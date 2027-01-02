mod bound;
mod type_var_matcher;
mod utils;

use core::fmt;
use parsa_python_cst::ParamKind;
use std::{
    borrow::Cow,
    cell::{Cell, RefCell},
    collections::{HashMap, HashSet},
    iter::Peekable,
};
use utils::AlreadySeen;

use crate::{prelude::*, type_::MaybeUnpackGatherer};
use type_var_matcher::TypeVarMatcher;
use utils::match_arguments_against_params;
pub(crate) use utils::{
    CalculatedTypeArgs, calc_callable_dunder_init_type_vars, calc_callable_type_vars,
    calc_class_dunder_init_type_vars, calc_func_type_vars, calc_untyped_func_type_vars,
};

use self::{
    bound::{Bound, BoundKind},
    type_var_matcher::CalculatingTypeArg,
};

use crate::{
    arguments::{Arg, ArgKind, InferredArg},
    format_data::ParamsStyle,
    match_::SignatureMatch,
    matcher::bound::BoundOrigin,
    params::{
        InferrableParamIterator, Param, WrappedParamType, WrappedStar, WrappedStarStar,
        matches_params,
    },
    type_::{
        GotType, OnTypeError, ParamSpecArg, ParamType, ReplaceSelf, StarParamType,
        StarStarParamType, TupleUnpack, TypeArgs, TypedDictGenerics, WithUnpack,
        add_param_spec_to_params,
    },
    type_helpers::{Callable, FuncLike, Function, Generics},
    utils::join_with_commas,
};

pub type CheckedTypeRecursion<'a> = AlreadySeen<'a, (&'a Type, &'a Type)>;

thread_local! {
    static MATCHING_CACHE: MatchingCache = MatchingCache::default();
}

type MatchingTypesCacheType = HashMap<(Type, Type, bool, Variance), Match>;

#[derive(Default)]
struct MatchingCache {
    avoid_recursions: RefCell<Vec<(Type, Type)>>,
    cached: RefCell<MatchingTypesCacheType>,
}

pub fn invalidate_matching_cache() {
    MATCHING_CACHE.with(|cache| {
        debug_assert!(cache.avoid_recursions.borrow().is_empty());
        cache.cached.borrow_mut().clear()
    })
}

#[derive(Default, Clone)]
pub(crate) struct Matcher<'a> {
    type_var_matchers: Vec<TypeVarMatcher>,
    pub checking_type_recursion: Option<CheckedTypeRecursion<'a>>,
    class: Option<&'a Class<'a>>,
    func_like: Option<&'a dyn FuncLike>,
    ignore_promotions: bool,
    pub is_matching_context: bool,
    pub precise_matching: bool, // This is what Mypy does with proper_subtype=True
    pub replace_self: Option<AsSelf<'a>>,
    pub ignore_positional_param_names: bool, // Matches `ignore_pos_arg_names` in Mypy
    match_reverse: bool,                     // For contravariance subtypes
    type_var_specific_matching_cache: MatchingTypesCacheType,
}

impl<'a> Matcher<'a> {
    fn new(
        class: Option<&'a Class<'a>>,
        func_like: &'a dyn FuncLike,
        type_var_matchers: Vec<TypeVarMatcher>,
        replace_self: Option<AsSelf<'a>>,
    ) -> Self {
        Self {
            class,
            func_like: Some(func_like),
            type_var_matchers,
            replace_self,
            ..Self::default()
        }
    }

    pub fn new_self_replacer(replace_self: AsSelf<'a>) -> Self {
        Self {
            replace_self: Some(replace_self),
            ..Self::default()
        }
    }

    pub fn new_class_matcher(i_s: &InferenceState, class: Class) -> Self {
        let type_var_likes = class.type_vars(i_s);
        if type_var_likes.is_empty() {
            Self::default()
        } else {
            Self {
                type_var_matchers: vec![TypeVarMatcher::new(
                    class.node_ref.as_link(),
                    type_var_likes.clone(),
                )],
                ..Self::default()
            }
        }
    }

    pub fn new_callable_matcher(callable: &'a Callable<'a>) -> Self {
        let type_vars = &callable.content.type_vars;
        let type_var_matcher = (!type_vars.is_empty())
            .then(|| TypeVarMatcher::new(callable.content.defined_at, type_vars.clone()));
        Self {
            class: None,
            type_var_matchers: type_var_matcher.into_iter().collect(),
            func_like: Some(callable),
            ..Self::default()
        }
    }

    pub fn new_reverse_callable_matcher(
        callable: &'a Callable<'a>,
        replace_self: Option<AsSelf<'a>>,
    ) -> Self {
        Self {
            match_reverse: true,
            replace_self,
            ..Self::new_callable_matcher(callable)
        }
    }

    pub fn with_precise_matching(mut self) -> Self {
        self.precise_matching = true;
        self
    }

    pub(crate) fn new_function_matcher(
        function: &'a Function<'a, 'a>,
        type_vars: &TypeVarLikes,
        replace_self: AsSelf<'a>,
    ) -> Self {
        let type_var_matcher = (!type_vars.is_empty())
            .then(|| TypeVarMatcher::new(function.node_ref.as_link(), type_vars.clone()));
        Self {
            type_var_matchers: type_var_matcher.into_iter().collect(),
            func_like: Some(function),
            replace_self: Some(replace_self),
            ..Self::default()
        }
    }

    pub fn new_typed_dict_matcher(typed_dict: &TypedDict) -> Self {
        let type_var_matcher = match &typed_dict.generics {
            TypedDictGenerics::NotDefinedYet(type_var_likes) => Some(TypeVarMatcher::new(
                typed_dict.defined_at,
                type_var_likes.clone(),
            )),
            TypedDictGenerics::None => None,
            TypedDictGenerics::Generics(_) => None,
        };
        Self {
            type_var_matchers: type_var_matcher.into_iter().collect(),
            ..Self::default()
        }
    }

    pub fn set_all_type_vars_uncalculated(&mut self) {
        for tvm in &mut self.type_var_matchers {
            for ta in &mut tvm.calculating_type_args {
                *ta = Default::default();
            }
        }
    }

    pub fn mark_mismatching_type_vars_uninferrable(&mut self, i_s: &InferenceState, other: &Self) {
        for (self_tvm, other_tvm) in self
            .type_var_matchers
            .iter_mut()
            .zip(other.type_var_matchers.iter())
        {
            for (self_ta, other_ta) in self_tvm
                .calculating_type_args
                .iter_mut()
                .zip(other_tvm.calculating_type_args.iter())
            {
                if other_ta.uninferrable {
                    self_ta.uninferrable = true;
                    continue;
                }
                if let Some(self_kind) = self_ta.maybe_calculated()
                    && let Some(other_kind) = other_ta.maybe_calculated()
                    && !self_kind.is_simple_same_type(i_s, other_kind).bool()
                {
                    self_ta.uninferrable = true;
                }
            }
        }
    }

    pub fn matches_callable(
        &mut self,
        i_s: &InferenceState,
        c1: &CallableContent,
        c2: &CallableContent,
    ) -> Match {
        debug!(
            "Matching callable {} against {}",
            c1.format(&FormatData::new_short(i_s.db)),
            c2.format(&FormatData::new_short(i_s.db)),
        );
        let indent = debug_indent();
        let mut c2 = Cow::Borrowed(c2);
        let type_var_matchers_len = self.type_var_matchers.len() as u32;
        if !c2.type_vars.is_empty() {
            if self
                .type_var_matchers
                .iter()
                .any(|tvm| tvm.match_in_definition == c2.defined_at)
                && let Some(new) = c2.change_temporary_matcher_index(i_s.db, type_var_matchers_len)
            {
                debug!(
                    "Changed type {} to use temporary matcher id {}",
                    new.format(&FormatData::new_short(i_s.db)),
                    type_var_matchers_len
                );
                c2 = Cow::Owned(new);
            }
            self.type_var_matchers
                .push(TypeVarMatcher::new(c2.defined_at, c2.type_vars.clone()))
        }

        let mut result = matches_params(i_s, self, &c1.params, &c2.params);
        if result.bool() || c1.return_type.has_type_vars() || c2.return_type.has_type_vars() {
            result &= c1.return_type.is_super_type_of(i_s, self, &c2.return_type);
        }

        if let Some(guard1) = &c1.guard {
            if let Some(guard2) = c2
                .guard
                .as_ref()
                .filter(|g2| guard1.from_type_is == g2.from_type_is)
            {
                if guard1.from_type_is {
                    result &= guard1.type_.is_same_type(i_s, self, &guard2.type_);
                } else {
                    result &= guard1.type_.is_super_type_of(i_s, self, &guard2.type_);
                }
            } else {
                result = Match::new_false();
            }
        }

        drop(indent);
        if cfg!(feature = "zuban_debug") && !c2.type_vars.is_empty() {
            let i = self
                .find_responsible_type_var_matcher_index(c2.defined_at, type_var_matchers_len)
                .unwrap();
            let matcher = &self.type_var_matchers[i];
            let generics = matcher.clone().into_generics_list(i_s.db, true);
            debug!(
                "Type vars for reverse callable matching [{}]{}",
                generics.format(&FormatData::new_short(i_s.db)),
                if matcher.has_unresolved_transitive_constraints() {
                    " (has unresolved transitive constraints)"
                } else {
                    ""
                }
            );
        }
        debug!(
            "Match callable {} :> {}: {:?}",
            c1.format(&FormatData::new_short(i_s.db)),
            c2.format(&FormatData::new_short(i_s.db)),
            result,
        );
        result
    }

    pub fn with_ignored_promotions() -> Self {
        Self {
            ignore_promotions: true,
            ..Self::default()
        }
    }

    pub fn with_ignore_positional_param_names(mut self) -> Self {
        self.ignore_positional_param_names = true;
        self
    }

    pub fn ignore_positional_param_names(&self) -> bool {
        self.ignore_positional_param_names
    }

    pub fn ignore_promotions(&self) -> bool {
        self.ignore_promotions
    }

    #[inline]
    pub fn might_have_defined_type_vars(&self) -> bool {
        !self.type_var_matchers.is_empty() || self.func_like.is_some()
    }

    #[inline]
    pub fn has_type_var_matcher(&self) -> bool {
        !self.type_var_matchers.is_empty()
    }

    #[inline]
    pub fn affects_types(
        &self,
        db: &Database,
        t1: &impl SearchTypeVars,
        t2: &impl SearchTypeVars,
    ) -> bool {
        self.affects_type_var_matcher(t1)
            || self.affects_type_var_matcher(t2)
            || t1.has_self_type(db)
            || t2.has_self_type(db)
    }

    #[inline]
    fn affects_type_var_matcher(&self, t: &impl SearchTypeVars) -> bool {
        t.search_type_vars_with_condition(&mut |usage| {
            self.find_responsible_type_var_matcher_index(
                usage.in_definition(),
                usage.temporary_matcher_id(),
            )
            .is_some()
        })
    }

    #[inline]
    pub fn has_responsible_type_var_matcher(&self, tv2: &TypeVarUsage) -> bool {
        self.find_responsible_type_var_matcher_index(tv2.in_definition, tv2.temporary_matcher_id)
            .is_some()
    }

    #[inline]
    pub fn has_responsible_type_var_tuple_matcher(&self, tvt2: &TypeVarTupleUsage) -> bool {
        self.find_responsible_type_var_matcher_index(tvt2.in_definition, tvt2.temporary_matcher_id)
            .is_some()
    }

    pub fn is_matching_reverse(&self) -> bool {
        self.match_reverse
    }

    pub fn has_calculated_type_args(&self) -> bool {
        self.type_var_matchers.iter().any(|tvm| {
            tvm.calculating_type_args
                .iter()
                .any(|type_arg| type_arg.calculated())
        })
    }

    pub fn match_reverse<T, C: FnOnce(&mut Self) -> T>(&mut self, callable: C) -> T {
        self.match_reverse = !self.match_reverse;
        let result = callable(self);
        self.match_reverse = !self.match_reverse;
        result
    }

    pub fn match_self(
        &mut self,
        i_s: &InferenceState,
        value_type: &Type,
        variance: Variance,
    ) -> Match {
        let check_enum = |e: &Enum| {
            if let Some(cls) = i_s.current_class() {
                (e.class == cls.as_link()).into()
            } else {
                recoverable_error!(
                    "Tried to match Self against enum, but current_class was not available"
                );
                Match::new_false()
            }
            //
        };
        match value_type {
            Type::Self_ => {
                if let Some(func_like) = self.func_like
                    && let Some(class) = func_like.class()
                    && let Some(other_class) = i_s.current_class()
                    && !other_class.class_link_in_mro(i_s.db, class.node_ref.as_link())
                {
                    debug!(
                        "Mismatched Self, because the func class {:?} is different from the i_s class {:?}",
                        class.qualified_name(i_s.db),
                        other_class.qualified_name(i_s.db),
                    );
                    return Match::new_false();
                }
                Match::new_true()
            }
            _ => {
                if self.is_matching_reverse() {
                    Match::new_false()
                } else {
                    if let Some(replace_self) = self.replace_self {
                        return replace_self().simple_matches(i_s, value_type, variance);
                    }
                    let check_class = |cls: Class| {
                        if self.func_like.is_none_or(|c| c.is_callable()) {
                            // In case we are working within a function, Self is bound already.
                            if cls.use_cached_class_infos(i_s.db).is_final
                                && let Some(current) = i_s.current_class()
                                && current.node_ref == cls.node_ref
                            {
                                return Match::new_true();
                            }
                        }
                        Match::new_false()
                    };
                    match value_type {
                        Type::Enum(e) => check_enum(e),
                        Type::EnumMember(m) => check_enum(&m.enum_),
                        Type::Class(c) => check_class(c.class(i_s.db)),
                        Type::Dataclass(c) => check_class(c.class(i_s.db)),
                        _ => Match::new_false(),
                    }
                }
            }
        }
    }

    fn find_responsible_type_var_matcher_index(
        &self,
        in_definition: PointLink,
        temporary_matcher_index: u32,
    ) -> Option<usize> {
        for (i, tv_matcher) in self.type_var_matchers.iter().enumerate() {
            if tv_matcher.match_in_definition == in_definition {
                if temporary_matcher_index > 0 && i != temporary_matcher_index as usize {
                    continue;
                }
                return Some(i);
            }
        }
        None
    }
    fn match_or_add_type_var_if_responsible(
        &mut self,
        i_s: &InferenceState,
        t1: &TypeVarUsage,
        value_type: &Type,
        variance: Variance,
    ) -> Option<Match> {
        if let Some(matcher_index) =
            self.find_responsible_type_var_matcher_index(t1.in_definition, t1.temporary_matcher_id)
        {
            if self.check_if_unresolved_transitive_constraint(
                TypeVarIndexed {
                    matcher_index,
                    type_var_index: t1.index.as_usize(),
                },
                |found_type_var| value_type.search_type_vars(found_type_var),
                || Bound::new(BoundKind::TypeVar(value_type.clone()).into(), variance),
            ) {
                debug!(
                    "Saved unresolved transitive constraint for {:?} for value_type {:?}",
                    t1.type_var.format_short(i_s.db),
                    value_type.format_short(i_s.db),
                );
                return Some(Match::new_true());
            }
            let replaced = if self.type_var_matchers.len() > 1 {
                value_type.replace_type_var_likes(i_s.db, &mut |usage| {
                    self.replace_implicit_type_var_likes(i_s.db, &usage)
                })
            } else {
                // TODO I'm not sure why we cannot/shouldn't remap for multiple type var matchers.
                Cow::Borrowed(value_type)
            };
            let tv_matcher = &mut self.type_var_matchers[matcher_index];
            return Some(tv_matcher.match_or_add_type_var(i_s, t1, &replaced, variance));
        }
        if !self.match_reverse {
            if let Some(class) = self.class
                && class.node_ref.as_link() == t1.in_definition
            {
                let g = class
                    .generics()
                    .nth_usage(i_s.db, &TypeVarLikeUsage::TypeVar(t1.clone()))
                    .expect_type_argument();
                debug!(
                    "Use class type argument {:?} to match {:?}",
                    g.format_short(i_s.db),
                    value_type.format_short(i_s.db),
                );
                self.class = None;
                let m = g.matches(i_s, self, value_type, variance);
                self.class = Some(class);
                return Some(m);
            }
            // If we're in a class context, we must also be in a method.
            if let Some(func_class) =
                self.maybe_func_class_for_usage(&TypeVarLikeUsage::TypeVar(t1.clone()))
            {
                let g = func_class
                    .generics()
                    .nth_usage(i_s.db, &TypeVarLikeUsage::TypeVar(t1.clone()))
                    .expect_type_argument();
                debug!(
                    "Use func type argument {:?} to match {:?}",
                    g.format_short(i_s.db),
                    value_type.format_short(i_s.db),
                );
                // Avoid matching the function again to avoid recursions
                let taken_func_like = self.func_like.take();
                let result = Some(g.matches(i_s, self, value_type, variance));
                self.func_like = taken_func_like;
                return result;
            }
            // The case that the if does not hit happens e.g. for
            // testInvalidNumberOfTypeArgs:
            // class C:  # Forgot to add type params here
            //     def __init__(self, t: T) -> None: pass
        }
        None
    }

    #[inline]
    fn check_if_unresolved_transitive_constraint(
        &mut self,
        tv: TypeVarIndexed,
        find_type_var: impl FnOnce(&mut dyn FnMut(TypeVarLikeUsage)),
        as_constraint: impl Fn() -> Bound,
    ) -> bool {
        if self.type_var_matchers.len() <= 1 {
            return false;
        }
        let mut has_unresolved_constraint = false;
        find_type_var(&mut |tv| {
            if self
                .find_responsible_type_var_matcher_index(
                    tv.in_definition(),
                    tv.temporary_matcher_id(),
                )
                .is_some()
            {
                has_unresolved_constraint = true;
            }
        });
        if has_unresolved_constraint {
            self.add_unresolved_constraint(tv, as_constraint())
        }
        has_unresolved_constraint
    }

    fn add_unresolved_constraint(&mut self, tv: TypeVarIndexed, constraint: Bound) {
        if let Some(tv_matcher) = self.type_var_matchers.get_mut(tv.matcher_index) {
            if let Some(calculating_type_arg) =
                tv_matcher.calculating_type_args.get_mut(tv.type_var_index)
            {
                calculating_type_arg
                    .unresolved_transitive_constraints
                    .push(constraint)
            } else {
                recoverable_error!("A TypeVar was missing for a specific matcher")
            }
        } else {
            recoverable_error!("A matcher was missing for a TypeVar")
        }
    }

    pub fn match_or_add_type_var(
        &mut self,
        i_s: &InferenceState,
        tv1: &TypeVarUsage,
        other: &Type,
        variance: Variance,
    ) -> Match {
        debug!(
            "Match TypeVar {:?} against {:?}",
            tv1.type_var.format_short(i_s.db),
            other.format_short(i_s.db)
        );
        let _indent = debug_indent();
        let other_side = match other {
            Type::TypeVar(tv2) => self
                .match_reverse(|matcher| {
                    debug!("Since both sides are TypeVars also match TypeVar against other side");
                    let _indent = debug_indent();
                    matcher.match_or_add_type_var_if_responsible(
                        i_s,
                        tv2,
                        &Type::TypeVar(tv1.clone()),
                        variance.invert(),
                    )
                })
                .unwrap_or_else(|| {
                    (tv1.index == tv2.index && tv1.in_definition == tv2.in_definition).into()
                }),
            _ => Match::new_false(),
        };
        let m = self.match_or_add_type_var_if_responsible(i_s, tv1, other, variance);
        m.unwrap_or(other_side)
    }

    pub fn match_or_add_type_var_reverse_if_responsible(
        &mut self,
        i_s: &InferenceState,
        type_var_usage: &TypeVarUsage,
        other: &Type,
        variance: Variance,
    ) -> Option<Match> {
        self.match_reverse(|matcher| {
            matcher.match_or_add_type_var_if_responsible(
                i_s,
                type_var_usage,
                other,
                variance.invert(),
            )
        })
    }

    pub fn match_or_add_type_var_tuple(
        &mut self,
        i_s: &InferenceState,
        tvt1: &TypeVarTupleUsage,
        args2: TupleArgs,
        variance: Variance,
    ) -> Match {
        let other_side = match &args2 {
            TupleArgs::WithUnpack(WithUnpack {
                before,
                unpack: TupleUnpack::TypeVarTuple(tvt2),
                after,
            }) if before.is_empty() && after.is_empty() => self.match_reverse(|matcher| {
                matcher.match_or_add_type_var_tuple_internal(
                    i_s,
                    tvt2,
                    TupleArgs::WithUnpack(WithUnpack::with_empty_before_and_after(
                        TupleUnpack::TypeVarTuple(tvt1.clone()),
                    )),
                    variance.invert(),
                )
            }),
            _ => Match::new_false(),
        };
        let m = self.match_or_add_type_var_tuple_internal(i_s, tvt1, args2, variance);
        m.or(|| other_side)
    }

    fn match_or_add_type_var_tuple_internal(
        &mut self,
        i_s: &InferenceState,
        tvt: &TypeVarTupleUsage,
        args2: TupleArgs,
        variance: Variance,
    ) -> Match {
        if let Some(matcher_index) = self
            .find_responsible_type_var_matcher_index(tvt.in_definition, tvt.temporary_matcher_id)
        {
            if self.check_if_unresolved_transitive_constraint(
                TypeVarIndexed {
                    matcher_index,
                    type_var_index: tvt.index.as_usize(),
                },
                |found_type_var| args2.search_type_vars(found_type_var),
                || Bound::new_type_args(TypeArgs::new(args2.clone()), variance),
            ) {
                return Match::new_true();
            }
            let tv_matcher = &mut self.type_var_matchers[matcher_index];
            let m = tv_matcher.calculating_type_args[tvt.index.as_usize()]
                .merge(i_s, Bound::new_type_args(TypeArgs::new(args2), variance));
            debug!(
                "Generics after changing {:?} (#{}/{}) are now: [{}]",
                tvt.type_var_tuple.format(&FormatData::new_short(i_s.db)),
                tvt.temporary_matcher_id,
                tvt.index.as_usize(),
                tv_matcher.debug_format(i_s.db),
            );
            return m;
        }

        if !self.match_reverse {
            let usage = TypeVarLikeUsage::TypeVarTuple(tvt.clone());
            if let Some(class) = self.class
                && class.node_ref.as_link() == tvt.in_definition
            {
                let ts1 = class
                    .generics()
                    .nth_usage(i_s.db, &usage)
                    .expect_type_arguments();
                return ts1
                    .args
                    .matches(i_s, &mut Matcher::default(), &args2, variance);
            }
            // If we're in a class context, we must also be in a method.
            if let Some(func_class) = self.maybe_func_class_for_usage(&usage) {
                let ts1 = func_class
                    .generics()
                    .nth_usage(i_s.db, &usage)
                    .expect_type_arguments();
                return ts1
                    .args
                    .matches(i_s, &mut Matcher::default(), &args2, variance);
            }
        }
        match args2 {
            TupleArgs::WithUnpack(u) => {
                u.before.is_empty()
                    && u.after.is_empty()
                    && matches!(&u.unpack, TupleUnpack::TypeVarTuple(tvt2) if tvt == tvt2)
            }
            TupleArgs::ArbitraryLen(t) => {
                t.is_any() || t.is_object(i_s.db) && variance == Variance::Contravariant
            }
            TupleArgs::FixedLen(_) => false,
        }
        .into()
    }

    pub fn match_unpack_against_params<'db: 'x, 'x, P: Param<'x>>(
        &mut self,
        i_s: &InferenceState<'db, '_>,
        tuple: &Tuple,
        params: &mut Peekable<impl Iterator<Item = P>>,
        variance: Variance,
    ) -> Option<Match> {
        let has_uncalculated_type_var_tuple = Cell::new(false);
        let param_args = if let TupleArgs::WithUnpack(with_unpack) = &tuple.args
            && let TupleUnpack::TypeVarTuple(tvt) = &with_unpack.unpack
            && with_unpack.after.is_empty()
        {
            let mut positional_params: Vec<P> = vec![];
            let mut known_positional_count = 0;
            let mut no_default_count = 0;
            while let Some(p) = params.next_if(|p| match p.kind(i_s.db) {
                ParamKind::PositionalOnly | ParamKind::PositionalOrKeyword => {
                    known_positional_count += 1;
                    if !p.has_default() {
                        no_default_count += 1;
                    }
                    true
                }
                ParamKind::Star => true,
                _ => false,
            }) {
                positional_params.push(p)
            }
            if let Some(matcher_index) = self.find_responsible_type_var_matcher_index(
                tvt.in_definition,
                tvt.temporary_matcher_id,
            ) && with_unpack.before.len() < known_positional_count
                && no_default_count != known_positional_count
            {
                // There are default params and some of them might not be necessary as a type
                // argument. Therefore we gather the defaults as part of the type arguments in this
                // special case and save it as well as the tuple information so it can be used
                // downstream when matching this specific tuple.
                let mut matches = Match::new_true();
                let mut positional_params = positional_params.into_iter();
                for (match_t, param) in with_unpack.before.iter().zip(positional_params.by_ref()) {
                    matches &= match_t.matches(
                        i_s,
                        self,
                        param.specific(i_s.db).expect_positional_type(),
                        variance,
                    );
                }
                let tv_matcher = &mut self.type_var_matchers[matcher_index];
                let found =
                    gather_unpack_args(i_s.db, &tuple.args, &mut positional_params.peekable())?;
                matches &= tv_matcher.calculating_type_args[tvt.index.as_usize()]
                    .merge(i_s, Bound::new_type_args(found, variance));
                return Some(matches);
            }
            let args = self.replace_type_var_likes(
                i_s.db,
                &tuple.args,
                false,
                |usage| {
                    if matches!(usage, TypeVarLikeUsage::TypeVarTuple(_)) {
                        has_uncalculated_type_var_tuple.set(true)
                    }
                    Some(usage.as_type_var_like().as_never_generic_item(i_s.db))
                },
                &|| None,
            );
            // Just fall back to gathering the params
            gather_unpack_args(i_s.db, &args, &mut positional_params.into_iter().peekable())?
        } else {
            gather_unpack_args(i_s.db, &tuple.args, params)?
        };
        Some(tuple.args.matches(i_s, self, &param_args.args, variance))
    }

    pub fn match_or_add_param_spec<'db: 'x, 'x, P2: Param<'x>, I: Iterator<Item = P2>>(
        &mut self,
        i_s: &InferenceState<'db, '_>,
        p1: &ParamSpecUsage,
        params2_iterator: I,
        variance: Variance,
    ) -> Match {
        let new_params = |params: I| {
            CallableParams::new_simple(params.map(|p| p.into_callable_param()).collect())
        };
        if let Some(matcher_index) =
            self.find_responsible_type_var_matcher_index(p1.in_definition, p1.temporary_matcher_id)
        {
            return self.match_or_add_param_spec_internal(
                i_s,
                matcher_index,
                p1,
                new_params(params2_iterator),
                variance,
            );
        }
        if !self.match_reverse {
            if let Some(class) = self.class
                && class.node_ref.as_link() == p1.in_definition
            {
                let usage = class.nth_param_spec_usage(i_s.db, p1);
                return matches_params(
                    i_s,
                    &mut Matcher::default(),
                    &usage.params,
                    &new_params(params2_iterator),
                );
            }
            let usage = &TypeVarLikeUsage::ParamSpec(p1.clone());
            if let Some(func_class) = self.maybe_func_class_for_usage(usage) {
                let ts1 = func_class
                    .generics()
                    .nth_usage(i_s.db, usage)
                    .expect_param_spec_arg();
                return matches_params(
                    i_s,
                    &mut Matcher::default(),
                    &ts1.params,
                    &new_params(params2_iterator),
                );
            }
        }
        let mut star_count = 0;
        for p in params2_iterator {
            let t = match p.specific(i_s.db) {
                WrappedParamType::Star(WrappedStar::ParamSpecArgs(p2)) => {
                    // Nothing comes after *args: P2.args except the kwargs part that will be
                    // checked earlier, so we can safely return.
                    if let Some(matcher_index) = self.find_responsible_type_var_matcher_index(
                        p2.in_definition,
                        p2.temporary_matcher_id,
                    ) {
                        return self.match_or_add_param_spec_internal(
                            i_s,
                            matcher_index,
                            p2,
                            CallableParams::new_param_spec(p1.clone()),
                            variance,
                        );
                    }
                    let result = p1 == p2;
                    if !result {
                        debug!("ParamSpec mismatch, because the two specs did not match")
                    }
                    return result.into();
                }
                WrappedParamType::Star(WrappedStar::ArbitraryLen(t))
                | WrappedParamType::StarStar(WrappedStarStar::ValueType(t)) => t,
                _ => {
                    debug!("ParamSpec mismatch, because no match found");
                    return Match::new_false();
                }
            };
            star_count += t.is_none_or(|t| {
                t.is_any() || variance == Variance::Covariant && t.is_object(i_s.db)
            }) as usize;
        }
        (star_count == 2).into()
    }

    fn match_or_add_param_spec_internal(
        &mut self,
        i_s: &InferenceState,
        matcher_index: usize,
        usage: &ParamSpecUsage,
        new_params: CallableParams,
        variance: Variance,
    ) -> Match {
        let type_var_index = usage.index.as_usize();
        if self.check_if_unresolved_transitive_constraint(
            TypeVarIndexed {
                matcher_index,
                type_var_index: usage.index.as_usize(),
            },
            |found_type_var| new_params.search_type_vars(found_type_var),
            || Bound::new_param_spec(new_params.clone(), variance.invert()),
        ) {
            return Match::new_true();
        }
        let tv_matcher = &mut self.type_var_matchers[matcher_index];
        // It feels weird that we invert the variance here. However we have inverted the
        // variance to match params and we just invert it back.
        tv_matcher.calculating_type_args[type_var_index]
            .merge(i_s, Bound::new_param_spec(new_params, variance.invert()))
    }

    pub(crate) fn match_param_spec_arguments<'db>(
        &mut self,
        i_s: &InferenceState<'db, '_>,
        usage: &ParamSpecUsage,
        args: Box<[Arg<'db, '_>]>,
        func_like: &dyn FuncLike,
        add_issue: &dyn Fn(IssueKind) -> bool,
        on_type_error: Option<OnTypeError>,
        of_function: &dyn Fn(&str) -> Option<Box<str>>,
    ) -> SignatureMatch {
        let func_class;
        let param_spec_usage;
        let params = if let Some(matcher_index) = self.find_responsible_type_var_matcher_index(
            usage.in_definition,
            usage.temporary_matcher_id,
        ) {
            let tv_matcher = &mut self.type_var_matchers[matcher_index];
            let t = &mut tv_matcher.calculating_type_args[usage.index.as_usize()].type_;
            let bound = match t {
                // TODO fix variance for matching
                Bound::Invariant(bound) | Bound::Upper(bound) | Bound::Lower(bound) => bound,
                Bound::Uncalculated { .. } => {
                    // TODO fix variance
                    *t = Bound::new_param_spec(
                        infer_params_from_args(i_s, &args),
                        Variance::Contravariant,
                    );
                    return SignatureMatch::new_true();
                }
                Bound::UpperAndLower(upper, _lower) => {
                    // TODO also match with lower
                    upper
                }
            };
            match &bound.kind {
                BoundKind::ParamSpec(p) => p,
                _ => unreachable!(),
            }
        } else if let Some(fc) =
            self.maybe_func_class_for_usage(&TypeVarLikeUsage::ParamSpec(usage.clone()))
        {
            func_class = fc;
            param_spec_usage = func_class.nth_param_spec_usage(i_s.db, usage);
            &param_spec_usage.params
        } else if self
            .class
            .is_some_and(|c| usage.in_definition == c.node_ref.as_link())
        {
            param_spec_usage = self.class.unwrap().nth_param_spec_usage(i_s.db, usage);
            &param_spec_usage.params
        } else {
            return match args.as_ref() {
                [
                    arg @ Arg {
                        kind: ArgKind::ParamSpec { usage: u2, .. },
                        ..
                    },
                ] => {
                    let matches = usage == u2;
                    if !matches {
                        let expected_name = usage.param_spec.name(i_s.db);
                        let got_name = u2.param_spec.name(i_s.db);
                        arg.add_argument_issue(
                            i_s,
                            &format!("\"*{got_name}.args\""),
                            &format!("{expected_name}.args"),
                            of_function,
                        );
                        let mut kwarg = arg.clone();
                        let ArgKind::ParamSpec { position, .. } = &mut kwarg.kind else {
                            unreachable!()
                        };
                        *position += 1;
                        kwarg.add_argument_issue(
                            i_s,
                            &format!("\"**{got_name}.kwargs\""),
                            &format!("{expected_name}.kwargs"),
                            of_function,
                        );
                    }
                    matches.into()
                }
                _ => {
                    if args.is_empty() {
                        if on_type_error.is_some() {
                            let s = on_type_error
                                .and_then(|on_type_error| {
                                    (on_type_error.generate_diagnostic_string)(func_like, i_s.db)
                                })
                                .map(|s| format!(" for {s}").into())
                                .unwrap_or_else(|| Box::from(""));
                            add_issue(IssueKind::TooFewArguments(s));
                        }
                        return SignatureMatch::False { similar: false };
                    }
                    for arg in args.iter() {
                        let inferred = match arg.infer(&mut ResultContext::Unknown) {
                            InferredArg::Inferred(inferred) => {
                                if inferred.maybe_any(i_s.db).is_some() {
                                    continue;
                                }
                                inferred
                            }
                            // It seems like simply skipping these is fine and it's not necessary
                            // to add an issue here, because I was not able to create a case where
                            // these are needed.
                            InferredArg::ParamSpec { .. } => continue,
                            InferredArg::StarredWithUnpack(_) => continue,
                        };
                        let got_t = inferred.as_cow_type(i_s);
                        let got = GotType::from_arg(i_s, arg, &got_t);
                        let param_spec_name = usage.param_spec.name(i_s.db);
                        let expected = match &got {
                            GotType::DoubleStarred(_) => format!("{param_spec_name}.kwargs"),
                            _ => format!("{param_spec_name}.args"),
                        };
                        let got = &format!("\"{}\"", got.format(&FormatData::new_short(i_s.db)));
                        arg.add_argument_issue(i_s, got, &expected, of_function);
                    }
                    SignatureMatch::False { similar: false }
                }
            };
        };
        match params {
            CallableParams::Simple(params) => {
                let iter = InferrableParamIterator::new(
                    i_s.db,
                    params.as_ref().iter(),
                    args.into_vec().into_iter(),
                );
                match_arguments_against_params(
                    i_s,
                    &mut Matcher::default(),
                    func_like,
                    &add_issue,
                    on_type_error,
                    iter,
                )
            }
            CallableParams::Any(_) => SignatureMatch::new_true(),
        }
    }

    pub fn format(
        &self,
        usage: &TypeVarLikeUsage,
        format_data: &FormatData,
        params_style: ParamsStyle,
    ) -> MatcherFormatResult {
        // In general this whole function should look very similar to the matches function, since
        // on mismatches this can be run.
        if let Some(i) = self.find_responsible_type_var_matcher_index(
            usage.in_definition(),
            usage.temporary_matcher_id(),
        ) {
            let current =
                &self.type_var_matchers[i].calculating_type_args[usage.index().as_usize()];
            return current
                .type_
                .format(usage, &format_data.remove_matcher(), params_style);
        }
        if !self.match_reverse {
            if let Some(class) = self.class
                && class.node_ref.as_link() == usage.in_definition()
            {
                return MatcherFormatResult::Str(
                    class
                        .generics()
                        .nth_usage(format_data.db, usage)
                        .format(&format_data.remove_matcher())
                        .unwrap_or("()".into()),
                );
            }
            if let Some(func_class) = self.maybe_func_class_for_usage(usage) {
                let generic = func_class.generics().nth_usage(format_data.db, usage);
                let is_same = match (usage, generic.as_ref()) {
                    (TypeVarLikeUsage::TypeVar(u1), Generic::TypeArg(Type::TypeVar(u2))) => {
                        u1 == u2
                    }
                    // TODO there should probably be TypeVarTuple/ParamSpec cases here, but we can
                    // probably just wait until we have a proper test case.
                    _ => false,
                };
                // If it's the same, it probably recurses, which we want to avoid
                if !is_same {
                    return MatcherFormatResult::Str(
                        generic.format(format_data).unwrap_or("()".into()),
                    );
                }
            }
        }
        format_data
            .remove_matcher()
            .format_type_var_like(usage, params_style)
    }

    pub fn remove_self_from_callable(
        self,
        i_s: &InferenceState,
        mut callable: CallableContent,
    ) -> CallableContent {
        // Since self was removed, there is no self without annotation anymore.
        callable
            .kind
            .update_had_first_self_or_class_annotation(true);

        if !callable.type_vars.is_empty()
            && let Some(tv_matcher) = self.type_var_matchers.first()
        {
            let defined_at = callable.defined_at;
            callable = callable.replace_type_var_likes_and_self_inplace(
                i_s.db,
                &mut self.as_usage_closure(i_s.db, false, |usage| {
                    if usage.in_definition() == defined_at {
                        let index = usage.index().as_usize();
                        let c = &tv_matcher.calculating_type_args[index];
                        debug_assert!(!c.calculated());
                        let new_index = tv_matcher
                            .calculating_type_args
                            .iter()
                            .take(index)
                            .filter(|c| !c.calculated())
                            .count();
                        Some(usage.into_generic_item_with_new_index(new_index.into()))
                    } else {
                        None
                    }
                }),
                &|| None,
            );
            let mut old_type_vars = std::mem::replace(
                &mut callable.type_vars,
                i_s.db.python_state.empty_type_var_likes.clone(),
            )
            .as_vec();
            for (i, c) in tv_matcher.calculating_type_args.iter().enumerate().rev() {
                if c.calculated() {
                    old_type_vars.remove(i);
                }
            }
            if !old_type_vars.is_empty() {
                callable.type_vars = TypeVarLikes::from_vec(old_type_vars);
            }
        }
        callable
    }

    pub fn replace_type_var_likes_for_nested_context<
        'x,
        T: ReplaceTypeVarLikes + Clone + SearchTypeVars,
    >(
        &self,
        db: &Database,
        t: &'x T,
    ) -> Cow<'x, T> {
        self.replace_type_var_likes(
            db,
            t,
            true,
            |usage| {
                Some(
                    if let TypeVarLikeUsage::TypeVar(tv_usage) = &usage
                    // Self names for TypeVars are a bit special, the context is probably wanted
                    // unlike other TypeVars.
                    && tv_usage.type_var.is_self_name()
                    && let TypeVarKind::Bound(bound) = tv_usage.type_var.kind(db)
                    {
                        Generic::TypeArg(bound.clone())
                    } else {
                        usage.as_any_generic_item()
                    },
                )
            },
            &|| {
                let func_like = self.func_like?;
                let class = func_like.class()?;
                Some(class.as_type(db))
            },
        )
    }

    pub fn replace_type_var_likes_for_unknown_type_vars<
        'x,
        T: ReplaceTypeVarLikes + Clone + SearchTypeVars,
    >(
        &self,
        db: &Database,
        t: &'x T,
    ) -> Cow<'x, T> {
        self.replace_type_var_likes(
            db,
            t,
            false,
            |usage| Some(usage.as_type_var_like().as_never_generic_item(db)),
            &|| None,
        )
    }

    fn replace_type_var_likes<'x, T: ReplaceTypeVarLikes + Clone + SearchTypeVars>(
        &self,
        db: &Database,
        t: &'x T,
        for_context: bool,
        on_uncalculated: impl Fn(TypeVarLikeUsage) -> Option<Generic>,
        replace_self: ReplaceSelf,
    ) -> Cow<'x, T> {
        t.replace_type_var_likes_and_self(
            db,
            &mut self.as_usage_closure(
                db,
                // TODO It is a bad heuristic to do this for Callable only at the moment, however
                // we would need to do this in a more sophisticated way to keep track of the
                // expected variance.
                for_context && !t.find_in_type(db, &mut |t| matches!(t, Type::Callable(_))),
                on_uncalculated,
            ),
            replace_self,
        )
    }

    pub fn replace_usage_if_calculated(
        &self,
        db: &Database,
        usage: TypeVarLikeUsage,
    ) -> Option<Generic> {
        self.as_usage_closure(db, false, |_| None)(usage)
    }

    fn as_usage_closure<'b>(
        &'b self,
        db: &'b Database,
        for_context: bool,
        on_uncalculated: impl Fn(TypeVarLikeUsage) -> Option<Generic> + 'b,
    ) -> impl Fn(TypeVarLikeUsage) -> Option<Generic> + 'b {
        move |usage| {
            if let Some(i) = self.find_responsible_type_var_matcher_index(
                usage.in_definition(),
                usage.temporary_matcher_id(),
            ) {
                let current =
                    &self.type_var_matchers[i].calculating_type_args[usage.index().as_usize()];
                if for_context && matches!(current.type_, Bound::Lower(_)) {
                    return on_uncalculated(usage);
                }
                return current
                    .type_
                    .clone()
                    .into_maybe_generic_item(db, true, |_| on_uncalculated(usage));
            }
            self.replace_implicit_type_var_likes(db, &usage)
        }
    }

    fn replace_implicit_type_var_likes(
        &self,
        db: &Database,
        usage: &TypeVarLikeUsage,
    ) -> Option<Generic> {
        if let Some(c) = self.class
            && c.node_ref.as_link() == usage.in_definition()
        {
            return Some(c.generics().nth_usage(db, usage).into_owned());
        }
        if let Some(func_class) = self.maybe_func_class_for_usage(usage) {
            let g = func_class.generics().nth_usage(db, usage).into_owned();
            // We want to make sure that we don't remap the func_class again (otherwise we
            // cause infinite recursions)
            let without_func_class = Self {
                type_var_matchers: self.type_var_matchers.clone(),
                ..Self::default()
            };
            return Some(match g {
                Generic::TypeArg(t) => Generic::TypeArg(
                    without_func_class
                        .replace_type_var_likes_for_nested_context(db, &t)
                        .into_owned(),
                ),
                Generic::TypeArgs(ts) => Generic::TypeArgs(
                    without_func_class
                        .replace_type_var_likes_for_nested_context(db, &ts)
                        .into_owned(),
                ),
                Generic::ParamSpecArg(p) => Generic::ParamSpecArg(ParamSpecArg::new(
                    self.replace_type_var_likes_for_nested_context(db, &p.params)
                        .into_owned(),
                    None,
                )),
            });
        }
        None
    }

    fn maybe_func_class_for_usage(&self, usage: &TypeVarLikeUsage) -> Option<Class<'a>> {
        self.func_like
            .as_ref()
            .and_then(|f| f.class())
            .filter(|func_class| {
                usage.in_definition() == func_class.node_ref.as_link()
                    && !matches!(func_class.generics, Generics::Self_ { .. })
            })
    }

    pub fn set_all_contained_type_vars_to_any<S: SearchTypeVars>(
        &mut self,
        type_: &S,
        cause: AnyCause,
    ) {
        for (i, tvm) in self.type_var_matchers.iter_mut().enumerate() {
            tvm.set_all_contained_type_vars_to_any(
                |callback| type_.search_type_vars(callback),
                i as u32,
                cause,
            )
        }
    }

    pub fn avoid_recursion(
        &mut self,
        type1: &Type,
        type2: &Type,
        callable: impl FnOnce(&mut Matcher) -> Match,
    ) -> Match {
        let checking_type_recursion = CheckedTypeRecursion {
            current: (type1, type2),
            previous: self.checking_type_recursion.as_ref(),
        };
        if checking_type_recursion.is_cycle() {
            return Match::new_true();
        }
        let mut inner_matcher = Matcher {
            type_var_matchers: std::mem::take(&mut self.type_var_matchers),
            checking_type_recursion: Some(checking_type_recursion),
            class: self.class,
            func_like: self.func_like,
            ignore_promotions: self.ignore_promotions,
            precise_matching: self.precise_matching,
            ignore_positional_param_names: self.ignore_positional_param_names,
            replace_self: self.replace_self,
            match_reverse: self.match_reverse,
            type_var_specific_matching_cache: std::mem::take(
                &mut self.type_var_specific_matching_cache,
            ),
            is_matching_context: self.is_matching_context,
        };
        let result = callable(&mut inner_matcher);
        // Need to move back, because it was moved previously.
        self.type_var_matchers = std::mem::take(&mut inner_matcher.type_var_matchers);
        self.type_var_specific_matching_cache =
            std::mem::take(&mut inner_matcher.type_var_specific_matching_cache);
        result
    }

    fn constraint_count(&self) -> usize {
        self.type_var_matchers
            .iter()
            .flat_map(|tvm| {
                tvm.calculating_type_args
                    .iter()
                    .map(|c| c.unresolved_transitive_constraints.len() + c.calculated() as usize)
            })
            .sum()
    }

    fn calculating_arg(&self, tv: TypeVarIndexed) -> &CalculatingTypeArg {
        &self.type_var_matchers[tv.matcher_index].calculating_type_args[tv.type_var_index]
    }

    fn find_secondary_transitive_constraints(
        &mut self,
        db: &Database,
        cycles: &TypeVarCycles,
    ) -> Match {
        debug!("Start calculating secondary transitive constraints");
        let _indent = debug_indent();
        for cycle in &cycles.cycles {
            let mut unresolved = vec![];
            // First check for all relevant unresolved constraints in the cycle that are non-cycles
            for tv_index in &cycle.set {
                let tv = self.calculating_arg(*tv_index);
                for u in &tv.unresolved_transitive_constraints {
                    let mut is_cycle = false;
                    u.search_type_vars(&mut |usage| {
                        if let Some(matcher_index) = self.find_responsible_type_var_matcher_index(
                            usage.in_definition(),
                            usage.temporary_matcher_id(),
                        ) {
                            let current = TypeVarIndexed {
                                matcher_index,
                                type_var_index: usage.index().as_usize(),
                            };
                            if cycle.set.contains(&current) {
                                is_cycle = true;
                            }
                        }
                    });
                    if !is_cycle {
                        unresolved.push(u.clone());
                    }
                }
            }

            // Check non-transitive constraints first
            for wanted_constraint in &unresolved {
                for tv_index in &cycle.set {
                    let c = self.calculating_arg(*tv_index);
                    if c.calculated() {
                        let bound = c.type_.clone();
                        let i_s = &InferenceState::new_in_unknown_file(db);

                        let t1 = match wanted_constraint {
                            Bound::Invariant(t) => t,
                            Bound::Upper(t) => t,
                            Bound::UpperAndLower(t, _) => {
                                debug!("TODO Maybe unreachable?");
                                t
                            }
                            Bound::Lower(t) => t,
                            Bound::Uncalculated { .. } => unreachable!(),
                        };
                        let (t2, variance) = match bound {
                            Bound::Invariant(t) => (t, Variance::Invariant),
                            Bound::Upper(t) => (t, Variance::Contravariant),
                            Bound::UpperAndLower(upper, lower) => {
                                t1.matches(i_s, self, &lower, Variance::Covariant);
                                (upper, Variance::Contravariant)
                            }
                            Bound::Lower(t) => (t, Variance::Covariant),
                            Bound::Uncalculated { .. } => unreachable!(),
                        };
                        let m = t1.matches(i_s, self, &t2, variance);
                        if !m.bool() {
                            return m;
                        }
                        debug!(
                            "Secondary constraint match {variance:?} for {} against {}: {m:?}",
                            t1.format_short(db),
                            t2.format_short(db)
                        );
                    }
                }
            }

            // TODO check unresolved against each other
        }
        Match::new_true()
    }

    fn finish_matcher(
        mut self,
        i_s: &InferenceState,
    ) -> (Self, Result<Option<TypeVarLikes>, Match>) {
        if self.type_var_matchers.len() < 2 {
            // Finishing is only needed if multiple type var matchers need to negotiate type
            // vars.
            return (self, Ok(None));
        }

        // This does what Mypy introduced with --new-type-inference, which is described here:
        //
        // - https://github.com/python/mypy/pull/15287
        // - https://github.com/python/mypy/pull/15754
        // - Description of the algorithm:
        //   https://inria.hal.science/inria-00073205/document Definition 7.1

        // First we find cycles, i.e. type var likes that depend on each other.
        let mut cycles = self.find_unresolved_transitive_constraint_cycles();
        let before = self.constraint_count();
        // Some cases need to propagate type vars across ParamSpec and TypeVarTuple. In that case
        // we need to match constraints against each other, see for example
        // testInferenceAgainstGenericParamSpecSecondary.
        let m = self.find_secondary_transitive_constraints(i_s.db, &cycles);
        if !m.bool() {
            debug!("Secondary transitive constraint mismatch -> abort");
            return (self, Err(m));
        }
        // If constraints were added, that we rescan for cycles, because the information is out of
        // date.
        if before < self.constraint_count() {
            cycles = self.find_unresolved_transitive_constraint_cycles();
        }
        // Some cycles have no bounds at all. In that case we need to "invent" type variables that
        // will take the place of the cycles.
        if let Err(m) = self.add_free_type_var_likes_to_cycles(i_s.db, &mut cycles) {
            return (self, Err(m));
        }

        if cfg!(feature = "zuban_debug") {
            debug!("Got the following transitive constraint cycles:");
            for cycle in &cycles.cycles {
                let bound = match cycle.free_type_var_index {
                    Some(index) => format!(
                        "with free type var {:?}",
                        cycles.free_type_var_likes[index].name(i_s.db)
                    ),
                    None => "has bounds".into(),
                };
                debug!(" - {} {}", cycle.format(&self, i_s.db), bound);
            }
        }
        for cycle in &cycles.cycles {
            debug!(
                "Try to resolve the following transitive constraint cycle: {}",
                cycle.format(&self, i_s.db)
            );
            let _indent = debug_indent();
            if let Err(e) = self.resolve_cycle(i_s, &cycles, cycle) {
                // Set the type vars to Any if the cycle is impossible
                for type_var_matcher in &mut self.type_var_matchers {
                    for (i, c) in type_var_matcher
                        .calculating_type_args
                        .iter_mut()
                        .enumerate()
                    {
                        c.type_
                            .set_to_any(&type_var_matcher.type_var_likes[i], AnyCause::FromError);
                    }
                }
                return (self, Err(e));
            }
        }
        (
            self,
            Ok((!cycles.free_type_var_likes.is_empty())
                .then(|| TypeVarLikes::from_vec(cycles.free_type_var_likes))),
        )
    }

    fn resolve_cycle(
        &mut self,
        i_s: &InferenceState,
        cycles: &TypeVarCycles,
        cycle: &TypeVarCycle,
    ) -> Result<(), Match> {
        let bound = if let Some(free_type_var_index) = cycle.free_type_var_index {
            // We are using the first matcher, because the first matcher is responsible for the
            // type vars that we actually care about.
            // TODO please explain why this is fine in cases like __init__ with generics in both
            // class and function.
            let in_definition = self.type_var_matchers[0].match_in_definition;
            Bound::Invariant(
                match cycles.free_type_var_likes[free_type_var_index].clone() {
                    TypeVarLike::TypeVar(type_var) => {
                        BoundKind::TypeVar(Type::TypeVar(TypeVarUsage {
                            type_var,
                            index: free_type_var_index.into(),
                            in_definition,
                            temporary_matcher_id: 0,
                        }))
                    }
                    TypeVarLike::TypeVarTuple(tvt) => BoundKind::TypeVarTuple(TypeArgs::new(
                        TupleArgs::WithUnpack(WithUnpack::with_empty_before_and_after(
                            TupleUnpack::TypeVarTuple(TypeVarTupleUsage {
                                type_var_tuple: tvt,
                                index: free_type_var_index.into(),
                                in_definition,
                                temporary_matcher_id: 0,
                            }),
                        )),
                    )),
                    TypeVarLike::ParamSpec(param_spec) => {
                        let usage = ParamSpecUsage {
                            param_spec,
                            index: free_type_var_index.into(),
                            in_definition,
                            temporary_matcher_id: 0,
                        };
                        BoundKind::ParamSpec(CallableParams::new_param_spec(usage))
                    }
                }
                .into(),
            )
        } else {
            Bound::default()
        };
        let mut current = CalculatingTypeArg {
            type_: bound,
            ..Default::default()
        };
        for tv_in_cycle in &cycle.set {
            // Use normal bound
            let used = &mut self.type_var_matchers[tv_in_cycle.matcher_index].calculating_type_args
                [tv_in_cycle.type_var_index];

            // Use unresolved transitive constraints
            let unresolved_transitive_constraints =
                std::mem::take(&mut used.unresolved_transitive_constraints);

            let m = current.merge_full(i_s, std::mem::take(used));
            if !m.bool() {
                debug!("Wasn't able to merge cycle");
                return Err(m);
            }

            for unresolved in unresolved_transitive_constraints.into_iter() {
                // Cache unresolved transitive constraints recursively to create a topological
                // sorting.
                let mut is_in_cycle = false;
                let mut had_error = None;
                let replaced_unresolved = unresolved.replace_type_var_likes(i_s.db, &mut |usage| {
                    if had_error.is_some() {
                        return None;
                    }
                    if let Some(matcher_index) = self.find_responsible_type_var_matcher_index(
                        usage.in_definition(),
                        usage.temporary_matcher_id(),
                    ) {
                        let tv = TypeVarIndexed {
                            matcher_index,
                            type_var_index: usage.index().as_usize(),
                        };
                        let c = self.calculating_arg(tv);
                        let depending_on = cycles.find_cycle(tv).unwrap();
                        if !c.unresolved_transitive_constraints.is_empty() {
                            debug!(
                                "Resolve nested transitive cycle: {}",
                                depending_on.format(self, i_s.db)
                            );
                            let _indent = debug_indent();
                            let m = self.resolve_cycle(i_s, cycles, depending_on);
                            if let Err(err) = m {
                                debug!("Wasn't able to resolve nested cycle");
                                had_error = Some(err);
                                return None;
                            }
                        }
                        if let Some(free_type_var_index) = depending_on.free_type_var_index {
                            let in_definition = self.type_var_matchers[0].match_in_definition;
                            let index = free_type_var_index.into();
                            return Some(
                                match cycles.free_type_var_likes[free_type_var_index].clone() {
                                    TypeVarLike::TypeVar(type_var) => {
                                        Generic::TypeArg(Type::TypeVar(TypeVarUsage {
                                            type_var,
                                            index,
                                            in_definition,
                                            temporary_matcher_id: 0,
                                        }))
                                    }
                                    TypeVarLike::TypeVarTuple(type_var_tuple) => {
                                        Generic::TypeArgs(TypeArgs::new(TupleArgs::WithUnpack(
                                            WithUnpack::with_empty_before_and_after(
                                                TupleUnpack::TypeVarTuple(TypeVarTupleUsage {
                                                    type_var_tuple,
                                                    index,
                                                    in_definition,
                                                    temporary_matcher_id: 0,
                                                }),
                                            ),
                                        )))
                                    }
                                    TypeVarLike::ParamSpec(param_spec) => {
                                        Generic::ParamSpecArg(ParamSpecArg {
                                            params: CallableParams::new_param_spec(
                                                ParamSpecUsage {
                                                    param_spec,
                                                    index: free_type_var_index.into(),
                                                    in_definition,
                                                    temporary_matcher_id: 0,
                                                },
                                            ),
                                            type_vars: None,
                                        })
                                    }
                                },
                            );
                        } else {
                            if depending_on.set.contains(tv_in_cycle) {
                                is_in_cycle = true;
                                return None;
                            }
                            let first_entry = depending_on.set.iter().next().unwrap();
                            let tv_matcher = &self.type_var_matchers[first_entry.matcher_index];
                            let tvl = &tv_matcher.type_var_likes[first_entry.type_var_index];
                            return Some(
                                tv_matcher.calculating_type_args[first_entry.type_var_index]
                                    .clone()
                                    .into_generic_item(i_s.db, tvl, true),
                            );
                        }
                    }
                    None
                });
                if let Some(err) = had_error {
                    debug!("Had mismatch while trying to resolve a nested cycle");
                    return Err(err);
                }
                if !is_in_cycle {
                    // This means we hit a cycle and are now just trying to merge.
                    let to_be_merged = replaced_unresolved.unwrap_or(unresolved);
                    debug!(
                        "Trying to merge {:?} with {:?} for cycle",
                        current.type_.debug_format(i_s.db),
                        to_be_merged.debug_format(i_s.db),
                    );
                    let indent = debug_indent();
                    let m = current.merge(i_s, to_be_merged);
                    if !m.bool() {
                        drop(indent);
                        debug!("Wasn't able to merge cycle");
                        return Err(m);
                    }
                }
            }
        }

        // Set the bounds properly
        for tv_in_cycle in &cycle.set {
            self.type_var_matchers[tv_in_cycle.matcher_index].calculating_type_args
                [tv_in_cycle.type_var_index] = current.clone();
        }
        Ok(())
    }

    fn add_free_type_var_likes_to_cycles(
        &self,
        db: &Database,
        cycles: &mut TypeVarCycles,
    ) -> Result<(), Match> {
        for cycle in &mut cycles.cycles {
            if !cycle.has_bound {
                cycle.free_type_var_index = Some(cycles.free_type_var_likes.len());
                let new_tv = self.choose_free_type_variable(db, cycle)?;
                cycles.free_type_var_likes.push(new_tv);
            }
        }
        Ok(())
    }

    fn choose_free_type_variable(
        &self,
        db: &Database,
        cycle: &TypeVarCycle,
    ) -> Result<TypeVarLike, Match> {
        let as_type_var_like = |tv_index: TypeVarIndexed| {
            &self.type_var_matchers[tv_index.matcher_index].type_var_likes[tv_index.type_var_index]
        };
        let mut lst = Vec::from_iter(cycle.set.iter().cloned());
        lst.sort();
        let mut preferred_bound: Option<&_> = None;
        let mut kind = None;
        for tv_index in &lst {
            let type_var_like = as_type_var_like(*tv_index);
            if let Some(should_be_kind) = kind {
                if should_be_kind != type_var_like.kind() {
                    debug!("Unable to create higher order free type variable");
                    return Err(Match::new_false());
                }
            } else {
                kind = Some(type_var_like.kind());
            }
            if let TypeVarLike::TypeVar(new) = type_var_like
                && !new.is_unrestricted()
            {
                if let Some(current) = preferred_bound {
                    let TypeVarLike::TypeVar(current_tv) = current else {
                        unreachable!()
                    };
                    match (&current_tv.kind(db), &new.kind(db)) {
                        (TypeVarKind::Bound(t1), TypeVarKind::Bound(t2)) => {
                            let i_s = &InferenceState::new_in_unknown_file(db);
                            if t1.is_simple_sub_type_of(i_s, t2).bool() {
                                // Nothing left to do here.
                            } else if t2.is_simple_sub_type_of(i_s, t1).bool() {
                                preferred_bound = Some(type_var_like)
                            } else {
                                return Err(Match::new_false());
                            }
                        }
                        _ => return Err(Match::new_false()),
                    }
                } else {
                    preferred_bound = Some(type_var_like)
                }
                continue;
            }
        }
        if let Some(preferred_bound) = preferred_bound {
            Ok(preferred_bound.clone())
        } else {
            Ok(as_type_var_like(lst[0]).clone())
        }
    }

    fn find_unresolved_transitive_constraint_cycles(&self) -> TypeVarCycles {
        // To find cycles we run `add_cycles`, which recursively finds type var cycles.
        let mut cycles = TypeVarCycles::default();
        for (i, tv_matcher) in self.type_var_matchers.iter().enumerate() {
            for (k, tv) in tv_matcher.calculating_type_args.iter().enumerate() {
                let current = TypeVarIndexed {
                    matcher_index: i,
                    type_var_index: k,
                };
                if tv.calculated() || !tv.unresolved_transitive_constraints.is_empty() {
                    let already_seen = AlreadySeen::new(current);
                    let has_bound = self.add_cycles(&mut cycles, tv, already_seen);
                    if has_bound {
                        cycles.enable_has_bound_for_type_var(current)
                    }
                }
            }
        }
        // Add all the remaining type vars that are not actually a cycle to the list of cycles, so
        // we can just iterate over all distinct "cycles".
        for (i, tv_matcher) in self.type_var_matchers.iter().enumerate() {
            for (k, tv) in tv_matcher.calculating_type_args.iter().enumerate() {
                let current = TypeVarIndexed {
                    matcher_index: i,
                    type_var_index: k,
                };
                if cycles.find_cycle(current).is_none() {
                    cycles.cycles.push(TypeVarCycle {
                        set: HashSet::from([current]),
                        has_bound: tv.calculated()
                            | !tv.unresolved_transitive_constraints.is_empty(),
                        free_type_var_index: None,
                    });
                }
            }
        }
        cycles
    }

    fn add_cycles(
        &self,
        cycles: &mut TypeVarCycles,
        calc: &CalculatingTypeArg,
        current_seen: AlreadySeen<TypeVarIndexed>,
    ) -> bool {
        let mut has_bound = calc.calculated();
        for unresolved in &calc.unresolved_transitive_constraints {
            let cycle_search = &mut |usage: TypeVarLikeUsage| {
                if let Some(matcher_index) = self.find_responsible_type_var_matcher_index(
                    usage.in_definition(),
                    usage.temporary_matcher_id(),
                ) {
                    let type_var_index = usage.index().as_usize();
                    let new_current_seen = TypeVarIndexed {
                        matcher_index,
                        type_var_index,
                    };
                    let new_already_seen = current_seen.append(new_current_seen);
                    if new_already_seen.is_cycle() {
                        cycles.add(new_already_seen)
                    } else {
                        let current = self.calculating_arg(new_current_seen);
                        has_bound |= self.add_cycles(cycles, current, new_already_seen);
                        if cycles.find_cycle(new_current_seen).is_none() {
                            has_bound = true;
                        }
                    }
                }
            };
            unresolved.search_type_vars(cycle_search)
        }
        has_bound
    }

    pub fn reset_invalid_bounds_of_context(&mut self, db: &Database) {
        for tv_matcher in &mut self.type_var_matchers {
            for calc in tv_matcher.calculating_type_args.iter_mut() {
                // Make sure that the fallback is never used from a context.
                // Also None as a type is a partial type, so don't use that either.
                if calc.type_.is_none() || !calc.calculated() || calc.uninferrable {
                    *calc = Default::default();
                } else {
                    calc.type_.set_origin_if_inference(BoundOrigin::Context);
                    calc.has_any_in_context = calc.type_.has_any(db);
                }
            }
        }
    }

    pub(crate) fn cache_match_result(
        &mut self,
        db: &Database,
        t1: &Type,
        t2: &Type,
        is_matching_reverse: bool,
        variance: Variance,
        callable: impl FnOnce(&mut Matcher) -> Match,
    ) -> Match {
        MATCHING_CACHE.with(|cache| {
            let key = (t1.clone(), t2.clone(), is_matching_reverse, variance);
            let can_be_cached = !self.affects_types(db, t1, t2);
            if !can_be_cached {
                // We cache the results locally in the matcher if we cannot cache them in a more
                // general way. This is necessary to avoid problems with recursive types or protocols
                // if type vars are involved.
                if let Some(already_known) = self.type_var_specific_matching_cache.get(&key) {
                    debug!(
                        r#"Used matching cache "{}" against "{}": {:?}"#,
                        t1.format_short(db),
                        t2.format_short(db),
                        already_known,
                    );
                    return already_known.clone();
                }
                let result = callable(self);
                self.type_var_specific_matching_cache
                    .insert(key, result.clone());
                return result;
            }
            if let Some(already_known) = cache.cached.borrow().get(&key) {
                debug!(
                    r#"Used matching cache "{}" against "{}": {:?}"#,
                    t1.format_short(db),
                    t2.format_short(db),
                    already_known,
                );
                return already_known.clone();
            }
            let result = callable(self);
            cache.cached.borrow_mut().insert(key, result.clone());
            result
        })
    }

    // For both Protocols and TypedDict
    pub(crate) fn avoid_structural_matching_recursion(
        &mut self,
        db: &Database,
        t1: &Type,
        t2: &Type,
        is_matching_reverse: bool,
        callable: impl FnOnce(&mut Matcher) -> Match,
    ) -> Match {
        MATCHING_CACHE.with(|cache| {
            let current = cache.avoid_recursions.borrow_mut();
            if current.iter().any(|(x1, x2)| x1 == t1 && x2 == t2) {
                debug!(
                    r#"Avoided recursion for structural matching "{}" against "{}" -> return true"#,
                    t1.format_short(db),
                    t2.format_short(db),
                );
                Match::new_true()
            } else {
                let is_empty = current.is_empty();
                // This needs to be dropped before replacing type vars since that potentially
                // recurses.
                drop(current);
                if !is_empty {
                    let replace = move |t: &Type| {
                        let mut had_temporary_matcher_id = false;
                        t.search_type_vars(&mut |usage| {
                            if usage.temporary_matcher_id() > 0 {
                                had_temporary_matcher_id = true;
                            }
                        });
                        if !had_temporary_matcher_id {
                            return None;
                        }
                        t.maybe_replace_type_var_likes(db, &mut |mut usage| {
                            usage.update_temporary_matcher_index(0);
                            Some(usage.into_generic_item())
                        })
                    };
                    if let Some(new_t1) = replace(t1) {
                        // This case arose in
                        // testTwoUncomfortablyIncompatibleProtocolsWithoutRunningInIssue9771
                        // where it replace function type vars repeatedly with new generated type vars.
                        // I'm not 100% sure this holds for all cases, but it feels like this is fine.
                        return self.avoid_structural_matching_recursion(
                            db,
                            &new_t1,
                            t2,
                            is_matching_reverse,
                            callable,
                        );
                    }
                    if let Some(new_t2) = replace(t2) {
                        return self.avoid_structural_matching_recursion(
                            db,
                            t1,
                            &new_t2,
                            is_matching_reverse,
                            callable,
                        );
                    }
                }
                self.cache_match_result(
                    db,
                    t1,
                    t2,
                    is_matching_reverse,
                    Variance::Covariant,
                    |matcher| {
                        let new_t = (t1.clone(), t2.clone());
                        cache.avoid_recursions.borrow_mut().push(new_t);
                        debug!(
                            r#"Match protocol/TypedDict "{}" against "{}""#,
                            t1.format_short(db),
                            t2.format_short(db),
                        );
                        let _indent = debug_indent();
                        let result = callable(matcher);
                        cache.avoid_recursions.borrow_mut().pop();
                        result
                    },
                )
            }
        })
    }

    pub fn into_type_arg_iterator_or_any(self, db: &Database) -> impl Iterator<Item = Type> + '_ {
        debug_assert!(
            self.type_var_matchers
                .first()
                .unwrap()
                .type_var_likes
                .iter()
                .all(|tvl| matches!(tvl, TypeVarLike::TypeVar(_)))
        );
        self.type_var_matchers
            .into_iter()
            .next()
            .unwrap()
            .calculating_type_args
            .into_iter()
            .map(|c| {
                let Generic::TypeArg(g) = c
                    .type_
                    .into_generic_item(db, false, |_| Generic::TypeArg(Type::Any(AnyCause::Todo)))
                else {
                    unreachable!();
                };
                g
            })
    }

    pub fn into_type_arg_iterator<'x>(
        self,
        db: &'x Database,
        type_vars: &'x TypeVarLikes,
    ) -> impl Iterator<Item = Type> + 'x {
        self.type_var_matchers
            .into_iter()
            .next()
            .unwrap()
            .calculating_type_args
            .into_iter()
            .zip(type_vars.iter())
            .map(|(c, type_var_like)| {
                let Generic::TypeArg(t) = c.into_generic_item(db, type_var_like, true) else {
                    unreachable!();
                };
                t
            })
    }

    pub fn into_type_arguments(
        self,
        i_s: &InferenceState,
        in_definition: PointLink,
        avoid_implicit_literals: bool,
    ) -> CalculatedTypeArgs {
        let (slf, result) = self.finish_matcher(i_s);
        let type_arguments = slf
            .type_var_matchers
            .into_iter()
            .next()
            .map(|m| m.into_generics_list(i_s.db, avoid_implicit_literals));
        let mut type_var_likes = None;
        let mut matches = SignatureMatch::new_true();
        match result {
            Ok(tvls) => type_var_likes = tvls,
            Err(m) => {
                if let Match::False { similar, .. } = m {
                    matches = SignatureMatch::False { similar };
                }
            }
        }
        CalculatedTypeArgs {
            in_definition,
            matches,
            type_arguments,
            type_var_likes,
        }
    }
}

impl fmt::Debug for Matcher<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.debug_struct("Matcher")
            .field("type_var_matcher", &self.type_var_matchers)
            .field(
                "checking_type_recursion",
                &self.checking_type_recursion.as_ref().map(|_| "..."),
            )
            .field("class", &self.class)
            .field("func_like", &self.func_like)
            .field("ignore_promotions", &self.ignore_promotions)
            .field("replace_self", &self.replace_self.map(|_| "..."))
            .field(
                "ignore_positional_param_names",
                &self.ignore_positional_param_names,
            )
            .field("match_reverse", &self.match_reverse)
            .finish()
    }
}

fn gather_unpack_args<'db: 'x, 'x, P: Param<'x>>(
    db: &'db Database,
    for_tuple: &TupleArgs,
    params: &mut Peekable<impl Iterator<Item = P>>,
) -> Option<TypeArgs> {
    let mut gatherer = MaybeUnpackGatherer::default();
    let mut first_positional_default = None;
    let mut tuple_iterator = match for_tuple {
        TupleArgs::FixedLen(items) => Some(items.iter()),
        _ => None,
    };
    let mut counter = 0;
    while let Some(next) = params.peek() {
        match next.specific(db) {
            WrappedParamType::PositionalOnly(t2) | WrappedParamType::PositionalOrKeyword(t2) => {
                let needs_next = tuple_iterator.as_mut().is_none_or(|it| it.next().is_some());
                if !needs_next && next.has_default() {
                    first_positional_default = None;
                    break;
                }
                if next.has_default() && first_positional_default.is_none() {
                    first_positional_default = Some(counter)
                }
                let t2 = t2
                    .map(|t2| t2.into_owned())
                    .unwrap_or(Type::Any(AnyCause::Unannotated));
                if !next.has_default() || needs_next {
                    gatherer.add_type(t2)
                }
            }
            WrappedParamType::Star(WrappedStar::UnpackedTuple(tup)) => gatherer
                .add_tuple_args(&tup.args)
                .expect("There shouldn't ever be an unpack after an unpack"),
            WrappedParamType::Star(WrappedStar::ArbitraryLen(t)) => gatherer
                .add_unpack(TupleUnpack::ArbitraryLen(
                    t.map(|t| t.into_owned())
                        .unwrap_or(Type::Any(AnyCause::Unannotated)),
                ))
                .expect("There shouldn't ever be an unpack after an unpack"),
            WrappedParamType::Star(WrappedStar::ParamSpecArgs(_)) => return None,
            _ => break,
        }
        counter += 1;
        params.next();
    }
    Some(TypeArgs {
        args: gatherer.into_tuple_args(),
        first_positional_default,
    })
}

#[derive(Copy, Clone, PartialEq, Debug, Eq, Hash, PartialOrd, Ord)]
struct TypeVarIndexed {
    matcher_index: usize,
    type_var_index: usize,
}

#[derive(Default)]
struct TypeVarCycles {
    cycles: Vec<TypeVarCycle>,
    free_type_var_likes: Vec<TypeVarLike>,
}

impl TypeVarCycles {
    fn add(&mut self, already_seen: AlreadySeen<TypeVarIndexed>) {
        let cycle_parts = || {
            already_seen
                .iter_ancestors()
                .take_while(|tv| **tv != already_seen.current)
                .chain(std::iter::once(&already_seen.current))
        };
        for tv in cycle_parts() {
            for (i, cycle) in self.cycles.iter_mut().enumerate() {
                if cycle.set.contains(tv) {
                    // If a cycle is discovered, add the type vars to that cycle.
                    cycle.set.extend(cycle_parts());

                    // We have to merge cycles that are connected to our cycle here.
                    // e.g. we have (A, B) and (C, D) and a new cycle (B, C) is added.
                    // In that case it should not be 2 or 3 cycles, but one like:
                    // (A, B, C, D).
                    let mut taken_cycle = std::mem::take(&mut cycle.set);
                    let mut new_has_bound = false;
                    for other_cycle in self.cycles.iter_mut().skip(i) {
                        for other_tv in cycle_parts() {
                            if other_cycle.set.contains(other_tv) {
                                taken_cycle.extend(other_cycle.set.drain());
                                new_has_bound |= other_cycle.has_bound;
                            }
                        }
                    }
                    self.cycles[i].set = taken_cycle;
                    self.cycles[i].has_bound |= new_has_bound;
                    self.cycles.retain(|cycle| !cycle.set.is_empty());
                    return;
                }
            }
        }
        self.cycles.push(TypeVarCycle::new(HashSet::from_iter(
            cycle_parts().copied(),
        )));
    }

    fn enable_has_bound_for_type_var(&mut self, tv: TypeVarIndexed) {
        for cycle in &mut self.cycles {
            if cycle.set.contains(&tv) {
                cycle.has_bound = true;
                return;
            }
        }
    }

    fn find_cycle(&self, tv: TypeVarIndexed) -> Option<&TypeVarCycle> {
        self.cycles.iter().find(|&cycle| cycle.set.contains(&tv))
    }
}

#[derive(Debug)]
struct TypeVarCycle {
    set: HashSet<TypeVarIndexed>,
    has_bound: bool,
    free_type_var_index: Option<usize>,
}

impl TypeVarCycle {
    fn new(set: HashSet<TypeVarIndexed>) -> Self {
        // has_bound is initially initialized false and later updated.
        Self {
            set,
            has_bound: false,
            free_type_var_index: None,
        }
    }

    fn format(&self, matcher: &Matcher, db: &Database) -> String {
        join_with_commas(self.set.iter().map(|tv| {
            format!(
                "({}, {}, {})",
                tv.matcher_index,
                tv.type_var_index,
                matcher.type_var_matchers[tv.matcher_index].type_var_likes[tv.type_var_index]
                    .name(db)
            )
        }))
    }
}

fn infer_params_from_args<'db>(
    i_s: &InferenceState<'db, '_>,
    args: &[Arg<'db, '_>],
) -> CallableParams {
    let mut params = vec![];
    let mut iterator = args.iter().peekable();
    while let Some(arg) = iterator.next() {
        match arg.infer(&mut ResultContext::Unknown) {
            InferredArg::Inferred(inf) => {
                let t = inf.as_type(i_s);
                let p = match (
                    arg.is_keyword_argument(),
                    arg.in_args_or_kwargs_and_arbitrary_len(),
                ) {
                    (false, false) => CallableParam::new_anonymous(ParamType::PositionalOnly(t)),
                    (true, false) => {
                        let Some(key) = arg.keyword_name(i_s.db) else {
                            unreachable!()
                        };
                        CallableParam::new(DbString::ArcStr(key.into()), ParamType::KeywordOnly(t))
                    }
                    (false, true) => CallableParam::new_anonymous(ParamType::Star(
                        StarParamType::ArbitraryLen(t),
                    )),
                    (true, true) => CallableParam::new_anonymous(ParamType::StarStar(
                        StarStarParamType::ValueType(t),
                    )),
                };
                params.push(p);
            }
            InferredArg::StarredWithUnpack(mut u) => {
                let mut after: Result<std::sync::Arc<[Type]>, _> = u
                    .after
                    .iter()
                    .map(|t| Ok(t.clone()))
                    .chain(
                        std::iter::from_fn(|| {
                            iterator.next_if(|arg| {
                                !arg.is_keyword_argument()
                                    && !arg.in_args_or_kwargs_and_arbitrary_len()
                            })
                        })
                        .map(|a| {
                            match a.infer(&mut ResultContext::Unknown) {
                                InferredArg::Inferred(inf) => Ok(inf.as_type(i_s)),
                                _ => Err(()),
                            }
                        }),
                    )
                    .collect();
                if let Some(next) = iterator.peek()
                    && !next.is_keyword_argument()
                    && next.in_args_or_kwargs_and_arbitrary_len()
                {
                    after = Err(())
                }
                match after {
                    Ok(after) => u.after = after,
                    Err(()) => return CallableParams::Any(AnyCause::UnknownTypeParam),
                };
                params.push(CallableParam::new_anonymous(ParamType::Star(
                    StarParamType::UnpackedTuple(Tuple::new(TupleArgs::WithUnpack(u))),
                )))
            }
            InferredArg::ParamSpec { usage: u, .. } => {
                add_param_spec_to_params(&mut params, u.clone())
            }
        };
    }
    CallableParams::new_simple(params.into())
}

pub(crate) enum MatcherFormatResult {
    Str(Box<str>),
    TypeVarTupleUnknown,
}
