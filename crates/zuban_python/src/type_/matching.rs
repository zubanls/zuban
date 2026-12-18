use std::{borrow::Cow, sync::Arc};

use utils::FastHashSet;

use crate::prelude::*;
use crate::type_::TypeArgs;
use crate::{
    database::MetaclassState,
    match_::MismatchReason,
    params::matches_params,
    type_::{
        ClassGenerics, ErrorStrs, ErrorTypes, FunctionOverload, GotType, TupleUnpack, UnionType,
        WithUnpack, format_got_expected,
    },
    type_helpers::TypeOrClass,
};

pub(crate) trait Matching {
    fn is_super_type_of(&self, i_s: &InferenceState, matcher: &mut Matcher, other: &Self) -> Match;
    fn is_same_type(&self, i_s: &InferenceState, matcher: &mut Matcher, other: &Self) -> Match;

    fn is_sub_type_of(&self, i_s: &InferenceState, matcher: &mut Matcher, other: &Self) -> Match {
        matcher.match_reverse(|matcher| other.is_super_type_of(i_s, matcher, self))
    }

    fn matches(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        other: &Self,
        variance: Variance,
    ) -> Match {
        match variance {
            Variance::Covariant => self.is_super_type_of(i_s, matcher, other),
            Variance::Invariant => self.is_same_type(i_s, matcher, other),
            Variance::Contravariant => self.is_sub_type_of(i_s, matcher, other),
        }
    }

    fn is_simple_sub_type_of(&self, i_s: &InferenceState, other: &Self) -> Match {
        self.is_sub_type_of(i_s, &mut Matcher::default(), other)
    }
    fn is_simple_super_type_of(&self, i_s: &InferenceState, other: &Self) -> Match {
        self.is_super_type_of(i_s, &mut Matcher::default(), other)
    }
    fn is_simple_same_type(&self, i_s: &InferenceState, other: &Self) -> Match {
        self.is_same_type(i_s, &mut Matcher::default(), other)
    }
    fn simple_matches(&self, i_s: &InferenceState, other: &Self, variance: Variance) -> Match {
        self.matches(i_s, &mut Matcher::default(), other, variance)
    }
}

impl Matching for Type {
    fn is_same_type(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        value_type: &Self,
    ) -> Match {
        let m = self.matches_internal(i_s, matcher, value_type, Variance::Invariant);
        let result = m.or(|| self.check_other_side(i_s, matcher, value_type, Variance::Invariant));
        if cfg!(feature = "zuban_debug") {
            let ErrorStrs { got, expected } = format_got_expected(i_s.db, self, value_type);
            debug!("Match invariant {got} ≡ {expected} -> {result:?}");
        }
        result
    }

    fn is_super_type_of(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        value_type: &Self,
    ) -> Match {
        // 1. Check if the type is part of the mro.
        let debug_message_for_result = |result| {
            if cfg!(feature = "zuban_debug") {
                let ErrorStrs { got, expected } = format_got_expected(i_s.db, self, value_type);
                debug!("Match covariant {got} :> {expected} -> {result:?}",)
            }
        };

        if !matches!(
            self,
            Type::Class(_)
                | Type::Tuple(_)
                | Type::Dataclass(_)
                | Type::TypedDict(_)
                | Type::NamedTuple(_)
        ) {
            let m = self.matches_internal(i_s, matcher, value_type, Variance::Covariant);
            if !matches!(
                m,
                Match::False {
                    reason: MismatchReason::None,
                    similar: false
                }
            ) {
                debug_message_for_result(&m);
                return m;
            }
            let result =
                m.or(|| self.check_other_side(i_s, matcher, value_type, Variance::Covariant));
            debug_message_for_result(&result);
            return result;
        }

        let mut m = Match::new_false();
        let mut mro = value_type.mro(i_s.db);
        // Protocols contain no object in its MRO, therefore we add that here.
        mro.returned_object = false;

        for (i, t2) in mro {
            m = match t2 {
                TypeOrClass::Class(c2) => match self.maybe_class(i_s.db) {
                    Some(c1) => Self::matches_class(i_s, matcher, &c1, &c2, Variance::Covariant),
                    None => {
                        // Performance might be slow here, since it allocates. However we have
                        // already excluded literal/None matching above and this therefore doesn't
                        // happen that often.
                        let t2 = c2.as_type(i_s.db);
                        self.matches_internal(i_s, matcher, &t2, Variance::Covariant)
                    }
                },
                TypeOrClass::Type(t2) => {
                    self.matches_internal(i_s, matcher, &t2, Variance::Covariant)
                }
            };
            if !matches!(
                m,
                Match::False {
                    reason: MismatchReason::None,
                    similar: false
                }
            ) {
                if let Match::False {
                    reason: reason @ MismatchReason::ConstraintMismatch { .. },
                    ..
                } = &mut m
                    && i.0 != 0
                {
                    // If the constraint matched previously, but doesn't anymore, because we
                    // have a non-matching super class, the constraint was actually fine, but
                    // there were other issues.
                    *reason = MismatchReason::None;
                }
                debug_message_for_result(&m);
                return m;
            }
        }
        let result = m
            .or(|| {
                // Check if it is a class with a protocol
                if let Some(class1) = self.maybe_class(i_s.db)
                    && class1.is_protocol(i_s.db)
                {
                    let value_type = if let Type::Literal(l) = value_type {
                        // If there are literals involved, we can simply check protocols without
                        // the literals. This makes cases much better where we need to check 100+
                        // literals, where we can simply use the cache in this case.
                        //
                        // Note: This could in theory be a problem if typeshed ever adds some
                        // method that returns Self on a literal. This is probably unlikely,
                        // because I don't know of such a method, but in that case we might need to
                        // change this.
                        Cow::Owned(l.fallback_type(i_s.db))
                    } else {
                        Cow::Borrowed(value_type)
                    };
                    matcher.avoid_structural_matching_recursion(
                        i_s.db,
                        self,
                        &value_type,
                        matcher.is_matching_reverse(),
                        |matcher| class1.check_protocol_match(i_s, matcher, &value_type),
                    )
                } else {
                    Match::new_false()
                }
            })
            .or(|| self.check_other_side(i_s, matcher, value_type, Variance::Covariant))
            .or(|| self.check_promotion(i_s, matcher, value_type));
        debug_message_for_result(&result);
        result
    }
}

impl Type {
    fn matches_internal(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        value_type: &Self,
        variance: Variance,
    ) -> Match {
        debug_assert_ne!(variance, Variance::Contravariant);
        match self {
            Type::Class(c) => Self::matches_class_against_type(
                i_s,
                matcher,
                &c.class(i_s.db),
                value_type,
                variance,
            ),
            Type::Type(t1) => match value_type {
                Type::Type(t2) => {
                    if matches!(t2.as_ref(), Type::NewType(_)) {
                        // NewType can never be subtyped as type[Any], because unlike all other
                        // types it is not an actual type and is more like a function.
                        Match::new_false()
                    } else {
                        let m = t1.matches(i_s, matcher, t2, variance);
                        if t2.is_union_like(i_s.db) {
                            m
                        } else {
                            m.similar_if_false()
                        }
                    }
                }
                Type::Union(_) => match t1.as_ref() {
                    Type::Union(u) => {
                        let repacked = Type::Union(UnionType::from_types(
                            u.iter().map(|t| Type::Type(Arc::new(t.clone()))),
                            u.might_have_type_vars,
                        ));
                        repacked.matches_internal(i_s, matcher, value_type, variance)
                    }
                    _ => Match::new_false(),
                },
                _ => match t1.as_ref() {
                    Type::Any(_) if value_type.is_metaclass(i_s.db) => Match::True {
                        with_any: matcher.is_matching_reverse(),
                    },
                    _ => Match::new_false(),
                },
            },
            Type::TypeVar(t1) => matcher.match_or_add_type_var(i_s, t1, value_type, variance),
            Type::Callable(c1) => {
                Self::matches_callable_against_arbitrary(i_s, matcher, c1, value_type, variance)
            }
            Type::None => (matches!(value_type, Type::None)
                || !i_s.flags().strict_optional && variance == Variance::Invariant)
                .into(),
            Type::Any(cause) => {
                matcher.set_all_contained_type_vars_to_any(value_type, *cause);
                Match::True {
                    with_any: matcher.is_matching_reverse()
                        && !(matches!(value_type, Type::Any(_))
                            // Never is a subtype of all types.
                            || variance == Variance::Covariant
                                && matches!(value_type, Type::Never(_))),
                }
            }
            Type::Never(_) => matches!(value_type, Type::Never(_)).into(),
            Type::Tuple(t1) => match value_type {
                Type::Tuple(t2) => t1
                    .args
                    .matches(i_s, matcher, &t2.args, variance)
                    .similar_if_false(),
                Type::NamedTuple(t2) => t1
                    .args
                    .matches(i_s, matcher, &t2.as_tuple().args, variance)
                    .similar_if_false(),
                Type::ParamSpecArgs(_) => t1.args.maybe_any().is_some().into(),
                _ => Match::new_false(),
            },
            Type::Union(union_type1) => {
                if variance == Variance::Invariant {
                    debug!(
                        "Match invariant unions: {:?} against {:?}",
                        self.format_short(i_s.db),
                        value_type.format_short(i_s.db)
                    );
                    let _indent = debug_indent();
                    self.is_super_type_of(i_s, matcher, value_type)
                        & self.is_sub_type_of(i_s, matcher, value_type)
                } else {
                    self.union_is_super_type_of(i_s, matcher, union_type1, value_type)
                }
            }
            Type::FunctionOverload(_) if variance == Variance::Invariant => self
                .matches_internal(i_s, matcher, value_type, Variance::Covariant)
                .or(|| value_type.matches_internal(i_s, matcher, self, Variance::Covariant)),
            Type::FunctionOverload(overload1) => match value_type {
                Type::FunctionOverload(overload2) => {
                    Self::matches_overload(i_s, matcher, overload1, overload2)
                }
                _ => Match::all(overload1.iter_functions(), |c1| {
                    Self::matches_callable_against_arbitrary(i_s, matcher, c1, value_type, variance)
                }),
            },
            Type::Literal(literal1) => match value_type {
                Type::Literal(literal2) => {
                    (literal1.value(i_s.db) == literal2.value(i_s.db)).into()
                }
                _ => Match::new_false(),
            },
            Type::NewType(new_type1) => match value_type {
                Type::NewType(new_type2) => (new_type1 == new_type2).into(),
                _ => Match::new_false(),
            },
            original_t1 @ Type::RecursiveType(rec1) => {
                if let Some(t1) = rec1.calculated_type_if_ready(i_s.db) {
                    matcher.avoid_recursion(original_t1, value_type, |matcher| {
                        matcher.cache_match_result(
                            i_s.db,
                            original_t1,
                            value_type,
                            matcher.is_matching_reverse(),
                            variance,
                            |matcher| {
                                debug!(
                                    "Match recursive: {} against {}",
                                    original_t1.format_short(i_s.db),
                                    value_type.format_short(i_s.db)
                                );
                                let _indent = debug_indent();
                                match value_type {
                                    Type::Class(_) | Type::RecursiveType(_) => {
                                        // Classes like aliases can also be recursive in mypy, like
                                        // `class B(List[B])`.
                                        if let Type::RecursiveType(rec2) = value_type
                                            && rec1.link == rec2.link
                                            && let Some(t2) = rec2.calculated_type_if_ready(i_s.db)
                                        {
                                            // Here we try to align the types. If they have the same link
                                            // we should probably unpack them at the same time, because
                                            // otherwise some TypeVars might match in weird ways and create
                                            // weird unnecessary unions.
                                            t1.matches(i_s, matcher, t2, variance)
                                        } else {
                                            t1.matches(i_s, matcher, value_type, variance)
                                        }
                                    }
                                    _ => t1.matches(i_s, matcher, value_type, variance),
                                }
                            },
                        )
                    })
                } else {
                    // Happens for example when creating the MRO of a class with a
                    // tuple base class.
                    Match::new_false()
                }
            }
            Type::Self_ => matcher.match_self(i_s, value_type, variance),
            Type::ParamSpecArgs(usage1) => match value_type {
                Type::ParamSpecArgs(usage2) => (usage1 == usage2).into(),
                _ => Match::new_false(),
            },
            Type::ParamSpecKwargs(usage1) => match value_type {
                Type::ParamSpecKwargs(usage2) => (usage1 == usage2).into(),
                _ => Match::new_false(),
            },
            Type::Dataclass(d1) => match value_type {
                Type::Dataclass(d2) => {
                    let c1 = d1.class(i_s.db);
                    let c2 = d2.class(i_s.db);
                    Self::matches_class(i_s, matcher, &c1, &c2, Variance::Covariant)
                }
                _ => Match::new_false(),
            },
            Type::TypedDict(d1) => match value_type {
                Type::TypedDict(d2) => {
                    if d1.defined_at == d2.defined_at && d1.generics.is_empty() {
                        // This is a shortcut that might happen pretty often
                        return Match::new_true();
                    }
                    let mut m = matcher.avoid_structural_matching_recursion(
                        i_s.db,
                        self,
                        value_type,
                        matcher.is_matching_reverse(),
                        |matcher| d1.is_super_type_of(i_s, matcher, d2),
                    );
                    if variance == Variance::Invariant {
                        m &= matcher.avoid_structural_matching_recursion(
                            i_s.db,
                            value_type,
                            self,
                            matcher.is_matching_reverse(),
                            |matcher| d2.is_super_type_of(i_s, matcher, d1),
                        )
                    }
                    m.similar_if_false()
                }
                _ => Match::new_false(),
            },
            Type::NamedTuple(nt1) => match value_type {
                Type::NamedTuple(nt2) => {
                    let c1 = &nt1.__new__;
                    let c2 = &nt2.__new__;
                    if c1.defined_at != c2.defined_at {
                        return Match::new_false();
                    }
                    matcher.avoid_recursion(self, value_type, |m| {
                        Type::Callable(c1.clone()).is_same_type(i_s, m, &Type::Callable(c2.clone()))
                    })
                }
                _ => Match::new_false(),
            },
            Type::Enum(e1) => match value_type {
                Type::Enum(e2) => (e1 == e2).into(),
                Type::EnumMember(member) if variance == Variance::Covariant => {
                    (e1 == &member.enum_).into()
                }
                _ => Match::new_false(),
            },
            Type::EnumMember(m1) => match value_type {
                Type::EnumMember(m2) => (m1.is_same_member(m2)).into(),
                _ => Match::new_false(),
            },
            Type::Module(file_index1) => {
                matches!(value_type, Type::Module(file_index2) if file_index1 == file_index2).into()
            }
            Type::Namespace(ns1) => matches!(value_type, Type::Namespace(ns2) if ns1 == ns2).into(),
            Type::Super { .. } => match value_type {
                Type::Super { .. } => (self == value_type).into(),
                _ => Match::new_false(),
            },
            Type::CustomBehavior(_) | Type::DataclassTransformObj(_) => Match::new_false(),
            Self::Intersection(intersection1) => {
                if variance == Variance::Invariant {
                    self.is_super_type_of(i_s, matcher, value_type)
                        & self.is_sub_type_of(i_s, matcher, value_type)
                } else {
                    Match::all(intersection1.iter_entries(), |t| {
                        t.matches(i_s, matcher, value_type, variance)
                    })
                }
            }
            Self::LiteralString { .. } => match value_type {
                Self::LiteralString { .. } => Match::new_true(),
                Self::Literal(l) => match &l.kind {
                    LiteralKind::String(_) => Match::new_true(),
                    _ => Match::new_false(),
                },
                _ => Match::new_false(),
            },
            Self::TypeForm(tf1) => match value_type {
                Self::TypeForm(t2) | Self::Type(t2) => tf1.matches(i_s, matcher, t2, variance),
                Self::None => tf1.matches_internal(i_s, matcher, &Self::None, variance),
                _ => Match::new_false(),
            },
            Self::Sentinel(_) => (self == value_type).into(),
        }
    }

    fn check_promotion(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        value_type: &Type,
    ) -> Match {
        match value_type {
            Type::Class(c2) => {
                let class2 = c2.class(i_s.db);
                if class2.incomplete_mro(i_s.db) && self.is_subclassable(i_s.db) {
                    debug!(
                        "Match of class, because base class is incomplete: {}",
                        class2.format_short(i_s.db)
                    );
                    return Match::new_true();
                }
                self.check_class_promotion(i_s, matcher, class2.node_ref)
            }
            Type::Literal(literal) => {
                self.check_class_promotion(i_s, matcher, literal.fallback_node_ref(i_s.db))
            }
            Type::Enum(enum_) => {
                self.check_class_promotion(i_s, matcher, enum_.class(i_s.db).node_ref)
            }
            Type::EnumMember(member) => {
                self.check_class_promotion(i_s, matcher, member.enum_.class(i_s.db).node_ref)
            }
            _ => Match::new_false(),
        }
    }

    #[inline]
    fn check_class_promotion(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        class2_node_ref: ClassNodeRef,
    ) -> Match {
        if matcher.ignore_promotions() {
            return Match::new_false();
        }
        if matches!(self, Type::None) {
            // In no-strict optional cases we don't want to match.
            return Match::new_false();
        }
        let infos = class2_node_ref.use_cached_class_infos(i_s.db);
        if let Some(promote_to) = infos.promote_to() {
            let cls_node_ref = ClassNodeRef::from_link(i_s.db, promote_to);
            self.is_same_type(
                i_s,
                matcher,
                &Type::new_class(cls_node_ref.as_link(), ClassGenerics::new_none()),
            )
            .or(|| self.check_class_promotion(i_s, matcher, cls_node_ref))
        } else {
            Match::new_false()
        }
    }

    fn check_other_side(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        value_type: &Self,
        variance: Variance,
    ) -> Match {
        // Check if the value_type is special like Any or a Typevar and needs to be checked again.
        match value_type {
            Type::Any(cause) => {
                matcher.set_all_contained_type_vars_to_any(self, *cause);
                Match::True {
                    with_any: !matcher.is_matching_reverse(),
                }
            }
            Type::None if !i_s.flags().strict_optional => Match::new_true(),
            Type::TypeVar(t2) => {
                if let Some(match_) =
                    matcher.match_or_add_type_var_reverse_if_responsible(i_s, t2, self, variance)
                {
                    return match_;
                }
                if variance == Variance::Covariant {
                    match t2.type_var.kind(i_s.db) {
                        TypeVarKind::Unrestricted => Match::new_false(),
                        TypeVarKind::Bound(bound) => {
                            self.matches(i_s, matcher, bound, variance)
                        }
                        TypeVarKind::Constraints(mut constraints) => {
                            let m = constraints
                                .all(|r| self.simple_matches(i_s, r, variance).bool());
                            m.into()
                        }
                    }
                } else {
                    Match::new_false()
                }
            }
            // Necessary to e.g. match int to Literal[1, 2]
            Type::Union(u2)
                // Union matching was already done.
                if !self.is_union_like(i_s.db) =>
            {
                let m =
                    Match::all(u2.iter(), |t| {
                        if matches!(t, Type::None) && i_s.should_ignore_none_in_untyped_context() {
                            Match::new_true()
                        } else {
                            self.is_super_type_of(i_s, matcher, t)
                        }
                    });
                if variance == Variance::Invariant {
                    m & self.is_sub_type_of(i_s, matcher, value_type)
                } else {
                    m
                }
            }
            Type::Intersection(intersection2) if variance == Variance::Covariant => {
                Match::any(intersection2.iter_entries(), |t| {
                    self.matches(i_s, matcher, t, variance)
                })
            }
            Type::NewType(n2) if variance == Variance::Covariant => {
                self.matches(i_s, matcher, &n2.type_, variance)
            }
            // Never is assignable to anything
            Type::Never(_) if variance == Variance::Covariant => Match::new_true(),
            Type::Self_ if variance == Variance::Covariant => {
                if matches!(self, Type::Self_) {
                    // This matching did already happen.
                    return Match::new_false()
                }
                if matcher.is_matching_reverse()
                    && let Some(replace_self) = matcher.replace_self
                {
                    let replaced = replace_self();
                    // We already matched Self
                    if replaced == Type::Self_ {
                        Match::new_false()
                    } else {
                        self.matches(
                            i_s,
                            matcher,
                            &replaced,
                            variance,
                        )
                    }
                } else if let Some(t) = i_s.current_type() {
                    self.matches(i_s, matcher, &t, variance)
                } else {
                    Match::new_false()
                }
            }
            Type::RecursiveType(rec2) => {
                if let Some(t2) = rec2.calculated_type_if_ready(i_s.db) {
                    matcher.avoid_recursion(self, value_type, |matcher| {
                        debug!(
                            "Match recursive from other side: {} against {}",
                            self.format_short(i_s.db),
                            value_type.format_short(i_s.db)
                        );
                        let _indent = debug_indent();
                        self.matches(i_s, matcher, t2, variance)
                    })
                } else {
                    Match::new_false()
                }
            }
            Type::Module(_) => {
                self.matches_internal(
                    i_s,
                    matcher,
                    &i_s.db.python_state.module_type(),
                    variance,
                )
            }
            _ => Match::new_false()
        }
    }

    fn union_is_super_type_of(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        u1: &UnionType,
        value_type: &Self,
    ) -> Match {
        match value_type {
            Type::Union(u2) => {
                if !u1.might_have_type_vars && !u2.might_have_type_vars && u1 == u2 {
                    return Match::new_true();
                }
                debug!(
                    "Match union {:?} against union {:?}",
                    self.format_short(i_s.db),
                    value_type.format_short(i_s.db)
                );
                let _indent = debug_indent();
                const MAX_UNION_WITHOUT_HASHING: usize = 5;
                let check = |matcher: &mut Matcher, g2: &_| {
                    if matches!(g2, Type::None) && i_s.should_ignore_none_in_untyped_context() {
                        Match::new_true()
                    } else {
                        self.union_is_super_type_of(i_s, matcher, u1, g2)
                    }
                };
                if u1.entries.len() > MAX_UNION_WITHOUT_HASHING
                    && u2.entries.len() > MAX_UNION_WITHOUT_HASHING
                {
                    let literals1: FastHashSet<_> = u1
                        .iter()
                        .filter_map(|t| match t {
                            Type::Literal(l) => Some(l.value(i_s.db)),
                            _ => None,
                        })
                        .collect();
                    let non_literals1: Vec<_> = u1
                        .iter()
                        .filter(|t| !matches!(t, Type::Literal(_)))
                        .collect();
                    Match::all(u2.iter(), |g2| {
                        if let Type::Literal(l2) = g2 {
                            if literals1.contains(&l2.value(i_s.db)) {
                                Match::new_true()
                            } else if non_literals1.is_empty() {
                                Match::new_false()
                            } else {
                                Match::any(non_literals1.iter(), |g1| {
                                    g1.is_super_type_of(i_s, matcher, g2)
                                })
                            }
                        } else {
                            check(matcher, g2)
                        }
                    })
                } else {
                    Match::all(u2.iter(), |g2| check(matcher, g2))
                }
            }
            Type::Type(t) if matches!(t.as_ref(), Type::Union(_)) => {
                let Type::Union(u) = t.as_ref() else {
                    unreachable!();
                };
                let repacked = Type::Union(UnionType::from_types(
                    u.iter().map(|t| Type::Type(Arc::new(t.clone()))),
                    u.might_have_type_vars,
                ));
                self.union_is_super_type_of(i_s, matcher, u1, &repacked)
            }
            Type::Class(c2)
                if c2.link == i_s.db.python_state.bool_link() && u1.bool_literal_count() == 2 =>
            {
                Match::new_true()
            }
            Type::Enum(e2)
                if u1
                    .iter()
                    .filter(|t| match t {
                        Type::EnumMember(e1) => e1.enum_.defined_at == e2.defined_at,
                        _ => false,
                    })
                    .count()
                    == e2.members.len() =>
            {
                Match::new_true()
            }
            _ => {
                if let Type::TypeVar(type_var2) = value_type {
                    if matcher.is_matching_reverse()
                        && let Some(matched) = matcher.match_or_add_type_var_reverse_if_responsible(
                            i_s,
                            type_var2,
                            self,
                            Variance::Covariant,
                        )
                    {
                        return matched;
                    }
                    // It is possible for bounds to be unions and we therefore need to be able to
                    // match int | str against a TypeVar with the same bound.
                    if let TypeVarKind::Bound(bound) = type_var2.type_var.kind(i_s.db)
                        && let m = self.union_is_super_type_of(i_s, matcher, u1, bound)
                        && m.bool()
                    {
                        return m;
                    }
                }
                let mut had_any = None;
                let result = if matcher.is_matching_context && matcher.has_type_var_matcher() {
                    // If we're matching the context we want to make sure that types are marked as
                    // uninferrable if the union TypeVars differ. For normal matching we would need
                    // o do something like this as well, but without some sort of backtracking or
                    // advanced solving of type vars, it's just making results worse so we only use
                    // it for the context.
                    let mut result = Match::new_false();
                    let value_type_has_type_vars = value_type.has_type_vars();
                    let mut type_vars_for_matcher = vec![];
                    let reset_context_if_ambiguous = |matcher: &mut Matcher, g: &Type| {
                        debug!("Check for ambiguous type with cloned matcher");
                        let _indent = debug_indent();
                        // The result here is irrelevant, because one of the union entries
                        // already matched. We only want to make sure the type vars
                        // are matched.
                        let mut new_matcher = matcher.clone();
                        new_matcher.set_all_type_vars_uncalculated();
                        g.is_super_type_of(i_s, &mut new_matcher, value_type);
                        matcher.mark_mismatching_type_vars_uninferrable(i_s, &new_matcher);
                    };
                    for g in u1.iter() {
                        match g {
                            Type::TypeVar(tv) if matcher.has_responsible_type_var_matcher(tv) => {
                                // We have to handle type vars for the matcher later, because otherwise
                                // matching things like:
                                //
                                //     list[T].__add__[S](self, x: list[S]) -> list[S | T]
                                //
                                // is going to be impossible if the context is list[None | str],
                                // S is assumed to be None | str if we do not try to match against T
                                // (which is going to be defined by the class) first.
                                type_vars_for_matcher.push(g);
                            }
                            Type::Any(_) => had_any = Some(g),
                            _ => {
                                if result.bool() {
                                    if g.has_type_vars() || value_type_has_type_vars {
                                        reset_context_if_ambiguous(matcher, g)
                                    }
                                } else {
                                    let r = g.is_super_type_of(i_s, matcher, value_type);
                                    if r.bool() {
                                        result = r
                                    }
                                }
                            }
                        }
                    }
                    if !result.bool() {
                        for g in type_vars_for_matcher {
                            if result.bool() {
                                reset_context_if_ambiguous(matcher, g)
                            } else {
                                let r = g.is_super_type_of(i_s, matcher, value_type);
                                if r.bool() {
                                    result = r
                                }
                            }
                        }
                    }
                    result
                } else {
                    let mut type_vars_for_matcher = vec![];
                    let result = Match::any(u1.iter(), |g| {
                        match g {
                            Type::TypeVar(tv) if matcher.has_responsible_type_var_matcher(tv) => {
                                // See comment above
                                type_vars_for_matcher.push(g);
                                Match::new_false()
                            }
                            Type::Any(_) => {
                                had_any = Some(g);
                                Match::new_false()
                            }
                            _ => g.is_super_type_of(i_s, matcher, value_type),
                        }
                    });
                    if result.bool() || type_vars_for_matcher.is_empty() {
                        result
                    } else {
                        Match::any(type_vars_for_matcher.iter(), |g| {
                            g.is_super_type_of(i_s, matcher, value_type)
                        })
                    }
                };
                if !result.bool()
                    && let Some(t) = had_any
                {
                    t.is_super_type_of(i_s, matcher, value_type)
                } else {
                    result
                }
            }
        }
    }

    fn matches_class(
        i_s: &InferenceState,
        matcher: &mut Matcher,
        class1: &Class,
        class2: &Class,
        variance: Variance,
    ) -> Match {
        if class1.node_ref != class2.node_ref {
            return Match::new_false();
        }
        let type_vars = class1.type_vars(i_s);
        if !type_vars.is_empty() {
            class1.ensure_calculated_variance(i_s.db);
            let mut matches = Match::new_true();
            for ((t1, t2), tv) in class1
                .generics()
                .iter(i_s.db)
                .zip(class2.generics().iter(i_s.db))
                .zip(type_vars.iter())
            {
                let v = match variance {
                    Variance::Covariant => tv.inferred_variance(i_s.db, class1),
                    Variance::Invariant => Variance::Invariant,
                    Variance::Contravariant => tv.inferred_variance(i_s.db, class1).invert(),
                };
                matches &= t1.matches(i_s, matcher, &t2, v);
            }

            if !matches.bool() {
                let mut check = |i_s: &InferenceState, n| {
                    let t1 = class1.nth_type_argument(i_s.db, n);
                    if matches!(t1, Type::Any(_)) {
                        return false;
                    }
                    let t2 = class2.nth_type_argument(i_s.db, n);
                    if matches!(t2, Type::Any(_)) {
                        return false;
                    }
                    t1.matches(i_s, matcher, &t2, variance).bool()
                };
                if class1.node_ref == i_s.db.python_state.list_node_ref() && check(i_s, 0) {
                    return Match::False {
                        similar: true,
                        reason: MismatchReason::SequenceInsteadOfListNeeded,
                    };
                } else if class1.node_ref == i_s.db.python_state.dict_node_ref()
                    && check(i_s, 0)
                    && check(i_s, 1)
                {
                    return Match::False {
                        similar: true,
                        reason: MismatchReason::MappingInsteadOfDictNeeded,
                    };
                }
            }
            return matches.similar_if_false();
        }
        Match::new_true()
    }

    fn matches_class_against_type(
        i_s: &InferenceState,
        matcher: &mut Matcher,
        class1: &Class,
        value_type: &Type,
        variance: Variance,
    ) -> Match {
        match value_type {
            Type::Class(c2) => {
                Self::matches_class(i_s, matcher, class1, &c2.class(i_s.db), variance)
            }
            Type::Type(t2) => {
                let result = match t2.as_ref() {
                    Type::TypeVar(tv) => match tv.type_var.kind(i_s.db) {
                        TypeVarKind::Bound(bound) => Self::matches_class_against_type(
                            i_s,
                            matcher,
                            class1,
                            &Type::Type(Arc::new(bound.clone())),
                            variance,
                        ),
                        TypeVarKind::Constraints(_) => {
                            debug!("TODO TypeVar constraint matching");
                            Match::new_true()
                        }
                        TypeVarKind::Unrestricted => Match::new_false(),
                    },
                    Type::Class(c2) => {
                        match c2.class(i_s.db).use_cached_class_infos(i_s.db).metaclass {
                            MetaclassState::Some(link) => {
                                // Protocols are handled separately
                                if class1.is_protocol(i_s.db) {
                                    return Match::new_false();
                                }
                                class1.as_type(i_s.db).matches(
                                    i_s,
                                    matcher,
                                    &Type::new_class(link, ClassGenerics::new_none()),
                                    variance,
                                )
                            }
                            MetaclassState::Unknown => (class1.is_metaclass(i_s.db)
                                || class1.incomplete_mro(i_s.db))
                            .into(),
                            MetaclassState::None => Match::new_false(),
                        }
                        .or(|| {
                            // x: GenericAlias = list[int] is fine
                            (class1.node_ref == i_s.db.python_state.generic_alias_node_ref()
                                && matches!(c2.generics, ClassGenerics::List(_))
                                && variance == Variance::Covariant)
                                .into()
                        })
                    }
                    _ => Match::new_false(),
                };
                result.or(|| (class1.node_ref == i_s.db.python_state.bare_type_node_ref()).into())
            }
            Type::Literal(literal) if variance == Variance::Covariant => {
                Self::matches_class_against_type(
                    i_s,
                    matcher,
                    class1,
                    &literal.fallback_type(i_s.db),
                    variance,
                )
            }

            Type::NamedTuple(_)
                if class1.node_ref.as_link() == i_s.db.python_state.typinglike_namedtuple_link =>
            {
                Match::new_true()
            }
            Type::TypeVar(tv)
                if class1.node_ref == i_s.db.python_state.object_node_ref()
                    && tv.type_var.is_unrestricted() =>
            {
                // This is a bit special. We need to match object here, because object :> T and it
                // will not create the proper generics otherwise.
                matcher
                    .match_or_add_type_var_reverse_if_responsible(
                        i_s,
                        tv,
                        &i_s.db.python_state.object_type(),
                        variance,
                    )
                    .unwrap_or_else(Match::new_false)
            }
            Type::Union(u2) if class1.node_ref == i_s.db.python_state.bool_node_ref() => {
                (u2.bool_literal_count() == 2 && u2.entries.len() == 2).into()
            }
            Type::ParamSpecKwargs(_) if class1.is_dict_with_str_any(i_s.db) => Match::new_true(),
            Type::LiteralString { .. }
                if class1.node_ref == i_s.db.python_state.str_node_ref()
                    && variance == Variance::Covariant =>
            {
                Match::new_true()
            }
            Type::TypedDict(td) => {
                if class1.node_ref == i_s.db.python_state.dict_node_ref()
                    || class1.node_ref == i_s.db.python_state.mutable_mapping_node_ref()
                {
                    let mut match_ = if let Some(got_value) = td.can_be_overwritten_with(i_s) {
                        class1.nth_type_argument(i_s.db, 0).is_same_type(
                            i_s,
                            matcher,
                            &i_s.db.python_state.str_type(),
                        ) & class1
                            .nth_type_argument(i_s.db, 1)
                            .is_same_type(i_s, matcher, got_value)
                    } else {
                        Match::new_false()
                    };
                    if let Match::False { reason, .. } = &mut match_ {
                        let from = match class1.node_ref == i_s.db.python_state.dict_node_ref() {
                            false => "MutableMapping",
                            true => "dict",
                        };
                        *reason = MismatchReason::TypedDictAgainstDictMatching { from }
                    }
                    match_
                } else if class1.node_ref == i_s.db.python_state.mapping_node_ref()
                    && td.has_extra_items(i_s.db)
                {
                    class1.nth_type_argument(i_s.db, 0).is_same_type(
                        i_s,
                        matcher,
                        &i_s.db.python_state.str_type(),
                    ) & class1.nth_type_argument(i_s.db, 1).is_super_type_of(
                        i_s,
                        matcher,
                        &td.union_of_all_types(i_s),
                    )
                } else {
                    Match::new_false()
                }
            }
            Type::Sentinel(_) if variance == Variance::Covariant => {
                Self::matches_class_against_type(
                    i_s,
                    matcher,
                    class1,
                    &i_s.db.python_state.sentinel_type(),
                    variance,
                )
            }
            _ => Match::new_false(),
        }
    }

    fn matches_callable_against_arbitrary(
        i_s: &InferenceState,
        matcher: &mut Matcher,
        c1: &CallableContent,
        value_type: &Self,
        variance: Variance,
    ) -> Match {
        debug_assert_ne!(variance, Variance::Contravariant);
        match value_type {
            Type::FunctionOverload(overload) if variance == Variance::Covariant => {
                // Since only one of the overloads is going to match, but all of them can change
                // the type var inference, we simply "backtrack" here.
                let has_type_var_matcher = matcher.has_type_var_matcher();
                let mut check = |overload: &FunctionOverload| {
                    Match::any(overload.iter_functions(), |c2| {
                        let mut new_matcher = matcher.clone();
                        let result = new_matcher.matches_callable(i_s, c1, c2);
                        if result.bool() {
                            *matcher = new_matcher;
                        }
                        result
                    })
                };
                // TODO We erase TypeVars here for overloads, because otherwise we can get
                // extremely weird interactions with for example a signature like dict
                // (see for example dataclass_transform_converter_conformance). TypeVar solving is
                // lazy and does not have branches. We only ever take one branch and trust it.
                // Theoretically we would need to have multiple branches here that might all be
                // valid, but that's a lot of extra work.
                // To not break defaultdict partials, we run the normal code for a very specific
                // case.
                debug!(
                    "Match callable {} against overload with {} members and cloned matcher",
                    c1.format(&FormatData::new_short(i_s.db)),
                    overload.len()
                );
                let _indent = debug_indent();
                if has_type_var_matcher
                    && let Some(Type::FunctionOverload(o)) = value_type
                        .maybe_replace_type_var_likes(i_s.db, &mut |usage| {
                            overload
                                .iter_functions()
                                .any(|c| c.defined_at == usage.in_definition())
                                .then(|| usage.as_any_generic_item())
                        })
                    && !matches!(&c1.return_type, Type::TypeVar(usage)
                                 if usage.in_definition == i_s.db.python_state.defaultdict_link())
                {
                    check(&o)
                } else {
                    check(overload)
                }
            }
            Type::Type(t2) if matches!(c1.params, CallableParams::Any(_)) => {
                c1.return_type.matches(i_s, matcher, t2, variance)
            }
            Type::Type(t2) if t2.is_any() => {
                matcher.set_all_contained_type_vars_to_any(
                    &Type::Callable(Arc::new(c1.clone())),
                    AnyCause::Todo,
                );
                Match::new_true()
            }
            Type::Any(_) => {
                // Return false, because this case is handled in check_other_side.
                // We have to handle this to avoid expanding types below in maybe_callable and
                // recursing, if the return value is a recursive type definition.
                Match::new_false()
            }
            _ => match value_type.maybe_callable(i_s) {
                Some(CallableLike::Callable(c2)) => {
                    let mut m = matcher.matches_callable(i_s, c1, &c2);
                    if variance == Variance::Invariant {
                        m &= matcher.matches_callable(i_s, &c2, c1);
                    }
                    m
                }
                Some(CallableLike::Overload(overload)) if variance == Variance::Covariant => {
                    Self::matches_callable_against_arbitrary(
                        i_s,
                        matcher,
                        c1,
                        &Type::FunctionOverload(overload),
                        variance,
                    )
                }
                _ => Match::new_false(),
            },
        }
    }

    fn matches_overload(
        i_s: &InferenceState,
        matcher: &mut Matcher,
        overload1: &FunctionOverload,
        overload2: &FunctionOverload,
    ) -> Match {
        const MAX_OVERLOAD_MATCH_COUNT: usize = 50;

        debug!("Match overload with cloned matcher");
        if overload1 == overload2 && !matcher.affects_types(i_s.db, overload1, overload2) {
            return Match::new_true();
        }
        let _indent = debug_indent();
        let mut previous_match_right_index: isize = -1;
        let mut matches = Match::new_true();
        let mut tried_to_match_count = 0;
        let mut latest_match = None;
        'outer: for (left_index, c1) in overload1.iter_functions().enumerate() {
            for (right_index, c2) in overload2.iter_functions().enumerate() {
                tried_to_match_count += 1;
                // Match the first element always against everything and then avoid matching too
                // many elements.
                if tried_to_match_count >= MAX_OVERLOAD_MATCH_COUNT && left_index > 0 {
                    if let Some(latest_match) = latest_match {
                        debug!(
                            "Fall back to latest match for overload, because there were too many"
                        );
                        matches &= matcher.matches_callable(i_s, c1, latest_match);
                        continue 'outer;
                    } else {
                        return Match::new_false();
                    }
                }
                debug!("Match overload #{left_index} against #{right_index}");
                let indent = debug_indent();
                let right_index = right_index as isize;
                let mut new_matcher = matcher.clone();
                let m = new_matcher.matches_callable(i_s, c1, c2);
                if m.bool() && right_index >= previous_match_right_index {
                    previous_match_right_index = right_index;
                    // We only want the matcher to update if the overload matches.
                    *matcher = new_matcher;
                    matches &= m;
                    drop(indent);
                    debug!("Decided to use overload #{left_index} against #{right_index}");
                    latest_match = Some(c2);
                    continue 'outer;
                } else {
                    // An overload only matches if a params + return type match. However if only
                    // the return type differs and it's not a fallback, it might not match, see for
                    // example testSubtypeOverloadWithOverlappingArgumentsButWrongReturnType.
                    if right_index > previous_match_right_index
                        && (matches_params(i_s, &mut Matcher::default(), &c1.params, &c2.params)
                            .bool()
                            || matches_params(i_s, &mut Matcher::default(), &c2.params, &c1.params)
                                .bool())
                    {
                        return Match::new_false();
                    }
                }
            }
            if tried_to_match_count > MAX_OVERLOAD_MATCH_COUNT {
                return Match::new_false();
            }
            return Match::new_false();
        }
        matches
    }
}

impl Matching for TypeArgs {
    fn is_same_type(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        value_type: &Self,
    ) -> Match {
        self.args.is_same_type(i_s, matcher, &value_type.args)
    }

    fn is_super_type_of(&self, i_s: &InferenceState, matcher: &mut Matcher, other: &Self) -> Match {
        if let Some(first_positional_default) = self.first_positional_default
            && let TupleArgs::FixedLen(ts1) = &self.args
            && let TupleArgs::FixedLen(ts2) = &other.args
            && first_positional_default <= ts2.len()
            && ts2.len() <= ts1.len()
        {
            // This is a special case. A TypeVarTuple may have been formed by matching against a
            // callable. In that case there might be multiple valid tuple lengths and the inferred
            // type arguments from the callable may just be default params.
            let mut matches = Match::new_true();
            for (t1, t2) in ts1.iter().zip(ts2.iter()) {
                matches &= t1.is_super_type_of(i_s, matcher, t2);
            }
            debug!(
                "Matched tuples (with first_positional_default={first_positional_default}) \
                 {} against {}: {matches:?}",
                self.args.format(&FormatData::new_short(i_s.db)),
                other.args.format(&FormatData::new_short(i_s.db))
            );
            matches
        } else {
            self.args.is_super_type_of(i_s, matcher, &other.args)
        }
    }
}

impl Matching for TupleArgs {
    fn is_same_type(&self, i_s: &InferenceState, matcher: &mut Matcher, other: &Self) -> Match {
        self.matches_with_variance(i_s, matcher, other, Variance::Invariant)
    }

    fn is_super_type_of(&self, i_s: &InferenceState, matcher: &mut Matcher, other: &Self) -> Match {
        self.matches_with_variance(i_s, matcher, other, Variance::Covariant)
    }
}

impl TupleArgs {
    fn matches_with_variance(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        other: &Self,
        variance: Variance,
    ) -> Match {
        debug_assert_ne!(variance, Variance::Contravariant);
        let m = self.matches_internal(i_s, matcher, other, variance);
        let m = if !m.bool()
            && matcher.has_type_var_matcher()
            && matches!(
                other,
                TupleArgs::WithUnpack(WithUnpack {
                    unpack: TupleUnpack::TypeVarTuple(_),
                    ..
                })
            ) {
            m.or(|| {
                matcher.match_reverse(|matcher| {
                    other.matches_internal(i_s, matcher, self, variance.invert())
                })
            })
        } else {
            m
        };
        debug!(
            "Matched tuples {} against {}: {m:?}",
            self.format(&FormatData::new_short(i_s.db)),
            other.format(&FormatData::new_short(i_s.db))
        );
        m
    }

    fn matches_internal(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        other: &TupleArgs,
        variance: Variance,
    ) -> Match {
        use TupleArgs::*;
        match (self, other) {
            (FixedLen(ts1), FixedLen(ts2)) => {
                if ts1.len() == ts2.len() {
                    let mut matches = Match::new_true();
                    for (t1, t2) in ts1.iter().zip(ts2.iter()) {
                        matches &= t1.matches(i_s, matcher, t2, variance);
                    }
                    matches
                } else {
                    Match::new_false()
                }
            }
            (ArbitraryLen(t1), ArbitraryLen(t2)) => t1.matches(i_s, matcher, t2, variance),
            (WithUnpack(unpack), _) => {
                unpack.is_super_type_of_tuple_part2(i_s, matcher, other, variance, None, None)
            }
            (ArbitraryLen(t1), WithUnpack(u2)) => {
                match_arbitrary_len_vs_unpack(i_s, matcher, t1, u2, variance)
            }
            (FixedLen(ts1), WithUnpack(w2)) => {
                match_fixed_len_vs_unpack(i_s, matcher, ts1, w2, variance)
            }
            (FixedLen(_), ArbitraryLen(t2)) => Match::from_bool_into_any_match(t2.is_any()),
            (ArbitraryLen(t1), FixedLen(ts2)) => {
                if variance == Variance::Invariant {
                    return matches!(t1.as_ref(), Type::Any(_)).into();
                }
                ts2.iter()
                    .all(|t2| t1.matches(i_s, matcher, t2, variance).bool())
                    .into()
            }
        }
    }
}

fn match_fixed_len_vs_unpack(
    i_s: &InferenceState,
    matcher: &mut Matcher,
    ts1: &[Type],
    with_unpack2: &WithUnpack,
    variance: Variance,
) -> Match {
    let mut ts1 = ts1.iter();
    match &with_unpack2.unpack {
        TupleUnpack::TypeVarTuple(tvt) => {
            if (with_unpack2.before.len() + with_unpack2.after.len()) > ts1.len() {
                debug!(
                    "Unpack mismatch because there was a fixed len vs. with_unpack and one side is too short"
                );
                Match::new_false();
            }
            let mut matches = Match::new_true();
            for (t1, t2) in with_unpack2.before.iter().zip(ts1.by_ref()) {
                matches &= t1.matches(i_s, matcher, t2, variance)
            }
            for (t1, t2) in with_unpack2.after.iter().rev().zip(ts1.by_ref().rev()) {
                matches &= t1.matches(i_s, matcher, t2, variance);
            }
            matches &= matcher.match_reverse(|matcher| {
                with_unpack2.check_type_var_tuple(
                    i_s,
                    matcher,
                    tvt,
                    TupleArgs::FixedLen(ts1.cloned().collect()),
                    variance.invert(),
                    None,
                )
            });
            matches
        }
        TupleUnpack::ArbitraryLen(_) => Match::new_false(),
    }
}

pub fn match_arbitrary_len_vs_unpack(
    i_s: &InferenceState,
    matcher: &mut Matcher,
    t1: &Type,
    with_unpack: &WithUnpack,
    variance: Variance,
) -> Match {
    let mut matches = Match::new_true();
    for t2 in with_unpack.before.iter() {
        matches &= t1.matches(i_s, matcher, t2, variance)
    }
    match &with_unpack.unpack {
        TupleUnpack::TypeVarTuple(tvt) => {
            matches &= matcher.match_or_add_type_var_tuple(
                i_s,
                tvt,
                TupleArgs::ArbitraryLen(t1.clone().into()),
                variance.invert(),
            )
        }
        TupleUnpack::ArbitraryLen(inner_t2) => {
            matches &= t1.matches(i_s, matcher, inner_t2, variance);
        }
    }
    for t2 in with_unpack.after.iter() {
        matches &= t1.matches(i_s, matcher, t2, variance)
    }
    matches
}

type OnMismatch<'x> = &'x dyn Fn(ErrorTypes, isize);

impl WithUnpack {
    pub fn is_super_type_of_tuple(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        tup2: &TupleArgs,
        variance: Variance,
        on_mismatch: Option<OnMismatch>,
        on_too_few_args: Option<&dyn Fn()>,
    ) -> Match {
        debug_assert!(!matcher.is_matching_reverse());
        self.is_super_type_of_tuple_part2(
            i_s,
            matcher,
            tup2,
            variance,
            on_mismatch,
            on_too_few_args,
        )
    }

    fn check_type_var_tuple(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        tvt: &TypeVarTupleUsage,
        args: TupleArgs,
        variance: Variance,
        on_mismatch: Option<OnMismatch>,
    ) -> Match {
        let m = matcher.match_or_add_type_var_tuple(i_s, tvt, args.clone(), variance);
        if let Match::False { reason, .. } = &m {
            debug!("Unpack mismatch of TypeVarTuple");
            if let Some(on_mismatch) = on_mismatch {
                on_mismatch(
                    ErrorTypes {
                        matcher: Some(matcher),
                        reason,
                        expected: &Type::Tuple(Tuple::new(TupleArgs::WithUnpack(self.clone()))),
                        got: GotType::Type(&Type::Tuple(Tuple::new(args))),
                    },
                    self.before.len() as isize,
                );
            }
        }
        m
    }

    fn is_super_type_of_tuple_part2(
        &self,
        i_s: &InferenceState,
        matcher: &mut Matcher,
        tuple2: &TupleArgs,
        variance: Variance,
        on_mismatch: Option<OnMismatch>,
        on_too_few_args: Option<&dyn Fn()>,
    ) -> Match {
        let mut matches = Match::new_true();

        let check_type = |matcher: &mut _, t1: &Type, t2, index| {
            let match_ = t1.matches(i_s, matcher, t2, variance);
            if let Match::False { reason, .. } = &match_
                && let Some(on_mismatch) = on_mismatch
            {
                on_mismatch(
                    ErrorTypes {
                        matcher: Some(matcher),
                        reason,
                        expected: t1,
                        got: GotType::Type(t2),
                    },
                    index,
                );
            }
            match_
        };
        match tuple2 {
            TupleArgs::FixedLen(ts2) => {
                let mut t2_iterator = ts2.iter().enumerate();
                for (t1, (i, t2)) in self.before.iter().zip(t2_iterator.by_ref()) {
                    matches &= check_type(matcher, t1, t2, i as isize);
                }
                for (t1, (i, t2)) in self.after.iter().rev().zip(t2_iterator.by_ref().rev()) {
                    matches &= check_type(matcher, t1, t2, i as isize);
                }
                if (self.before.len() + self.after.len()) > ts2.len() {
                    debug!(
                        "Unpack mismatch because there was a fixed len and one side is too short"
                    );
                    if let Some(on_too_few_args) = on_too_few_args {
                        on_too_few_args()
                    }
                    return Match::new_false();
                } else {
                    match &self.unpack {
                        TupleUnpack::TypeVarTuple(tvt) => {
                            matches &= self.check_type_var_tuple(
                                i_s,
                                matcher,
                                tvt,
                                TupleArgs::FixedLen(
                                    t2_iterator.map(|(_, t2)| t2.clone()).collect(),
                                ),
                                variance,
                                on_mismatch,
                            )
                        }
                        TupleUnpack::ArbitraryLen(inner_t1) => {
                            for (i, t2) in t2_iterator {
                                matches &= check_type(matcher, inner_t1, t2, i as isize)
                            }
                        }
                    }
                }
            }
            TupleArgs::WithUnpack(with_unpack2) => {
                let mut before2_it = with_unpack2.before.iter();
                for (i, (t1, t2)) in self.before.iter().zip(before2_it.by_ref()).enumerate() {
                    matches &= check_type(matcher, t1, t2, i as isize)
                }

                let mut after2_it = with_unpack2.after.iter();
                for (i, (t1, t2)) in self
                    .after
                    .iter()
                    .rev()
                    .zip(after2_it.by_ref().rev())
                    .enumerate()
                {
                    matches &= check_type(matcher, t1, t2, -(i as isize) - 1)
                }

                let len_before1 = self.before.len();
                let len_before2 = with_unpack2.before.len();
                let len_after1 = self.after.len();
                let len_after2 = with_unpack2.after.len();

                let mut matches_arbitrary_len_unpack_with_same_types = || match &self.unpack {
                    TupleUnpack::TypeVarTuple(_) => false,
                    TupleUnpack::ArbitraryLen(_) => {
                        let min_len1 = len_before1 + len_after1;
                        let min_len2 = len_before2 + len_after2;
                        if min_len1 > min_len2 {
                            return false;
                        }

                        // Check before entries that might be satisfied from the after side
                        for (i, t2) in with_unpack2.after.iter().skip(len_after1).rev().enumerate()
                        {
                            for t1 in self.before.iter().skip(len_before2).rev() {
                                matches &= check_type(matcher, t1, t2, -(i as isize));
                            }
                        }
                        // Check after entries that might be satisfied from the before side
                        for (i, t2) in with_unpack2.before.iter().skip(len_before1).enumerate() {
                            for t1 in self.after.iter().rev().skip(len_after2).rev() {
                                matches &= check_type(matcher, t1, t2, i as isize);
                            }
                        }
                        matches.bool()
                    }
                };
                if len_before1 > len_before2 && !matches_arbitrary_len_unpack_with_same_types() {
                    debug!("Unpack mismatch because of different lengths");
                    if let Some(on_mismatch) = on_mismatch {
                        on_mismatch(
                            ErrorTypes {
                                matcher: Some(matcher),
                                reason: &MismatchReason::None,
                                expected: &self.before[len_before2],
                                got: GotType::Starred(Type::Tuple(Tuple::new(tuple2.clone()))),
                            },
                            len_before1 as isize,
                        );
                        // Somehow mypy adds two errors here.
                        if let Some(on_too_few_args) = on_too_few_args {
                            on_too_few_args()
                        }
                    }
                    return Match::new_false();
                } else if len_after1 > len_after2 && !matches_arbitrary_len_unpack_with_same_types()
                {
                    debug!("Unpack mismatch because one side is too short");
                    if let Some(on_too_few_args) = on_too_few_args {
                        on_too_few_args()
                    }
                    return Match::new_false();
                }

                match &self.unpack {
                    TupleUnpack::TypeVarTuple(tvt1) => {
                        matches &= self.check_type_var_tuple(
                            i_s,
                            matcher,
                            tvt1,
                            TupleArgs::WithUnpack(WithUnpack {
                                before: before2_it.cloned().collect(),
                                unpack: with_unpack2.unpack.clone(),
                                after: after2_it.cloned().collect(),
                            }),
                            variance,
                            on_mismatch,
                        )
                    }
                    TupleUnpack::ArbitraryLen(inner_t1) => {
                        for (i, t2) in before2_it.enumerate() {
                            matches &= check_type(matcher, inner_t1, t2, i as isize);
                        }
                        for (i, t2) in after2_it.enumerate() {
                            matches &= check_type(matcher, inner_t1, t2, -(i as isize));
                        }
                        match &with_unpack2.unpack {
                            TupleUnpack::TypeVarTuple(tvt2) => {
                                matches &= self.check_type_var_tuple(
                                    i_s,
                                    matcher,
                                    tvt2,
                                    TupleArgs::ArbitraryLen(Arc::new(inner_t1.clone())),
                                    variance.invert(),
                                    on_mismatch,
                                )
                            }
                            TupleUnpack::ArbitraryLen(inner_t2) => {
                                matches &= inner_t1.matches(i_s, matcher, inner_t2, variance);
                            }
                        }
                    }
                };
            }
            TupleArgs::ArbitraryLen(t2) => {
                if let Type::Any(cause) = &**t2 {
                    debug!("Matched unpack tuple because the other side is Any");
                    matcher.set_all_contained_type_vars_to_any(self, *cause);
                    return Match::True {
                        with_any: matcher.is_matching_reverse(),
                    };
                }
                if !self.before.is_empty() || !self.after.is_empty() {
                    debug!(
                        "Unpack mismatch because there were before or after elements matching vs. arbitrary len"
                    );
                    return Match::new_false();
                }
                match &self.unpack {
                    TupleUnpack::TypeVarTuple(tvt) => {
                        matches &= self.check_type_var_tuple(
                            i_s,
                            matcher,
                            tvt,
                            TupleArgs::ArbitraryLen(t2.clone()),
                            variance,
                            on_mismatch,
                        )
                    }
                    TupleUnpack::ArbitraryLen(_) => {
                        recoverable_error!(
                            "Arbitrary len with unpacks should not exist without before and \
                                  after. They should be simplified to normal arbitrary len"
                        )
                    }
                }
            }
        };
        matches
    }
}
