use std::{borrow::Cow, sync::Arc};

use parsa_python_cst::{FunctionDef, ParamKind};
use vfs::FileIndex;

use super::{TypeLikeInTypeVar, TypeVarKindInfos};
use crate::file::FuncNodeRef;
use crate::inferred::AttributeKind;
use crate::prelude::*;
use crate::type_helpers::{InstanceLookupOptions, LookupDetails};
use crate::{
    format_data::ParamsStyle,
    params::{
        Param, WrappedParamType, WrappedStar, WrappedStarStar, params_have_self_type_after_self,
    },
    type_helpers::Generics,
    type_helpers::TypeOrClass,
    utils::join_with_commas,
};

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum StarParamType {
    ArbitraryLen(Type),
    ParamSpecArgs(ParamSpecUsage),
    UnpackedTuple(Arc<Tuple>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum StarStarParamType {
    ValueType(Type),
    ParamSpecKwargs(ParamSpecUsage),
    UnpackTypedDict(Arc<TypedDict>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum ParamType {
    PositionalOnly(Type),
    PositionalOrKeyword(Type),
    KeywordOnly(Type),
    Star(StarParamType),
    StarStar(StarStarParamType),
}

impl ParamType {
    pub fn param_kind(&self) -> ParamKind {
        match self {
            Self::PositionalOnly(_) => ParamKind::PositionalOnly,
            Self::PositionalOrKeyword(_) => ParamKind::PositionalOrKeyword,
            Self::KeywordOnly(_) => ParamKind::KeywordOnly,
            Self::Star(_) => ParamKind::Star,
            Self::StarStar(_) => ParamKind::StarStar,
        }
    }

    pub fn maybe_positional_type(&self) -> Option<&Type> {
        match self {
            Self::PositionalOnly(t) | Self::PositionalOrKeyword(t) => Some(t),
            _ => None,
        }
    }

    pub fn into_expected_positional_type(self) -> Type {
        match self {
            Self::PositionalOnly(t) | Self::PositionalOrKeyword(t) => t,
            _ => unreachable!(),
        }
    }

    pub fn expect_positional_type(&self) -> &Type {
        match &self {
            Self::PositionalOnly(t) | Self::PositionalOrKeyword(t) => t,
            _ => unreachable!(),
        }
    }

    pub fn maybe_type(&self) -> Option<&Type> {
        match self {
            Self::PositionalOnly(t)
            | Self::PositionalOrKeyword(t)
            | Self::KeywordOnly(t)
            | Self::Star(StarParamType::ArbitraryLen(t))
            | Self::StarStar(StarStarParamType::ValueType(t)) => Some(t),
            Self::Star(_) | Self::StarStar(_) => None,
        }
    }

    pub fn maybe_param_spec(&self) -> Option<&ParamSpecUsage> {
        match self {
            Self::Star(StarParamType::ParamSpecArgs(p)) => Some(p),
            Self::StarStar(StarStarParamType::ParamSpecKwargs(p)) => Some(p),
            _ => None,
        }
    }

    pub fn details(&self) -> ParamTypeDetails<'_> {
        match self {
            Self::PositionalOnly(t)
            | Self::PositionalOrKeyword(t)
            | Self::KeywordOnly(t)
            | Self::Star(StarParamType::ArbitraryLen(t))
            | Self::StarStar(StarStarParamType::ValueType(t)) => ParamTypeDetails::Type(t),
            Self::Star(StarParamType::ParamSpecArgs(usage)) => {
                ParamTypeDetails::ParamSpecUsage(usage)
            }
            Self::Star(StarParamType::UnpackedTuple(tup)) => {
                ParamTypeDetails::UnpackedTuple(tup.clone())
            }
            Self::StarStar(StarStarParamType::ParamSpecKwargs(usage)) => {
                ParamTypeDetails::ParamSpecUsage(usage)
            }
            Self::StarStar(StarStarParamType::UnpackTypedDict(td)) => {
                ParamTypeDetails::UnpackTypedDict(td.clone())
            }
        }
    }
}

pub(crate) enum ParamTypeDetails<'a> {
    Type(&'a Type),
    ParamSpecUsage(&'a ParamSpecUsage),
    UnpackedTuple(Arc<Tuple>),
    UnpackTypedDict(Arc<TypedDict>),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct CallableParam {
    pub type_: ParamType,
    pub name: Option<DbString>,
    pub has_default: bool,
    // This is a simple optimization to avoid trying to replace types when not necessary
    pub might_have_type_vars: bool,
}

impl CallableParam {
    pub fn new(name: DbString, type_: ParamType) -> Self {
        CallableParam {
            type_,
            name: Some(name),
            has_default: false,
            might_have_type_vars: true,
        }
    }

    pub fn new_anonymous(type_: ParamType) -> Self {
        CallableParam {
            type_,
            name: None,
            has_default: false,
            might_have_type_vars: true,
        }
    }

    pub fn similar_kind_and_keyword_if_kw_param(&self, db: &Database, other: &Self) -> bool {
        use ParamType::*;
        match &self.type_ {
            PositionalOnly(_) | PositionalOrKeyword(_) => {
                matches!(&other.type_, PositionalOnly(_) | PositionalOrKeyword(_))
            }
            KeywordOnly(_) => {
                matches!(&other.type_, KeywordOnly(_))
                    && self
                        .name
                        .as_ref()
                        .zip(other.name.as_ref())
                        .is_some_and(|(n1, n2)| n1.as_str(db) == n2.as_str(db))
            }
            Star(_) => matches!(&other.type_, Star(_)),
            StarStar(_) => matches!(&other.type_, StarStar(_)),
        }
    }

    pub fn format(&self, format_data: &FormatData) -> Box<str> {
        if !matches!(self.type_, ParamType::PositionalOnly(_))
            || format_data.verbose && self.has_default
        {
            if let ParamType::Star(t) = &self.type_ {
                return match t {
                    StarParamType::ArbitraryLen(t) => {
                        format!("VarArg({})", t.format(format_data))
                    }
                    StarParamType::ParamSpecArgs(_) => unreachable!(),
                    StarParamType::UnpackedTuple(tup) => {
                        match format_tuple_unpack(tup, format_data) {
                            FormatTupleUnpackResult::FixedLen(s) => s,
                            FormatTupleUnpackResult::Other(s) => format!("VarArg({s})"),
                        }
                    }
                }
                .into();
            } else if let ParamType::StarStar(t) = &self.type_ {
                return match t {
                    StarStarParamType::ValueType(t) => {
                        format!("KwArg({})", t.format(format_data))
                    }
                    StarStarParamType::UnpackTypedDict(td) => {
                        format!("**Unpack[{}]", td.format(format_data))
                    }
                    StarStarParamType::ParamSpecKwargs(_) => unreachable!(),
                }
                .into();
            } else if let Some(name) = self.name.as_ref() {
                match format_data.style {
                    FormatStyle::MypyRevealType => {
                        let mut string = match &self.type_ {
                            ParamType::PositionalOnly(t)
                            | ParamType::PositionalOrKeyword(t)
                            | ParamType::KeywordOnly(t) => {
                                format!(
                                    "{}: {}",
                                    name.as_str(format_data.db),
                                    t.format(format_data),
                                )
                            }
                            _ => unreachable!(), // Cases are handled above
                        };
                        if self.has_default {
                            string += " =";
                        }
                        return string.into();
                    }
                    FormatStyle::Short => {
                        return match &self.type_ {
                            ParamType::PositionalOnly(t) | ParamType::PositionalOrKeyword(t) => {
                                let t = t.format(format_data);
                                if !format_data.verbose {
                                    return t;
                                }
                                let default = match self.has_default {
                                    false => "",
                                    true => "Default",
                                };
                                format!("{default}Arg({t}, '{}')", name.as_str(format_data.db))
                            }
                            ParamType::KeywordOnly(t) => {
                                let default = match self.has_default {
                                    false => "",
                                    true => "Default",
                                };
                                format!(
                                    "{default}NamedArg({}, '{}')",
                                    t.format(format_data),
                                    name.as_str(format_data.db)
                                )
                            }
                            ParamType::Star(_) | ParamType::StarStar(_) => {
                                unreachable!()
                            }
                        }
                        .into();
                    }
                }
            } else if self.has_default {
                return match &self.type_ {
                    ParamType::PositionalOnly(t)
                    | ParamType::PositionalOrKeyword(t)
                    | ParamType::KeywordOnly(t) => {
                        format!("DefaultArg({})", t.format(format_data)).into()
                    }
                    _ => unreachable!(),
                };
            }
        }
        match &self.type_ {
            ParamType::PositionalOnly(t) => t.format(format_data),
            _ => unreachable!(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum CallableParams {
    Simple(Arc<[CallableParam]>),
    Any(AnyCause),
}

impl CallableParams {
    pub const ERROR: CallableParams = CallableParams::Any(AnyCause::FromError);

    pub fn new_simple(params: Arc<[CallableParam]>) -> Self {
        Self::Simple(params)
    }

    pub fn new_param_spec(p: ParamSpecUsage) -> Self {
        Self::Simple(Arc::new([
            CallableParam::new_anonymous(ParamType::Star(StarParamType::ParamSpecArgs(p.clone()))),
            CallableParam::new_anonymous(ParamType::StarStar(StarStarParamType::ParamSpecKwargs(
                p,
            ))),
        ]))
    }

    pub fn format(&self, format_data: &FormatData, style: ParamsStyle) -> Box<str> {
        let parts = match self {
            Self::Simple(params) => {
                if let Some(result) = format_params_as_param_spec(format_data, params) {
                    return result;
                }
                let mut out_params = Vec::with_capacity(params.len());
                // Display a star only if we are displaying a "normal" function signature
                for param in params.iter() {
                    match &param.type_ {
                        ParamType::Star(StarParamType::ParamSpecArgs(usage)) => {
                            out_params.push(format_data.format_param_spec(usage, style));
                            // ParamSpecs are are always at the end
                            break;
                        }
                        _ => out_params.push(param.format(format_data)),
                    }
                }
                out_params
            }
            Self::Any(_) => return Box::from("..."),
        };
        let params = parts.join(", ");
        match style {
            ParamsStyle::CallableParams => format!("[{params}]").into(),
            _ => params.into(),
        }
    }

    pub fn has_any(&self, db: &Database) -> bool {
        match self {
            Self::Simple(params) => any_for_each_type_like(params, |t| t.has_any(db)),
            Self::Any(_) => true,
        }
    }

    pub fn maybe_param_spec(&self) -> Option<&ParamSpecUsage> {
        let Self::Simple(params) = self else {
            return None;
        };
        params.last()?.type_.maybe_param_spec()
    }
}

// This probably shouldn't be used too much, it's just a helper function
fn any_for_each_type_like(
    params: &Arc<[CallableParam]>,
    mut callback: impl FnMut(&Type) -> bool,
) -> bool {
    params.iter().any(|param| match &param.type_ {
        ParamType::PositionalOnly(t)
        | ParamType::PositionalOrKeyword(t)
        | ParamType::KeywordOnly(t)
        | ParamType::Star(StarParamType::ArbitraryLen(t))
        | ParamType::StarStar(StarStarParamType::ValueType(t)) => callback(t),
        ParamType::Star(StarParamType::ParamSpecArgs(_)) => false,
        ParamType::Star(StarParamType::UnpackedTuple(u)) => callback(&Type::Tuple(u.clone())),
        ParamType::StarStar(StarStarParamType::ParamSpecKwargs(_)) => false,
        ParamType::StarStar(StarStarParamType::UnpackTypedDict(td)) => {
            callback(&Type::TypedDict(td.clone()))
        }
    })
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct CallableContent {
    pub name: Option<DbString>,
    pub class_name: Option<StringSlice>,
    pub defined_at: PointLink,
    pub kind: FunctionKind,
    pub type_vars: TypeVarLikes,
    pub params: CallableParams,
    pub guard: Option<TypeGuardInfo>,
    pub return_type: Type,
    pub is_abstract: bool,
    pub is_abstract_from_super: bool,
    pub is_final: bool,
    pub deprecated_reason: Option<Arc<Box<str>>>, // Contains the reason (first argument to deprecated())
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct TypeGuardInfo {
    pub type_: Type,
    pub from_type_is: bool, // true when TypeIs[...], false when TypeGuard[...]
}

impl TypeGuardInfo {
    pub fn format(&self, format_data: &FormatData) -> String {
        let name = if self.from_type_is {
            "TypeIs"
        } else {
            "TypeGuard"
        };
        format!("{name}[{}]", self.type_.format(format_data))
    }
}

impl CallableContent {
    pub fn new_simple(
        name: Option<DbString>,
        class_name: Option<StringSlice>,
        defined_at: PointLink,
        type_vars: TypeVarLikes,
        params: CallableParams,
        return_type: Type,
    ) -> Self {
        Self {
            name,
            class_name,
            defined_at,
            kind: FunctionKind::Function {
                had_first_self_or_class_annotation: true,
            },
            type_vars,
            params,
            guard: None,
            return_type,
            is_abstract: false,
            is_abstract_from_super: false,
            is_final: false,
            deprecated_reason: None,
        }
    }

    pub fn new_non_generic(
        db: &Database,
        name: Option<DbString>,
        class_name: Option<StringSlice>,
        defined_at: PointLink,
        params: impl Into<Arc<[CallableParam]>>,
        return_type: Type,
    ) -> Self {
        Self::new_simple(
            name,
            class_name,
            defined_at,
            db.python_state.empty_type_var_likes.clone(),
            CallableParams::new_simple(params.into()),
            return_type,
        )
    }

    pub fn new_any(type_vars: TypeVarLikes, cause: AnyCause) -> Self {
        Self::new_any_internal(PointLink::new(FileIndex(0), 0), type_vars, cause)
    }

    pub fn name<'x>(&'x self, db: &'x Database) -> &'x str {
        self.name
            .as_ref()
            .map(|n| n.as_str(db))
            .unwrap_or("function")
    }

    fn new_any_internal(defined_at: PointLink, type_vars: TypeVarLikes, cause: AnyCause) -> Self {
        Self {
            name: None,
            class_name: None,
            defined_at,
            kind: FunctionKind::Function {
                had_first_self_or_class_annotation: false,
            },
            type_vars,
            params: CallableParams::Any(cause),
            guard: None,
            is_abstract: false,
            is_abstract_from_super: false,
            is_final: false,
            deprecated_reason: None,
            return_type: Type::Any(cause),
        }
    }
    pub fn new_any_with_defined_at(db: &Database, defined_at: PointLink, cause: AnyCause) -> Self {
        Self::new_any_internal(
            defined_at,
            db.python_state.empty_type_var_likes.clone(),
            cause,
        )
    }

    pub fn maybe_original_func_node_ref<'db>(&self, db: &'db Database) -> Option<FuncNodeRef<'db>> {
        let node = NodeRef::from_link(db, self.defined_at);
        Some(FuncNodeRef::new(node.file, node.maybe_function()?))
    }

    pub fn maybe_original_func_def<'db>(&self, db: &'db Database) -> Option<FunctionDef<'db>> {
        NodeRef::from_link(db, self.defined_at).maybe_function()
    }

    pub fn expect_simple_params(&self) -> &[CallableParam] {
        let CallableParams::Simple(params) = &self.params else {
            unreachable!()
        };
        params
    }

    pub fn remove_first_positional_param(&self) -> Option<Self> {
        let mut c = self.clone();
        c.params = match &self.params {
            CallableParams::Simple(params) => {
                if params.is_empty() {
                    return None;
                }
                match &params[0].type_ {
                    ParamType::PositionalOnly(_) | ParamType::PositionalOrKeyword(_) => {
                        let mut params = params.to_vec();
                        params.remove(0);
                        CallableParams::Simple(params.into())
                    }
                    ParamType::Star(_) => return Some(c),
                    _ => return None,
                }
            }
            CallableParams::Any(cause) => CallableParams::Any(*cause),
        };
        Some(c)
    }

    pub fn first_positional_type(&self) -> Option<&Type> {
        match &self.params {
            CallableParams::Simple(params) => params.first().and_then(|p| match &p.type_ {
                ParamType::PositionalOnly(t)
                | ParamType::PositionalOrKeyword(t)
                | ParamType::Star(StarParamType::ArbitraryLen(t)) => Some(t),
                ParamType::Star(StarParamType::UnpackedTuple(tup)) => {
                    let TupleArgs::WithUnpack(w) = &tup.args else {
                        return None;
                    };
                    if let Some(first) = w.before.first() {
                        return Some(first);
                    }
                    Some(&Type::NEVER)
                }
                _ => None,
            }),
            CallableParams::Any(_) => Some(&Type::ERROR),
        }
    }

    pub fn second_positional_type(&self) -> Option<Type> {
        match &self.params {
            CallableParams::Simple(params) => {
                let mut iterator = params.iter();
                if let Some(first) = iterator.next()
                    && let ParamType::Star(StarParamType::ArbitraryLen(t)) = &first.type_
                {
                    return Some(t.clone());
                }
                iterator.next().and_then(|second| match &second.type_ {
                    ParamType::PositionalOnly(t)
                    | ParamType::PositionalOrKeyword(t)
                    | ParamType::Star(StarParamType::ArbitraryLen(t)) => Some(t.clone()),
                    _ => None,
                })
            }
            CallableParams::Any(cause) => Some(Type::Any(*cause)),
        }
    }

    pub fn has_exactly_one_positional_parameter(&self) -> Option<WrongPositionalCount> {
        match &self.params {
            CallableParams::Simple(params) => match params.len() {
                0 => Some(WrongPositionalCount::TooFew),
                1 => None,
                _ => {
                    for param in params.iter().skip(1) {
                        if !param.has_default
                            && !matches!(&param.type_, ParamType::Star(_) | ParamType::StarStar(_))
                        {
                            return Some(WrongPositionalCount::TooMany);
                        }
                    }
                    None
                }
            },
            CallableParams::Any(_) => None,
        }
    }

    pub fn erase_func_type_vars_for_type<'x>(
        &self,
        db: &Database,
        type_: &'x Type,
    ) -> Cow<'x, Type> {
        if self.type_vars.is_empty() {
            Cow::Borrowed(type_)
        } else {
            type_.replace_type_var_likes(db, &mut |usage| {
                (usage.in_definition() == self.defined_at).then(|| usage.as_any_generic_item())
            })
        }
    }

    pub fn has_self_type(&self, db: &Database) -> bool {
        self.find_in_type(db, &mut |t| matches!(t, Type::Self_))
    }

    pub fn format(&self, format_data: &FormatData) -> String {
        if format_data.style == FormatStyle::MypyRevealType {
            return self.format_pretty(format_data).into();
        }
        if let CallableParams::Simple(simple) = &self.params
            && simple.iter().any(|p| match &p.type_ {
                ParamType::PositionalOnly(_) => p.has_default(),
                ParamType::PositionalOrKeyword(_) => format_data.verbose,
                ParamType::Star(StarParamType::ParamSpecArgs(_))
                | ParamType::StarStar(StarStarParamType::ParamSpecKwargs(_)) => false,
                _ => true,
            })
        {
            // Needs more advanced formatting, because the Callable is more complicated
            return self.format_pretty(format_data).into();
        }
        let result = if let Some(guard) = self.guard.as_ref() {
            guard.format(format_data).into()
        } else {
            self.return_type.format(format_data)
        };
        let params = self.params.format(format_data, ParamsStyle::CallableParams);
        format!("Callable[{params}, {result}]")
    }

    pub fn format_pretty(&self, format_data: &FormatData) -> Box<str> {
        self.format_pretty_detailed(format_data, PrettyCallableOptions::default())
    }

    pub fn format_pretty_detailed(
        &self,
        format_data: &FormatData,
        options: PrettyCallableOptions,
    ) -> Box<str> {
        match &self.params {
            CallableParams::Simple(params) => {
                let not_reveal_type = format_data.style != FormatStyle::MypyRevealType;
                let mut params = format_callable_params(
                    format_data,
                    !options.show_self_annotation
                        && not_reveal_type
                        && !self.kind.had_first_self_or_class_annotation(),
                    params.iter(),
                    format_data.style != FormatStyle::MypyRevealType,
                    options.try_to_format_default,
                );
                if !options.avoid_classmethod_param
                    && matches!(self.kind, FunctionKind::Classmethod { .. })
                    && not_reveal_type
                {
                    if params.is_empty() {
                        params = "cls".to_string();
                    } else {
                        params = "cls, ".to_string() + &params;
                    }
                }
                self.format_pretty_function_with_params(format_data, &params)
            }
            CallableParams::Any(_) => {
                self.format_pretty_function_with_params(format_data, "*Any, **Any")
            }
        }
    }

    fn format_pretty_function_with_params(
        &self,
        format_data: &FormatData,
        params: &str,
    ) -> Box<str> {
        let name = self
            .name
            .as_ref()
            .and_then(|s| {
                (format_data.style != FormatStyle::MypyRevealType).then(|| s.as_str(format_data.db))
            })
            .unwrap_or("");
        let type_var_string =
            (!self.type_vars.is_empty()).then(|| self.type_vars.format(format_data));
        let type_var_str = type_var_string.as_deref().unwrap_or("");

        if format_data.style != FormatStyle::MypyRevealType
            || !matches!(self.return_type, Type::None)
        {
            let result_string = match self.guard.as_ref() {
                Some(guard) => guard.format(format_data).into(),
                None => self.return_type.format(format_data),
            };
            format!("def {type_var_str}{name}({params}) -> {result_string}").into()
        } else {
            format!("def {type_var_str}{name}({params})").into()
        }
    }

    pub fn change_temporary_matcher_index(
        &self,
        db: &Database,
        temporary_matcher_index: u32,
    ) -> Option<Self> {
        self.replace_type_var_likes_and_self(
            db,
            &mut |mut usage| {
                (usage.in_definition() == self.defined_at && usage.temporary_matcher_id() == 0)
                    .then(|| {
                        usage.update_temporary_matcher_index(temporary_matcher_index);
                        usage.into_generic_item()
                    })
            },
            &|| None,
        )
    }

    fn has_self_type_after_first_param(&self, db: &Database) -> bool {
        self.return_type.has_self_type(db)
            || match &self.params {
                CallableParams::Simple(params) => {
                    params_have_self_type_after_self(db, params.iter())
                }
                CallableParams::Any(_) => false,
            }
    }

    pub fn is_typed(&self, skip_first_param: bool) -> bool {
        if self.is_typed_result() {
            return true;
        }
        match &self.params {
            CallableParams::Simple(params) => {
                !params.iter().skip(skip_first_param.into()).all(|t| {
                    t.type_
                        .maybe_type()
                        .is_some_and(|t| matches!(t, Type::Any(AnyCause::Unannotated)))
                })
            }
            CallableParams::Any(cause) => !matches!(cause, AnyCause::Unannotated),
        }
    }

    fn is_typed_result(&self) -> bool {
        !matches!(&self.return_type, Type::Any(AnyCause::Unannotated))
    }

    pub fn is_typed_and_annotated_result(&self, db: &Database) -> bool {
        self.is_typed_result()
            && self
                .maybe_original_func_def(db)
                .is_none_or(|f| f.return_annotation().is_some())
    }

    pub fn qualified_name(&self, db: &Database) -> String {
        let name = self
            .name
            .as_ref()
            .map(|n| n.as_str(db))
            .unwrap_or_else(|| "<nameless>");
        let file = db.loaded_python_file(self.defined_at.file);
        let base = file.qualified_name(db);
        match self.class_name {
            Some(class_name) => format!("{base}.{}.{name}", class_name.as_str(db)),
            _ => format!("{base}.{name}"),
        }
    }

    pub fn merge_class_type_vars(
        &self,
        db: &Database,
        class: Class,
        attribute_class: Class,
        func_class_type: &TypeOrClass,
    ) -> Self {
        self.merge_class_type_vars_detailed(
            db,
            class,
            attribute_class,
            self.has_self_type_after_first_param(db),
            || func_class_type.as_type(db),
        )
    }

    pub fn merge_class_type_vars_detailed(
        &self,
        db: &Database,
        class: Class,
        attribute_class: Class,
        needs_self_type_variable: bool,
        as_self_type: impl Fn() -> Type,
    ) -> Self {
        let mut attribute_class = attribute_class; // A lifetime issue
        let mut type_vars = self.type_vars.as_vec();
        let mut self_type_var_usage = None;
        let needs_additional_remap =
            matches!(attribute_class.generics, Generics::NotDefinedYet { .. })
                && !class.use_cached_type_vars(db).is_empty();
        if needs_self_type_variable {
            let bound = as_self_type();
            /*
            let bound = attribute_class.as_type_with_type_vars_for_not_yet_defined_generics(db);
            let bound = class_t.replace_type_var_likes(db, &mut |usage| {
                (usage.in_definition() == class.node_ref.as_link()).then(|| {
                    usage.add_to_index(self.type_vars.len() as i32 + 1);
                    usage.into_generic_item()
                    //usage.as_any_generic_item()
                })
            }).unwrap_or(class_t);
            */
            let self_type_var = Arc::new(TypeVar::new_self(TypeVarKindInfos::Bound(
                TypeLikeInTypeVar::new_known(bound),
            )));
            self_type_var_usage = Some(TypeVarUsage::new(
                self_type_var.clone(),
                self.defined_at,
                type_vars.len().into(),
            ));
            type_vars.push(TypeVarLike::TypeVar(self_type_var));
        } else if needs_additional_remap {
            // We actually want to retain generics.
            attribute_class.generics = Generics::Self_ {
                class_ref: class.node_ref,
            };
            for type_var in class.use_cached_type_vars(db).iter() {
                type_vars.push(type_var.clone());
            }
        }

        let type_vars = TypeVarLikes::from_vec(type_vars);
        let remap_usage = |usage: TypeVarLikeUsage| {
            if usage.in_definition() == attribute_class.node_ref.as_link() {
                Some(
                    type_vars
                        .find(&usage.as_type_var_like(), self.defined_at)?
                        .into_generic_item(),
                )
            } else {
                None
            }
        };
        let Some(mut callable) = self.replace_type_var_likes_and_self(
            db,
            &mut |usage| {
                // The ? can happen for example if the return value is a Callable with its
                // own type vars.
                let result = usage.maybe_class_generic(db, &attribute_class)?;
                if !needs_additional_remap {
                    return Some(result);
                }
                Some(
                    result
                        .maybe_replace_type_var_likes(db, &mut &remap_usage)
                        .unwrap_or(result),
                )
            },
            &|| {
                Some(match &self_type_var_usage {
                    Some(u) => Type::TypeVar(u.clone()),
                    None => {
                        let t = as_self_type();
                        if !needs_additional_remap {
                            return Some(t);
                        }
                        t.maybe_replace_type_var_likes(db, &mut &remap_usage)
                            .unwrap_or(t)
                    }
                })
            },
        ) else {
            return self.clone();
        };
        callable.type_vars = type_vars;
        callable
    }

    pub fn set_all_types_to_any_for_no_type_check(&mut self, cause: AnyCause) {
        self.params = match &self.params {
            CallableParams::Simple(params) => CallableParams::Simple(
                params
                    .iter()
                    .map(|p| {
                        let mut p = p.clone();
                        match &mut p.type_ {
                            ParamType::PositionalOnly(t)
                            | ParamType::PositionalOrKeyword(t)
                            | ParamType::KeywordOnly(t) => *t = Type::Any(cause),
                            ParamType::Star(s) => {
                                *s = StarParamType::ArbitraryLen(Type::Any(cause))
                            }
                            ParamType::StarStar(s) => {
                                *s = StarStarParamType::ValueType(Type::Any(cause))
                            }
                        }
                        p
                    })
                    .collect(),
            ),
            CallableParams::Any(_) => CallableParams::Any(cause),
        };
        self.guard = None;
        self.return_type = Type::Any(cause)
    }

    pub fn remove_deprecated_reason(&self) -> Arc<CallableContent> {
        debug_assert!(self.deprecated_reason.is_some());
        let mut c = self.clone();
        c.deprecated_reason = None;
        Arc::new(c)
    }

    pub(crate) fn lookup<'a>(
        &self,
        i_s: &'a InferenceState,
        callable_type: &Type,
        name: &str,
        options: InstanceLookupOptions,
    ) -> LookupDetails<'a> {
        let fallback = || {
            i_s.db
                .python_state
                .function_class()
                .instance()
                .lookup(i_s, name, options)
        };
        match &self.kind {
            FunctionKind::Property {
                had_first_self_or_class_annotation,
                ..
            } => {
                let result = match name {
                    "setter" => {
                        let mut new = self.clone();
                        new.kind = FunctionKind::Property {
                            setter_type: Some(Arc::new(PropertySetter {
                                // TODO theoretically this should be populated by the callable
                                // that's going to be given
                                type_: PropertySetterType::OtherType(
                                    i_s.db.python_state.object_type(),
                                ),
                                deprecated_reason: None,
                            })),
                            had_first_self_or_class_annotation: *had_first_self_or_class_annotation,
                        };
                        Type::Callable(Arc::new(new))
                    }
                    // The type does not change at this point.
                    "deleter" | "getter" => callable_type.clone(),
                    // This is pretty rare and probably an error
                    _ => return fallback(),
                };
                // Return a new callable for "setter" (et. al) that returns the same property
                LookupDetails::new(
                    callable_type.clone(),
                    LookupResult::UnknownName(Inferred::from_type(Type::Callable(Arc::new(
                        CallableContent::new_simple(
                            Some(DbString::ArcStr(name.into())),
                            None,
                            // TODO this should be the setter origin of builtins.property not the
                            // callable with kind property we're working on
                            self.defined_at,
                            i_s.db.python_state.empty_type_var_likes.clone(),
                            CallableParams::Simple(
                                [CallableParam::new_anonymous(ParamType::PositionalOnly(
                                    i_s.db.python_state.object_type(),
                                ))]
                                .into(),
                            ),
                            result,
                        ),
                    )))),
                    AttributeKind::DefMethod { is_final: false },
                )
            }
            _ => fallback(),
        }
    }
}

type PrettyDefaultFormatter<'func> =
    Option<&'func dyn for<'db> Fn(&'db Database, /* name: */ &str) -> Option<&'db str>>;

#[derive(Default)]
pub(crate) struct PrettyCallableOptions<'func> {
    pub show_self_annotation: bool,
    pub avoid_classmethod_param: bool,
    pub try_to_format_default: PrettyDefaultFormatter<'func>,
}

pub(crate) enum WrongPositionalCount {
    TooMany,
    TooFew,
}

pub fn format_callable_params<'db: 'x, 'x, P: Param<'x>>(
    format_data: &FormatData<'db, '_, '_, '_>,
    avoid_self_annotation: bool,
    params: impl Iterator<Item = P>,
    show_additional_information: bool,
    try_to_format_default: PrettyDefaultFormatter,
) -> String {
    let db = format_data.db;
    let mut previous_kind = None;
    let mut had_kwargs_separator = false;
    let mut args = join_with_commas(params.enumerate().map(|(i, p)| {
        let specific = p.specific(db);
        let current_kind = p.kind(db);
        let mut stars = match current_kind {
            ParamKind::Star => "*",
            ParamKind::StarStar => "**",
            _ => "",
        };
        let annotation_str = match &specific {
            WrappedParamType::PositionalOnly(t)
            | WrappedParamType::PositionalOrKeyword(t)
            | WrappedParamType::KeywordOnly(t)
            | WrappedParamType::Star(WrappedStar::ArbitraryLen(t))
            | WrappedParamType::StarStar(WrappedStarStar::ValueType(t)) => {
                t.as_ref().map(|t| t.format(format_data))
            }
            WrappedParamType::Star(WrappedStar::ParamSpecArgs(u)) => {
                Some(format!("{}.args", u.param_spec.name(db)).into())
            }
            WrappedParamType::Star(WrappedStar::UnpackedTuple(tup)) => {
                Some(match format_tuple_unpack(tup, format_data) {
                    FormatTupleUnpackResult::FixedLen(s) => {
                        stars = "";
                        s.into_boxed_str()
                    }
                    FormatTupleUnpackResult::Other(s) => s.into_boxed_str(),
                })
            }
            WrappedParamType::StarStar(WrappedStarStar::UnpackTypedDict(td)) => {
                Some(format!("Unpack[{}]", td.format(format_data)).into())
            }
            WrappedParamType::StarStar(WrappedStarStar::ParamSpecKwargs(u)) => {
                Some(format!("{}.kwargs", u.param_spec.name(db)).into())
            }
        };
        let mut out = if i == 0 && avoid_self_annotation && stars.is_empty() {
            p.name(db).unwrap_or("self").to_owned()
        } else {
            if current_kind == ParamKind::PositionalOnly {
                annotation_str.unwrap_or_else(|| Box::from("Any")).into()
            } else if let Some(name) = p.name(db) {
                format!(
                    "{stars}{name}: {}",
                    annotation_str.as_deref().unwrap_or("Any")
                )
            } else {
                format!("{stars}{}", annotation_str.as_deref().unwrap_or("Any"))
            }
        };
        if matches!(&specific, WrappedParamType::KeywordOnly(_)) && !had_kwargs_separator {
            had_kwargs_separator = true;
            out = format!("*, {out}");
        }
        if previous_kind == Some(ParamKind::PositionalOnly)
            && current_kind != ParamKind::PositionalOnly
            && show_additional_information
        {
            out = format!("/, {out}")
        }
        had_kwargs_separator |= matches!(specific, WrappedParamType::Star(_));
        if p.has_default() {
            if let Some(try_to_format_default) = try_to_format_default
                && let Some(name) = p.name(db)
                && let Some(default) = try_to_format_default(db, name)
            {
                out += " = ";
                out += default;
            } else if show_additional_information {
                out += " = ...";
            } else {
                out += " =";
            }
        }
        previous_kind = Some(current_kind);
        out
    }));
    if previous_kind == Some(ParamKind::PositionalOnly) && show_additional_information {
        args += ", /";
    }
    args
}

pub fn format_params_as_param_spec(
    format_data: &FormatData,
    params: &[CallableParam],
) -> Option<Box<str>> {
    let mut params_iter = params.iter();
    let last = params_iter.next_back()?;
    let p = last.type_.maybe_param_spec()?;
    params_iter.next_back()?;
    Some(if params.len() == 2 {
        format_data.format_param_spec(p, ParamsStyle::CallableParams)
    } else {
        let name = format_data.format_param_spec(p, ParamsStyle::CallableParamsInner);
        let ps = join_with_commas(
            params_iter.map(|p| p.type_.expect_positional_type().format(format_data)),
        );
        if name.is_empty() {
            format!("[{ps}]").into()
        } else {
            format!("[{ps}, {name}]").into()
        }
    })
}

pub fn add_param_spec_to_params(params: &mut Vec<CallableParam>, p: ParamSpecUsage) {
    params.push(CallableParam::new_anonymous(ParamType::Star(
        StarParamType::ParamSpecArgs(p.clone()),
    )));
    params.push(CallableParam::new_anonymous(ParamType::StarStar(
        StarStarParamType::ParamSpecKwargs(p),
    )));
}

pub fn add_any_params_to_params(params: &mut Vec<CallableParam>) {
    params.push(CallableParam::new_anonymous(ParamType::Star(
        StarParamType::ArbitraryLen(Type::Any(AnyCause::Todo)),
    )));
    params.push(CallableParam::new_anonymous(ParamType::StarStar(
        StarStarParamType::ValueType(Type::Any(AnyCause::Todo)),
    )));
}

enum FormatTupleUnpackResult {
    FixedLen(String),
    Other(String),
}

fn format_tuple_unpack(tup: &Arc<Tuple>, format_data: &FormatData) -> FormatTupleUnpackResult {
    if let Some(matcher) = format_data.matcher {
        let tup_t = Type::Tuple(tup.clone());
        let replaced = matcher.replace_type_var_likes_for_unknown_type_vars(format_data.db, &tup_t);
        let Type::Tuple(tup) = replaced.as_ref() else {
            unreachable!()
        };
        format_tuple_unpack(tup, &format_data.remove_matcher())
    } else {
        FormatTupleUnpackResult::Other(match &tup.args {
            TupleArgs::WithUnpack(w) if w.before.is_empty() && w.after.is_empty() => w
                .unpack
                .format(format_data)
                .unwrap_or("Unpack[Never]".into())
                .into_string(),
            TupleArgs::WithUnpack(_) => format!("Unpack[{}]", tup.format(format_data)),
            TupleArgs::FixedLen(ts) => {
                return FormatTupleUnpackResult::FixedLen(join_with_commas(
                    ts.iter().map(|t| t.format(&format_data.remove_matcher())),
                ));
            }
            TupleArgs::ArbitraryLen(t) => t.format(format_data).into_string(),
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum PropertySetterType {
    SameTypeFromCachedProperty, // This happens when @functools.cached_property is used
    OtherType(Type),
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct PropertySetter {
    pub type_: PropertySetterType,
    pub deprecated_reason: Option<Arc<Box<str>>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) enum FunctionKind {
    Function {
        had_first_self_or_class_annotation: bool,
    },
    Property {
        had_first_self_or_class_annotation: bool,
        setter_type: Option<Arc<PropertySetter>>,
    },
    Classmethod {
        had_first_self_or_class_annotation: bool,
    },
    Staticmethod,
}

impl FunctionKind {
    pub fn is_same_base_kind(&self, other: &Self) -> bool {
        matches!(
            (self, other),
            (Self::Function { .. }, Self::Function { .. })
                | (Self::Property { .. }, Self::Property { .. })
                | (Self::Classmethod { .. }, Self::Classmethod { .. })
                | (Self::Staticmethod, Self::Staticmethod)
        )
    }

    pub fn had_first_self_or_class_annotation(&self) -> bool {
        match self {
            Self::Function {
                had_first_self_or_class_annotation,
            }
            | Self::Property {
                had_first_self_or_class_annotation,
                ..
            }
            | Self::Classmethod {
                had_first_self_or_class_annotation,
            } => *had_first_self_or_class_annotation,
            Self::Staticmethod => true,
        }
    }

    pub fn update_had_first_self_or_class_annotation(&mut self, new_value: bool) {
        match self {
            Self::Function {
                had_first_self_or_class_annotation,
            }
            | Self::Property {
                had_first_self_or_class_annotation,
                ..
            }
            | Self::Classmethod {
                had_first_self_or_class_annotation,
            } => *had_first_self_or_class_annotation = new_value,
            Self::Staticmethod => (),
        }
    }
}

#[derive(Debug, PartialEq, Eq, Hash)]
pub(crate) enum CallableLike {
    Callable(Arc<CallableContent>),
    Overload(FunctionOverload),
}

impl CallableLike {
    pub fn from_overload_funcs(funcs: Arc<[Arc<CallableContent>]>) -> Option<Self> {
        Some(match funcs.len() {
            0 => return None,
            1 => Self::Callable(funcs.iter().next().unwrap().clone()),
            _ => Self::Overload(FunctionOverload::new(funcs)),
        })
    }

    pub fn format(&self, format_data: &FormatData) -> String {
        match self {
            Self::Callable(c) => c.format(format_data),
            Self::Overload(overload) => format!(
                "Overload({})",
                join_with_commas(overload.iter_functions().map(|c| c.format(format_data)))
            ),
        }
    }

    pub fn is_typed(&self, skip_first_param: bool) -> bool {
        match self {
            Self::Callable(c) => c.is_typed(skip_first_param),
            Self::Overload(overload) => overload
                .iter_functions()
                .all(|c| c.is_typed(skip_first_param)),
        }
    }

    pub fn is_typed_and_annotated_result(&self, db: &Database) -> bool {
        match self {
            Self::Callable(c) => c.is_typed_and_annotated_result(db),
            Self::Overload(overload) => overload
                .iter_functions()
                .all(|c| c.is_typed_and_annotated_result(db)),
        }
    }

    pub fn had_first_self_or_class_annotation(&self) -> bool {
        match self {
            Self::Callable(c) => c.kind.had_first_self_or_class_annotation(),
            Self::Overload(o) => o.kind().had_first_self_or_class_annotation(),
        }
    }
}

impl From<CallableLike> for Type {
    fn from(callable: CallableLike) -> Self {
        match callable {
            CallableLike::Callable(c) => Type::Callable(c),
            CallableLike::Overload(o) => Type::FunctionOverload(o),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub(crate) struct FunctionOverload(Arc<[Arc<CallableContent>]>);

impl FunctionOverload {
    pub fn new(functions: Arc<[Arc<CallableContent>]>) -> Self {
        debug_assert!(!functions.is_empty());
        Self(functions)
    }

    pub fn kind(&self) -> &FunctionKind {
        &self.0[0].kind
    }

    pub fn is_abstract(&self) -> bool {
        self.0[0].is_abstract
    }

    pub fn iter_functions(&self) -> impl Iterator<Item = &Arc<CallableContent>> + Clone {
        self.0.iter()
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }
}
