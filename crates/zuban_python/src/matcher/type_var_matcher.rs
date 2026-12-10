use std::cell::Cell;

use super::bound::{Bound, BoundKind};
use crate::{
    match_::MismatchReason,
    matcher::bound::{BoundInfo, BoundOrigin},
    prelude::*,
    type_::GenericsList,
    utils::join_with_commas,
};

#[derive(Debug, Default, Clone)]
pub(super) struct CalculatingTypeArg {
    pub(super) type_: Bound,
    pub(super) unresolved_transitive_constraints: Vec<Bound>,
    pub(super) uninferrable: bool,
    pub(super) has_any_in_context: bool,
}

impl CalculatingTypeArg {
    pub fn calculated(&self) -> bool {
        !matches!(self.type_, Bound::Uncalculated { .. })
    }

    pub fn merge_full(&mut self, i_s: &InferenceState, other: Self) -> Match {
        self.merge(i_s, other.type_)
    }

    pub fn merge(&mut self, i_s: &InferenceState, other: Bound) -> Match {
        if self.type_ == other {
            return Match::new_true();
        }
        if let Bound::Uncalculated { fallback } = &self.type_ {
            if !matches!(&other, Bound::Uncalculated { .. }) || fallback.is_none() {
                let any = other.maybe_any();
                if matches!(any, Some(AnyCause::UnknownTypeParam)) {
                    return Match::True { with_any: true };
                }
                self.type_ = other;
                if any.is_some() {
                    return Match::True { with_any: true };
                }
            }
            return Match::new_true();
        }

        let (t, variance) = match other {
            Bound::Upper(t) => (t, Variance::Contravariant),
            Bound::Lower(t) => (t, Variance::Covariant),
            Bound::Invariant(t) => (t, Variance::Invariant),
            Bound::UpperAndLower(upper, lower) => {
                debug!("Trying to merge the upper bound first, because there's upper and lower");
                let _indent = debug_indent();
                let m = self.merge_or_mismatch(i_s, upper, Variance::Contravariant);
                return m & self.merge_or_mismatch(i_s, lower, Variance::Covariant);
            }
            Bound::Uncalculated { .. } => return Match::new_true(),
        };
        self.merge_or_mismatch(i_s, t, variance)
    }

    fn merge_or_mismatch(
        &mut self,
        i_s: &InferenceState,
        other: BoundInfo,
        variance: Variance,
    ) -> Match {
        // First check if the value is between the bounds.
        let matches = match &mut self.type_ {
            Bound::Invariant(t) => {
                let m = t.is_simple_same_type(i_s, &other);
                if m.bool() {
                    if self.has_any_in_context {
                        self.type_ = Bound::new(other, variance);
                        self.has_any_in_context = false;
                    }
                    return m; // In the false case we still have to check for the variance cases.
                }
                m
            }
            Bound::Upper(upper) => upper.is_simple_super_type_of(i_s, &other),
            Bound::Lower(lower) => lower.is_simple_sub_type_of(i_s, &other),
            Bound::UpperAndLower(upper, lower) => {
                upper.is_simple_super_type_of(i_s, &other)
                    & lower.is_simple_sub_type_of(i_s, &other)
            }
            Bound::Uncalculated { .. } => unreachable!(),
        };
        if matches.bool() {
            // If we are between the bounds we might need to update lower/upper bounds
            match variance {
                Variance::Invariant => self.type_ = Bound::Invariant(other),
                Variance::Covariant => self.update_lower_bound(i_s, other),
                Variance::Contravariant => self.update_upper_bound(other),
            }
            matches
        } else {
            // If we are not between the lower and upper bound, but the value is co or
            // contravariant, it can still be valid.
            let m = match variance {
                Variance::Invariant => matches,
                Variance::Covariant => match &mut self.type_ {
                    Bound::Lower(t) => {
                        if let Some(new) = t.common_base_type(i_s, &other, i_s.flags().use_joins) {
                            *t = new;
                            Match::new_true()
                        } else {
                            t.is_simple_super_type_of(i_s, &other)
                        }
                    }
                    Bound::Invariant(t) => t.is_simple_super_type_of(i_s, &other),
                    Bound::Upper(_) => matches,
                    Bound::UpperAndLower(upper, lower) => {
                        if let Some(new) = lower.common_base_type(i_s, &other, false)
                            && upper.is_simple_super_type_of(i_s, &new).bool()
                        {
                            *lower = new;
                            return Match::new_true();
                        }
                        matches
                    }
                    Bound::Uncalculated { .. } => unreachable!(),
                },
                Variance::Contravariant => match &mut self.type_ {
                    Bound::Upper(t) => {
                        if let Some(new) = t.common_sub_type(i_s, &other) {
                            *t = new;
                            Match::new_true()
                        } else {
                            t.is_simple_sub_type_of(i_s, &other)
                        }
                    }
                    Bound::Invariant(t) => t.is_simple_sub_type_of(i_s, &other),
                    Bound::UpperAndLower(upper, lower) => {
                        if let Some(new) = upper.common_sub_type(i_s, &other)
                            && lower.is_simple_sub_type_of(i_s, &new).bool()
                        {
                            *upper = new;
                            return Match::new_true();
                        }
                        matches
                    }
                    Bound::Lower(_) => matches,
                    Bound::Uncalculated { .. } => unreachable!(),
                },
            };
            if !m.bool() {
                let origin = match &self.type_ {
                    Bound::Invariant(b) | Bound::Upper(b) | Bound::Lower(b) => b.origin,
                    Bound::UpperAndLower(upper, lower) => {
                        // TODO Here we have two potential origins so we should pick one in a
                        // better way.
                        if upper.origin == lower.origin {
                            upper.origin
                        } else {
                            BoundOrigin::Inference
                        }
                    }
                    Bound::Uncalculated { .. } => unreachable!(),
                };
                if !matches!(origin, BoundOrigin::Context) {
                    self.uninferrable = true;
                }
            }
            m
        }
    }

    fn update_upper_bound(&mut self, upper: BoundInfo) {
        self.type_ = match &self.type_ {
            Bound::Upper(_) => Bound::Upper(upper),
            Bound::Lower(lower) => {
                if &upper == lower {
                    Bound::Invariant(upper)
                } else {
                    Bound::UpperAndLower(upper, lower.clone())
                }
            }
            Bound::UpperAndLower(_, lower) => {
                if &upper == lower {
                    Bound::Invariant(upper)
                } else {
                    Bound::UpperAndLower(upper, lower.clone())
                }
            }
            _ => unreachable!(),
        };
    }

    fn update_lower_bound(&mut self, i_s: &InferenceState, lower: BoundInfo) {
        let common = |b: &BoundInfo, lower: BoundInfo| {
            b.common_base_type(i_s, &lower, i_s.flags().use_joins)
                .unwrap_or_else(|| {
                    recoverable_error!(
                        "Why is there no common base type when matching happened before?"
                    );
                    lower
                })
        };
        self.type_ = match &self.type_ {
            Bound::Lower(old) => Bound::Lower(common(old, lower)),
            Bound::Upper(upper) => {
                if upper == &lower {
                    Bound::Invariant(lower)
                } else {
                    Bound::UpperAndLower(upper.clone(), lower)
                }
            }
            Bound::UpperAndLower(upper, old) => {
                let new_lower = common(old, lower);
                if upper == &new_lower {
                    Bound::Invariant(new_lower)
                } else {
                    Bound::UpperAndLower(upper.clone(), new_lower)
                }
            }
            _ => unreachable!(),
        };
    }

    fn merge_constraints<'x>(&mut self, i_s: &InferenceState, other: Bound) -> Match {
        let upgrade_type = Cell::new(false);
        let check_upper = |u1: &BoundInfo, u2| {
            let m = u1.is_simple_sub_type_of(i_s, u2);
            if !m.bool() && u2.is_simple_sub_type_of(i_s, u1).bool() {
                upgrade_type.set(true);
                Match::new_true()
            } else {
                m
            }
        };
        let check_lower = |l1: &BoundInfo, l2| {
            let m = l1.is_simple_super_type_of(i_s, l2);
            if !m.bool() && l2.is_simple_super_type_of(i_s, l1).bool() {
                upgrade_type.set(true);
                Match::new_true()
            } else {
                m
            }
        };
        let matches = match (&self.type_, &other) {
            (Bound::Invariant(_), _)
            | (_, Bound::Invariant(_))
            | (Bound::Lower(_), Bound::Upper(_))
            | (Bound::Upper(_), Bound::Lower(_)) => return self.merge(i_s, other),
            (Bound::Upper(u1), Bound::Upper(u2)) => check_upper(u1, u2),
            (Bound::Lower(l1), Bound::Lower(l2)) => check_lower(l1, l2),
            (Bound::UpperAndLower(u1, lower), Bound::Upper(u2)) => {
                let m = lower.is_simple_sub_type_of(i_s, &u2);
                if !m.bool() {
                    return m;
                }
                check_upper(u1, u2)
            }
            (Bound::UpperAndLower(upper, l1), Bound::Lower(l2)) => {
                let m = upper.is_simple_super_type_of(i_s, &l2);
                if !m.bool() {
                    return m;
                }
                check_lower(l1, l2)
            }
            (Bound::Uncalculated { .. }, _) => {
                self.type_ = other;
                return if self.type_.maybe_any().is_some() {
                    Match::True { with_any: true }
                } else {
                    Match::new_true()
                };
            }
            (_, Bound::UpperAndLower(_, _) | Bound::Uncalculated { .. }) => unreachable!(),
        };
        if upgrade_type.get() {
            self.type_ = other;
        }
        matches
    }

    pub fn into_generic_item(
        self,
        db: &Database,
        type_var_like: &TypeVarLike,
        avoid_implicit_literals: bool,
    ) -> Generic {
        if self.uninferrable {
            return type_var_like.as_any_generic_item();
        }
        self.type_
            .into_generic_item(db, avoid_implicit_literals, |fallback| {
                if let Some(fallback) = fallback {
                    Generic::TypeArg(fallback)
                } else {
                    type_var_like.as_never_generic_item(db)
                }
            })
    }

    pub fn maybe_calculated(&self) -> Option<&BoundInfo> {
        match &self.type_ {
            Bound::Uncalculated { .. } => None,
            Bound::Invariant(t)
            | Bound::Upper(t)
            // TODO we're not using the lower bound here
            | Bound::UpperAndLower(t, _)
            | Bound::Lower(t) => Some(t),
        }
    }
}

#[derive(Debug, Clone)]
pub(crate) struct TypeVarMatcher {
    pub(super) calculating_type_args: Vec<CalculatingTypeArg>,
    pub(super) type_var_likes: TypeVarLikes,
    pub(super) match_in_definition: PointLink,
}

impl TypeVarMatcher {
    pub fn new(match_in_definition: PointLink, type_var_likes: TypeVarLikes) -> Self {
        Self::new_internal(match_in_definition, type_var_likes)
    }

    fn new_internal(match_in_definition: PointLink, type_var_likes: TypeVarLikes) -> Self {
        // We could allocate on stack as described here:
        // https://stackoverflow.com/questions/27859822/is-it-possible-to-have-stack-allocated-arrays-with-the-size-determined-at-runtim
        let mut calculated_type_vars = vec![];
        calculated_type_vars.resize_with(type_var_likes.len(), Default::default);
        Self {
            calculating_type_args: calculated_type_vars,
            match_in_definition,
            type_var_likes,
        }
    }

    pub fn set_all_contained_type_vars_to_any(
        &mut self,
        search_type_vars: impl FnOnce(&mut dyn FnMut(TypeVarLikeUsage)),
        matcher_index: u32,
        cause: AnyCause,
    ) {
        search_type_vars(&mut |usage: TypeVarLikeUsage| {
            if usage.in_definition() == self.match_in_definition {
                let temporary_matcher_id = usage.temporary_matcher_id();
                if temporary_matcher_id == 0 || temporary_matcher_id == matcher_index {
                    let Some(current) =
                        self.calculating_type_args.get_mut(usage.index().as_usize())
                    else {
                        recoverable_error!(
                            "Wanted to set a TypeVar to Any that does not exist, matcher={matcher_index}"
                        );
                        return;
                    };
                    if current.calculated() {
                        if let Bound::Upper(upper) = &current.type_ {
                            // This is a bit of a special case, but happens typically when the
                            // context is provided like `x: int = type_var_return(<any>)`.
                            // If we do not add the lower bound, the calculation will return the
                            // upper bound instead of the correct Any lower bound.
                            current.type_ = Bound::UpperAndLower(
                                upper.clone(),
                                BoundKind::new_any(&usage.as_type_var_like(), cause).into(),
                            )
                        }
                    } else {
                        current.type_.set_to_any(&usage.as_type_var_like(), cause)
                    }
                }
            }
        });
    }

    pub fn match_or_add_type_var(
        &mut self,
        i_s: &InferenceState,
        type_var_usage: &TypeVarUsage,
        value_type: &Type,
        variance: Variance,
    ) -> Match {
        debug_assert_eq!(type_var_usage.in_definition, self.match_in_definition);
        debug!(
            "Try to add TypeVar #{}/{} for {:?}: {:?}",
            type_var_usage.temporary_matcher_id,
            type_var_usage.index.as_usize(),
            type_var_usage.type_var.format_short(i_s.db),
            value_type.format_short(i_s.db)
        );
        let indent = debug_indent();
        let Some(current) = self
            .calculating_type_args
            .get_mut(type_var_usage.index.as_usize())
        else {
            recoverable_error!(
                "Tried to access type arg {}, but there are only {}, for: {:?}",
                type_var_usage.index.as_usize(),
                self.calculating_type_args.len(),
                self.match_in_definition,
            );
            return Match::new_true();
        };
        // Before setting the type var, we need to check if the constraints match.
        let constraint_mismatch = |current: &mut CalculatingTypeArg| {
            if !current.calculated() {
                current.type_ = Bound::Uncalculated {
                    fallback: Some(value_type.clone()),
                };
            }
            Match::False {
                reason: MismatchReason::ConstraintMismatch {
                    expected: value_type.clone(),
                    type_var: type_var_usage.type_var.clone(),
                },
                similar: false,
            }
        };
        match type_var_usage.type_var.kind(i_s.db) {
            TypeVarKind::Unrestricted => (),
            TypeVarKind::Bound(bound) => {
                if !bound.is_simple_super_type_of(i_s, value_type).bool() {
                    debug!(
                        "Mismatched constraint {} :> {}",
                        bound.format_short(i_s.db),
                        value_type.format_short(i_s.db)
                    );
                    return constraint_mismatch(current);
                }
            }
            TypeVarKind::Constraints(constraints) => {
                match check_constraints(i_s, constraints, value_type, variance) {
                    Ok(bound) => {
                        let mut matches = current.merge_constraints(i_s, bound);
                        if let Match::False {
                            reason: reason @ MismatchReason::None,
                            ..
                        } = &mut matches
                        {
                            // This means that if the constraints are (x, y) and we set
                            *reason = MismatchReason::ConstraintAlreadySet;
                        }
                        return matches;
                    }
                    Err(()) => return constraint_mismatch(current),
                }
            }
        }
        let m = current.merge(
            i_s,
            Bound::new(BoundKind::TypeVar(value_type.clone()).into(), variance),
        );
        drop(indent);
        debug!(
            "TypeVars after changing {:?} (#{}/{}) are now: [{}]",
            type_var_usage.type_var.format_short(i_s.db),
            type_var_usage.temporary_matcher_id,
            type_var_usage.index.as_usize(),
            self.debug_format(i_s.db),
        );
        m
    }

    pub fn debug_format(&self, db: &Database) -> String {
        join_with_commas(
            self.calculating_type_args
                .iter()
                .map(|arg| arg.type_.debug_format(db)),
        )
    }

    pub fn into_generics_list(self, db: &Database, avoid_implicit_literals: bool) -> GenericsList {
        GenericsList::new_generics(
            self.calculating_type_args
                .into_iter()
                .zip(self.type_var_likes.iter())
                .map(|(c, type_var_like)| {
                    c.into_generic_item(db, type_var_like, avoid_implicit_literals)
                })
                .collect(),
        )
    }

    pub fn has_unresolved_transitive_constraints(&self) -> bool {
        self.calculating_type_args
            .iter()
            .any(|calculated| !calculated.unresolved_transitive_constraints.is_empty())
    }
}

fn check_constraints<'x>(
    i_s: &InferenceState,
    constraints: impl Iterator<Item = &'x Type> + Clone,
    value_type: &Type,
    variance: Variance,
) -> Result<Bound, ()> {
    if let Type::TypeVar(t2) = value_type
        && let TypeVarKind::Constraints(mut constraints2) = t2.type_var.kind(i_s.db)
    {
        if constraints2.all(|r2| {
            constraints
                .clone()
                .any(|r1| r1.is_simple_super_type_of(i_s, r2).bool())
        }) {
            return Ok(Bound::Invariant(
                BoundKind::TypeVar(value_type.clone()).into(),
            ));
        } else {
            return Err(());
        }
    }
    let mut matched_constraint: Option<&Type> = None;
    let value_type_has_any = value_type.has_any(i_s.db);
    for constraint in constraints {
        let m = constraint.simple_matches(i_s, value_type, variance);
        if m.bool() {
            if let Some(matched_constraint) = &mut matched_constraint {
                if value_type_has_any {
                    // This means that any is involved and multiple constraints
                    // are matching. Therefore just return Any.
                    return Ok(Bound::Invariant(
                        BoundKind::TypeVar(Type::Any(AnyCause::Todo)).into(),
                    ));
                } else {
                    let m = matched_constraint.simple_matches(i_s, constraint, variance);
                    if m.bool() {
                        *matched_constraint = constraint
                    }
                }
            } else {
                matched_constraint = Some(constraint);
            }
        }
    }
    if let Some(constraint) = matched_constraint {
        if value_type_has_any {
            return Ok(Bound::Invariant(
                BoundKind::TypeVar(constraint.clone()).into(),
            ));
        } else {
            return Ok(Bound::new(
                BoundKind::TypeVar(constraint.clone()).into(),
                variance,
            ));
        }
    }
    Err(())
}
