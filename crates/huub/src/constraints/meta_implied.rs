//! A meta propagator that enforces the half reification of the constraint
//! enforced by another propagator.
//!
//! [`Implied`] wraps a propagator `P` for a constraint `c`, and enforces `r ->
//! c` for a Boolean decision `r`:
//!
//! - If `r` is `true`, then `P` propagates as normal. Every change that `P`
//!   makes includes `r` in its reason.
//! - If `r` is `false`, then the constraint is trivially satisfied and nothing
//!   happens.
//! - If `r` is undecided, then `P` runs in "check" mode. If `P` raises a
//!   conflict, then `r` is set to `false`, with the conflict as its reason.
//!
//! The wrapped propagator is run against [`ImpliedEngine`], a reasoning engine
//! that shares its initialization, notification, and explanation contexts with
//! the engine `E` that runs [`Implied`]. Only its propagation context,
//! [`ImpliedContext`], differs: it forwards every change to the propagation
//! context of `E`, and adds `r` to the reasons in enforce mode. As a result,
//! any propagator that is generic over its reasoning engine can be wrapped
//! without any changes.
//!
//! # Check mode
//!
//! In check mode, the changes of the propagator are made speculatively (see
//! [`SpeculativeEngine`]). The propagator sees the effects of its own changes,
//! but other propagators and the SAT solver do not. After the propagator
//! returns, all speculative changes are undone.
//!
//! If the propagator raised a conflict, then the conflict is first resolved: in
//! reverse order, each speculatively propagated literal in the conflict is
//! replaced by its reason. A literal that was not propagated, but that is
//! implied by speculatively propagated literals (e.g., `x >= 2` after a
//! speculative `x >= 3`, or `x = 3` after a speculative `x >= 3` and `x <=
//! 3`), is first replaced by those literals. The result only contains literals
//! that held before the speculation, and it is the reason for `!r`.
//!
//! The literal required by the failed change does not always exist (e.g., an
//! order literal that has not yet been created). The conflict, therefore, uses
//! literals that already exist and that show that the failed change contradicts
//! the current state (e.g., `x <= 2` for a failed `x >= 4`).
//!
//! # Requirements on the wrapped propagator
//!
//! In check mode, the changes of the propagator never trigger the advisors of
//! any propagator, including its own. Changes to trailed state are undone, and
//! the propagator is advised of a backtrack if it asked to be (see
//! [`InitActions::advise_on_backtrack`]). As a result, a wrapped propagator
//! must not rely on untrailed state that records its own changes, unless it
//! resets that state when it is advised of a backtrack.
//!
//! A conflict in check mode is discarded, and `!r` is not propagated, if its
//! resolved reason does not hold after the speculative changes are undone.
//! This only happens if a reason of the propagator relies on more than the
//! literals it contains.
//!
//! [`InitActions::advise_on_backtrack`]: crate::actions::InitActions::advise_on_backtrack

use std::{fmt, marker::PhantomData, mem, ops::Not, ptr::NonNull};

use pindakaas::{Lit as RawLit, solver::propagation::ClauseBuilder};
use rustc_hash::FxHashSet;

use crate::{
	DeepClone, IntSet, IntVal,
	actions::{
		BoolInspectionActions, BoolPropagationActions, DecisionActions, DeferReasonActions,
		IntDecisionActions, IntEvent, IntInspectionActions, IntPropagationActions, PostingActions,
		PropagationActions, PropagationContext, ReasonActions, ReasoningContext, ReasoningEngine,
		Trailed, TrailingActions,
	},
	constraints::{BoolSolverActions, Propagator},
	helpers::bytes::Bytes,
	solver::{
		Decision, IntLitMeaning, View,
		engine::{Engine, EngineReason, EngineReasonSink, State},
		solving_context::SolvingContext,
		view::boolean::BoolView,
	},
};

/// A conflict raised by the wrapped propagator in check mode.
#[derive(Debug)]
struct CheckConflict<A> {
	/// The reason given by the propagator for the failed change.
	reason: ImpliedReasonSink<A>,
	/// The literal required by the failed change, given to
	/// [`Propagator::explain`] if the reason is deferred.
	head: A,
	/// Conditions that hold in the speculative state and that contradict the
	/// failed change, or `None` if no such conditions are known.
	failure: Option<Vec<A>>,
}

/// The state of an [`Engine`] when speculation began.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct EngineSpeculation {
	/// The decision level of the trail before speculation began.
	level: usize,
	/// The length of the propagation queue before speculation began.
	queue_len: usize,
}

/// A propagator that enforces the half reification of the constraint enforced
/// by the wrapped propagator.
///
/// See the [module documentation](self) for details.
#[derive(Clone, Debug, DeepClone)]
pub struct Implied<P, B> {
	/// The Boolean decision that implies the constraint.
	implication: B,
	/// The propagator enforcing the constraint when `implication` is `true`.
	propagator: P,
}

/// The propagation context given to a propagator wrapped by [`Implied`].
///
/// The context exclusively borrows the propagation context of `E`, with
/// lifetime `'l`, for the lifetime `'a`. The borrow is stored as a pointer,
/// because [`ImpliedEngine`] cannot declare that `E::PropagationContext<'l>`
/// outlives `'a`, as the generic associated type of [`ReasoningEngine`] does
/// not have this bound.
///
/// See the [module documentation](self) for details.
pub struct ImpliedContext<'a, 'l, E: ReasoningEngine + 'static> {
	/// The borrowed propagation context of `E`.
	///
	/// This pointer is created from a `&'a mut E::PropagationContext<'l>` in
	/// [`ImpliedContext::new`], and is never copied out of the context.
	inner: NonNull<E::PropagationContext<'l>>,
	/// Marker for the lifetime of the borrow of `inner`.
	borrow: PhantomData<&'a mut ()>,
	/// The Boolean decision that implies the constraint.
	implication: E::Atom,
	/// Whether changes are enforced or checked.
	mode: Mode<E::Atom>,
	/// Reusable storage for the collected reasons.
	buffer: Vec<E::Atom>,
}

/// The reasoning engine against which propagators wrapped by [`Implied`] are
/// run.
///
/// The lifetime `'l` is the lifetime of the propagation context of `E` that the
/// [`ImpliedContext`] borrows.
///
/// See the [module documentation](self) for details.
#[derive(Debug)]
pub struct ImpliedEngine<'l, E>(PhantomData<&'l E>);

/// The reason sink of an [`ImpliedContext`].
///
/// The reason is collected before it is written to the engine context, because
/// the reason closure is given the [`ImpliedContext`], which the engine context
/// cannot provide.
#[derive(Debug)]
pub struct ImpliedReasonSink<A> {
	/// The atoms of the reason.
	atoms: Vec<A>,
	/// The data given to [`DeferReasonActions::defer`], if the reason has been
	/// deferred.
	deferred: Option<u64>,
}

/// The mode in which an [`ImpliedContext`] runs the wrapped propagator.
#[derive(Debug)]
enum Mode<A> {
	/// The implication is `true`: changes are made, with the implication added
	/// to their reasons.
	Enforce,
	/// The implication is undecided: changes are made speculatively, and the
	/// first conflict is recorded.
	Check(Option<CheckConflict<A>>),
}

/// A reason collected by an [`ImpliedContext`], to be written to the reason
/// sink of the engine context.
struct Replay<'s, A> {
	/// The collected reason.
	reason: &'s ImpliedReasonSink<A>,
	/// The implication to add to a non-deferred reason, if any.
	implication: Option<A>,
}

/// A reasoning engine that can make changes speculatively, such that they can
/// be undone during propagation.
///
/// Changes made between [`Self::begin_speculation`] and
/// [`Self::end_speculation`] are made as usual, except that they are not
/// communicated to other propagators or to the SAT solver.
pub trait SpeculativeEngine: ReasoningEngine {
	/// The state recorded when speculation begins.
	type Speculation;

	/// Begin making changes speculatively.
	fn begin_speculation(ctx: &mut Self::PropagationContext<'_>) -> Self::Speculation;

	/// Undo all changes made since `speculation` began.
	///
	/// If the current propagator asked to be advised of backtracking, then
	/// `advise` is called after the changes are undone.
	fn end_speculation(
		ctx: &mut Self::PropagationContext<'_>,
		speculation: Self::Speculation,
		advise: impl FnOnce(&mut Self::NotificationContext<'_>),
	);

	/// Resolve a conflict that is found during `speculation` into conditions
	/// that held before `speculation` began.
	///
	/// The conflict is given by `conditions`, which hold in the current state,
	/// and, if the reason of the conflict was deferred, by the literal and data
	/// for which `explain` computes the remaining conditions.
	///
	/// Each speculatively propagated literal in the conflict is replaced by its
	/// reason. A deferred reason is computed by `explain`, which is called in
	/// the state just before the literal was propagated. A condition that was
	/// not propagated, but that is implied by speculatively propagated
	/// literals, is first replaced by those literals.
	///
	/// The resulting conditions might not hold after
	/// [`Self::end_speculation`] if the reasons are not sound.
	fn resolve_speculation(
		ctx: &mut Self::PropagationContext<'_>,
		speculation: &Self::Speculation,
		conditions: Vec<Self::Atom>,
		deferred: Option<(Self::Atom, u64)>,
		explain: impl FnMut(
			&mut Self::ExplanationContext<'_>,
			Self::Atom,
			u64,
			&mut Self::ReasonSink<'_>,
		),
	) -> Vec<Self::Atom>;
}

/// A literal propagated during speculation in [`Engine`], with its reason and
/// its meaning for an integer decision (if any).
type SpeculativeLit = (
	RawLit,
	Option<EngineReason>,
	Option<(Decision<IntVal>, IntLitMeaning)>,
);

/// Explain a deferred reason of the wrapped propagator.
fn explain_wrapped<'l, E, P>(
	propagator: &mut P,
	ctx: &mut E::ExplanationContext<'_>,
	lit: E::Atom,
	data: u64,
	reason: &mut E::ReasonSink<'_>,
) where
	E: ReasoningEngine + 'static,
	E::Atom: From<bool>,
	P: Propagator<ImpliedEngine<'l, E>>,
{
	Propagator::<ImpliedEngine<'l, E>>::explain(propagator, ctx, lit, data, reason);
}

/// Whether a literal with meaning `lhs` implies a literal with meaning `rhs`
/// (for the same integer decision).
fn implies(lhs: IntLitMeaning, rhs: IntLitMeaning) -> bool {
	use IntLitMeaning::*;

	match (lhs, rhs) {
		(Eq(i), Eq(j)) => i == j,
		(Eq(i), NotEq(j)) | (NotEq(i), NotEq(j)) => (i != j) == matches!(lhs, Eq(_)),
		(Eq(i), GreaterEq(j)) | (GreaterEq(i), GreaterEq(j)) => i >= j,
		(Eq(i), Less(j)) => i < j,
		(GreaterEq(i), NotEq(j)) => j < i,
		(Less(i), Less(j)) => i <= j,
		(Less(i), NotEq(j)) => j >= i,
		_ => false,
	}
}

/// Run the wrapped propagator in the given context.
fn propagate_wrapped<'a, 'l, E, P>(
	propagator: &mut P,
	ctx: &mut ImpliedContext<'a, 'l, E>,
) -> Result<(), E::Conflict>
where
	E: ReasoningEngine + 'static,
	E::Atom: From<bool>,
	P: Propagator<ImpliedEngine<'l, E>>,
{
	Propagator::<ImpliedEngine<'l, E>>::propagate(propagator, ctx)
}

/// Push (negated) literals to `causes` that show that `iv` satisfies `meaning`
/// in the state just before the speculatively propagated literal at index
/// `before`. Returns `false`, and leaves `causes` unchanged, if no such
/// literals are found.
///
/// The literals are found in the following order:
///
/// 1. A literal for `meaning` that was assigned before speculation began.
/// 2. The latest speculatively propagated literal (before index `before`) that
///    implies `meaning`.
/// 3. Resolution with the clauses that define `[x = v]` in terms of the order
///    literals `[x >= v]` and `[x < v + 1]`. The SAT solver uses these clauses
///    to propagate in normal search. The rules are as follows.
///    - `x = v` holds if `x >= v` and `x < v + 1` hold.
///    - `x < v` holds if `x != v` and `x < v + 1` hold.
///    - `x >= v` holds if `x != v - 1` and `x >= v - 1` hold.
fn resolve_meaning(
	state: &State,
	speculative: &[SpeculativeLit],
	speculative_lits: &FxHashSet<RawLit>,
	before: usize,
	iv: Decision<IntVal>,
	meaning: IntLitMeaning,
	causes: &mut Vec<RawLit>,
) -> bool {
	match state.int_vars[iv.idx()]
		.try_lit(meaning)
		.map(|(bv, _)| bv.0)
	{
		Some(BoolView::Const(b)) => return b,
		Some(BoolView::Lit(lit))
			if !speculative_lits.contains(&lit.0) && state.trail.sat_value(lit.0) == Some(true) =>
		{
			causes.push(!lit.0);
			return true;
		}
		_ => {}
	}
	if let Some(&(lit, _, _)) = speculative[..before]
		.iter()
		.rev()
		.find(|(_, _, m)| matches!(m, Some((jv, m)) if *jv == iv && implies(*m, meaning)))
	{
		causes.push(!lit);
		return true;
	}
	let (lhs, rhs) = match meaning {
		IntLitMeaning::Eq(v) => (IntLitMeaning::GreaterEq(v), IntLitMeaning::Less(v + 1)),
		// The `NotEq` condition is resolved first: it does not split further,
		// which ensures that the recursion terminates.
		IntLitMeaning::Less(v) => (IntLitMeaning::NotEq(v), IntLitMeaning::Less(v + 1)),
		IntLitMeaning::GreaterEq(v) => {
			(IntLitMeaning::NotEq(v - 1), IntLitMeaning::GreaterEq(v - 1))
		}
		IntLitMeaning::NotEq(_) => return false,
	};
	let len = causes.len();
	let resolve = |m, causes: &mut Vec<RawLit>| {
		resolve_meaning(state, speculative, speculative_lits, before, iv, m, causes)
	};
	if resolve(lhs, causes) && resolve(rhs, causes) {
		true
	} else {
		causes.truncate(len);
		false
	}
}

/// Find the literals that caused the condition of `clause_lit` (its negation)
/// to hold during speculation, and push them (negated) to `causes`.
///
/// A condition that is not assigned on the trail can still hold, because it is
/// implied by speculative changes to an integer decision (e.g., `x >= 2` after
/// a speculative `x >= 3`). During normal search, the SAT solver assigns such
/// literals, but it does not run during speculation. Such a condition is
/// replaced by speculatively propagated literals before index `before` that
/// imply it (see [`resolve_meaning`]). Any other condition, or a condition that
/// cannot be resolved, is pushed unchanged.
fn speculative_causes(
	state: &State,
	speculative: &[SpeculativeLit],
	speculative_lits: &FxHashSet<RawLit>,
	before: usize,
	clause_lit: RawLit,
	causes: &mut Vec<RawLit>,
) {
	let condition = !clause_lit;
	if state.trail.sat_value(condition).is_none()
		&& let Some((iv, meaning)) = state.get_int_lit_meaning(Decision(condition))
		&& resolve_meaning(
			state,
			speculative,
			speculative_lits,
			before,
			iv,
			meaning,
			causes,
		) {
		return;
	}
	causes.push(clause_lit);
}

impl<'a, 'l, E> BoolInspectionActions<ImpliedContext<'a, 'l, E>> for Decision<bool>
where
	E: ReasoningEngine + 'static,
	Self: BoolInspectionActions<E::PropagationContext<'l>>,
{
	fn val(&self, ctx: &ImpliedContext<'a, 'l, E>) -> Option<bool> {
		self.val(ctx.inner())
	}
}

impl<'a, 'l, E> BoolPropagationActions<ImpliedContext<'a, 'l, E>> for Decision<bool>
where
	E: ReasoningEngine<Atom = View<bool>> + 'static,
	Self: BoolPropagationActions<E::PropagationContext<'l>>,
{
	fn fix(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: bool,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = BoolInspectionActions::val(self, ctx.inner()) == Some(val);
		let lit = if val { *self } else { !*self };
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.fix(inner, val, |_, sink| replay.write(sink)),
			|_| (lit.into(), Some(vec![(!lit).into()])),
		)
	}
}

impl<'a, 'l, E> IntDecisionActions<ImpliedContext<'a, 'l, E>> for Decision<IntVal>
where
	E: ReasoningEngine + 'static,
	Self: IntDecisionActions<E::PropagationContext<'l>>,
{
	fn lit(&self, ctx: &mut ImpliedContext<'a, 'l, E>, meaning: IntLitMeaning) -> E::Atom {
		self.lit(ctx.inner_mut(), meaning)
	}
}

impl<'a, 'l, E> IntInspectionActions<ImpliedContext<'a, 'l, E>> for Decision<IntVal>
where
	E: ReasoningEngine + 'static,
	Self: IntInspectionActions<E::PropagationContext<'l>>,
{
	fn bounds(&self, ctx: &ImpliedContext<'a, 'l, E>) -> (IntVal, IntVal) {
		self.bounds(ctx.inner())
	}

	fn domain(&self, ctx: &ImpliedContext<'a, 'l, E>) -> IntSet {
		self.domain(ctx.inner())
	}

	fn in_domain(&self, ctx: &ImpliedContext<'a, 'l, E>, val: IntVal) -> bool {
		self.in_domain(ctx.inner(), val)
	}

	fn lit_meaning(&self, ctx: &ImpliedContext<'a, 'l, E>, lit: E::Atom) -> Option<IntLitMeaning> {
		self.lit_meaning(ctx.inner(), lit)
	}

	fn max(&self, ctx: &ImpliedContext<'a, 'l, E>) -> IntVal {
		self.max(ctx.inner())
	}

	fn max_lit(&self, ctx: &ImpliedContext<'a, 'l, E>) -> E::Atom {
		self.max_lit(ctx.inner())
	}

	fn min(&self, ctx: &ImpliedContext<'a, 'l, E>) -> IntVal {
		self.min(ctx.inner())
	}

	fn min_lit(&self, ctx: &ImpliedContext<'a, 'l, E>) -> E::Atom {
		self.min_lit(ctx.inner())
	}

	fn try_lit(&self, ctx: &ImpliedContext<'a, 'l, E>, meaning: IntLitMeaning) -> Option<E::Atom> {
		self.try_lit(ctx.inner(), meaning)
	}

	fn val(&self, ctx: &ImpliedContext<'a, 'l, E>) -> Option<IntVal> {
		self.val(ctx.inner())
	}
}

impl<'a, 'l, E> IntPropagationActions<ImpliedContext<'a, 'l, E>> for Decision<IntVal>
where
	E: ReasoningEngine<Atom = View<bool>> + 'static,
	Self: IntPropagationActions<E::PropagationContext<'l>>,
{
	fn fix(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: IntVal,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let (min, max) = IntInspectionActions::bounds(self, ctx.inner());
		ctx.apply(
			min == val && max == val,
			reason,
			|inner, replay| self.fix(inner, val, |_, sink| replay.write(sink)),
			|inner| {
				let head = self.lit(inner, IntLitMeaning::Eq(val));
				let (min, max) = IntInspectionActions::bounds(self, inner);
				let failure = if val > max {
					Some(vec![self.max_lit(inner)])
				} else if val < min {
					Some(vec![self.min_lit(inner)])
				} else {
					self.try_lit(inner, IntLitMeaning::NotEq(val))
						.map(|lit| vec![lit])
				};
				(head, failure)
			},
		)
	}

	fn remove_val(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: IntVal,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = !IntInspectionActions::in_domain(self, ctx.inner(), val);
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.remove_val(inner, val, |_, sink| replay.write(sink)),
			|inner| {
				let head = self.lit(inner, IntLitMeaning::NotEq(val));
				(head, Some(vec![self.min_lit(inner), self.max_lit(inner)]))
			},
		)
	}

	fn tighten_max(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: IntVal,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = val >= IntInspectionActions::max(self, ctx.inner());
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.tighten_max(inner, val, |_, sink| replay.write(sink)),
			|inner| {
				// A conflicting upper bound is less than the lower bound, so
				// adding one cannot overflow.
				let head = self.lit(inner, IntLitMeaning::Less(val + 1));
				(head, Some(vec![self.min_lit(inner)]))
			},
		)
	}

	fn tighten_min(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: IntVal,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = val <= IntInspectionActions::min(self, ctx.inner());
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.tighten_min(inner, val, |_, sink| replay.write(sink)),
			|inner| {
				let head = self.lit(inner, IntLitMeaning::GreaterEq(val));
				(head, Some(vec![self.max_lit(inner)]))
			},
		)
	}
}

impl SpeculativeEngine for Engine {
	type Speculation = EngineSpeculation;

	fn begin_speculation(ctx: &mut SolvingContext<'_>) -> EngineSpeculation {
		let speculation = EngineSpeculation {
			level: ctx.state.trail.decision_level() as usize,
			queue_len: ctx.state.propagation_queue.len(),
		};
		// The temporary decision level is only known to the trail, so that
		// backtracking does not affect the queues of the engine.
		ctx.state.trail.notify_new_decision_level();
		speculation
	}

	fn end_speculation(
		ctx: &mut SolvingContext<'_>,
		speculation: EngineSpeculation,
		advise: impl FnOnce(&mut State),
	) {
		// Speculative propagations are never communicated: removing them from
		// the propagation queue ensures that no advisor is notified.
		ctx.state.propagation_queue.truncate(speculation.queue_len);
		ctx.state.trail.notify_backtrack(speculation.level);
		if ctx.state.notify_of_backtrack.contains(&ctx.current_prop) {
			advise(ctx.state);
		}
	}

	fn resolve_speculation(
		ctx: &mut SolvingContext<'_>,
		speculation: &EngineSpeculation,
		conditions: Vec<View<bool>>,
		deferred: Option<(View<bool>, u64)>,
		mut explain: impl FnMut(&mut State, View<bool>, u64, &mut EngineReasonSink<'_>),
	) -> Vec<View<bool>> {
		// The speculatively propagated literals, with their integer meaning.
		let speculative: Vec<SpeculativeLit> = ctx
			.state
			.propagation_queue
			.iter()
			.skip(speculation.queue_len)
			.map(|p| {
				let meaning = ctx.state.get_int_lit_meaning(Decision(p.lit));
				(p.lit, p.reason, meaning)
			})
			.collect();

		// The conflict is collected as a clause of literals that are `false`.
		let mut clause: Vec<RawLit> = Vec::new();
		EngineReasonSink(ClauseBuilder::new(&mut clause)).extend(conditions);
		if let Some((head, data)) = deferred {
			explain(
				ctx.state,
				head,
				data,
				&mut EngineReasonSink(ClauseBuilder::new(&mut clause)),
			);
		}
		let speculative_lits: FxHashSet<RawLit> = speculative.iter().map(|&(l, _, _)| l).collect();
		let mut causes: Vec<RawLit> = Vec::new();
		for lit in clause {
			speculative_causes(
				ctx.state,
				&speculative,
				&speculative_lits,
				speculative.len(),
				lit,
				&mut causes,
			);
		}
		let mut pending: FxHashSet<RawLit> = causes.drain(..).collect();

		let mut reason: Vec<RawLit> = Vec::new();
		for (i, &(lit, lit_reason, _)) in speculative.iter().enumerate().rev() {
			if !pending.remove(&!lit) {
				continue;
			}
			reason.clear();
			match lit_reason {
				None => {}
				Some(EngineReason::Small { len, lits }) => {
					reason.extend(lits[..len as usize].iter().map(|l| l.unwrap()));
				}
				Some(EngineReason::Eager { begin, len }) => {
					let begin = begin as usize;
					reason.extend(&ctx.state.trail.reason_trail[begin..begin + len as usize]);
				}
				Some(EngineReason::Lazy { propagator, data }) => {
					debug_assert_eq!(propagator as usize, ctx.current_prop.index());
					ctx.state.trail.goto_assign_lit(lit);
					explain(
						ctx.state,
						Decision(lit).into(),
						data,
						&mut EngineReasonSink(ClauseBuilder::new(&mut reason)),
					);
				}
			}
			for &l in &reason {
				speculative_causes(
					ctx.state,
					&speculative,
					&speculative_lits,
					i,
					l,
					&mut causes,
				);
			}
			pending.extend(causes.drain(..));
		}
		// Restore the trail, which `goto_assign_lit` might have moved.
		ctx.state.trail.reset_to_trail_head();

		let mut pending: Vec<RawLit> = pending.into_iter().collect();
		pending.sort_unstable_by_key(|&lit| i32::from(lit));
		pending
			.into_iter()
			.map(|lit| !View::from(Decision(lit)))
			.collect()
	}
}

impl<P, B> Implied<P, B> {
	/// Create a new [`Implied`] propagator that enforces the constraint of
	/// `propagator` when `implication` is `true`.
	pub fn new(implication: B, propagator: P) -> Self {
		Self {
			implication,
			propagator,
		}
	}
}

impl<P> Implied<P, Decision<bool>> {
	/// Create a new [`Implied`] propagator and post it in the solver.
	///
	/// If `implication` is known to be `true`, then `propagator` is posted
	/// directly, and if it is known to be `false`, then nothing is posted.
	pub fn post<S>(solver: &mut S, implication: View<bool>, propagator: P)
	where
		S: PostingActions + ?Sized,
		P: DeepClone + Propagator<Engine> + for<'l> Propagator<ImpliedEngine<'l, Engine>>,
	{
		match implication.0 {
			BoolView::Lit(implication) => {
				let _ = solver.add_propagator(Box::new(Self::new(implication, propagator)));
			}
			BoolView::Const(true) => {
				let _ = solver.add_propagator(Box::new(propagator));
			}
			BoolView::Const(false) => {}
		}
	}
}

impl<B, E, P> Propagator<E> for Implied<P, B>
where
	B: BoolSolverActions<E> + Not<Output = B>,
	E: SpeculativeEngine + 'static,
	E::Atom: BoolSolverActions<E> + From<bool>,
	P: DeepClone + for<'l> Propagator<ImpliedEngine<'l, E>>,
{
	fn advise_of_backtrack(&mut self, ctx: &mut E::NotificationContext<'_>) {
		Propagator::<ImpliedEngine<'_, E>>::advise_of_backtrack(&mut self.propagator, ctx);
	}

	fn advise_of_bool_change(&mut self, ctx: &mut E::NotificationContext<'_>, data: u64) -> bool {
		Propagator::<ImpliedEngine<'_, E>>::advise_of_bool_change(&mut self.propagator, ctx, data)
	}

	fn advise_of_int_change(
		&mut self,
		ctx: &mut E::NotificationContext<'_>,
		data: u64,
		event: IntEvent,
	) -> bool {
		Propagator::<ImpliedEngine<'_, E>>::advise_of_int_change(
			&mut self.propagator,
			ctx,
			data,
			event,
		)
	}

	fn explain(
		&mut self,
		ctx: &mut E::ExplanationContext<'_>,
		lit: E::Atom,
		data: u64,
		reason: &mut E::ReasonSink<'_>,
	) {
		// Reasons are only deferred to this propagator in enforce mode, where
		// every reason must include the implication. Deferred reasons in check
		// mode are explained during propagation.
		explain_wrapped::<E, P>(&mut self.propagator, ctx, lit, data, reason);
		reason.push(self.implication.clone().into());
	}

	fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
		Propagator::<ImpliedEngine<'_, E>>::initialize(&mut self.propagator, ctx);
		self.implication.enqueue_when_fixed(ctx);
	}

	#[tracing::instrument(name = "implied", target = "solver", level = "trace", skip(self, ctx))]
	fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
		let mode = match self.implication.val(ctx) {
			Some(false) => return Ok(()),
			Some(true) => Mode::Enforce,
			None => Mode::Check(None),
		};
		let speculation = matches!(mode, Mode::Check(_)).then(|| E::begin_speculation(ctx));
		let implication: E::Atom = self.implication.clone().into();
		let mut implied_ctx = ImpliedContext::new(ctx, implication, mode);
		let result = propagate_wrapped(&mut self.propagator, &mut implied_ctx);
		let mode = implied_ctx.mode;
		let Some(speculation) = speculation else {
			return result;
		};
		let Mode::Check(conflict) = mode else {
			unreachable!("the mode of the implied context cannot change")
		};
		let conditions = conflict.and_then(|conflict| {
			let mut conditions = conflict.reason.atoms;
			conditions.extend(conflict.failure?);
			let deferred = conflict.reason.deferred.map(|data| (conflict.head, data));
			Some(E::resolve_speculation(
				ctx,
				&speculation,
				conditions,
				deferred,
				|ctx, lit, data, reason| {
					explain_wrapped::<E, P>(&mut self.propagator, ctx, lit, data, reason);
				},
			))
		});
		E::end_speculation(ctx, speculation, |ctx| {
			Propagator::<ImpliedEngine<'_, E>>::advise_of_backtrack(&mut self.propagator, ctx);
		});
		let Some(conditions) = conditions else {
			return Ok(());
		};
		// Conditions that do not hold can only result from reasons that rely on
		// more than the speculative changes record. Such a conflict cannot be
		// explained, and is discarded.
		if !conditions.iter().all(|c| c.val(ctx) == Some(true)) {
			tracing::debug!(
				target: "solver",
				?conditions,
				"discarded implied conflict with conditions that do not hold"
			);
			return Ok(());
		}
		(!self.implication.clone()).require(ctx, |_, reason| reason.extend(conditions))
	}

	fn update_initialization(&mut self, ctx: &mut E::InitializationContext<'_>) {
		Propagator::<ImpliedEngine<'_, E>>::update_initialization(&mut self.propagator, ctx);
	}
}

impl<'a, 'l, E> ImpliedContext<'a, 'l, E>
where
	E: ReasoningEngine + 'static,
{
	/// Apply a change requested by the wrapped propagator.
	///
	/// If the change is not `redundant`, then the reason is collected and the
	/// change is made by `make`, with the collected reason. If the change fails
	/// in check mode, then `failure` is used to record the conflict: it returns
	/// the literal required by the change, and conditions that contradict the
	/// change.
	fn apply(
		&mut self,
		redundant: bool,
		reason: impl FnOnce(&mut Self, &mut ImpliedReasonSink<E::Atom>),
		make: impl FnOnce(
			&mut E::PropagationContext<'l>,
			Replay<'_, E::Atom>,
		) -> Result<(), E::Conflict>,
		failure: impl FnOnce(&mut E::PropagationContext<'l>) -> (E::Atom, Option<Vec<E::Atom>>),
	) -> Result<(), E::Conflict> {
		if redundant {
			return Ok(());
		}
		let mut sink = ImpliedReasonSink {
			atoms: mem::take(&mut self.buffer),
			deferred: None,
		};
		reason(self, &mut sink);
		let implication = match self.mode {
			Mode::Enforce => Some(self.implication.clone()),
			Mode::Check(_) => None,
		};
		let result = make(
			self.inner_mut(),
			Replay {
				reason: &sink,
				implication,
			},
		);
		if result.is_err() && matches!(self.mode, Mode::Check(None)) {
			let (head, failure) = failure(self.inner_mut());
			self.mode = Mode::Check(Some(CheckConflict {
				reason: sink,
				head,
				failure,
			}));
		} else {
			self.buffer = sink.atoms;
			self.buffer.clear();
		}
		result
	}

	/// Access the borrowed propagation context of `E`.
	fn inner(&self) -> &E::PropagationContext<'l> {
		// SAFETY: `inner` was created from a `&'a mut` borrow in `Self::new`,
		// which is valid and exclusive for `'a`. `Self` cannot outlive `'a`,
		// and the returned borrow is bound to the borrow of `self`.
		unsafe { self.inner.as_ref() }
	}

	/// Mutably access the borrowed propagation context of `E`.
	fn inner_mut(&mut self) -> &mut E::PropagationContext<'l> {
		// SAFETY: See `Self::inner`. The returned borrow is bound to the
		// exclusive borrow of `self`.
		unsafe { self.inner.as_mut() }
	}

	/// Create a new context that borrows the propagation context of `E`.
	fn new(
		ctx: &'a mut E::PropagationContext<'l>,
		implication: E::Atom,
		mode: Mode<E::Atom>,
	) -> Self {
		Self {
			inner: NonNull::from(ctx),
			borrow: PhantomData,
			implication,
			mode,
			buffer: Vec::new(),
		}
	}
}

impl<E> DecisionActions for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
{
	fn num_conflicts(&self) -> u64 {
		self.inner().num_conflicts()
	}
}

impl<E> PropagationActions for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
	E::Atom: From<bool>,
{
	fn declare_conflict(
		&mut self,
		reason: impl FnOnce(&mut Self, &mut ImpliedReasonSink<E::Atom>),
	) -> E::Conflict {
		let result = self.apply(
			false,
			reason,
			|inner, replay| Err(inner.declare_conflict(|_, sink| replay.write(sink))),
			|_| (true.into(), Some(Vec::new())),
		);
		match result {
			Ok(()) => unreachable!("a declared conflict is never redundant"),
			Err(conflict) => conflict,
		}
	}
}

impl<E> PropagationContext for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
{
	type Conflict = E::Conflict;
	type ReasonSink<'b> = ImpliedReasonSink<E::Atom>;
}

impl<E> ReasoningContext for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
{
	type Atom = E::Atom;
}

impl<E> TrailingActions for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
{
	fn set_trailed<T: Bytes>(&mut self, i: Trailed<T>, v: T) -> T {
		self.inner_mut().set_trailed(i, v)
	}

	fn trailed<T: Bytes>(&self, i: Trailed<T>) -> T {
		self.inner().trailed(i)
	}
}

impl<E> fmt::Debug for ImpliedContext<'_, '_, E>
where
	E: ReasoningEngine + 'static,
	for<'b> E::PropagationContext<'b>: fmt::Debug,
{
	fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
		f.debug_struct("ImpliedContext")
			.field("inner", self.inner())
			.field("implication", &self.implication)
			.field("mode", &self.mode)
			.finish()
	}
}

impl<'l, E> ReasoningEngine for ImpliedEngine<'l, E>
where
	E: ReasoningEngine + 'static,
	E::Atom: From<bool>,
{
	type Atom = E::Atom;
	type Conflict = E::Conflict;
	type ExplanationContext<'a> = E::ExplanationContext<'a>;
	type InitializationContext<'a> = E::InitializationContext<'a>;
	type NotificationContext<'a> = E::NotificationContext<'a>;
	type PropagationContext<'a> = ImpliedContext<'a, 'l, E>;

	type ReasonSink<'a> = E::ReasonSink<'a>;
}

impl<A> DeferReasonActions<A> for ImpliedReasonSink<A> {
	fn defer(&mut self, data: u64) {
		self.deferred = Some(data);
	}
}

impl<A> Extend<A> for ImpliedReasonSink<A> {
	fn extend<T: IntoIterator<Item = A>>(&mut self, iter: T) {
		self.atoms.extend(iter);
	}
}

impl<A> ReasonActions<A> for ImpliedReasonSink<A> {
	fn push(&mut self, atom: A) {
		self.atoms.push(atom);
	}

	fn reserve(&mut self, additional: usize) {
		self.atoms.reserve(additional);
	}
}

impl<A: Clone> Replay<'_, A> {
	/// Write the collected reason to the reason sink of the engine context.
	fn write(self, sink: &mut impl DeferReasonActions<A>) {
		match self.reason.deferred {
			// `Implied::explain` adds the implication to a deferred reason.
			Some(data) => sink.defer(data),
			None => {
				sink.extend(self.reason.atoms.iter().cloned());
				if let Some(implication) = self.implication {
					sink.push(implication);
				}
			}
		}
	}
}

impl<'a, 'l, E> BoolPropagationActions<ImpliedContext<'a, 'l, E>> for View<bool>
where
	E: ReasoningEngine<Atom = View<bool>> + 'static,
	Self: BoolPropagationActions<E::PropagationContext<'l>>,
	Decision<bool>: BoolInspectionActions<E::PropagationContext<'l>>,
{
	fn fix(
		&self,
		ctx: &mut ImpliedContext<'a, 'l, E>,
		val: bool,
		reason: impl FnOnce(&mut ImpliedContext<'a, 'l, E>, &mut ImpliedReasonSink<View<bool>>),
	) -> Result<(), E::Conflict> {
		let redundant = BoolInspectionActions::val(self, ctx.inner()) == Some(val);
		let lit = if val { *self } else { !*self };
		ctx.apply(
			redundant,
			reason,
			|inner, replay| self.fix(inner, val, |_, sink| replay.write(sink)),
			|_| (lit, Some(vec![!lit])),
		)
	}
}

#[cfg(test)]
mod tests {
	use std::{cell::Cell, rc::Rc};

	use expect_test::expect;
	use pindakaas::Lit as RawLit;
	use rustc_hash::FxHashSet;
	use tracing_test::traced_test;

	use crate::{
		DeepClone, IntVal,
		actions::{
			DeferReasonActions, InitActions, IntDecisionActions, IntInspectionActions, IntPropCond,
			PostingActions, PropagationActions, ReasonActions, ReasoningEngine,
		},
		constraints::{
			IntSolverActions, NO_REASON, Propagator,
			int_abs::IntAbsBounds,
			int_linear::IntLinearLessEqBounds,
			meta_implied::{Implied, implies},
			reason_ty,
		},
		helpers::{overflow::OverflowImpossible, true_type::True},
		solver::{
			AnyView, Decision, IntLitMeaning, LiteralStrategy, Solver, Value, View,
			engine::EngineReason, queue::PriorityLevel, solving_context::SolvingContext,
			view::boolean::BoolView,
		},
	};

	/// A sound propagator for the conjunction of `z >= 1 -> x >= 3`, `x >= 2
	/// -> w >= 1`, `w >= 1 -> x >= 4`, and `w >= 1 -> y <= 0`. The reason of
	/// its change to `w` uses a literal that holds after its first change to
	/// `x`, but that is not the literal that the change propagated. Its second
	/// change to `x` also implies that literal.
	#[derive(Clone, Debug, DeepClone)]
	struct ChainOfChanges<I> {
		/// The decision variable that is changed by the conditions on `x`.
		w: I,
		/// The decision variable that is changed twice.
		x: I,
		/// The decision variable that conflicts once `w >= 1`.
		y: I,
		/// The decision variable that triggers the first change of `x`.
		z: I,
	}

	/// A propagator for `x <= 0` that counts the times it is advised of a
	/// backtrack.
	#[derive(Clone, Debug, DeepClone)]
	struct CountBacktracks<I> {
		/// The number of times the propagator was advised of a backtrack.
		count: Rc<Cell<usize>>,
		/// The decision variable that is tightened.
		x: I,
	}

	/// A sound propagator for `(z >= 1 -> x = 3) /\ (x = 3 -> y <= 0)` that
	/// fixes `x` by tightening its bounds to 3, or (if `remove`) to 2 and 4
	/// before it removes 2 and 4. Its conflict uses the literal `x = 3`, which
	/// is only implied by the changes together.
	#[derive(Clone, Debug, DeepClone)]
	struct EqFromBounds<I> {
		/// Whether the bounds of `x` are tightened to 2 and 4, and 2 and 4 are
		/// removed.
		remove: bool,
		/// The decision variable that is changed.
		x: I,
		/// The decision variable that conflicts once `x = 3`.
		y: I,
		/// The decision variable that triggers the change of `x`.
		z: I,
	}

	/// A sound propagator for `(z >= 1 -> x = 3) /\ (x >= 3 -> y <= 0)` (if
	/// `fix`), or `(z >= 1 -> x >= 3) /\ (x >= 2 -> y <= 0)`. Its conflict
	/// uses literals that hold after its change to `x`, but that are not the
	/// literal that the change propagated.
	#[derive(Clone, Debug, DeepClone)]
	struct ImpliedByOwnChange<I> {
		/// Whether `x` is fixed to 3, or its lower bound is tightened to 3.
		fix: bool,
		/// The decision variable that is changed.
		x: I,
		/// The decision variable that conflicts once `x` is changed.
		y: I,
		/// The decision variable that triggers the change of `x`.
		z: I,
	}

	/// A sound propagator for `(z >= 1 -> x >= 1) /\ (x >= 1 -> y <= 0)` that,
	/// after it has tightened `x` (with a deferred reason), relies on that
	/// change when it explains a conflict.
	#[derive(Clone, Debug, DeepClone)]
	struct RelyOnOwnChange<I> {
		/// The decision variable that is tightened.
		x: I,
		/// The decision variable that conflicts once `x >= 1`.
		y: I,
		/// The decision variable that triggers the tightening of `x`.
		z: I,
	}

	/// A propagator that enforces `x <= max` at the highest priority.
	#[derive(Clone, Debug, DeepClone)]
	struct TightenMax<I> {
		/// The decision variable whose upper bound is tightened.
		x: I,
		/// The upper bound enforced on `x`.
		max: IntVal,
	}

	/// Enumerate all solutions and check that each satisfies `r -> c`, where
	/// `c` is given by `pred`, and that their number is `expected`.
	fn assert_half_reified(
		slv: Solver,
		vars: &[View<IntVal>],
		r: View<bool>,
		pred: impl Fn(&[IntVal]) -> bool,
		expected: usize,
	) {
		let count = Cell::new(0);
		let mut all = vec![AnyView::from(r)];
		all.extend(vars.iter().map(|&v| AnyView::from(v)));
		slv.assert_all_solutions(&all, |sol| {
			count.set(count.get() + 1);
			let Value::Bool(r) = sol[0] else {
				unreachable!()
			};
			let vals: Vec<IntVal> = sol[1..]
				.iter()
				.map(|v| match v {
					Value::Int(i) => *i,
					Value::Bool(_) => unreachable!(),
				})
				.collect();
			!r || pred(&vals)
		});
		assert_eq!(count.get(), expected);
	}

	/// Check that a conflict that uses `x = 3`, after `x` is fixed by
	/// speculative changes that do not propagate `x = 3` directly, is resolved
	/// to propagate `!r`.
	fn check_eq_from_bounds(remove: bool) {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 5);
		let y = int_decision(&mut slv, 0, 2);
		let z = int_decision(&mut slv, 0, 2);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		Implied::post(&mut slv, r.into(), EqFromBounds { remove, x, y, z });
		let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let z_ge_1 = z.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let _ = slv.propagate_next().unwrap();
		let _ = slv.propagate_next().unwrap();

		// No single speculative change implies `x = 3`. It is resolved using
		// `x >= 3` and `x < 4`. If `remove`, then `x >= 3` is resolved using
		// `x != 2` and `x >= 2`, and `x < 4` using `x != 4` and `x < 5`.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated.len(), 1);
		assert_eq!(propagated[0].0, View::from(!r));
		let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
		assert_eq!(reason, FxHashSet::from_iter([y_ge_1, z_ge_1]));
		assert_eq!(x.bounds(&slv), (0, 5));
	}

	/// Check that a conflict that uses literals implied by speculative changes
	/// is resolved into literals that held before speculation.
	fn check_implied_by_own_change(fix: bool) {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 5);
		// Domains of size two would be represented by Boolean decisions.
		let y = int_decision(&mut slv, 0, 2);
		let z = int_decision(&mut slv, 0, 2);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		Implied::post(&mut slv, r.into(), ImpliedByOwnChange { fix, x, y, z });
		let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let z_ge_1 = z.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let _ = slv.propagate_next().unwrap();
		let _ = slv.propagate_next().unwrap();

		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated.len(), 1);
		assert_eq!(propagated[0].0, View::from(!r));
		let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
		assert_eq!(reason, FxHashSet::from_iter([y_ge_1, z_ge_1]));
	}

	/// Create a new integer decision with eager order literals.
	fn int_decision(slv: &mut Solver, min: IntVal, max: IntVal) -> View<IntVal> {
		int_decision_with(slv, min, max, LiteralStrategy::Eager)
	}

	/// Create a new integer decision with the given order literal strategy.
	fn int_decision_with(
		slv: &mut Solver,
		min: IntVal,
		max: IntVal,
		strategy: LiteralStrategy,
	) -> View<IntVal> {
		slv.new_int_decision(min..=max)
			.order_literals(strategy)
			.view()
	}

	/// Create a linear propagator enforcing `sum(terms) <= max`.
	fn linear_le(
		terms: Vec<View<IntVal>>,
		max: IntVal,
	) -> IntLinearLessEqBounds<OverflowImpossible, View<IntVal>> {
		IntLinearLessEqBounds {
			terms,
			max,
			reification: True,
		}
	}

	/// Run the next propagator at the root, and return the literals it
	/// propagated together with their (non-deferred) reasons.
	fn propagate_next_with_reasons(slv: &mut Solver) -> Vec<(View<bool>, Vec<View<bool>>)> {
		let (mut actions, mut engine) = slv.as_parts_mut();
		let engine = &mut *engine;
		SolvingContext::new(&mut actions, &mut engine.state)
			.run_next_propagator(&mut engine.propagators)
			.unwrap();
		let state = &mut engine.state;
		state
			.propagation_queue
			.drain(..)
			.map(|p| {
				// Reasons are stored as clauses, i.e., negated.
				let clause: Vec<RawLit> = match p.reason {
					None => Vec::new(),
					Some(EngineReason::Small { len, lits }) => {
						lits[..len as usize].iter().map(|l| l.unwrap()).collect()
					}
					Some(EngineReason::Eager { begin, len }) => {
						let begin = begin as usize;
						state.trail.reason_trail[begin..begin + len as usize].to_vec()
					}
					Some(EngineReason::Lazy { .. }) => panic!("unexpected deferred reason"),
				};
				let reason = clause
					.into_iter()
					.map(|l| !View::from(Decision(l)))
					.collect();
				(View::from(Decision(p.lit)), reason)
			})
			.collect()
	}

	#[test]
	#[traced_test]
	fn test_implied_abs_sat() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let a = int_decision(&mut slv, -2, 2);
		let b = int_decision(&mut slv, -2, 2);
		let BoolView::Lit(origin_positive) = a.lit(&mut slv, IntLitMeaning::GreaterEq(0)).0 else {
			unreachable!()
		};
		let abs = IntAbsBounds {
			origin: a,
			abs: b,
			origin_positive,
		};
		Implied::post(&mut slv, r.into(), abs);

		// 25 solutions with `r = false`, and 5 with `r = true`.
		assert_half_reified(slv, &[a, b], r.into(), |v| v[0].abs() == v[1], 30);
	}

	#[test]
	#[traced_test]
	fn test_implied_chain_sat() {
		for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
			let mut slv = Solver::default();
			let r = slv.new_bool_decision();
			let w = int_decision_with(&mut slv, 0, 2, strategy);
			let x = int_decision_with(&mut slv, 0, 5, strategy);
			let y = int_decision_with(&mut slv, 0, 2, strategy);
			let z = int_decision_with(&mut slv, 0, 2, strategy);
			Implied::post(&mut slv, r.into(), ChainOfChanges { w, x, y, z });

			// 162 solutions with `r = false`, and 18 with `r = true`.
			assert_half_reified(
				slv,
				&[w, x, y, z],
				r.into(),
				|v| {
					let [w, x, y, z] = [v[0], v[1], v[2], v[3]];
					(z < 1 || x >= 3) && (x < 2 || w >= 1) && (w < 1 || x >= 4) && (w < 1 || y <= 0)
				},
				180,
			);
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_check_advise_of_backtrack() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 2);
		let count = Rc::new(Cell::new(0));
		Implied::post(
			&mut slv,
			r.into(),
			CountBacktracks {
				count: Rc::clone(&count),
				x,
			},
		);

		// The speculative `x <= 0` is undone, and the propagator is advised.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated, Vec::new());
		assert_eq!(x.bounds(&slv), (0, 2));
		assert_eq!(count.get(), 1);
	}

	#[test]
	#[traced_test]
	fn test_implied_check_chain() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let w = int_decision(&mut slv, 0, 2);
		let x = int_decision(&mut slv, 0, 5);
		let y = int_decision(&mut slv, 0, 2);
		let z = int_decision(&mut slv, 0, 2);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		Implied::post(&mut slv, r.into(), ChainOfChanges { w, x, y, z });
		let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let z_ge_1 = z.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let _ = slv.propagate_next().unwrap();
		let _ = slv.propagate_next().unwrap();

		// The `x >= 2` in the reason for `w >= 1` is resolved using `x >= 3`,
		// the change made before `w >= 1`, and not `x >= 4`.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated.len(), 1);
		assert_eq!(propagated[0].0, View::from(!r));
		let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
		assert_eq!(reason, FxHashSet::from_iter([y_ge_1, z_ge_1]));
	}

	#[test]
	#[traced_test]
	fn test_implied_check_conflict() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 2, 3);
		let y = int_decision(&mut slv, 2, 3);
		Implied::post(&mut slv, r.into(), linear_le(vec![x, y], 3));

		// The linear propagator defers the reason for its conflict, which is
		// resolved eagerly to propagate `!r`. All conditions hold at the root,
		// so the reason is empty.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated, vec![(View::from(!r), Vec::new())]);
	}

	#[test]
	#[traced_test]
	fn test_implied_check_conflict_lazy() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = slv
			.new_int_decision(0..=5)
			.order_literals(LiteralStrategy::Lazy)
			.view();
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x, max: 2 }));
		Implied::post(&mut slv, r.into(), linear_le(vec![-x], -4));

		let propagated = slv.propagate_next().unwrap();
		assert_eq!(propagated, vec![x.lit(&mut slv, IntLitMeaning::Less(3))]);
		// The conflicting `x >= 4` has no literal yet, so the conflict must be
		// explained using `x <= 2` instead.
		let x_le_2 = x.lit(&mut slv, IntLitMeaning::Less(3));
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated, vec![(View::from(!r), vec![x_le_2])]);
	}

	#[test]
	#[traced_test]
	fn test_implied_check_eq_from_bounds() {
		check_eq_from_bounds(false);
	}

	#[test]
	#[traced_test]
	fn test_implied_check_eq_from_removal() {
		check_eq_from_bounds(true);
	}

	#[test]
	#[traced_test]
	fn test_implied_check_implied_by_fix() {
		check_implied_by_own_change(true);
	}

	#[test]
	#[traced_test]
	fn test_implied_check_implied_by_tighten() {
		check_implied_by_own_change(false);
	}

	#[test]
	#[traced_test]
	fn test_implied_check_resolve() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 1);
		let y = int_decision(&mut slv, 0, 1);
		let z = int_decision(&mut slv, 0, 1);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -y, max: -1 }));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		Implied::post(&mut slv, r.into(), RelyOnOwnChange { x, y, z });
		let y_ge_1 = y.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let z_ge_1 = z.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let _ = slv.propagate_next().unwrap();
		let _ = slv.propagate_next().unwrap();

		// The conflict uses the speculative `x >= 1`, which is replaced by its
		// (deferred) reason `z >= 1`.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated.len(), 1);
		assert_eq!(propagated[0].0, View::from(!r));
		let reason: FxHashSet<_> = propagated[0].1.iter().copied().collect();
		assert_eq!(reason, FxHashSet::from_iter([y_ge_1, z_ge_1]));
		assert_eq!(x.bounds(&slv), (0, 1));
	}

	#[test]
	#[traced_test]
	fn test_implied_check_undone() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 1);
		let y = int_decision(&mut slv, 0, 1);
		let z = int_decision(&mut slv, 0, 1);
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		Implied::post(&mut slv, r.into(), RelyOnOwnChange { x, y, z });
		let _ = slv.propagate_next().unwrap();

		// `x >= 1` and `y <= 0` are propagated speculatively, without a
		// conflict, so both are undone.
		let propagated = propagate_next_with_reasons(&mut slv);
		assert_eq!(propagated, Vec::new());
		assert_eq!(x.bounds(&slv), (0, 1));
		assert_eq!(y.bounds(&slv), (0, 1));
	}

	#[test]
	#[traced_test]
	fn test_implied_const() {
		let mut slv = Solver::default();
		let x = int_decision(&mut slv, 0, 2);
		let y = int_decision(&mut slv, 0, 2);
		Implied::post(&mut slv, true.into(), linear_le(vec![x, y], 2));
		Implied::post(&mut slv, false.into(), linear_le(vec![x, y], 0));

		slv.expect_solutions(
			&[x, y],
			expect![[r#"
    0, 0
    0, 1
    0, 2
    1, 0
    1, 1
    2, 0"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_implied_enforce_no_backtrack() {
		let mut slv = Solver::default();
		let x = int_decision(&mut slv, 0, 2);
		let z = int_decision(&mut slv, 0, 2);
		let r = z.lit(&mut slv, IntLitMeaning::GreaterEq(1));
		let _ = PostingActions::add_propagator(&mut slv, Box::new(TightenMax { x: -z, max: -1 }));
		let count = Rc::new(Cell::new(0));
		Implied::post(
			&mut slv,
			r,
			CountBacktracks {
				count: Rc::clone(&count),
				x,
			},
		);
		let _ = slv.propagate_next().unwrap();

		// In enforce mode, `x <= 0` is kept, and nothing is undone.
		let _ = slv.propagate_next().unwrap();
		assert_eq!(x.bounds(&slv), (0, 0));
		assert_eq!(count.get(), 0);
	}

	#[test]
	#[traced_test]
	fn test_implied_eq_from_bounds_sat() {
		for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
			for remove in [false, true] {
				let mut slv = Solver::default();
				let r = slv.new_bool_decision();
				let x = int_decision_with(&mut slv, 0, 5, strategy);
				let y = int_decision_with(&mut slv, 0, 2, strategy);
				let z = int_decision_with(&mut slv, 0, 2, strategy);
				Implied::post(&mut slv, r.into(), EqFromBounds { remove, x, y, z });

				// 54 solutions with `r = false`. With `r = true`, `z = 0` and
				// not both `x = 3` and `y >= 1` (16), or `z >= 1`, `x = 3`, and
				// `y = 0` (2).
				assert_half_reified(
					slv,
					&[x, y, z],
					r.into(),
					|v| (v[2] < 1 || v[0] == 3) && (v[0] != 3 || v[1] <= 0),
					72,
				);
			}
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_implied_by_own_change_sat() {
		for strategy in [LiteralStrategy::Eager, LiteralStrategy::Lazy] {
			for fix in [false, true] {
				let mut slv = Solver::default();
				let r = slv.new_bool_decision();
				let x = int_decision_with(&mut slv, 0, 5, strategy);
				let y = int_decision_with(&mut slv, 0, 2, strategy);
				let z = int_decision_with(&mut slv, 0, 2, strategy);
				Implied::post(&mut slv, r.into(), ImpliedByOwnChange { fix, x, y, z });

				// 54 solutions with `r = false`. With `r = true` and `z = 0`,
				// all 18 except those with `y >= 1` and `x >= 3` (6) or `x >=
				// 2` (8). With `r = true` and `z >= 1`, `y = 0` and `x = 3` (2)
				// or `x >= 3` (6).
				let threshold = if fix { 3 } else { 2 };
				assert_half_reified(
					slv,
					&[x, y, z],
					r.into(),
					|v| {
						(v[2] < 1 || if fix { v[0] == 3 } else { v[0] >= 3 })
							&& (v[0] < threshold || v[1] < 1)
					},
					if fix { 68 } else { 70 },
				);
			}
		}
	}

	#[test]
	#[traced_test]
	fn test_implied_linear_lazy_sat() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision_with(&mut slv, 0, 3, LiteralStrategy::Lazy);
		let y = int_decision_with(&mut slv, 0, 3, LiteralStrategy::Lazy);
		let z = int_decision_with(&mut slv, 0, 3, LiteralStrategy::Lazy);
		Implied::post(&mut slv, r.into(), linear_le(vec![x, y, z], 4));

		// 64 solutions with `r = false`, and 32 with `r = true`.
		assert_half_reified(
			slv,
			&[x, y, z],
			r.into(),
			|v| v.iter().sum::<IntVal>() <= 4,
			96,
		);
	}

	#[test]
	#[traced_test]
	fn test_implied_linear_sat() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 3);
		let y = int_decision(&mut slv, 0, 3);
		let z = int_decision(&mut slv, 0, 3);
		Implied::post(&mut slv, r.into(), linear_le(vec![x, y, z], 4));

		// 64 solutions with `r = false`, and 32 with `r = true`.
		assert_half_reified(
			slv,
			&[x, y, z],
			r.into(),
			|v| v.iter().sum::<IntVal>() <= 4,
			96,
		);
	}

	#[test]
	#[traced_test]
	fn test_implied_rely_on_own_change_lazy_sat() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision_with(&mut slv, 0, 2, LiteralStrategy::Lazy);
		let y = int_decision_with(&mut slv, 0, 2, LiteralStrategy::Lazy);
		let z = int_decision_with(&mut slv, 0, 2, LiteralStrategy::Lazy);
		Implied::post(&mut slv, r.into(), RelyOnOwnChange { x, y, z });

		// See `test_implied_rely_on_own_change_sat`.
		assert_half_reified(
			slv,
			&[x, y, z],
			r.into(),
			|v| (v[2] < 1 || v[0] >= 1) && (v[0] < 1 || v[1] <= 0),
			36,
		);
	}

	#[test]
	#[traced_test]
	fn test_implied_rely_on_own_change_sat() {
		let mut slv = Solver::default();
		let r = slv.new_bool_decision();
		let x = int_decision(&mut slv, 0, 2);
		let y = int_decision(&mut slv, 0, 2);
		let z = int_decision(&mut slv, 0, 2);
		Implied::post(&mut slv, r.into(), RelyOnOwnChange { x, y, z });

		// 27 solutions with `r = false`; with `r = true`, `z = 0` and `x = 0`
		// (3), `x >= 1` and `y = 0` (6).
		assert_half_reified(
			slv,
			&[x, y, z],
			r.into(),
			|v| (v[2] < 1 || v[0] >= 1) && (v[0] < 1 || v[1] <= 0),
			36,
		);
	}

	#[test]
	fn test_implies() {
		use IntLitMeaning::*;

		let meanings = |v| [Eq(v), NotEq(v), GreaterEq(v), Less(v)];
		let holds = |m: IntLitMeaning, x: IntVal| match m {
			Eq(v) => x == v,
			NotEq(v) => x != v,
			GreaterEq(v) => x >= v,
			Less(v) => x < v,
		};
		for i in 0..4 {
			for j in 0..4 {
				for lhs in meanings(i) {
					for rhs in meanings(j) {
						// Compare against implication over a range of values
						// that includes all relevant cases.
						let expected = (-2..6).all(|x| !holds(lhs, x) || holds(rhs, x));
						assert_eq!(implies(lhs, rhs), expected, "{lhs:?} -> {rhs:?}");
					}
				}
			}
		}
	}

	impl<E, I> Propagator<E> for ChainOfChanges<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.w.enqueue_when(ctx, IntPropCond::LowerBound);
			self.x.enqueue_when(ctx, IntPropCond::LowerBound);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 3, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
			}
			if self.x.min(ctx) >= 2 {
				self.w.tighten_min(ctx, 1, |ctx, reason| {
					reason.push(self.x.lit(ctx, IntLitMeaning::GreaterEq(2)));
				})?;
			}
			if self.w.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 4, |ctx, reason| {
					reason.push(self.w.min_lit(ctx));
				})?;
				self.y.tighten_max(ctx, 0, |ctx, reason| {
					reason.push(self.w.min_lit(ctx));
				})?;
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for CountBacktracks<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn advise_of_backtrack(&mut self, _: &mut E::NotificationContext<'_>) {
			self.count.set(self.count.get() + 1);
		}

		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.advise_on_backtrack();
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			self.x.tighten_max(ctx, 0, NO_REASON)
		}
	}

	impl<E, I> Propagator<E> for EqFromBounds<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.x.enqueue_when(ctx, IntPropCond::Domain);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				let (min, max) = if self.remove { (2, 4) } else { (3, 3) };
				self.x.tighten_min(ctx, min, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
				self.x.tighten_max(ctx, max, |ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				})?;
				if self.remove {
					for v in [2, 4] {
						self.x.remove_val(ctx, v, |ctx, reason| {
							reason.push(self.z.min_lit(ctx));
						})?;
					}
				}
			}
			// Without the SAT solver, the bounds of `x` stay 2 and 4 after 2
			// and 4 are removed.
			let (min, max) = self.x.bounds(ctx);
			let fixed = (min..=max).filter(|&v| self.x.in_domain(ctx, v)).eq([3]);
			if self.y.min(ctx) >= 1 && fixed {
				return Err(ctx.declare_conflict(|ctx, reason| {
					reason.push(self.y.min_lit(ctx));
					reason.push(self.x.lit(ctx, IntLitMeaning::Eq(3)));
				}));
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for ImpliedByOwnChange<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.x.enqueue_when(ctx, IntPropCond::Bounds);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				let reason = reason_ty::<E::PropagationContext<'_>, _>(|ctx, reason| {
					reason.push(self.z.min_lit(ctx));
				});
				if self.fix {
					self.x.fix(ctx, 3, reason)?;
				} else {
					self.x.tighten_min(ctx, 3, reason)?;
				}
			}
			// After a speculative `x = 3` (if `fix`) or `x >= 3`, the literal
			// `x >= 3` or `x >= 2` (respectively) was not propagated directly.
			let threshold = if self.fix { 3 } else { 2 };
			if self.y.min(ctx) >= 1 && self.x.min(ctx) >= threshold {
				return Err(ctx.declare_conflict(|ctx, reason| {
					reason.push(self.y.min_lit(ctx));
					reason.push(self.x.lit(ctx, IntLitMeaning::GreaterEq(threshold)));
				}));
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for RelyOnOwnChange<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn explain(
			&mut self,
			ctx: &mut E::ExplanationContext<'_>,
			_: E::Atom,
			_: u64,
			reason: &mut E::ReasonSink<'_>,
		) {
			// The engine explains in the state before `x >= 1` was propagated.
			assert_eq!(self.x.min(ctx), 0);
			reason.push(self.z.min_lit(ctx));
		}

		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Low);
			self.x.enqueue_when(ctx, IntPropCond::LowerBound);
			self.y.enqueue_when(ctx, IntPropCond::LowerBound);
			self.z.enqueue_when(ctx, IntPropCond::LowerBound);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			if self.z.min(ctx) >= 1 {
				self.x.tighten_min(ctx, 1, |_, reason| reason.defer(0))?;
				if self.y.min(ctx) >= 1 {
					// Sound only because `x >= 1` was propagated above.
					return Err(ctx.declare_conflict(|ctx, reason| {
						reason.push(self.y.min_lit(ctx));
						reason.push(self.x.min_lit(ctx));
					}));
				}
			}
			if self.x.min(ctx) >= 1 {
				self.y.tighten_max(ctx, 0, |ctx, reason| {
					reason.push(self.x.min_lit(ctx));
				})?;
			}
			Ok(())
		}
	}

	impl<E, I> Propagator<E> for TightenMax<I>
	where
		E: ReasoningEngine,
		I: IntSolverActions<E>,
	{
		fn initialize(&mut self, ctx: &mut E::InitializationContext<'_>) {
			ctx.enqueue_now(true);
			ctx.set_priority(PriorityLevel::Highest);
		}

		fn propagate(&mut self, ctx: &mut E::PropagationContext<'_>) -> Result<(), E::Conflict> {
			self.x.tighten_max(ctx, self.max, NO_REASON)
		}
	}
}
