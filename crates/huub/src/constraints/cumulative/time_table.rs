//! Time-table propagation for the `cumulative` constraint: building the
//! compulsory-part profile, the overload check, and the forward/backward
//! sweeps that tighten task start times, together with their explanations.
//! Methods extend [`CumulativePropagator`].
//!
//! Both sweeps move a task in steps the size of its duration lower bound
//! rather than straight to the final bound. Every step is then justified by a
//! single time point at which the task would overrun the profile, which is
//! what makes the point-wise explanations of Schutt et al. (2011) possible.

use std::{cmp, iter::once};

use itertools::Itertools;
use tracing::trace;

use crate::{
	actions::{
		DeferReasonActions, IntDecisionActions, IntInspectionActions, ReasonActions,
		ReasoningContext, ReasoningEngine,
	},
	constraints::{
		IntSolverActions,
		cumulative::{CumulativePropagationRule, CumulativePropagator},
	},
	solver::IntLitMeaning,
};

/// The kind of a deferred reason for a backward shift of a task.
const REASON_BACKWARD_SHIFT: u64 = 1;

/// The kind of a deferred reason for a forward shift of a task.
const REASON_FORWARD_SHIFT: u64 = 0;

/// The kind of a deferred reason for a limit on the usage of a task.
const REASON_LIMIT_USAGE: u64 = 3;

/// The kind of a deferred reason for an overload of the resource.
const REASON_OVERLOAD: u64 = 2;

impl<I1, I2, I3, I4> CumulativePropagator<I1, I2, I3, I4> {
	/// Build the time-table profile as a set of (time, height) rectangles to
	/// represent the compulsory parts of tasks. The compulsory part of a task
	/// is formed by the interval between its earliest start time and its latest
	/// completion time (i.e. the addition of its latest start time and its
	/// duration lower bound).
	/// The result is a tuple (bounds, heights), where bounds[i]..bounds[i+1]
	/// is the interval in which the cumulative compulsory part is heights[i].
	///
	/// When the profile is built, it checks if the cumulative compulsory part
	/// exceeds the capacity lower bound. If it does, it sets the lower bound
	/// of the capacity variable to the height of the profile at the time point.
	pub(super) fn build_profile_and_check_overload<E>(
		&mut self,
		ctx: &mut E::PropagationContext<'_>,
	) -> Result<bool, E::Conflict>
	where
		E: ReasoningEngine,
		I1: IntSolverActions<E>,
		I2: IntSolverActions<E>,
		I3: IntSolverActions<E>,
		I4: IntSolverActions<E>,
	{
		self.bounds.clear();
		self.heights.clear();
		let n = self.start_times.len();
		self.events.clear();
		let mut capacity_lb = self.capacity.min(ctx);
		// Collect all start and end events of compulsory tasks
		for i in 0..n {
			let lst = self.latest_start_time(ctx, i);
			let ect = self.earliest_completion_time(ctx, i);
			let min_usage = self.usages[i].min(ctx);
			if lst < ect {
				self.events.push((lst, min_usage));
				self.events.push((ect, -min_usage));
			}
		}
		// Sort events by time
		self.events.sort_unstable_by_key(|&(t, _)| t);

		if !self.events.is_empty() {
			trace!(
				target: "cumulative",
				events =? self.events,
				"events for compulsory parts from tasks"
			);
		}

		// Build bounds and heights from the events
		// Check if the resource usage exceeds the capacity lower bound
		let mut cur_height = 0;
		let mut last_time = None;
		for &(t, delta) in &self.events {
			if last_time != Some(t) {
				if let Some(lt) = last_time {
					self.bounds.push(lt);
					self.heights.push(cur_height);
				}
				if cur_height > capacity_lb {
					trace!(
						target: "cumulative",
						timepoint = t,
						capacity_lb, cur_height, "push capacity lower bound"
					);
					let mid_point = last_time.map_or(t, |lt| (lt + t) / 2);
					let deferred = Self::deferred_reason(REASON_OVERLOAD, 0, mid_point);
					self.capacity
						.tighten_min(ctx, cur_height, |ctx, reason| match deferred {
							Some(data) => reason.defer(data),
							None => {
								self.explain_overload_time_point(
									ctx, reason, cur_height, mid_point,
								);
							}
						})?;
					capacity_lb = cur_height;
				}
				last_time = Some(t);
			}
			cur_height += delta;
		}
		if let Some(lt) = last_time {
			self.bounds.push(lt);
			self.heights.push(cur_height);
		}

		if !self.bounds.is_empty() {
			trace!(
				target: "cumulative",
				bounds = ?self.bounds,
				heights = ?self.heights,
				capacity_ub =? self.capacity.max(ctx),
				"cumulative time table profile"
			);
		}
		Ok(self.bounds.is_empty())
	}

	/// A helper function to collect the compulsory tasks that cover a given
	/// amount of energy at a specific time point.
	fn collect_compulsory_tasks<Ctx>(
		&self,
		ctx: &mut Ctx,
		to_cover: i64,
		time_point: i64,
		skip_task: Option<usize>,
	) -> Vec<usize>
	where
		Ctx: ReasoningContext + ?Sized,
		I1: IntInspectionActions<Ctx>,
		I2: IntInspectionActions<Ctx>,
		I3: IntInspectionActions<Ctx>,
		I4: IntInspectionActions<Ctx>,
	{
		// No tasks needed to cover zero or negative energy
		if to_cover <= 0 {
			return Vec::new();
		}

		// Collect a sufficient set of tasks with compulsory parts at
		// `time_point` that cover `to_cover` energy
		let mut relevant_tasks = Vec::new();
		let mut collected_energy = 0;
		for i in 0..self.start_times.len() {
			if Some(i) == skip_task {
				continue; // Skip the task itself
			}
			if self.latest_start_time(ctx, i) <= time_point
				&& self.earliest_completion_time(ctx, i) > time_point
			{
				let usage_lb = self.usages[i].min(ctx);
				if usage_lb > 0 {
					relevant_tasks.push(i);
					collected_energy += usage_lb;
					if collected_energy >= to_cover {
						break;
					}
				}
			}
		}

		// Collect only the minimal set of tasks that cover `to_cover` energy
		let mut remaining_slack = collected_energy - to_cover;
		let mut minimal_relevant_tasks = Vec::new();
		for &i in relevant_tasks.iter() {
			let usage = self.usages[i].min(ctx);
			if remaining_slack > usage {
				remaining_slack -= usage;
				continue;
			} else {
				minimal_relevant_tasks.push(i);
			}
		}

		trace!(
			target: "cumulative",
			time_point,
			relevant_tasks = ?minimal_relevant_tasks.iter().map(|&i| (
				i,
				self.latest_start_time(ctx, i),
				self.earliest_completion_time(ctx, i),
				&self.durations[i]
			)).collect_vec(),
			"explain resource usage"
		);

		minimal_relevant_tasks
	}

	/// The sum of the usage lower bounds of the tasks, other than `skip_task`,
	/// that have a compulsory part at `time_point`.
	fn compulsory_usage<Ctx>(&self, ctx: &mut Ctx, time_point: i64, skip_task: Option<usize>) -> i64
	where
		Ctx: ReasoningContext + ?Sized,
		I1: IntInspectionActions<Ctx>,
		I2: IntInspectionActions<Ctx>,
		I3: IntInspectionActions<Ctx>,
	{
		let mut usage = 0;
		for i in 0..self.start_times.len() {
			if Some(i) != skip_task
				&& self.latest_start_time(ctx, i) <= time_point
				&& self.earliest_completion_time(ctx, i) > time_point
			{
				usage += self.usages[i].min(ctx);
			}
		}
		usage
	}

	/// Determine whether the reason of a time-table propagation is deferred
	/// until the reason is required, returning the data to defer it with.
	///
	/// A reason is deferred so that the literals that state that a task is
	/// active at a time point are only created for the propagations that take
	/// part in a conflict. The data packs the `kind` of the reason, the
	/// `task`, and the `time_point`, from which [`Self::explain_time_table`]
	/// rebuilds the reason. `None` is returned when these do not fit, in which
	/// case the reason must be given immediately.
	fn deferred_reason(kind: u64, task: usize, time_point: i64) -> Option<u64> {
		let task = u32::try_from(task).ok().filter(|&task| task < 1 << 30)?;
		let time_point = i32::try_from(time_point).ok()?;
		Some(kind << 62 | u64::from(task) << 32 | u64::from(time_point as u32))
	}

	/// Add to `reason` that task `i` is active at `time_point`: it starts no
	/// later than `time_point` and, given the lower bound of its duration, it
	/// cannot end before `time_point`.
	fn explain_active<Ctx, R>(&self, ctx: &mut Ctx, reason: &mut R, i: usize, time_point: i64)
	where
		Ctx: ReasoningContext + ?Sized,
		I1: IntDecisionActions<Ctx>,
		I2: IntInspectionActions<Ctx>,
		R: ReasonActions<Ctx::Atom>,
	{
		reason.push(self.start_times[i].lit(ctx, IntLitMeaning::Less(time_point + 1)));
		reason.push(self.start_times[i].lit(
			ctx,
			IntLitMeaning::GreaterEq(time_point + 1 - self.durations[i].min(ctx)),
		));
		reason.push(self.durations[i].min_lit(ctx));
	}

	/// Constructs a reason for limiting the usage of a task at a specific
	/// time point. The explanation includes:
	/// (1) relevant tasks (including the target task) that have compulsory
	/// parts at the given time point, which are used to cover the required
	/// resource usage, (2) and the resource capacity at its upper bound.
	fn explain_limit_usage<Ctx, R>(
		&self,
		ctx: &mut Ctx,
		reason: &mut R,
		task_no: usize,
		time_point: i64,
		to_cover: i64,
	) where
		Ctx: ReasoningContext + ?Sized,
		I1: IntDecisionActions<Ctx>,
		I2: IntDecisionActions<Ctx>,
		I3: IntDecisionActions<Ctx>,
		I4: IntDecisionActions<Ctx>,
		R: ReasonActions<Ctx::Atom>,
	{
		trace!(
			target: "cumulative",
			task_no,
			timepoint =? time_point,
			to_cover,
			"explain task usage limit"
		);
		let capacity_ub = self.capacity.max(ctx);
		let relevant_tasks =
			self.collect_compulsory_tasks(ctx, to_cover, time_point, Some(task_no));

		trace!(
			target: "cumulative",
			time_point,
			relevant_tasks = ?relevant_tasks.iter().map(|&i| (
				i,
				self.durations[i].min(ctx),
				self.usages[i].min(ctx),
				self.latest_start_time(ctx, i),
				self.earliest_completion_time(ctx, i),
			)).collect_vec(),
			capacity_ub,
			"explain task usage limit"
		);

		// Explanation: (1) relevant tasks (together with task `task_no`)
		// have the required compulsory part at time `time_point`
		for &i in relevant_tasks.iter().chain(once(&task_no)) {
			self.explain_active(ctx, reason, i, time_point);
			reason.push(self.usages[i].min_lit(ctx));
		}

		// Explanation: (2) the resource capacity is at a given level
		reason.push(self.capacity.max_lit(ctx));
	}

	/// Construct a reason for why the resource usage is over `to_cover` at a
	/// specific `time_point`. Refer to Schutt et al. (2011) for details on the
	/// explanation construction.
	fn explain_overload_time_point<Ctx, R>(
		&self,
		ctx: &mut Ctx,
		reason: &mut R,
		to_cover: i64,
		time_point: i64,
	) where
		Ctx: ReasoningContext + ?Sized,
		I1: IntDecisionActions<Ctx>,
		I2: IntDecisionActions<Ctx>,
		I3: IntDecisionActions<Ctx>,
		I4: IntDecisionActions<Ctx>,
		R: ReasonActions<Ctx::Atom>,
	{
		let relevant_tasks = self.collect_compulsory_tasks(ctx, to_cover, time_point, None);

		trace!(
			target: "cumulative",
			time_point,
			relevant_tasks = ?relevant_tasks.iter().map(|&i| (
				i,
				self.latest_start_time(ctx, i),
				self.earliest_completion_time(ctx, i),
				&self.durations[i]
			)).collect_vec(),
			"explain resource overload"
		);

		// Explanation: relevant tasks have the required compulsory part at
		// time `time_point`
		for &i in &relevant_tasks {
			self.explain_active(ctx, reason, i, time_point);
			reason.push(self.usages[i].min_lit(ctx));
		}
		reason.push(self.capacity.max_lit(ctx));
	}

	/// Construct a reason for the task sweeping explanation.
	/// Refer to Schutt et al. (2011) for details on the explanation
	/// construction.
	fn explain_sweeping_time<Ctx, R>(
		&self,
		ctx: &mut Ctx,
		reason: &mut R,
		task_no: usize,
		propagation_rule: CumulativePropagationRule,
		time_point: i64,
	) where
		Ctx: ReasoningContext + ?Sized,
		I1: IntDecisionActions<Ctx>,
		I2: IntDecisionActions<Ctx>,
		I3: IntDecisionActions<Ctx>,
		I4: IntDecisionActions<Ctx>,
		R: ReasonActions<Ctx::Atom>,
	{
		let capacity_ub = self.capacity.max(ctx);
		let min_usage = self.usages[task_no].min(ctx);
		let to_cover = capacity_ub - min_usage + 1;
		let relevant_tasks =
			self.collect_compulsory_tasks(ctx, to_cover, time_point, Some(task_no));

		trace!(
			target: "cumulative",
			time_point,
			relevant_tasks = ?relevant_tasks.iter().map(|&i| (
				i,
				self.durations[i].min(ctx),
				self.latest_start_time(ctx, i),
				self.earliest_completion_time(ctx, i),
			)).collect_vec(),
			rule =? propagation_rule,
			"explain task sweeping"
		);

		// Explanation: (1) relevant tasks have the required compulsory part
		// at time `time_point`
		for &i in &relevant_tasks {
			self.explain_active(ctx, reason, i, time_point);
			reason.push(self.usages[i].min_lit(ctx));
		}

		// Explanation: (2) the task itself is either left-conflict or
		// right-conflict with the time point, depending on the
		// propagation rule
		match propagation_rule {
			CumulativePropagationRule::ForwardShift => {
				reason.push(self.start_times[task_no].lit(
					ctx,
					IntLitMeaning::GreaterEq(time_point - self.durations[task_no].min(ctx) + 1),
				));
			}
			CumulativePropagationRule::BackwardShift => {
				reason
					.push(self.start_times[task_no].lit(ctx, IntLitMeaning::Less(time_point + 1)));
			}
		}
		reason.push(self.durations[task_no].min_lit(ctx));
		reason.push(self.usages[task_no].min_lit(ctx));

		// Explanation: (3) the resource capacity is at a given level
		reason.push(self.capacity.max_lit(ctx));
	}

	/// Rebuild the reason of a time-table propagation that was deferred with
	/// the given `data` (see [`Self::deferred_reason`]).
	///
	/// The amount of resource usage that the reason must account for is not
	/// part of the data. It is recomputed from the compulsory parts, which are
	/// the same as when the propagation was made.
	pub(super) fn explain_time_table<Ctx, R>(&self, ctx: &mut Ctx, data: u64, reason: &mut R)
	where
		Ctx: ReasoningContext + ?Sized,
		I1: IntDecisionActions<Ctx>,
		I2: IntDecisionActions<Ctx>,
		I3: IntDecisionActions<Ctx>,
		I4: IntDecisionActions<Ctx>,
		R: ReasonActions<Ctx::Atom>,
	{
		let task = ((data >> 32) & ((1 << 30) - 1)) as usize;
		let time_point = i64::from(data as u32 as i32);
		match data >> 62 {
			REASON_FORWARD_SHIFT => self.explain_sweeping_time(
				ctx,
				reason,
				task,
				CumulativePropagationRule::ForwardShift,
				time_point,
			),
			REASON_BACKWARD_SHIFT => self.explain_sweeping_time(
				ctx,
				reason,
				task,
				CumulativePropagationRule::BackwardShift,
				time_point,
			),
			REASON_OVERLOAD => {
				let to_cover = self.compulsory_usage(ctx, time_point, None);
				self.explain_overload_time_point(ctx, reason, to_cover, time_point);
			}
			REASON_LIMIT_USAGE => {
				let to_cover = self.compulsory_usage(ctx, time_point, Some(task));
				self.explain_limit_usage(ctx, reason, task, time_point, to_cover);
			}
			_ => unreachable!(),
		}
	}

	/// Propagates the upper bound of a task's resource usage to ensure that,
	/// together with the current resource profile, it does not exceed the
	/// resource capacity.
	///
	/// The room left for the task over its compulsory part is
	/// `capacity - max_usage + usage_lb`, where `max_usage` is the highest
	/// profile height there. The task's own usage lower bound is added back
	/// because the profile already counts it.
	pub(super) fn limit_usage<E>(
		&self,
		ctx: &mut E::PropagationContext<'_>,
		task: usize,
	) -> Result<(), E::Conflict>
	where
		E: ReasoningEngine,
		I1: IntSolverActions<E>,
		I2: IntSolverActions<E>,
		I3: IntSolverActions<E>,
		I4: IntSolverActions<E>,
	{
		let lst = self.latest_start_time(ctx, task);
		let ect = self.earliest_completion_time(ctx, task);
		let dur_lb = self.durations[task].min(ctx);
		let usage_lb = self.usages[task].min(ctx);
		debug_assert!(lst < ect, "Task must have compulsory part");

		if !(dur_lb > 0 && usage_lb > 0) {
			// If the task has no duration or usage, no need to sweep
			return Ok(());
		}

		// Find the maximum usage in the interval [lst, ect]
		// where the task has a compulsory part
		let max_period = self.max_period_within(lst, ect);
		if let Some(max_period) = max_period {
			let max_usage = self.heights[max_period];
			let limit = self.capacity.max(ctx) - max_usage + usage_lb;
			trace!(
				target: "cumulative",
				task,
				compulsory_part =? (lst, ect),
				max_period,
				max_usage,
				limit,
				"limit task usage"
			);
			let time_point = self.bounds[max_period];
			let deferred = Self::deferred_reason(REASON_LIMIT_USAGE, task, time_point);
			self.usages[task].tighten_max(ctx, limit, |ctx, reason| match deferred {
				Some(data) => reason.defer(data),
				None => {
					let to_cover = self.capacity.max(ctx) - limit;
					self.explain_limit_usage(ctx, reason, task, time_point, to_cover);
				}
			})?;
		}
		Ok(())
	}

	/// A helper function to find the index of the maximum usage in the
	/// time-table profile within a specified period [start, end].
	fn max_period_within(&self, start: i64, end: i64) -> Option<usize> {
		trace!(
			target: "cumulative",
			start,
			end,
			bounds = ?self.bounds,
			heights = ?self.heights,
			"find max usage period within compulsory part"
		);
		let begin = self.bounds.partition_point(|&b| b <= start);
		if begin >= self.bounds.len() {
			return None;
		}
		// Adjust begin to point to the interval containing `start`
		let begin = if begin == 0 { 0 } else { begin - 1 };
		let end = self.bounds[begin..].partition_point(|&b| b < end) + begin;
		(begin < end).then(|| begin + self.heights[begin..end].iter().position_max().unwrap())
	}

	/// Performs a backward sweep for a given task to propagate its latest
	/// completion time based on the current cumulative resource profile.
	///
	/// The task is pushed back past every profile interval that leaves less
	/// free than its usage lower bound, in the steps described in the module
	/// documentation. Returns whether a bound was updated.
	pub(super) fn sweep_backward<E>(
		&self,
		ctx: &mut E::PropagationContext<'_>,
		task: usize,
	) -> Result<bool, E::Conflict>
	where
		E: ReasoningEngine,
		I1: IntSolverActions<E>,
		I2: IntSolverActions<E>,
		I3: IntSolverActions<E>,
		I4: IntSolverActions<E>,
	{
		let est = self.earliest_start_time(ctx, task);
		let lst = self.latest_start_time(ctx, task);
		let ect = self.earliest_completion_time(ctx, task);
		let dur_lb = self.durations[task].min(ctx);
		let usage_lb = self.usages[task].min(ctx);

		if dur_lb <= 0 || usage_lb <= 0 {
			// If the task has no duration or usage, no need to sweep
			return Ok(false);
		}

		// Find the partition point where b < lst + dur
		let last = self.bounds.partition_point(|&b| b < lst + dur_lb);
		trace!(target: "cumulative", task, dur_lb, est, lst, usage_lb, "task sweep backward");
		let mut updated_lct = self.latest_completion_time(ctx, task);
		let max_capacity = self.capacity.max(ctx);
		let mut updated = false;
		for i in (1..last).rev() {
			let b_start = self.bounds[i - 1];
			let b_end = self.bounds[i];
			let height = self.heights[i - 1];
			assert!(b_start < b_end);

			// Stop when the task is not right-conflict with any interval
			// backward
			if b_end <= cmp::max(ect, updated_lct - dur_lb) {
				break;
			}
			// if `lct` can be push backward (to ≤ `b_end`) and the resource
			// usage is over the capacity
			if updated_lct > b_start && usage_lb + height > max_capacity {
				if updated_lct - dur_lb < ect && updated_lct - dur_lb <= b_start && ect >= b_end {
					// Skip if the task has a compulsory part in this interval
					// Resource overload is already checked in `check_overload`
					continue;
				}

				let expl_end = updated_lct;
				let remainder = (expl_end - b_start).rem_euclid(dur_lb);
				let expl_start = if remainder > 0 {
					b_start + remainder - dur_lb
				} else {
					b_start
				};
				// time points for latest completion time
				let time_points = (expl_start..=expl_end)
					.rev()
					.step_by(dur_lb as usize)
					.map(|t| cmp::max(b_start, t))
					.skip(1);
				trace!(
					target: "cumulative",
					updated_lct,
					b_start,
					remainder,
					time_points =? time_points.clone().collect_vec(),
					"propagate backward shifting"
				);

				for t in time_points {
					if t < updated_lct {
						// Set new upper bound for the task's start time
						let deferred = Self::deferred_reason(REASON_BACKWARD_SHIFT, task, t);
						self.start_times[task].tighten_max(ctx, t - dur_lb, |ctx, reason| {
							match deferred {
								Some(data) => reason.defer(data),
								None => self.explain_sweeping_time(
									ctx,
									reason,
									task,
									CumulativePropagationRule::BackwardShift,
									t,
								),
							}
						})?;
						updated_lct = t;
						updated = true;
					}
				}
			}
		}
		Ok(updated)
	}

	/// Performs a forward sweep for a given task to propagate its earliest
	/// start time based on the current cumulative resource profile. The mirror
	/// image of [`Self::sweep_backward`].
	pub(super) fn sweep_forward<E>(
		&self,
		ctx: &mut E::PropagationContext<'_>,
		task: usize,
	) -> Result<bool, E::Conflict>
	where
		E: ReasoningEngine,
		I1: IntSolverActions<E>,
		I2: IntSolverActions<E>,
		I3: IntSolverActions<E>,
		I4: IntSolverActions<E>,
	{
		let est = self.earliest_start_time(ctx, task);
		let lst = self.latest_start_time(ctx, task);
		let dur_lb = self.durations[task].min(ctx);
		let usage_lb = self.usages[task].min(ctx);

		if dur_lb <= 0 || usage_lb <= 0 {
			// If the task has no duration or usage, no need to sweep
			return Ok(false);
		}

		// Find the partition point where est > b
		let first = self.bounds.partition_point(|&b| b < est);
		trace!(target: "cumulative", task, dur_lb, est, lst, usage_lb, "task sweep forward");
		let mut updated_est = est;
		let max_capacity = self.capacity.max(ctx);
		let mut updated = false;
		for i in first..self.bounds.len() - 1 {
			let b_start = self.bounds[i];
			let b_end = self.bounds[i + 1];
			let height = self.heights[i];
			assert!(b_start < b_end);
			// Stop when the task is not left-conflict with any interval forward
			if b_start >= cmp::min(lst, updated_est + dur_lb) {
				break;
			}
			// if `est` can be push forward (to ≥ `b_end`) and the resource
			// usage is over the capacity
			if updated_est < b_end && usage_lb + height > max_capacity {
				if lst < updated_est + dur_lb && lst <= b_start && b_end <= updated_est + dur_lb {
					// Skip if the task has a compulsory part in this
					// Resource overload is already checked in `check_overload`
					continue;
				}

				let expl_start = updated_est;
				let remainder = (b_end - expl_start).rem_euclid(dur_lb);
				let expl_end = if remainder > 0 {
					b_end - remainder + dur_lb
				} else {
					b_end
				};
				// time points for earliest start time updates
				let time_points = (expl_start..=expl_end)
					.step_by(dur_lb as usize)
					.map(|t| cmp::min(b_end, t))
					.skip(1);
				trace!(
					target: "cumulative",
					updated_est,
					b_end,
					remainder,
					time_points =? time_points.clone().collect_vec(),
					"propagate forward shifting"
				);

				for t in time_points {
					if t > updated_est {
						// Set new lower bound for the task's start time
						let deferred = Self::deferred_reason(REASON_FORWARD_SHIFT, task, t - 1);
						self.start_times[task].tighten_min(
							ctx,
							t,
							|ctx, reason| match deferred {
								Some(data) => reason.defer(data),
								None => self.explain_sweeping_time(
									ctx,
									reason,
									task,
									CumulativePropagationRule::ForwardShift,
									t - 1,
								),
							},
						)?;
						updated_est = t;
						updated = true;
					}
				}
			}
		}
		Ok(updated)
	}
}

#[cfg(test)]
mod tests {
	use expect_test::expect;
	use itertools::Itertools;
	use pindakaas::solver::propagation::ClauseBuilder;
	use tracing_test::traced_test;

	use crate::{
		IntSet, IntVal,
		actions::{IntDecisionActions, IntPropagationActions},
		constraints::{NO_REASON, cumulative::CumulativePropagator},
		solver::{
			Decision, IntLitMeaning, LiteralStrategy, Solver, View, engine::EngineReason,
			solving_context::SolvingContext,
		},
	};

	/// Helper function to create a task with given start time, duration, and
	/// usage.
	fn create_task(
		slv: &mut Solver,
		start_time: impl Into<IntSet>,
		duration: impl Into<IntSet>,
		usage: impl Into<IntSet>,
	) -> (View<IntVal>, View<IntVal>, View<IntVal>) {
		let start = slv
			.new_int_decision(start_time)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let dur = slv
			.new_int_decision(duration)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let usage = slv
			.new_int_decision(usage)
			.order_literals(LiteralStrategy::Eager)
			.view();
		(start, dur, usage)
	}

	/// Like `test_cumulative_val_sat`, but with lazily created literals, so
	/// that the explanations have to create the literals they use.
	#[test]
	#[traced_test]
	fn test_cumulative_lazy_literals_sat() {
		let mut slv = Solver::default();
		let a = slv.new_int_decision(0..=4).view();
		let b = slv.new_int_decision(0..=4).view();
		let c = slv.new_int_decision(0..=4).view();

		let durations: Vec<View<IntVal>> = [2, 3, 1].into_iter().map_into().collect();
		CumulativePropagator::post(
			&mut slv,
			vec![a, b, c],
			durations.clone(),
			vec![1, 2, 3],
			3,
			false,
			false,
			false,
		);
		CumulativePropagator::post(
			&mut slv,
			vec![a, b, c],
			durations,
			vec![2, 2, 1],
			2,
			false,
			false,
			false,
		);

		slv.expect_solutions(
			&[a, b, c],
			expect![[r#"
    0, 3, 2
    0, 4, 2
    0, 4, 3
    1, 3, 0
    1, 4, 0
    1, 4, 3
    2, 4, 0
    2, 4, 1
    4, 0, 3
    4, 1, 0"#]],
		);
	}

	/// The reasons of time-table propagations are deferred, and are rebuilt
	/// from the time point when they are required.
	#[test]
	fn test_cumulative_lazy_reasons() {
		let mut slv: Solver = Solver::default();
		let a = slv.new_int_decision(0..=10).view();
		let b = slv.new_int_decision(0..=10).view();
		let c = slv.new_int_decision(1..=10).view();
		let durations: Vec<View<IntVal>> = [3, 3, 3].into_iter().map_into().collect();
		CumulativePropagator::post(
			&mut slv,
			vec![a, b, c],
			durations,
			vec![1, 1, 1],
			2,
			false,
			false,
			false,
		);
		// Give tasks A and B a compulsory part in [3, 5), which leaves no room
		// for task C.
		{
			let (mut actions, mut engine) = slv.as_parts_mut();
			let mut ctx = SolvingContext::new(&mut actions, &mut engine.state);
			for start in [a, b] {
				start.tighten_min(&mut ctx, 2, NO_REASON).unwrap();
				start.tighten_max(&mut ctx, 3, NO_REASON).unwrap();
			}
			ctx.state.propagation_queue.clear();
		}

		let (propagated, reasons) = {
			let (mut actions, mut engine) = slv.as_parts_mut();
			let engine = &mut *engine;
			let mut ctx = SolvingContext::new(&mut actions, &mut engine.state);
			ctx.run_next_propagator(&mut engine.propagators).unwrap();
			// The reasons are deferred, so the literals they use are only
			// created when the reasons are explained.
			let created = ctx.state.statistics.lazy_literals;
			let propagations: Vec<_> = ctx.state.propagation_queue.drain(..).collect();
			let mut reasons = Vec::new();
			for propagation in &propagations {
				let reason = propagation.reason.unwrap();
				assert!(matches!(reason, EngineReason::Lazy { .. }));
				let mut clause = Vec::new();
				reason.explain(
					&mut engine.propagators,
					&mut ctx,
					propagation.lit,
					ClauseBuilder::new(&mut clause),
				);
				// Drop the propagated literal, and turn the remainder of the
				// clause back into the reason.
				let reason: Vec<View<bool>> = clause[1..]
					.iter()
					.map(|&lit| Decision::<bool>(!lit).into())
					.collect();
				reasons.push(reason);
			}
			assert!(ctx.state.statistics.lazy_literals > created);
			let propagated: Vec<View<bool>> = propagations
				.iter()
				.map(|propagation| Decision::<bool>(propagation.lit).into())
				.collect();
			(propagated, reasons)
		};
		assert_eq!(
			propagated,
			vec![
				c.lit(&mut slv, IntLitMeaning::GreaterEq(4)),
				c.lit(&mut slv, IntLitMeaning::GreaterEq(5)),
			]
		);

		// Task C is pushed past time points 3 and 4, at which tasks A and B
		// are both active. The explanation creates the literals that state so.
		let mut active = |start: View<IntVal>, time_point: IntVal| {
			[
				start.lit(&mut slv, IntLitMeaning::Less(time_point + 1)),
				start.lit(&mut slv, IntLitMeaning::GreaterEq(time_point - 2)),
			]
		};
		let expected = [3, 4].map(|time_point| {
			let mut reason = Vec::new();
			reason.extend(active(a, time_point));
			reason.extend(active(b, time_point));
			reason
		});
		assert_eq!(reasons[0], expected[0]);
		// The second reason also requires that task C cannot end before time
		// point 4.
		let mut second = expected[1].clone();
		second.push(c.lit(&mut slv, IntLitMeaning::GreaterEq(2)));
		assert_eq!(reasons[1], second);
	}

	#[test]
	#[traced_test]
	fn test_cumulative_val_sat() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(0..=4)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(0..=4)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let c = slv
			.new_int_decision(0..=4)
			.order_literals(LiteralStrategy::Eager)
			.view();

		let durations: Vec<View<IntVal>> = [2, 3, 1].into_iter().map_into().collect();
		let resources_profile_1 = vec![1, 2, 3];
		let resources_profile_2 = vec![2, 2, 1];
		let capacity_1 = 3;
		let capacity_2 = 2;
		CumulativePropagator::post(
			&mut slv,
			vec![a, b, c],
			durations.clone(),
			resources_profile_1,
			capacity_1,
			false,
			false,
			false,
		);
		CumulativePropagator::post(
			&mut slv,
			vec![a, b, c],
			durations,
			resources_profile_2,
			capacity_2,
			false,
			false,
			false,
		);

		slv.expect_solutions(
			&[a, b, c],
			expect![[r#"
    0, 3, 2
    0, 4, 2
    0, 4, 3
    1, 3, 0
    1, 4, 0
    1, 4, 3
    2, 4, 0
    2, 4, 1
    4, 0, 3
    4, 1, 0"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_cumulative_val_unsat() {
		let mut slv = Solver::default();
		let a = slv
			.new_int_decision(0..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let b = slv
			.new_int_decision(0..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();
		let c = slv
			.new_int_decision(0..=3)
			.order_literals(LiteralStrategy::Eager)
			.view();

		let durations: Vec<View<IntVal>> = [2, 3, 2].into_iter().map_into().collect();
		let resources_profile_1: Vec<View<IntVal>> = [2, 2, 3].into_iter().map_into().collect();
		let resources_profile_2: Vec<View<IntVal>> = [2, 2, 2].into_iter().map_into().collect();
		let capacity = 3;

		CumulativePropagator::post(
			&mut slv,
			vec![a, b, c],
			durations.clone(),
			resources_profile_1,
			capacity,
			false,
			false,
			false,
		);
		CumulativePropagator::post(
			&mut slv,
			vec![a, b, c],
			durations,
			resources_profile_2,
			capacity,
			false,
			false,
			false,
		);

		slv.assert_unsatisfiable();
	}

	#[test]
	#[traced_test]
	fn test_cumulative_var_capacity_sat() {
		let mut slv = Solver::default();
		let start = vec![0, 3, 4, 6, 8, 8];
		let duration = vec![3, 2, 5, 2, 1, 4];
		let usage = vec![2, 3, 1, 4, 3, 2];
		let capacity = slv
			.new_int_decision(1..=6)
			.order_literals(LiteralStrategy::Eager)
			.view();
		CumulativePropagator::post(
			&mut slv, start, duration, usage, capacity, false, false, false,
		);

		slv.expect_solutions(&[capacity], expect![[r#"6"#]]);
	}

	#[test]
	#[traced_test]
	fn test_cumulative_var_capacity_unsat() {
		let mut slv = Solver::default();
		let start = vec![0, 3, 4, 6, 8, 8];
		let duration = vec![3, 2, 5, 2, 1, 4];
		let usage = vec![2, 3, 1, 4, 3, 2];
		let capacity = slv
			.new_int_decision(1..=4)
			.order_literals(LiteralStrategy::Eager)
			.view();
		CumulativePropagator::post(
			&mut slv, start, duration, usage, capacity, false, false, false,
		);

		slv.assert_unsatisfiable();
	}

	#[test]
	#[traced_test]
	fn test_cumulative_var_dur_sat() {
		let mut slv = Solver::default();
		let (s_a, d_a, u_a) = create_task(&mut slv, 0..=2, 1..=3, 2..=2);
		let (s_b, d_b, u_b) = create_task(&mut slv, 0..=2, 1..=3, 2..=2);
		let (s_c, d_c, u_c) = create_task(&mut slv, 0..=2, 1..=3, 2..=2);
		let capacity = 2;

		CumulativePropagator::post(
			&mut slv,
			vec![s_a, s_b, s_c],
			vec![d_a, d_b, d_c],
			vec![u_a, u_b, u_c],
			capacity,
			false,
			false,
			false,
		);

		slv.expect_solutions(
			&[s_a, s_b, s_c, d_a, d_b, d_c],
			expect![[r#"
    0, 1, 2, 1, 1, 1
    0, 1, 2, 1, 1, 2
    0, 1, 2, 1, 1, 3
    0, 2, 1, 1, 1, 1
    0, 2, 1, 1, 2, 1
    0, 2, 1, 1, 3, 1
    1, 0, 2, 1, 1, 1
    1, 0, 2, 1, 1, 2
    1, 0, 2, 1, 1, 3
    1, 2, 0, 1, 1, 1
    1, 2, 0, 1, 2, 1
    1, 2, 0, 1, 3, 1
    2, 0, 1, 1, 1, 1
    2, 0, 1, 2, 1, 1
    2, 0, 1, 3, 1, 1
    2, 1, 0, 1, 1, 1
    2, 1, 0, 2, 1, 1
    2, 1, 0, 3, 1, 1"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_cumulative_var_dur_unsat() {
		let mut slv = Solver::default();
		let (s_a, d_a, u_a) = create_task(&mut slv, 0..=2, 2..=3, 2..=2);
		let (s_b, d_b, u_b) = create_task(&mut slv, 0..=2, 2..=3, 2..=2);
		let (s_c, d_c, u_c) = create_task(&mut slv, 0..=2, 2..=3, 2..=2);
		let capacity = 2;

		CumulativePropagator::post(
			&mut slv,
			vec![s_a, s_b, s_c],
			vec![d_a, d_b, d_c],
			vec![u_a, u_b, u_c],
			capacity,
			false,
			false,
			false,
		);

		slv.assert_unsatisfiable();
	}

	#[test]
	#[traced_test]
	fn test_cumulative_var_usage_sat() {
		let mut slv = Solver::default();
		let (s_a, d_a, u_a) = create_task(&mut slv, 0..=2, 1..=1, 1..=2);
		let (s_b, d_b, u_b) = create_task(&mut slv, 0..=2, 3..=3, 2..=3);
		let (s_c, d_c, u_c) = create_task(&mut slv, 0..=2, 2..=2, 2..=3);
		let capacity = 3;

		CumulativePropagator::post(
			&mut slv,
			vec![s_a, s_b, s_c],
			vec![d_a, d_b, d_c],
			vec![u_a, u_b, u_c],
			capacity,
			false,
			false,
			false,
		);

		slv.expect_solutions(
			&[s_a, s_b, s_c, u_a, u_b, u_c],
			expect![[r#"
    0, 2, 0, 1, 2, 2
    0, 2, 0, 1, 3, 2
    1, 2, 0, 1, 2, 2
    1, 2, 0, 1, 3, 2
    2, 2, 0, 1, 2, 2
    2, 2, 0, 1, 2, 3"#]],
		);
	}

	#[test]
	#[traced_test]
	fn test_cumulative_var_usage_unsat() {
		let mut slv = Solver::default();
		let (s_a, d_a, u_a) = create_task(&mut slv, 0..=2, 2..=2, 1..=3);
		let (s_b, d_b, u_b) = create_task(&mut slv, 0..=2, 2..=2, 2..=3);
		let (s_c, d_c, u_c) = create_task(&mut slv, 0..=2, 2..=2, 2..=3);
		let capacity = 2;

		CumulativePropagator::post(
			&mut slv,
			vec![s_a, s_b, s_c],
			vec![d_a, d_b, d_c],
			vec![u_a, u_b, u_c],
			capacity,
			false,
			false,
			false,
		);

		slv.assert_unsatisfiable();
	}
}
