use crate::{
    DeterministicLimits, GroundAtom, QueryKey, ResourceKey, WorkCharges, WorkReceipt, WorkReceipts,
};
use denotate_ir::{ConstantId, SortId};
use std::{
    fmt,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};

/// Diagnostic context only. Counts describe the checked demand, including a
/// rejected addition, not the eventual size of a completed program. Unknown
/// solver counts are omitted. Deadline limits are milliseconds; no timings are
/// retained here or used in semantic equality.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct LimitDetails {
    pub subphase: Option<&'static str>,
    pub limit: Option<usize>,
    pub observed: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CheckError {
    Keys(denotate_ir::KeyError),
    Construction(denotate_ir::ConstructionError),
    /// Superseded work, not a resource limit or a semantic result.
    Cancelled,
    /// An explicit experiment stop at a completed admission round. Not cacheable.
    StoppedAfterRound {
        round: usize,
    },
    Deadline {
        phase: &'static str,
        details: LimitDetails,
    },
    InvalidRequest(&'static str),
    /// A selected restriction depends on a negative cycle before admission.
    InvalidAssumptionCone {
        relation: denotate_ir::RelationKey,
        cycles: Vec<crate::AssumptionCycle>,
    },
    /// Low-level property queries cannot report vacuous proofs. Request checking
    /// represents this as an inconsistent context with no obligation results.
    InconsistentAssumptions,
    EmptyInputUniverse,
    Receipts(crate::ReceiptError),
    InvalidDomain {
        sort: SortId,
        reason: &'static str,
    },
    ConstantOutsideDomain(ConstantId),
    InvalidObservation(GroundAtom),
    InvalidInputGroup(&'static str),
    UnknownAtom(GroundAtom),
    OutsideReplay(GroundAtom),
    ForeignCondition,
    LimitExceeded {
        phase: &'static str,
        resource: &'static str,
        details: LimitDetails,
    },
    Internal(&'static str),
}
impl CheckError {
    pub fn limit(
        phase: &'static str,
        resource: &'static str,
        limit: usize,
        observed: Option<usize>,
    ) -> Self {
        Self::LimitExceeded {
            phase,
            resource,
            details: LimitDetails {
                limit: Some(limit),
                observed,
                subphase: None,
            },
        }
    }
    pub fn deadline(phase: &'static str, timeout: Duration) -> Self {
        Self::Deadline {
            phase,
            details: LimitDetails {
                limit: timeout.as_millis().try_into().ok(),
                ..Default::default()
            },
        }
    }
    /// Keep an enclosing operation's established phase while preserving where
    /// within it the failure happened. This never changes the failure kind.
    pub(crate) fn in_phase(mut self, outer: &'static str, subphase: Option<&'static str>) -> Self {
        match &mut self {
            Self::LimitExceeded { phase, details, .. } | Self::Deadline { phase, details } => {
                details.subphase = subphase
                    .or(details.subphase)
                    .or_else(|| (*phase != outer).then_some(*phase));
                *phase = outer;
            }
            _ => {}
        }
        self
    }
}
impl fmt::Display for CheckError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Checker: {self:?}")
    }
}
impl std::error::Error for CheckError {}

pub(crate) type Result<T> = std::result::Result<T, CheckError>;

/// A work allowance shared by every budget whose limits carry it, clones
/// included: one question's searches draw on it together, where `max_work`
/// bounds each search alone. Counted, so the same input and options stop at
/// the same point on any machine.
#[derive(Debug, Clone)]
pub struct WorkPool(Arc<(std::sync::atomic::AtomicUsize, usize)>);
impl WorkPool {
    pub fn new(cap: usize) -> Self {
        Self(Arc::new((std::sync::atomic::AtomicUsize::new(0), cap)))
    }
    /// The work drawn so far, rejected draws included.
    pub fn used(&self) -> usize {
        self.0.0.load(Ordering::Relaxed)
    }
    pub fn cap(&self) -> usize {
        self.0.1
    }
    fn shares(&self, other: &WorkPool) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
    /// A rejected draw is still recorded (saturating), so once exhausted the
    /// pool stays exhausted.
    fn take(&self, amount: usize, phase: &'static str) -> Result<()> {
        let before = self
            .0
            .0
            .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |n| {
                Some(n.saturating_add(amount))
            })
            .unwrap_or_else(|n| n);
        let after = before.checked_add(amount);
        if after.is_none_or(|used| used > self.cap()) {
            return Err(CheckError::limit(phase, "work", self.cap(), after));
        }
        Ok(())
    }
}

/// One-way, per-run cancellation. Clones refer to the same request; a new run
/// gets a fresh token. Cancellation does not interrupt a BDD operation mid-call.
#[derive(Debug, Clone, Default)]
pub struct Cancellation(Arc<AtomicBool>);
impl Cancellation {
    pub fn cancel(&self) {
        self.0.store(true, Ordering::Relaxed);
    }
    pub fn check(&self) -> Result<()> {
        if self.0.load(Ordering::Relaxed) {
            Err(CheckError::Cancelled)
        } else {
            Ok(())
        }
    }
}

/// Per checker operation, including preparation, evaluation and Boolean queries.
/// Optional automatic runaway guards for time-boxed search. These floors are
/// operational only: child allocation may divide explicit caps, but must not
/// divide automatic guards below the cost of preparing a useful search. The
/// original absolute deadline remains authoritative. Structural caps are absent.
#[derive(Debug, Clone, Default)]
pub struct SearchGuards {
    pub work: Option<usize>,
    pub solves: Option<usize>,
    pub polls: Option<usize>,
    pub conflicts: Option<u64>,
    pub propagations: Option<u64>,
    pub worlds: Option<usize>,
}

/// Low-level operations return LimitExceeded; reporting APIs preserve completed
/// scopes and label unfinished work Inconclusive. Deadlines are checked
/// cooperatively between work items, not a promise of hard real-time preemption.
#[derive(Debug, Clone)]
pub struct Limits {
    /// Completion exploration: no implicit scheduling subdivisions. Off by default.
    /// Explicit resource caps and the shared invocation deadline still apply.
    pub completion_exploration: bool,
    /// Work for the exploration unsplit probe, including solver polls; zero skips it.
    pub completion_probe_work: usize,
    /// Forcing answers SAT from cached models (sampled tripwire); false keeps the
    /// cache in shadow mode, where every query is solved.
    pub completion_cache_enforce: bool,
    /// Trial every shortlisted split candidate instead of stopping at the first
    /// one that cuts a witness cycle in every child (comparison mode).
    pub completion_full_shortlist: bool,
    /// Retire each cube-lifting gate when its lift ends (opt-in, for corpus A/B):
    /// keeps solve assumptions from growing with cover rounds (the gate's clauses
    /// stay stored and counted), but changes the solver's search path.
    pub completion_retire_lift_gates: bool,
    /// Recheck every SAT model against the original rules, constants and
    /// input restrictions as a guard against encoder bugs. Validation consumes
    /// question work. Enabled by default in debug builds and on request in
    /// release (`--paranoid`).
    pub completion_paranoid: bool,
    /// Opt-in completion measurement, excluded from semantic/cache configuration.
    pub completion_sizes: Option<crate::CompletionSizes>,
    pub profile: crate::Profile,
    pub progress: crate::CheckingProgress,
    pub cancellation: Cancellation,
    pub max_atoms: usize,
    pub max_rules: usize,
    pub max_dependencies: usize,
    pub max_work: usize,
    /// A work allowance shared across searches (see `WorkPool`); `None`
    /// bounds each search by `max_work` alone.
    pub work_pool: Option<WorkPool>,
    pub timeout: Duration,
    /// Optional cooperative deadline shared across operations/queries. Operational
    /// only; never part of semantic identity. CLI SAT runs set it after loading.
    pub run_deadline: Option<Instant>,
    pub search_guards: Option<SearchGuards>,
    /// This verification's reservation from the invocation's aggregate optional
    /// pruning allowance. None uses one third of this invocation's timeout.
    pub pruning_allowance: Option<Duration>,
    pub max_bdd_variables: usize,
    pub max_bdd_nodes: usize,
    pub max_bdd_tasks: usize,
    /// Sum of BDD sizes retained in one query (or a whole property report in
    /// the historical low-level API). Symbolic evaluation is one shared query.
    /// Counts shared conditions conservatively, not exact heap usage.
    pub max_condition_nodes: usize,
    /// Optional input placement allowances; a cutoff falls back to key order.
    /// Entries bound peak retained metadata; work also consumes max_work.
    pub max_input_order_entries: usize,
    pub max_input_order_work: usize,
    /// Optional whole-component structural splitting. Exhausting these falls
    /// back to ordinary admission; global work and deadlines still apply.
    pub max_structural_split_depth: usize,
    pub max_structural_split_leaves: usize,
    pub max_structural_split_work: usize,
    pub max_structural_split_scoring_work: usize,
}
impl Limits {
    pub(crate) fn completion_share(&self, shares: usize) -> usize {
        if self.completion_exploration {
            1
        } else {
            shares.max(1)
        }
    }
    pub(crate) fn completion_slice(
        &self,
        remaining: Duration,
        shares: usize,
        cap: Duration,
    ) -> Duration {
        if self.completion_exploration {
            remaining
        } else {
            (remaining / shares.max(1).min(u32::MAX as usize) as u32).min(cap)
        }
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            completion_exploration: false,
            completion_probe_work: 256_000_000,
            completion_cache_enforce: true,
            completion_full_shortlist: false,
            completion_retire_lift_gates: false,
            completion_sizes: None,
            cancellation: Cancellation::default(),
            profile: Default::default(),
            progress: Default::default(),
            max_atoms: 100_000,
            max_rules: 200_000,
            max_dependencies: 1_000_000,
            max_work: 20_000_000,
            work_pool: None,
            completion_paranoid: cfg!(debug_assertions),
            timeout: Duration::from_secs(10),
            run_deadline: None,
            search_guards: None,
            pruning_allowance: None,
            max_bdd_variables: 10_000,
            max_bdd_nodes: 100_000,
            max_bdd_tasks: 100_000,
            max_condition_nodes: 1_000_000,
            max_input_order_entries: 1_000_000,
            max_input_order_work: 4_000_000,
            max_structural_split_depth: 32,
            max_structural_split_leaves: 64,
            max_structural_split_work: 100_000_000,
            max_structural_split_scoring_work: 1_000_000,
        }
    }
}

pub(crate) struct Budget<'a> {
    pub limits: &'a Limits,
    start: Instant,
    work: usize,
    charges: Option<WorkCharges>,
    preparation_work: Option<crate::completion_sizes::PreparationWorkMonitor>,
    query_work: Option<crate::completion_sizes::QueryWork>,
    structural_split_start: Option<usize>,
    charges_until_clock: usize,
    #[cfg(test)]
    clock: Option<TestClock>,
    #[cfg(any(test, feature = "test-support"))]
    pub profile: Option<PreparationProfile>,
}

// Bounds skipped polling opportunities, not time: one operation can be long.
const DEADLINE_POLL_CHARGES: usize = 256;

#[cfg(test)]
#[derive(Default)]
struct TestClock {
    elapsed: Duration,
    reads: std::cell::Cell<usize>,
    readings: Vec<Duration>,
}

/// Diagnostic-only counters. Timed public-path samples leave this disabled.
#[cfg(any(test, feature = "test-support"))]
#[derive(Debug)]
pub struct PreparationProfile {
    pub work: std::collections::BTreeMap<&'static str, usize>,
    pub calls: std::collections::BTreeMap<&'static str, usize>,
    pub segments_ns: std::collections::BTreeMap<&'static str, u128>,
    last: Instant,
}
impl<'a> Budget<'a> {
    pub fn new(limits: &'a Limits) -> Self {
        Self {
            limits,
            start: Instant::now(),
            work: 0,
            charges: None,
            preparation_work: None,
            query_work: None,
            structural_split_start: None,
            charges_until_clock: 0,
            #[cfg(test)]
            clock: None,
            #[cfg(any(test, feature = "test-support"))]
            profile: None,
        }
    }
    /// Detailed phase accounting only for the completion preparation budget.
    /// The monitor publishes on drop, including every early return.
    pub(crate) fn completion_preparation(limits: &'a Limits) -> Self {
        let mut budget = Self::new(limits);
        budget.preparation_work = limits
            .completion_sizes
            .clone()
            .map(crate::completion_sizes::PreparationWorkMonitor::new);
        budget
    }
    pub(crate) fn completion_stage(&mut self, stage: &'static str) {
        if let Some(monitor) = &mut self.preparation_work {
            monitor.stage(stage);
        }
    }
    pub(crate) fn completion_rule<T>(
        &mut self,
        rule: denotate_ir::RuleId,
        run: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let start = self
            .preparation_work
            .as_ref()
            .map(|m| (m.join_work, m.data.last_stage));
        let result = run(self);
        if let (Some((start, stage)), Some(m)) = (start, &mut self.preparation_work) {
            let entry = m.data.join_rules.entry((rule, stage)).or_default();
            entry.work += m.join_work - start;
            entry.calls += 1;
        }
        result
    }
    pub fn tracked(limits: &'a Limits) -> Self {
        let mut budget = Self::new(limits);
        budget.charges = Some(WorkCharges::default());
        budget
    }
    pub(crate) fn snapshot(&self) -> WorkCharges {
        self.charges.clone().expect("tracked budget")
    }
    pub(crate) fn resume(limits: &'a Limits, charges: WorkCharges) -> Self {
        Self {
            work: charges.work,
            charges: Some(charges),
            ..Self::tracked(limits)
        }
    }
    pub fn observe(&mut self, phase: &str, resource: &str, count: usize) {
        if let Some(charges) = &mut self.charges {
            let peak = charges
                .resource_peaks
                .entry(ResourceKey {
                    phase: phase.into(),
                    resource: resource.into(),
                })
                .or_default();
            *peak = (*peak).max(count);
        }
    }
    pub fn failure(&mut self, error: &CheckError) {
        self.limits.progress.failure(error);
        self.record_failure(error);
    }
    /// Admission emits its own recoverable-skip event, not a stopped query.
    pub(crate) fn record_failure(&mut self, error: &CheckError) {
        if let (
            Some(charges),
            CheckError::LimitExceeded {
                phase, resource, ..
            },
        ) = (&mut self.charges, error)
        {
            charges.exhausted.insert(ResourceKey {
                phase: (*phase).into(),
                resource: (*resource).into(),
            });
        }
    }
    pub fn record(
        &mut self,
        receipts: &mut WorkReceipts,
        key: QueryKey,
        dependencies: impl IntoIterator<Item = QueryKey>,
    ) -> Result<()> {
        #[cfg(any(test, feature = "test-support"))]
        crate::accounting::test_trace(&key);
        let own = self
            .charges
            .take()
            .ok_or(CheckError::Internal("untracked query receipt"))?;
        receipts
            .record(
                key,
                WorkReceipt {
                    allowance: DeterministicLimits::from(self.limits),
                    own,
                    dependencies: dependencies.into_iter().collect(),
                },
            )
            .map_err(CheckError::Receipts)
    }
    #[cfg(any(test, feature = "test-support"))]
    pub fn enable_profile(&mut self) {
        self.profile = Some(PreparationProfile {
            work: Default::default(),
            calls: Default::default(),
            segments_ns: Default::default(),
            last: Instant::now(),
        });
    }
    #[cfg(any(test, feature = "test-support"))]
    pub fn mark(&mut self, label: &'static str) {
        if let Some(profile) = &mut self.profile {
            profile
                .segments_ns
                .insert(label, profile.last.elapsed().as_nanos());
            profile.last = Instant::now();
        }
    }
    pub fn tick(&mut self, phase: &'static str) -> Result<()> {
        self.charge(1, phase)
    }
    /// Diagnostic work has its own clock. Preserve all elapsed checker time,
    /// including on errors; cancellation is checked by both budgets.
    pub(crate) fn excluding_time<T>(&mut self, run: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let result = run();
        self.exclude_elapsed(start.elapsed());
        result
    }
    fn exclude_elapsed(&mut self, elapsed: Duration) {
        if let Some(m) = &mut self.preparation_work {
            m.exclude_elapsed(elapsed);
        }
        self.start += elapsed;
    }
    pub fn remaining(&self) -> usize {
        let global = self.limits.max_work.saturating_sub(self.work);
        self.structural_split_start.map_or(global, |start| {
            global.min(
                self.limits
                    .max_structural_split_work
                    .saturating_sub(self.work - start),
            )
        })
    }
    /// A preflight can stop before consuming its allowance. Preserve which
    /// budget bounded it; only the global one may stop admission. Ties are global.
    pub(crate) fn work_exhaustion(&self, phase: &'static str) -> CheckError {
        if self.remaining() < self.limits.max_work.saturating_sub(self.work) {
            CheckError::limit(
                "structural split",
                "structural split work",
                self.limits.max_structural_split_work,
                None,
            )
            .in_phase("structural split", Some(phase))
        } else {
            CheckError::limit(phase, "work", self.limits.max_work, None)
        }
    }
    pub(crate) fn begin_query_work(&mut self) {
        if self.limits.completion_sizes.is_some() {
            self.query_work = Some(Default::default());
        }
    }
    pub(crate) fn query_work(&self) -> std::collections::BTreeMap<&'static str, usize> {
        self.query_work
            .as_ref()
            .map(|q| q.snapshot())
            .unwrap_or_default()
    }
    pub fn used(&self) -> usize {
        self.work
    }
    /// Charge all nested search, evaluation and staging work to the existing
    /// query, with an additional optional-search allowance. Always restore it
    /// before fallback, including on errors. No second deadline or receipt.
    pub(crate) fn structural_split<T>(
        &mut self,
        run: impl FnOnce(&mut Self) -> Result<T>,
    ) -> Result<T> {
        let previous = self.structural_split_start.replace(self.work);
        let result = run(self);
        self.structural_split_start = previous;
        result
    }
    pub fn check(&self, phase: &'static str) -> Result<()> {
        if self.limits.completion_exploration {
            self.limits.progress.exploration(
                phase,
                "progress",
                "work",
                self.work,
                self.start.elapsed(),
            );
        }
        self.limits.cancellation.check()?;
        if self.elapsed() >= self.limits.timeout
            || self
                .limits
                .run_deadline
                .is_some_and(|d| Instant::now() >= d)
        {
            let error = CheckError::deadline(phase, self.limits.timeout);
            self.limits.progress.failure(&error);
            return Err(error);
        }
        Ok(())
    }
    pub(crate) fn remaining_time(&self) -> Duration {
        let local = self.limits.timeout.saturating_sub(self.elapsed());
        self.limits.run_deadline.map_or(local, |d| {
            local.min(d.saturating_duration_since(Instant::now()))
        })
    }
    fn elapsed(&self) -> Duration {
        #[cfg(test)]
        if let Some(clock) = &self.clock {
            let read = clock.reads.get();
            clock.reads.set(read + 1);
            return clock.readings.get(read).copied().unwrap_or(clock.elapsed);
        }
        self.start.elapsed()
    }
    pub fn charge(&mut self, amount: usize, phase: &'static str) -> Result<()> {
        self.charge_from(amount, phase, true)
    }
    /// Charges a nested search's work to this ledger. Work the child already
    /// drew from this budget's shared pool is not drawn again.
    pub fn charge_child(&mut self, child: &Budget<'_>, phase: &'static str) -> Result<()> {
        self.charge_child_work(child.used(), child.limits, phase)
    }
    /// A search spanning multiple budgets reports their aggregate work under
    /// the same child limits.
    pub(crate) fn charge_child_work(
        &mut self,
        amount: usize,
        limits: &Limits,
        phase: &'static str,
    ) -> Result<()> {
        let pooled = match (&self.limits.work_pool, &limits.work_pool) {
            (Some(a), Some(b)) => !a.shares(b),
            _ => true,
        };
        self.charge_from(amount, phase, pooled)
    }
    fn charge_from(&mut self, amount: usize, phase: &'static str, pooled: bool) -> Result<()> {
        if amount == 0 || self.charges_until_clock == 0 {
            self.check(phase)?;
            self.charges_until_clock = DEADLINE_POLL_CHARGES - 1;
        } else {
            self.limits.cancellation.check()?;
            self.charges_until_clock -= 1;
        }
        if amount > self.limits.max_work.saturating_sub(self.work) {
            if let Some(monitor) = &mut self.preparation_work {
                let rejected = monitor.data.rejected_by_phase.entry(phase).or_default();
                *rejected = rejected.saturating_add(amount);
            }
            if let Some(charges) = &mut self.charges {
                let rejected = charges.rejected_work.entry(phase.into()).or_default();
                *rejected = rejected
                    .checked_add(amount)
                    .ok_or_else(|| CheckError::Receipts(crate::ReceiptError::Overflow))?;
                charges.exhausted.insert(ResourceKey {
                    phase: phase.into(),
                    resource: "work".into(),
                });
            }
            let error = CheckError::limit(
                phase,
                "work",
                self.limits.max_work,
                self.work.checked_add(amount),
            );
            self.limits.progress.failure(&error);
            return Err(error);
        }
        if let Some(pool) = self.limits.work_pool.as_ref().filter(|_| pooled) {
            if let Err(error) = pool.take(amount, phase) {
                self.limits.progress.failure(&error);
                return Err(error);
            }
        }
        if let Some(start) = self.structural_split_start {
            let used = self.work - start;
            let limit = self.limits.max_structural_split_work;
            if amount > limit.saturating_sub(used) {
                return Err(CheckError::limit(
                    "structural split",
                    "structural split work",
                    limit,
                    used.checked_add(amount),
                )
                .in_phase("structural split", Some(phase)));
            }
        }
        self.work = self
            .work
            .checked_add(amount)
            .ok_or_else(|| CheckError::Receipts(crate::ReceiptError::Overflow))?;
        if let Some(charges) = &mut self.charges {
            charges.work = charges
                .work
                .checked_add(amount)
                .ok_or_else(|| CheckError::Receipts(crate::ReceiptError::Overflow))?;
            let phase_work = charges.by_phase.entry(phase.into()).or_default();
            *phase_work = phase_work
                .checked_add(amount)
                .ok_or_else(|| CheckError::Receipts(crate::ReceiptError::Overflow))?;
        }
        if let Some(monitor) = &mut self.preparation_work {
            monitor.charge(amount, phase);
        }
        if let Some(monitor) = &mut self.query_work {
            monitor.charge(phase, amount);
        }
        #[cfg(any(test, feature = "test-support"))]
        if let Some(profile) = &mut self.profile {
            let work = profile.work.entry(phase).or_default();
            *work = work
                .checked_add(amount)
                .ok_or_else(|| CheckError::Receipts(crate::ReceiptError::Overflow))?;
            let calls = profile.calls.entry(phase).or_default();
            *calls = calls
                .checked_add(1)
                .ok_or_else(|| CheckError::Receipts(crate::ReceiptError::Overflow))?;
        }
        Ok(())
    }
    pub fn room(
        &mut self,
        count: usize,
        limit: usize,
        phase: &'static str,
        resource: &'static str,
    ) -> Result<()> {
        self.tick(phase)?;
        self.observe(phase, resource, count.saturating_add(1));
        if count >= limit {
            let error = CheckError::limit(phase, resource, limit, count.checked_add(1));
            self.failure(&error);
            return Err(error);
        }
        Ok(())
    }
}

impl From<denotate_ir::ConstructionError> for CheckError {
    fn from(e: denotate_ir::ConstructionError) -> Self {
        Self::Construction(e)
    }
}
impl From<denotate_ir::KeyError> for CheckError {
    fn from(e: denotate_ir::KeyError) -> Self {
        Self::Keys(e)
    }
}

#[cfg(test)]
mod diagnostic_clock_tests {
    use super::*;
    #[test]
    fn boolean_boundaries_read_deadlines_even_after_failed_operations() {
        use crate::test_support::rewrites::{atom, rel};
        let mut c = denotate_ir::Corpus::new();
        let i = rel(&mut c, "i", true);
        let j = rel(&mut c, "j", true);
        let defaults = Limits::default();
        let p = crate::GroundProgram::prepare(&c, &crate::Domains::new(), &defaults).unwrap();
        let ctx = p.condition_context(&defaults).unwrap();
        let a = ctx.input(&atom(i), &defaults).unwrap();
        let b = ctx.input(&atom(j), &defaults).unwrap();
        for (tasks, nodes, reads_before_expiry, phase) in [
            (0, 100, 0, "BDD operation"),   // start
            (0, 100, 2, "BDD preflight"),   // failed preflight
            (100, 100, 2, "BDD operation"), // successful preflight
            (100, 3, 3, "BDD operation"),   // failed result construction
            (100, 100, 3, "BDD operation"), // successful result construction
        ] {
            let limits = Limits {
                max_bdd_tasks: tasks,
                max_bdd_nodes: nodes,
                ..defaults.clone()
            };
            let mut budget = Budget::new(&limits);
            budget.charges_until_clock = DEADLINE_POLL_CHARGES - 1;
            budget.clock = Some(TestClock {
                elapsed: limits.timeout,
                readings: vec![Duration::ZERO; reads_before_expiry],
                ..TestClock::default()
            });
            assert!(
                matches!(ctx.apply(&a, &b, biodivine_lib_bdd::op_function::and, &mut budget),
                Err(CheckError::Deadline { phase: actual, .. }) if actual == phase)
            );
        }
    }
    #[test]
    fn deadline_is_read_on_schedule_and_at_explicit_boundaries() {
        let limits = Limits::default();
        let mut budget = Budget::tracked(&limits);
        budget.clock = Some(TestClock::default());
        budget.tick("first").unwrap();
        assert_eq!(budget.clock.as_ref().unwrap().reads.get(), 1);
        budget.clock.as_mut().unwrap().elapsed = limits.timeout;
        for _ in 1..DEADLINE_POLL_CHARGES {
            budget.tick("between polls").unwrap();
        }
        assert_eq!(budget.clock.as_ref().unwrap().reads.get(), 1);
        assert!(matches!(
            budget.tick("scheduled"),
            Err(CheckError::Deadline {
                phase: "scheduled",
                ..
            })
        ));
        assert_eq!(budget.clock.as_ref().unwrap().reads.get(), 2);
        assert_eq!(budget.used(), DEADLINE_POLL_CHARGES);
        assert_eq!(budget.snapshot().work, DEADLINE_POLL_CHARGES);

        // Explicit checks and zero-work charges never wait for that schedule.
        budget.clock.as_mut().unwrap().elapsed = Duration::ZERO;
        budget.tick("restart").unwrap();
        budget.clock.as_mut().unwrap().elapsed = limits.timeout;
        assert!(matches!(
            budget.check("boundary"),
            Err(CheckError::Deadline {
                phase: "boundary",
                ..
            })
        ));
        assert!(matches!(
            budget.charge(0, "zero"),
            Err(CheckError::Deadline { phase: "zero", .. })
        ));
    }

    #[test]
    fn cancellation_and_work_limits_do_not_wait_for_a_clock_poll() {
        let limits = Limits {
            max_work: 1,
            ..Limits::default()
        };
        let mut budget = Budget::tracked(&limits);
        budget.clock = Some(TestClock::default());
        budget.tick("first").unwrap();
        assert!(matches!(
            budget.tick("work"),
            Err(CheckError::LimitExceeded {
                resource: "work",
                ..
            })
        ));
        assert_eq!(budget.clock.as_ref().unwrap().reads.get(), 1);
        assert_eq!(budget.snapshot().rejected_work["work"], 1);
        limits.cancellation.cancel();
        assert!(matches!(budget.tick("cancel"), Err(CheckError::Cancelled)));
        assert_eq!(budget.clock.as_ref().unwrap().reads.get(), 1);
    }

    #[test]
    fn exclusion_preserves_spent_time_and_never_resets_a_deadline() {
        let limits = Limits {
            timeout: Duration::from_secs(30),
            ..Limits::default()
        };
        let mut budget = Budget::new(&limits);
        // Simulate 10 seconds of admission and 100 of diagnosis. Excluding the
        // latter must permit more admission, without erasing the former.
        let now = Instant::now();
        budget.start = now - Duration::from_secs(110);
        budget.exclude_elapsed(Duration::from_secs(100));
        assert_eq!(budget.start, now - Duration::from_secs(10));
        budget.check("admission").unwrap();
        budget.start -= Duration::from_secs(21);
        budget.excluding_time(|| ());
        assert!(matches!(
            budget.check("admission"),
            Err(CheckError::Deadline { .. })
        ));
    }
}

#[cfg(test)]
mod shared_deadline_tests {
    use super::*;
    #[test]
    fn new_budgets_and_excluded_diagnostic_time_cannot_restart_run_deadline() {
        let limits = Limits {
            run_deadline: Some(Instant::now()),
            timeout: Duration::from_secs(120),
            ..Default::default()
        };
        for _ in 0..2 {
            let mut b = Budget::new(&limits);
            b.exclude_elapsed(Duration::from_secs(1));
            assert!(matches!(
                b.check("query"),
                Err(CheckError::Deadline { phase: "query", .. })
            ));
            assert_eq!(b.remaining_time(), Duration::ZERO);
        }
        let operations = crate::OperationalLimits::from(&limits);
        let rebound = crate::DeterministicLimits::from(&limits).with_operations(&operations);
        assert_eq!(rebound.run_deadline, limits.run_deadline);
        assert!(Budget::new(&Limits::default()).check("BDD").is_ok());
    }
}

#[cfg(test)]
mod work_pool_tests {
    use super::*;

    #[test]
    fn searches_on_cloned_limits_draw_on_one_pool() {
        let limits = Limits {
            work_pool: Some(WorkPool::new(100)),
            ..Default::default()
        };
        let clone = limits.clone();
        let mut first = Budget::new(&limits);
        let mut second = Budget::new(&clone);
        // Each search alone is within max_work; together they pass the pool.
        first.charge(60, "first").unwrap();
        assert!(matches!(
            second.charge(60, "second"),
            Err(CheckError::LimitExceeded {
                resource: "work",
                ..
            })
        ));
        assert_eq!(limits.work_pool.as_ref().unwrap().used(), 120);
    }

    #[test]
    fn a_nested_search_draws_on_the_pool_once() {
        let limits = Limits {
            work_pool: Some(WorkPool::new(100)),
            ..Default::default()
        };
        let mut parent = Budget::new(&limits);
        let mut child = Budget::new(&limits);
        child.charge(40, "child").unwrap();
        parent.charge_child(&child, "roll-up").unwrap();
        let mut sibling = Budget::new(&limits);
        sibling.charge(40, "sibling").unwrap();
        parent.charge_child(&sibling, "roll-up").unwrap();
        // The parent's own ledger counts both; the pool counts each unit once.
        assert_eq!(parent.used(), 80);
        assert_eq!(limits.work_pool.as_ref().unwrap().used(), 80);
        // A child with its own pool is drawn from the parent's on roll-up.
        let own = Limits {
            work_pool: Some(WorkPool::new(100)),
            ..Default::default()
        };
        let mut other = Budget::new(&own);
        other.charge(30, "other").unwrap();
        assert!(parent.charge_child(&other, "roll-up").is_err());
    }

    #[test]
    fn an_exhausted_pool_stays_exhausted() {
        let pool = WorkPool::new(10);
        assert!(pool.take(usize::MAX, "huge").is_err());
        assert!(pool.take(1, "small").is_err());
        assert_eq!(pool.used(), usize::MAX);
        let largest = WorkPool::new(usize::MAX);
        largest.take(usize::MAX, "full").unwrap();
        assert!(largest.take(1, "overflow").is_err());
        assert!(largest.take(1, "still full").is_err());
    }
}
