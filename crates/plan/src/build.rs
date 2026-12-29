use super::*;
use denotate_check::{CheckError, Domains, GroundAtom, GroundRule, Limits, Polarity};
use denotate_ir::{Corpus, SemanticKeys, VerificationId};
use stable_query::{
    Answer, CheckOptions, Meaning, OracleLimits, Query, QueryLimits, SynthesisAnswer,
};
use std::time::Instant;
type Result<T> = std::result::Result<T, CheckError>;

#[derive(Debug, Clone)]
pub struct Output {
    pub atom: GroundAtom,
    /// Lower numbers are scheduled first among ready work. Never a truth assumption.
    pub priority: u32,
}
#[derive(Debug, Clone)]
pub struct Options {
    pub max_nodes: usize,
    /// Checker questions one build may ask. `None`: the planner's default,
    /// 256 for stable plans and 4,096 for completion plans; an explicit
    /// value always wins.
    pub max_oracle_calls: Option<usize>,
    pub max_split_depth: usize,
    /// Two-arm splits one build may take. `None`: the planner's default,
    /// 128 for stable plans and no cap for completion plans; an explicit
    /// value always wins, 0 included.
    pub max_splits: Option<usize>,
    pub max_split_candidates: usize,
    pub max_support_trials: usize,
    pub oracle: OracleLimits,
    pub meaning: CheckOptions,
    /// Legacy v7 ambiguity probe caps. The v8 planner ignores these fields.
    pub probe_conflicts: u64,
    pub probe_propagations: u64,
    /// Legacy v7 local split work allowance. The v8 planner ignores it.
    pub local_split_work: usize,
    /// Completion relations eligible for direct settlement under H.
    /// `None` designates no relations. Every choice must be compatible with
    /// the earlier choices on every permitted assignment reaching the path.
    pub hypothesis_settles: Option<BTreeSet<denotate_ir::RelationKey>>,
    /// Legacy v7 free-input split switch. The v8 planner branches only on
    /// settled derived facts, for either value of this switch.
    pub gated_splits: bool,
    /// Completion plans: the checker's search configuration (prune, split
    /// depth and branches, force) for every applicable checker question of
    /// one build. Exploration and the invocation deadline come from the
    /// planner's `Limits`.
    pub completion_search: denotate_check::completion_query::CheckOptions,
    /// Completion plans: solves for the root classification probe. `None`:
    /// an eighth of the per-question allowance; `Some(0)` skips the probe, so
    /// every path answers for its own assignments.
    pub classification_probe: Option<usize>,
    /// Completion plans, an experiment ([010]): checker questions a sweep of
    /// optional proofs asks before a split by rules alone gets a turn.
    /// `None` settles first: the sweep runs until nothing more settles.
    pub sweep_questions: Option<usize>,
    /// Completion plans: verify the lowering's two promises instead of
    /// trusting them: ordinary totality (every input reaching a path has an
    /// interpretation of a settled component's scope) and, for a
    /// `hypothesis_settles` relation, check 2. Forcing and check 1 are
    /// proved in both modes. The first confirmed violation of either stops
    /// the build with its input, path, earlier choices (those carried through
    /// joins included) and literal; a cutoff leaves the candidate unverified
    /// and uninstalled.
    pub validate_lowering: bool,
    /// Completion plans: the widest difference clause of the shared ordinary
    /// discovery (standing targets per question).
    pub discovery_width: usize,
    /// Completion plans: consecutive difference rounds without a confirmed
    /// chunk after which the shared ordinary discovery yields, while a full
    /// chunk still stands; `None` never yields.
    pub discovery_patience: Option<usize>,
    /// Completion plans, experiment: each discovery round aims the solver's
    /// saved phases at flipping its whole chunk. A cutoff can leave different targets unanswered.
    pub discovery_directed_phase: bool,
    /// Completion plans: the shortlisted split candidates whose arms are
    /// probed with one forcing question each over the heaviest frontier
    /// facts (B1); 0 ranks by rules alone.
    pub ranking_probes: usize,
    /// Completion plans (C8): a split whose rules-only trial settles at
    /// least 90% of the open facts on one arm is taken without ranking
    /// probes. `false` ranks every turn as before.
    pub ranking_peel: bool,
    /// Completion plans (C9): within one ranking, the effect of an implied
    /// input set shared by several trial arms is computed once and
    /// replayed. Trial scores are the same either way.
    pub trial_cache: bool,
    /// Completion plans (C7): join the two feasible, nonrejecting arms of
    /// every split, owing the facts one arm settled to the selector, which
    /// is branched on again once the independent work is done. `false`
    /// joins only when both arms settle facts of a stuck cycle, as before,
    /// for comparisons.
    pub join_every_split: bool,
    /// Completion plans (ask 29): a split one of whose feasible arms is
    /// complete branches instead of joining. `false` joins it.
    pub branch_complete_arms: bool,
    /// Completion plans: the join's parent proof pass offers the facts one
    /// arm settled for a proof on the parent path. `false` owes them all.
    pub join_parent_proofs: bool,
    /// Completion plans (ask 30): the original-witness and validation
    /// totality checks of a proof pass are asked once over the union of
    /// its scopes, with individual questions only where that fails.
    /// `false` asks every scope on its own.
    pub batch_proof_checks: bool,
    /// Completion plans (ask 31): a locked frontier (an owed frontier fact,
    /// no independent splitter) branches on its owner first. `false`
    /// leaves owners to the late demand once nothing else progresses.
    pub locked_owner_first: bool,
    /// Completion plans (ask 32): at a locked frontier, owners that test
    /// values of one exclusive input are grouped by what their trials
    /// settle on the knot; the split is at a class boundary, and a class
    /// covering every remaining outcome is released without a split.
    pub owner_classes: bool,
    /// Completion plans (ask 34): owner classes of an optional field also
    /// compare absence, every member false, and release the values when
    /// they form one class apart from it. `false` takes ask 31's owner.
    pub absence_classes: bool,
    /// Completion plans (ask 35): a turn whose splits all settle nothing by
    /// rules on one arm gives the downstream turn and the fallback under H
    /// their turn first, then takes its split. Off by default: a choice under
    /// H whose check 2 holds only after such a split would be made too early.
    /// `false` takes the split at once.
    pub one_sided_after_hypothesis: bool,
    /// Completion plans (ask 33): a join's parent proofs ask one batched
    /// question whether any scope has a counterexample to its own forced
    /// literals, each under its own equations. `false` asks each scope.
    pub batch_forcing: bool,
    /// Completion plans (ask 37): with `one_sided_after_hypothesis`, a turn
    /// whose split waits as one-sided tries the fallback under H before
    /// the downstream turn, which then does not run for it.
    pub hypothesis_before_downstream: bool,
    /// Completion plans (ask 38): a locked frontier's owner branch (asks 31
    /// and 32) comes after the downstream turn and the fallback under H, in
    /// place of the plain late demand. `false` branches before them.
    pub owner_after_turns: bool,
    /// Completion plans (ask 39a): a designated fact's rule that reads the
    /// hypothesis negatively and the fact itself positively is left out of
    /// its definition; it can only support a value the other rules give.
    pub escape_under_hypothesis: bool,
    /// Completion plans (ask 39b): at the fallback under H, a frontier
    /// fact's rule whose one open premise implies, in every H-model on the
    /// path, one of its decided rules is left out on this path. The value
    /// may contradict such a rule only on runs that reject.
    pub covered_under_hypothesis: bool,
    /// Completion plans (ask 41): when the frontier's proofs stall on a real
    /// path, one ordinary proof pass over the value components of the wait
    /// cycles before the split choice, again while it settles something.
    pub converge_before_split: bool,
    /// Completion plans (ask 42): the choice under H also takes the wait
    /// cycles' designated facts, and 39(b)'s coverage is asked for every
    /// wait-cycle fact at a converged state, not only at the fallback.
    pub cycle_under_hypothesis: bool,
    /// Completion plans (ask 43): a wait-cycle fact whose rules' open
    /// premises are each implied, on the path, by the rule's computed ones
    /// is computed as the OR of those computed premises.
    pub implied_premises: bool,
    /// Ask 43: the open premises a partial rule may have; facts over it are
    /// skipped and reported.
    pub implied_max_open: usize,
    /// Ask 41: the wait cycles' proofs, coverage and formula proofs are
    /// asked once per distinct frontier; a state whose frontier facts are
    /// those of the last pass on its path makes only the choice under H
    /// over the cycles. A skipped pass runs in full before the path stops.
    pub converge_once_per_frontier: bool,
    /// Ask 43: within a branch context, reuse conclusive refusals of a
    /// formula proof while the fact's live rules keep their shape.
    pub implied_shape_memory: bool,
    /// Completion plans (ask 44): ranking probes target the wait cycles'
    /// facts by their readers in the cycles, not the frontier's.
    pub cycle_probes: bool,
    /// Completion plans (ask 45): coverage and formula-proof questions of
    /// up to 64 facts share one union encoding; a "no run" there is asked
    /// again in the fact's own scope. `false` asks each fact alone.
    pub grouped_existence: bool,
    /// Ask 45: the frontier's forcing questions are batched as ask 33's.
    pub batch_frontier_forcing: bool,
    /// Ask 45: the wait cycles are computed once per unchanged state, and a
    /// ranking probe's answer is reused for the same query.
    pub reuse_cycle_and_probes: bool,
    /// Ask 45: retained discovery models and acceptance witnesses answer B2's
    /// varying candidates and "can H be v" where their inputs reach the path.
    pub retained_witnesses: bool,
    /// Completion plans, an experiment (off by default, also in
    /// `plan-den`): the rules-only trials stop at the first candidate in
    /// listing order that qualifies as a peel (C8), which is then taken. It
    /// saves the remaining trials but can take a different split from the
    /// one the full ranking takes.
    pub first_peel: bool,
    /// Completion plans: checker work one question may use across all its
    /// searches. Counted, so where a question stops does not depend on the
    /// machine; `None` leaves each search to `meaning`'s work limit alone.
    pub question_work: Option<usize>,
    /// Completion plans: checker work the root classification probes may
    /// use together.
    pub classification_probe_work: usize,
    /// Completion plans: checker work each ranking probe may use.
    pub ranking_probe_work: usize,
    /// Completion plans: compare every settled fact's equation in the
    /// accepted-trace check, the reference for the reduced check that
    /// compares only facts not computed from their own rules.
    pub full_trace: bool,
}
impl Options {
    pub const STABLE_ORACLE_CALLS: usize = 256;
    pub const STABLE_SPLITS: usize = 128;
    pub const COMPLETION_ORACLE_CALLS: usize = 4096;
    pub fn stable_oracle_calls(&self) -> usize {
        self.max_oracle_calls.unwrap_or(Self::STABLE_ORACLE_CALLS)
    }
    pub fn stable_splits(&self) -> usize {
        self.max_splits.unwrap_or(Self::STABLE_SPLITS)
    }
    /// A completion build has no split cap unless one is set: its counted
    /// allowances and the caller's cancellation bound it (010, C6).
    pub fn completion_splits(&self) -> Option<usize> {
        self.max_splits
    }
    pub fn completion_oracle_calls(&self) -> usize {
        self.max_oracle_calls
            .unwrap_or(Self::COMPLETION_ORACLE_CALLS)
    }
}
impl Default for Options {
    fn default() -> Self {
        Self {
            max_nodes: 100_000,
            max_oracle_calls: None,
            max_split_depth: 64,
            max_splits: None,
            max_split_candidates: 256,
            max_support_trials: 64,
            oracle: OracleLimits::default(),
            meaning: CheckOptions::default(),
            probe_conflicts: 20_000,
            probe_propagations: 20_000_000,
            local_split_work: 1 << 16,
            hypothesis_settles: None,
            gated_splits: false,
            completion_search: Default::default(),
            classification_probe: None,
            sweep_questions: Some(16),
            validate_lowering: false,
            discovery_width: 256,
            discovery_patience: None,
            discovery_directed_phase: false,
            ranking_probes: 8,
            ranking_peel: true,
            trial_cache: true,
            join_every_split: true,
            branch_complete_arms: true,
            join_parent_proofs: true,
            batch_proof_checks: true,
            locked_owner_first: true,
            owner_classes: true,
            absence_classes: true,
            one_sided_after_hypothesis: false,
            batch_forcing: true,
            hypothesis_before_downstream: true,
            owner_after_turns: true,
            escape_under_hypothesis: true,
            covered_under_hypothesis: true,
            // Asks 41 to 44 are off in the library, so established controls
            // keep the earlier order; `plan-den` turns them on (the measured
            // configuration).
            converge_before_split: false,
            cycle_under_hypothesis: false,
            implied_premises: false,
            implied_max_open: 3,
            converge_once_per_frontier: false,
            implied_shape_memory: false,
            cycle_probes: false,
            grouped_existence: false,
            batch_frontier_forcing: false,
            reuse_cycle_and_probes: false,
            retained_witnesses: false,
            first_peel: false,
            question_work: Some(1_000_000_000),
            classification_probe_work: 100_000_000,
            ranking_probe_work: 20_000_000,
            full_trace: false,
        }
    }
}
#[derive(Debug)]
pub enum Problem {
    /// Includes replayable no-meaning or ambiguity observations when established.
    Meaning(Meaning),
    /// Only bounded strategies were tried. This is not an impossibility proof.
    Unresolved {
        atoms: Vec<AtomKey>,
        answer: Option<SynthesisAnswer>,
        path: BTreeMap<AtomKey, bool>,
        dependencies: Vec<(AtomKey, AtomKey, bool)>,
        world: Option<stable_query::Model>,
    },
}
#[derive(Debug)]
pub enum Build {
    Ready(Plan),
    NoPermittedWorlds,
    Problem(Problem),
    Inconclusive(CheckError),
    OracleInconclusive(denotate_check::Inconclusive),
}

/// Owns one immutable program/verification and the latest output-scoped engine.
/// Equal output sets reuse its query cache; changed outputs prepare a fresh engine.
/// Program/domain/selection edits require a new Planner.
pub struct Planner<'a> {
    corpus: &'a Corpus,
    keys: &'a SemanticKeys,
    verification: VerificationId,
    limits: Limits,
    domains: Domains,
    queries: QueryLimits,
    roots: BTreeSet<AtomKey>,
    engine: Option<stable_query::Engine>,
    reported_scope: Option<stable_query::ScopeSummary>,
    task_configuration: Vec<Task>,
}
impl<'a> Planner<'a> {
    /// Expand a declared output relation over the resolved finite domains,
    /// including legal tuples that have no producer (and therefore are false).
    pub fn relation_outputs(
        &self,
        relation: denotate_ir::RelationId,
        priority: u32,
    ) -> Result<Vec<Output>> {
        relation_outputs(self.corpus, &self.domains, &self.limits, relation, priority)
    }

    pub fn prepare(
        corpus: &'a Corpus,
        domains: &Domains,
        keys: &'a SemanticKeys,
        verification: VerificationId,
        limits: &Limits,
        queries: QueryLimits,
    ) -> Result<Self> {
        limits.cancellation.check()?;
        if corpus.verification(verification).is_none() {
            return Err(CheckError::InvalidRequest("unknown plan verification"));
        }
        denotate_check::require_stable_verification(corpus, verification)?;
        // Outputs are supplied to build. Do not first encode a whole program
        // whose meaning and query cache would have the wrong scope.
        Ok(Self {
            corpus,
            keys,
            verification,
            limits: limits.clone(),
            domains: domains.clone(),
            queries,
            roots: BTreeSet::new(),
            engine: None,
            reported_scope: None,
            task_configuration: Vec::new(),
        })
    }
    /// Scope prepared for the latest build attempt, if any. The checker calls
    /// explicit output atom scopes "root-cones". Failures before preparation have
    /// no measured scope, even if a previous engine remains cached.
    pub fn scope(&self) -> Option<&stable_query::ScopeSummary> {
        self.reported_scope.as_ref()
    }
    pub fn build(&mut self, outputs: &[Output], options: &Options) -> Result<Build> {
        self.build_with_tasks(outputs, &[], options)
    }
    /// Task results are logical inputs, supplied only by their scheduled producer.
    /// This low-level API does not validate runtime callback contracts.
    pub fn build_with_tasks(
        &mut self,
        outputs: &[Output],
        tasks: &[Task],
        options: &Options,
    ) -> Result<Build> {
        self.reported_scope = None;
        match self.build_inner(outputs, tasks, options) {
            Err(e @ (CheckError::LimitExceeded { .. } | CheckError::Deadline { .. })) => {
                Ok(Build::Inconclusive(e))
            }
            other => other,
        }
    }
    fn build_inner(
        &mut self,
        outputs: &[Output],
        task_declarations: &[Task],
        options: &Options,
    ) -> Result<Build> {
        if outputs.is_empty() {
            return Err(CheckError::InvalidRequest("plan requires explicit outputs"));
        }
        if options.meaning.meaning != stable_query::MeaningMode::Full {
            return Err(CheckError::InvalidRequest(
                "plan requires both existence and uniqueness in its output cone",
            ));
        }
        let limits = self.limits.clone();
        let mut budget = Work {
            limits: &limits,
            start: Instant::now(),
            work: 0,
        };
        let tasks =
            crate::task::Tasks::prepare(self.corpus, self.keys, task_declarations, &mut budget)?;
        let mut configuration = task_declarations.to_vec();
        configuration.sort_by(|a, b| a.key.cmp(&b.key));
        let mut requested = BTreeMap::new();
        let mut roots = BTreeMap::new();
        for output in outputs {
            budget.tick(1)?;
            let key = AtomKey::from_atom(self.keys, &output.atom)?;
            roots.insert(key.clone(), output.atom.clone());
            requested
                .entry(key)
                .and_modify(|p: &mut u32| *p = (*p).min(output.priority))
                .or_insert(output.priority);
        }
        let root_keys = roots.keys().cloned().collect::<BTreeSet<_>>();
        if self.engine.is_none()
            || self.roots != root_keys
            || self.task_configuration != configuration
        {
            self.engine = None; // Drop old clauses before a fallible scope switch.
            self.roots.clear();
            let preparation_start = Instant::now();
            let engine = stable_query::Engine::prepare_scoped(
                self.corpus,
                &self.domains,
                self.keys,
                self.verification,
                &self.limits,
                self.queries.clone(),
                if tasks.edges.is_empty() {
                    stable_query::PreparationScope::Roots(roots.into_values().collect())
                } else {
                    stable_query::PreparationScope::RootsWithDependencies {
                        roots: roots.into_values().collect(),
                        dependencies: tasks.edges.clone(),
                    }
                },
            )?;
            // Preparation retains its own checker phase deadlines, as when it
            // happened in prepare(). Do not also charge it to driver elapsed time.
            budget.start += preparation_start.elapsed();
            self.engine = Some(engine);
            self.roots = root_keys;
            self.task_configuration = configuration;
        }
        let engine = self.engine.as_mut().unwrap();
        for atom in tasks.atoms.values() {
            budget.tick(atom.arguments.len() + 1)?;
            engine.program().is_possible(atom)?; // Validate even unused descriptor atoms.
        }
        for output in outputs {
            engine.prepared_value(&output.atom)?; // Also validate before empty-context results.
        }
        self.reported_scope = Some(engine.scope().clone());
        budget.tick(1)?;
        if engine.program().input_universe_is_empty() {
            return Ok(Build::NoPermittedWorlds);
        }
        match engine.worlds(&Query::default())? {
            Answer::NoModel => return Ok(Build::NoPermittedWorlds),
            Answer::Inconclusive(e) => return Ok(Build::OracleInconclusive(e)),
            Answer::Model(_) => {}
        }
        budget.tick(1)?;
        let meaning = engine.meaning(&options.meaning)?;
        budget.tick(1)?;
        if !meaning.unique_everywhere() {
            use stable_query::{Existence, Uniqueness};
            // Preserve a known semantic failure even if the other phase exhausted.
            if matches!(meaning.existence, Existence::NoMeaning(_))
                || matches!(meaning.uniqueness, Uniqueness::Multiple { .. })
            {
                return Ok(Build::Problem(Problem::Meaning(meaning)));
            }
            if let Existence::Inconclusive(e) = meaning.existence {
                return Ok(Build::OracleInconclusive(e));
            }
            if let Uniqueness::Inconclusive(e) = meaning.uniqueness {
                return Ok(Build::OracleInconclusive(e));
            }
            return Err(CheckError::Internal("full meaning check omitted a phase"));
        }

        // Index the existing grounded graph once. Do not copy its rules or build
        // whole-program structural semantic keys just to plan a small output cone.
        let graph = engine.program().clone();
        let mut producers = BTreeMap::<GroundAtom, Vec<&GroundRule>>::new();
        for rule in graph.rules() {
            budget.tick(rule.body.len() + 1)?;
            producers
                .entry(rule.head.atom.clone())
                .or_default()
                .push(rule);
        }
        let input_atoms: BTreeSet<_> = graph.input_atoms().cloned().collect();
        for k in tasks.by_result.keys() {
            budget.tick(1)?;
            if !input_atoms.contains(&tasks.atoms[k]) {
                return Err(CheckError::InvalidRequest(
                    "task result is outside the eligible input universe",
                ));
            }
        }
        let mut atoms = BTreeMap::new();
        let mut pending: Vec<_> = outputs.iter().map(|o| o.atom.clone()).collect();
        while let Some(atom) = pending.pop() {
            budget.tick(1)?;
            let key = AtomKey::from_atom(self.keys, &atom)?;
            if atoms.contains_key(&key) {
                continue;
            }
            if let Some(call) = tasks.by_result.get(&key) {
                pending.extend(
                    call.results
                        .iter()
                        .chain(call.arguments.iter())
                        .chain(call.when.iter())
                        .map(|k| tasks.atoms[k].clone()),
                );
            }
            if !input_atoms.contains(&atom) && engine.prepared_value(&atom)?.is_none() {
                for rule in producers.get(&atom).into_iter().flatten() {
                    budget.tick(rule.body.len())?;
                    pending.extend(rule.body.iter().map(|l| l.term.atom.clone()));
                }
            }
            atoms.insert(key, atom);
        }
        let mut rules = BTreeMap::new();
        let mut fixed = BTreeMap::new();
        let mut inputs = BTreeSet::new();
        for (key, atom) in &atoms {
            if input_atoms.contains(atom) && !tasks.by_result.contains_key(key) {
                inputs.insert(key.clone());
            }
            if !tasks.by_result.contains_key(key) {
                if let Some(v) = engine.prepared_value(atom)? {
                    fixed.insert(key.clone(), v);
                }
            }
            let mut rs = Vec::new();
            for r in producers.get(atom).into_iter().flatten() {
                budget.tick(r.body.len() + 1)?;
                let mut body = r
                    .body
                    .iter()
                    .map(|l| {
                        Ok((
                            AtomKey::from_atom(self.keys, &l.term.atom)?,
                            l.polarity == Polarity::Positive,
                        ))
                    })
                    .collect::<Result<Vec<_>>>()?;
                body.sort();
                body.dedup();
                rs.push(Rule {
                    head: key.clone(),
                    body,
                    source: self.keys.rule(r.source)?.clone(),
                });
            }
            rs.sort_by(|a, b| (&a.source, &a.body).cmp(&(&b.source, &b.body)));
            rules.insert(key.clone(), rs);
        }
        let mut search = crate::search::Search::new(
            engine,
            self.keys,
            &atoms,
            &rules,
            &fixed,
            &tasks,
            options,
            &mut budget,
        );
        let region = match search.region(
            &requested.keys().cloned().collect(),
            &inputs,
            &BTreeMap::new(),
            0,
        ) {
            Ok(r) => r,
            Err(crate::search::Failure::Check(e)) => return Err(e),
            Err(crate::search::Failure::Oracle(e)) => return Ok(Build::OracleInconclusive(e)),
            Err(crate::search::Failure::Problem(p)) => return Ok(Build::Problem(p)),
        };
        let nodes = region.nodes;
        let required_inputs = crate::search::external(&nodes, &requested.keys().cloned().collect());
        if !required_inputs.is_subset(&inputs) {
            return Err(CheckError::Internal("plan has unscheduled inputs"));
        }
        budget.tick(nodes.len() + requested.len())?;
        let declaration = self.corpus.verification(self.verification).unwrap();
        Ok(Build::Ready(Plan {
            scope: engine.scope().clone(),
            verification: self.keys.verification(self.verification)?.clone(),
            assumptions: declaration
                .assumptions
                .iter()
                .map(|a| self.keys.assumption(*a).cloned())
                .collect::<std::result::Result<_, _>>()?,
            inputs: required_inputs,
            produced_inputs: atoms
                .keys()
                .filter(|k| tasks.by_result.contains_key(*k))
                .cloned()
                .collect(),
            outputs: requested,
            nodes,
        }))
    }
}
pub(super) struct Work<'a> {
    pub(super) limits: &'a Limits,
    pub(super) start: Instant,
    pub(super) work: usize,
}
impl Work<'_> {
    pub(super) fn tick(&mut self, n: usize) -> Result<()> {
        self.limits.cancellation.check()?;
        let before = self.work;
        self.work = self.work.saturating_add(n);
        if self.work > self.limits.max_work {
            return Err(CheckError::limit(
                "plan construction",
                "work",
                self.limits.max_work,
                Some(self.work),
            ));
        }
        // Reading the clock costs more than a unit of work: poll it whenever
        // the counter crosses a multiple of 4,096 (deterministic in work).
        if before / 4096 == self.work / 4096 {
            return Ok(());
        }
        if self.start.elapsed() >= self.limits.timeout
            || self
                .limits
                .run_deadline
                .is_some_and(|d| Instant::now() >= d)
        {
            return Err(CheckError::deadline(
                "plan construction",
                self.limits.timeout,
            ));
        }
        Ok(())
    }
}
pub(super) fn room(n: usize, max: usize, resource: &'static str) -> Result<()> {
    if n >= max {
        Err(CheckError::limit(
            "plan construction",
            resource,
            max,
            Some(n.saturating_add(1)),
        ))
    } else {
        Ok(())
    }
}
pub(super) fn dependencies(expr: &Expression) -> BTreeSet<AtomKey> {
    expr.nodes
        .iter()
        .filter_map(|n| match n {
            Term::Read(k) | Term::If { atom: k, .. } => Some(k.clone()),
            _ => None,
        })
        .collect()
}
pub(super) fn convert(expr: stable_query::Expression, keys: &SemanticKeys) -> Result<Expression> {
    use stable_query::ExpressionNode as N;
    Ok(Expression {
        root: expr.root,
        nodes: expr
            .nodes
            .into_iter()
            .map(|n| {
                Ok(match n {
                    N::Constant(v) => Term::Constant(v),
                    N::Atom(a) => Term::Read(AtomKey::from_atom(keys, &a)?),
                    N::Not(i) => Term::Not(i),
                    N::And(v) => Term::And(v),
                    N::Or(v) => Term::Or(v),
                    N::If {
                        atom,
                        when_true,
                        when_false,
                    } => Term::If {
                        atom: AtomKey::from_atom(keys, &atom)?,
                        when_true,
                        when_false,
                    },
                })
            })
            .collect::<Result<_>>()?,
    })
}

/// Expand output tuples with the same resolved-domain and resource rules for both planners.
pub fn relation_outputs(
    corpus: &Corpus,
    domains: &Domains,
    limits: &Limits,
    relation: denotate_ir::RelationId,
    priority: u32,
) -> Result<Vec<Output>> {
    let r = corpus
        .relation(relation)
        .ok_or(CheckError::InvalidRequest("unknown output relation"))?;
    let mut budget = Work {
        limits: limits,
        start: Instant::now(),
        work: 0,
    };
    let mut tuples = vec![vec![]];
    for parameter in &r.parameters {
        let domain = domains
            .get(&parameter.sort)
            .ok_or(CheckError::InvalidRequest("missing output domain"))?;
        let mut next = Vec::new();
        for tuple in &tuples {
            for value in domain {
                budget.tick(tuple.len() + 1)?;
                room(next.len(), limits.max_atoms, "output atoms")?;
                let mut t = tuple.clone();
                t.push(*value);
                next.push(t);
            }
        }
        tuples = next;
    }
    Ok(tuples
        .into_iter()
        .map(|t| Output {
            atom: GroundAtom::new(relation, t),
            priority,
        })
        .collect())
}
