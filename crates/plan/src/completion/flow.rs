//! One planner loop (plan 010): a whole-program plan for one verification.
//! On each path the loop settles derived facts from their rules once the
//! facts those rules test are settled, proves constants on their own cones,
//! settles designated facts under H (checks 1 and 2), and otherwise branches
//! on a settled derived fact. Free inputs are read, never branched on. Arms
//! that settle the same stuck facts join, and the rest is planned once.
use super::*;
use crate::build::{Work, room};
use denotate_check::completion_query::{
    PathForced, PathFormula, PathTerm, PlanHypothesis, PlanPath, ScopeTargets, Search,
};
use denotate_check::{Inconclusive, Polarity};
use denotate_ir::RuleKey;
use std::rc::Rc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Duration;

/// The time budget a build's questions see: in effect none, so every share
/// they take of it is bounded by its counted share instead.
const UNBOUNDED: Duration = Duration::from_secs(100 * 365 * 24 * 60 * 60);
/// How often the build's watchdog looks for the caller's deadline or
/// cancellation.
const WATCH: Duration = Duration::from_millis(20);
mod export;
mod run;
pub use run::{Execution, Outcome, Proof};

type A = usize;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Step {
    /// Evaluate the fact from its rules on this path.
    Compute {
        fact: AtomKey,
        expression: Expression,
        prerequisites: BTreeSet<AtomKey>,
        /// The fact's original rules; the prerequisites and inputs decide them.
        definition: Expression,
        sources: BTreeSet<RuleKey>,
        /// Rules left out on this path as covered under H (ask 39b): not in
        /// `definition`; the value may contradict them only on a run that
        /// rejects.
        covered: BTreeSet<RuleKey>,
        /// Ask 43: per original rule, the signed premises its computed ones
        /// imply on this path, left out of `definition`, which is the OR of
        /// the rules over their computed premises. The value equals the
        /// authored rules on every run of the path.
        implied: Vec<(RuleKey, Vec<(AtomKey, bool)>)>,
    },
    /// A value proved for every run reaching this step: on its own cone, or
    /// directly under H for a designated fact (`hypothesis`).
    Settle {
        fact: AtomKey,
        value: bool,
        hypothesis: bool,
        /// The lowering supplies ordinary totality or, for a designated
        /// choice under H, Check 2.
        promised: bool,
        prerequisites: BTreeSet<AtomKey>,
        /// The fact's original rules; a run whose values contradict them is
        /// an internal error.
        definition: Expression,
        sources: BTreeSet<RuleKey>,
    },
    /// Run the arm for the computed value of `on`, then continue with the
    /// facts it supplies. The arm's other values stay private.
    Join {
        on: AtomKey,
        when_true: Option<Vec<Step>>,
        when_false: Option<Vec<Step>>,
        supplies: BTreeSet<AtomKey>,
        prerequisites: BTreeSet<AtomKey>,
    },
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum End {
    /// Every derived fact is settled on this path.
    Complete,
    /// H is proved false here; the run rejects and its open facts stay unset.
    Rejected,
    /// Continue on the arm for the computed value of `on`. A missing arm is
    /// infeasible.
    Branch {
        on: AtomKey,
        when_true: Option<Box<Block>>,
        when_false: Option<Box<Block>>,
    },
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub steps: Vec<Step>,
    pub end: End,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    verification: denotate_ir::VerificationKey,
    assumptions: BTreeSet<denotate_ir::AssumptionKey>,
    hypothesis: Option<AtomKey>,
    inputs: BTreeSet<AtomKey>,
    facts: BTreeSet<AtomKey>,
    /// Facts of precedence relations, settled only by computation.
    precedence: BTreeSet<AtomKey>,
    /// Facts of event relations: settled true only by computation.
    events: BTreeSet<AtomKey>,
    /// Ask 39a: rules left out of designated facts' definitions.
    left_out: BTreeMap<AtomKey, BTreeSet<RuleKey>>,
    root: Block,
    oracle_calls: usize,
}
impl Plan {
    /// Rules left out of designated facts' definitions (ask 39a): each reads
    /// the hypothesis negatively and its own head positively.
    pub fn left_out(&self) -> &BTreeMap<AtomKey, BTreeSet<RuleKey>> {
        &self.left_out
    }
    pub fn hypothesis(&self) -> Option<&AtomKey> {
        self.hypothesis.as_ref()
    }
    pub fn inputs(&self) -> &BTreeSet<AtomKey> {
        &self.inputs
    }
    /// Every derived fact of the program.
    pub fn facts(&self) -> &BTreeSet<AtomKey> {
        &self.facts
    }
    /// Facts of precedence relations: settled only by computation.
    pub fn precedence(&self) -> &BTreeSet<AtomKey> {
        &self.precedence
    }
    /// Facts of event relations: settled true only by computation.
    pub fn events(&self) -> &BTreeSet<AtomKey> {
        &self.events
    }
    pub fn root(&self) -> &Block {
        &self.root
    }
    /// The same plan with another tree (validation tests).
    pub fn with_root(&self, root: Block) -> Self {
        Self {
            root,
            ..self.clone()
        }
    }
    pub fn oracle_calls(&self) -> usize {
        self.oracle_calls
    }
    /// Branches at path ends and at joins.
    pub fn splits(&self) -> usize {
        fn steps(s: &[Step]) -> usize {
            s.iter()
                .map(|s| match s {
                    Step::Join {
                        when_true,
                        when_false,
                        ..
                    } => {
                        1 + [when_true, when_false]
                            .into_iter()
                            .flatten()
                            .map(|a| steps(a))
                            .sum::<usize>()
                    }
                    _ => 0,
                })
                .sum()
        }
        fn block(b: &Block) -> usize {
            steps(&b.steps)
                + match &b.end {
                    End::Branch {
                        when_true,
                        when_false,
                        ..
                    } => {
                        1 + [when_true, when_false]
                            .into_iter()
                            .flatten()
                            .map(|b| block(b))
                            .sum::<usize>()
                    }
                    _ => 0,
                }
        }
        block(&self.root)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Blocked {
    /// No settled derived fact made progress on either arm.
    NoSplit,
    /// The configured split depth stopped branching on this path after the
    /// work allowed without a branch: a search limit, not a finding.
    SplitDepth { bound: usize },
    /// The configured split count stopped branching, likewise.
    Splits { bound: usize },
}
#[derive(Debug)]
pub enum Problem {
    InputDomains(Vec<q::InputDomainIssue>),
    Context(q::PlanningContext),
    /// Derived facts this feasible path could not settle. `rules` are their
    /// remaining rules on the path.
    Blocked {
        path: PathFacts,
        facts: Vec<AtomKey>,
        rules: Vec<(AtomKey, RuleKey)>,
        reason: Blocked,
        /// Why proofs could not settle groups of these facts on the path.
        unsettled: Vec<(Vec<AtomKey>, Unsettled)>,
        /// A processing question that was cut off on this path.
        diagnosis: Option<(&'static str, Inconclusive)>,
    },
    /// A run on this complete path (accepted, or without a hypothesis) whose
    /// computed values break an equation. `facts` names the settled facts
    /// whose rules disagree with their computed values on that input. The
    /// program may still have an interpretation there: a trusted choice
    /// under H can be the cause.
    TraceViolation {
        path: PathFacts,
        facts: Vec<AtomKey>,
        observation: denotate_check::Observation,
        /// A processing question about this input that was cut off; with
        /// no diagnosis, neither processing fault holds there.
        diagnosis: Option<(&'static str, Inconclusive)>,
    },
    /// A permitted assignment reaches this rejected terminal with H settled
    /// true by the plan's own computation (a constant, its formula or an
    /// input H): the terminal's H = false would contradict the run.
    ContradictoryRejection {
        path: PathFacts,
        observation: denotate_check::Observation,
    },
    /// An assignment this complete path computes as rejected has an
    /// interpretation of H's classification equations with H: rules left
    /// out under H (ask 39) may have affected the computed verdict.
    RejectionViolation {
        path: PathFacts,
        observation: denotate_check::Observation,
    },
    /// Lowering validation: a promise the lowering makes failed on an input
    /// before a proposed installation, which stops the build. `promise` is
    /// `ordinary totality` (every input reaching the path has an
    /// interpretation of the component's scope) or `check 2`. `choices` are
    /// the earlier choices under H in force on the path.
    LoweringViolation {
        promise: &'static str,
        path: PathFacts,
        choices: PathFacts,
        literals: PathFacts,
        observation: denotate_check::Observation,
    },
    /// Scheduling finished, but the final classification certification of
    /// this region was cut off by its limit.
    CertificationIncomplete {
        path: PathFacts,
        question: &'static str,
        cause: Inconclusive,
    },
    /// A question this path needed was cut off by its limit.
    Undecided {
        path: PathFacts,
        question: &'static str,
        cause: Inconclusive,
    },
    /// A permitted assignment reaching the path whose classification
    /// equations have no interpretation.
    NoMeaning {
        path: PathFacts,
        observation: denotate_check::Observation,
    },
    /// Two interpretations under H of one assignment reaching the path differ
    /// on a selected decision; `differing` names facts where they differ.
    Ambiguous {
        path: PathFacts,
        differing: Vec<AtomKey>,
        observation: Option<denotate_check::Observation>,
    },
    /// An accepted assignment reaching this blocked path with no model of the
    /// whole program under H (without H: no model at all).
    ProcessingNoMeaning {
        path: PathFacts,
        observation: denotate_check::Observation,
    },
    /// Two whole-program models under H of one assignment reaching this
    /// blocked path that differ on a selected decision.
    ProcessingAmbiguous {
        path: PathFacts,
        differing: Vec<AtomKey>,
        observation: denotate_check::Observation,
    },
    /// No order exists on this path: once scheduling and splits were
    /// exhausted, its open facts still wait on each other through a
    /// precedence fact (like a DSL compiler's "cannot sequence"). `facts`
    /// are the cycle's members and `rules` their live rules on the path.
    CannotSequence {
        path: PathFacts,
        facts: Vec<AtomKey>,
        rules: Vec<(AtomKey, RuleKey)>,
    },
    /// The declared precedence facts are not certified constant, so no plan
    /// is exported. `varies` gives an input with an interpretation of the
    /// fact's own cone making it true, then false; `empty` facts have no
    /// interpretation on any permitted input; `unresolved` facts were not
    /// decided before `cutoff`.
    Precedence {
        varies: Vec<(
            AtomKey,
            denotate_check::Observation,
            denotate_check::Observation,
        )>,
        empty: Vec<AtomKey>,
        unresolved: Vec<AtomKey>,
        cutoff: Option<Inconclusive>,
    },
}
/// A step of the build, timed from its start (a measurement, never a test
/// threshold).
#[derive(Debug, Clone)]
pub struct Event {
    pub at: std::time::Duration,
    pub what: String,
}
/// What the authored program says on the exact input of a trace
/// counterexample (A9).
#[derive(Debug, Clone)]
pub enum TraceDiagnosis {
    /// The classification itself has no model on the input: classification
    /// no-meaning, whatever the plan computed.
    ClassificationNoMeaning,
    /// The classification accepts the input and the whole program has no
    /// model with H there (no model at all without H).
    NoMeaning,
    /// Two whole-program models with H (without H when there is none)
    /// differ on these selected decisions.
    Ambiguous(Vec<GroundAtom>),
    /// Neither processing fault holds; or the cut-off question and limit.
    Unexplained(Option<(&'static str, Inconclusive)>),
}
/// Diagnose one input with the authored classification and whole-program
/// equations: its complete assignment is pinned, false inputs included, and
/// no plan value, outcome or choice enters. With a hypothesis,
/// classification existence is asked first; then processing existence, then
/// processing ambiguity if existence holds. Each question gets the engine's
/// shared work allowance afresh. `ask` is told each question before it is
/// asked.
pub fn trace_diagnosis(
    engine: &q::Engine,
    observation: &denotate_check::Observation,
    options: &q::CheckOptions,
    ask: &mut dyn FnMut(&'static str) -> Result<()>,
) -> Result<TraceDiagnosis> {
    let at = PlanPath {
        inputs: engine
            .original_program()
            .input_atoms()
            .map(|a| (a.clone(), observation.present.contains(a)))
            .collect(),
        ..Default::default()
    };
    if engine.planning_has_hypothesis() {
        ask("plan_classification_gap")?;
        match engine
            .with_fresh_work_pool()
            .plan_classification_gap(&at, options)?
        {
            Search::Exists(_) => return Ok(TraceDiagnosis::ClassificationNoMeaning),
            Search::Inconclusive(c) => {
                return Ok(TraceDiagnosis::Unexplained(Some((
                    "classification existence",
                    c,
                ))));
            }
            Search::None => {}
            Search::NotAnalysed => unreachable!(),
        }
    }
    ask("plan_processing_gap")?;
    match engine
        .with_fresh_work_pool()
        .plan_processing_gap(&at, options)?
    {
        Search::Exists(_) => return Ok(TraceDiagnosis::NoMeaning),
        Search::Inconclusive(c) => {
            return Ok(TraceDiagnosis::Unexplained(Some((
                "processing existence",
                c,
            ))));
        }
        Search::None => {}
        Search::NotAnalysed => unreachable!(),
    }
    ask("plan_processing_pair")?;
    Ok(
        match engine.with_fresh_work_pool().plan_processing_pair(&at)? {
            Search::Exists((_, differing)) => TraceDiagnosis::Ambiguous(differing),
            Search::Inconclusive(c) => {
                TraceDiagnosis::Unexplained(Some(("processing ambiguity", c)))
            }
            Search::None => TraceDiagnosis::Unexplained(None),
            Search::NotAnalysed => unreachable!(),
        },
    )
}
/// A program form the planner accepts but may be unable to finish.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Warning {
    /// At the root, this open component reads inputs directly. Every derived
    /// premise outside the component in its live rules is a settled constant.
    /// Later proofs or splits elsewhere can still settle its facts.
    /// `facts` is the cycle's size, `rules` the live rules reading inputs,
    /// `inputs` the first eight inputs read and `count` all of them.
    InputOnlyCycle {
        facts: usize,
        rules: Vec<RuleKey>,
        inputs: Vec<AtomKey>,
        count: usize,
    },
    /// An event rule reads `alias`, an undeclared fact whose rule
    /// `definition` reads a precedence fact. A proof of the alias skips the
    /// wait: a constant alias can be declared `precedence`, otherwise the
    /// wait belongs in the event rule. `event` is one fact of `rule`.
    HiddenWait {
        event: AtomKey,
        rule: RuleKey,
        alias: AtomKey,
        definition: RuleKey,
    },
    /// `rule` reads `input`, a declared result, without a positive event
    /// literal or a precedence literal in the same body.
    UnguardedRead { rule: RuleKey, input: AtomKey },
}
/// Lowering validation: why check 2 left a choice under H open on a path.
#[derive(Debug, Clone)]
pub enum Refusal {
    /// Check 2 for `fact = value` on `path` was cut off.
    Cutoff {
        path: PathFacts,
        fact: AtomKey,
        value: bool,
        cause: Inconclusive,
    },
}
/// Why a proof left a group of facts open on a path.
#[derive(Debug, Clone)]
pub enum Unsettled {
    /// A run of the path has no interpretation of the group's scope.
    NoInterpretation(denotate_check::Observation),
    /// Both values occur on the path.
    BothValues,
    /// Forcing found no constant; why (both values, or a run with no
    /// interpretation) is asked only to explain a blocked path.
    Unforced,
    /// The designated facts failed check 1 or check 2 under H. In
    /// validation mode, the check 2 refusals on this path and its ancestors
    /// (bounded).
    HypothesisChecks(Vec<Refusal>),
    /// The proof question was cut off by its limit.
    Inconclusive(Inconclusive),
}
#[derive(Debug)]
pub enum Build {
    Ready(Plan),
    NoPermittedWorlds,
    /// Every recorded problem (at most 16); no plan is exposed.
    Problems(Vec<Problem>),
    Inconclusive(CheckError),
    OracleInconclusive(Inconclusive),
}

struct Fact {
    key: AtomKey,
    ground: GroundAtom,
    input: bool,
    designated: bool,
    /// Of a precedence relation: a constant used only to order steps.
    precedence: bool,
    /// Of an event relation: true only once computed.
    event: bool,
    /// An input declared a call's result.
    result: bool,
    rules: Vec<(Vec<(A, bool)>, usize)>,
    /// Ask 39a: rules left out of a designated fact's definition: each
    /// reads H negatively and the fact itself positively. A settle step
    /// keeps them in its definition: a value chosen under H may rest on one
    /// on a run that rejects.
    left_out: Vec<(Vec<(A, bool)>, usize)>,
    readers: Vec<A>,
    /// Mentioned by exactly one ground rule instance of the program, and
    /// only positively (C3). Ranking can pass its weight to its premises.
    read_once: bool,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Known {
    Constant(bool),
    /// Computed on this path; the value differs between runs.
    Computed,
}
/// The plan's computation of a fact, over inputs and settled facts.
#[derive(Debug, PartialEq)]
enum F {
    Const(bool),
    Read(A),
    Not(Rc<F>),
    And(Vec<Rc<F>>),
    Or(Vec<Rc<F>>),
    If(A, Rc<F>, Rc<F>),
}
impl State {
    /// Drop owed facts that are settled, and release an owed fact as soon as
    /// one of its owners has a real outcome (a branch, a fix or a refinement
    /// made it constant): in that new context it is an ordinary open fact
    /// again, a proof target, and its other owners ordinary candidates.
    fn discharge(&mut self) {
        if self.owed.is_empty() {
            return;
        }
        let settled = |a: &A| self.known[*a].is_some();
        let stale = self.owed.iter().any(|(a, owners)| {
            settled(a)
                || owners
                    .iter()
                    .any(|o| self.known[*o] != Some(Known::Computed))
        });
        if !stale {
            return;
        }
        let mut owed = (*self.owed).clone();
        owed.retain(|a, owners| {
            self.known[*a].is_none()
                && owners
                    .iter()
                    .all(|o| self.known[*o] == Some(Known::Computed))
        });
        self.set_owed(owed);
    }
    /// Replace the owed facts: recount the owners, reopen proof failures of
    /// components whose open heads become eligible again, and bump the tag
    /// epoch.
    fn set_owed(&mut self, owed: BTreeMap<A, BTreeSet<A>>) {
        let mut counts = BTreeMap::new();
        for owners in owed.values() {
            for o in owners {
                *counts.entry(*o).or_insert(0) += 1;
            }
        }
        // A component may have failed while only its untagged heads were
        // offered. Reopen it when an open head becomes eligible again.
        self.failed.retain(|group, _| {
            !group.iter().any(|a| {
                self.known[*a].is_none() && self.owed.contains_key(a) && !owed.contains_key(a)
            })
        });
        self.owed = Rc::new(owed);
        self.owners = Rc::new(counts);
        self.tags += 1;
    }
    /// Ask 32: release one class of owners together. Their facts stay open,
    /// for rules and proofs; the owners are remembered with what they
    /// released, so a real branch on one stays available if those facts
    /// stay open and nothing else progresses.
    fn release(&mut self, members: &BTreeSet<A>) {
        let mut owed = (*self.owed).clone();
        let mut freed: BTreeMap<A, Vec<A>> = BTreeMap::new();
        owed.retain(|a, owners| {
            for o in owners.iter().filter(|o| members.contains(o)) {
                freed.entry(*o).or_default().push(*a);
            }
            owners.retain(|o| !members.contains(o));
            !owners.is_empty()
        });
        Rc::make_mut(&mut self.released).extend(freed);
        self.set_owed(owed);
    }
    /// A released owner whose released facts are still open, first released
    /// first: the late demand's last real branch after a class release.
    fn released_owner(&self) -> Option<A> {
        self.released
            .iter()
            .find(|(o, facts)| {
                self.known[*o] == Some(Known::Computed)
                    && facts.iter().any(|a| self.known[*a].is_none())
            })
            .map(|(o, _)| *o)
    }
    /// Owners with open owed facts, in the order their selectors joined.
    fn owing(&self) -> Vec<A> {
        self.joined
            .iter()
            .copied()
            .filter(|o| self.owners.contains_key(o) && self.known[*o] == Some(Known::Computed))
            .collect()
    }
    /// A split outcome or fix makes computed `a` constant on this path. Its
    /// computed readers are rechecked at the next evaluation.
    fn make_constant(&mut self, a: A, value: bool) {
        self.known[a] = Some(Known::Constant(value));
        self.unrefined.push(a);
    }
    /// The path and choices a shared discovery answer depends on, by count.
    fn context(&self) -> (usize, usize) {
        (self.outcomes.len(), self.assumed.len() + self.guarded.len())
    }
    /// The path context of a last-resort choice under H.
    /// The open count, outcomes, choices, carried choices and the tags of
    /// joined selectors (C7): a change in tags reopens memos too.
    fn context_key(&self) -> Context {
        (
            self.open,
            self.outcomes.len(),
            self.assumed.len(),
            self.guarded.len(),
            self.tags,
        )
    }
}
/// A path context for memos: open facts, outcomes, choices under H,
/// carried choices, and the tag epoch of joined selectors.
type Context = (usize, usize, usize, usize, usize);
#[derive(Clone)]
struct State {
    /// Facts a joined selector still owes (C7): settled on one arm of its
    /// join only and not proved on the parent path, with their owners.
    /// Excluded as proof targets while owed.
    owed: Rc<BTreeMap<A, BTreeSet<A>>>,
    /// Owners with open owed facts, by count. An owner is not a split
    /// candidate; once independent work is exhausted it is branched on.
    owners: Rc<BTreeMap<A, usize>>,
    /// Selectors joined along this continuation, in order: never joined
    /// again on it.
    joined: Rc<Vec<A>>,
    /// Bumped whenever owed facts or owners change.
    tags: usize,
    /// Owners released by class (ask 32), with the facts they owed.
    released: Rc<Vec<(A, Vec<A>)>>,
    known: Vec<Option<Known>>,
    formula: Vec<Option<Rc<F>>>,
    /// Computed split/fix (or join selector) that established a raw input.
    /// Use the derived prerequisite when simplifying a subsequent step.
    input_source: BTreeMap<A, A>,
    /// Settled derived facts in the order they were settled.
    order: Vec<A>,
    /// Computed facts made constant on this path (a split outcome, a fix or
    /// a refinement) whose computed readers are not yet rechecked.
    unrefined: Vec<A>,
    /// Computed facts whose saved computation folds to a constant on this
    /// path, in order. They keep their step and formula; a trial restores
    /// them on undo.
    refined: Vec<A>,
    /// Readers that a join's computation adds beyond the authored rules:
    /// each joined fact under every fact its formula reads, its selector
    /// included.
    dependents: Rc<BTreeMap<A, Vec<A>>>,
    outcomes: Vec<(A, bool)>,
    /// Literals settled directly under H on this path.
    assumed: Vec<(A, bool)>,
    /// Settled facts whose equations the accepted-trace check must compare:
    /// proof installations (H and choices under H included) and joined
    /// facts. A fact computed from its own rules on the plan's values
    /// satisfies its equation by construction.
    checked: BTreeSet<A>,
    /// Choices under H made on a join's arm and carried into its
    /// continuation, as `(fact, value, guard, guard value)`: the fact has
    /// the value on the runs that took that arm.
    guarded: Vec<(A, bool, A, bool)>,
    open: usize,
    /// Facts settled on this path: by rules (joins included), by proof, and
    /// directly under H.
    settled_by: [usize; 3],
    /// Proof scopes that failed on this path's outcomes and choices, and why.
    failed: BTreeMap<Vec<A>, Unsettled>,
    /// Whether the path's acceptance was asked; the answer depends only on
    /// the outcomes.
    acceptance_asked: bool,
    /// Rejection is established on H's cone for every run of the path.
    rejected: bool,
    /// Classification existence and ambiguity are answered for every
    /// assignment of the path (region by region, through joins).
    certified: bool,
    /// Classification existence is proved for every assignment reaching this
    /// path: a check 2 here or on an ancestor found an interpretation in a
    /// scope holding H's equations, or every arm of a join was covered.
    existence: bool,
    /// The last sweep of optional proofs stopped at its budget.
    paused: bool,
    /// Open facts when a split by rules alone was last sought and none found.
    structural_none: Option<usize>,
    /// The path context in which a one-sided turn waited for the fallback
    /// under H (ask 35), so that the turn is chosen again once it is spent.
    one_sided: Option<Context>,
    /// Ask 39b: rules left out on this path and below as covered under H,
    /// as (fact, rule position).
    covered: Rc<BTreeSet<(A, usize)>>,
    /// Ask 42: wait-cycle facts whose coverage was asked, by branch context
    /// and rule shape (each live rule's position and signed residual body).
    coverage_tried: Rc<BTreeSet<CoverageShape>>,
    /// Rules were left out on this path or an arm joined into it (covered
    /// under H, ask 39b) or premises were left out as implied (ask 43): the
    /// complete leaf's rejected inputs are checked against H.
    omits: bool,
    /// The path context in which the converging work (asks 41 to 43) last
    /// found nothing: not asked again until the state changes.
    converged: Option<Context>,
    /// Ask 41: the frontier facts of the last full convergence pass on this
    /// path, inherited by its arms. Cleared on progress, pause or cutoff.
    frontier_seen: Option<Rc<BTreeSet<A>>>,
    /// The last convergence pass skipped the cycle's proofs, coverage and
    /// formula proofs for an unchanged frontier: a full pass is due before
    /// the path stops.
    frontier_skipped: bool,
    /// Ask 43: conclusive refusals by branch context, fact and rule shape.
    implied_tried: Rc<BTreeSet<ImpliedShape>>,
    /// Ask 45: permitted input assignments known to reach this path, each
    /// with H's value where an acceptance question witnessed it.
    retained_runs: Rc<Vec<RetainedRun>>,
    /// Literals under H attempted since S last grew (`order.len()`): check 1
    /// disagreed or a check was cut off. Check 1's scope grows with S, so
    /// they are asked again once S does.
    attempted: BTreeMap<(A, bool), usize>,
    /// Check 2 refusals on this path and its ancestors, for a blocked
    /// path's diagnosis; at most eight.
    refusals: Vec<Refusal>,
    /// The shared ordinary discovery for this path and choices (outcomes
    /// and choices under H, by count): the facts it showed to vary, kept on
    /// a cutoff, or `None` when it found no run. Asked once per path and
    /// choices.
    ordinary_discovery: Option<((usize, usize), bool, Option<Discovered>)>,
    /// Ask 41: the wait-cycle pass's own discovery, by path context and
    /// scope (the components selected), apart from the frontier's.
    cycle_discovery: Option<Rc<CycleDiscovery>>,
    /// The models the branch's last discovery kept. A later discovery on
    /// this path or below offers them back; the checker replays each against
    /// its own question, so a stale model only costs its replay.
    discovery_models: Rc<[q::DiscoveryModel]>,
    /// Deferred downstream components get their turn: proofs over every
    /// open component, not only the knot's.
    downstream: bool,
    /// Open facts when the deferred components last had their turn.
    downstream_tried: Option<usize>,
    /// The path context (open facts, outcomes, choices under H, carried
    /// choices) in which the last-resort choice under H found nothing, and
    /// one in which a paused fallback sweep resumes before any split trial.
    fallback_tried: Option<Context>,
    fallback_paused: Option<Context>,
    /// The path context and scheduling turn last checked for bulk fixes.
    bulk_tried: Option<(Context, bool)>,
    /// Candidates a bulk fix showed to vary on this path, valid while the
    /// path has the recorded number of outcomes. A fix adds outcomes that
    /// hold on every reachable input, so it leaves the reachable inputs and
    /// these facts' variation unchanged; a split's outcome does not.
    shown_varying: (usize, BTreeSet<A>),
    /// The discovery's candidates under H, with the targets it covered, for
    /// the outcomes and carried choices (by count) it was asked under. A
    /// choice under H holds in every H-model, so it leaves the answer valid.
    discovered: Option<((usize, usize), BTreeSet<A>, Vec<(GroundAtom, bool)>)>,
}
/// What taking a split leaves: a joined path to continue, or the arms'
/// finished block (`None`: a problem was recorded).
enum Taken {
    Continue(State, Vec<Step>),
    Done(Option<Block>),
}
/// A classification question a region still owes after scheduling.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Owed {
    Existence,
    Ambiguity,
}
/// One region's outstanding classification question, asked once the whole
/// schedule is built.
struct Obligation {
    /// The region's branch outcomes; a mixed leaf's remainder adds H = false.
    at: PathFacts,
    path: PlanPath,
    /// The region's location and progress when it was recorded.
    frontier: String,
    owed: Owed,
}
/// The B1 probes of one ranking: the heavy frontier weight in play, and
/// each probed candidate's resolved weight on its true and false arms.
#[derive(Default)]
struct Probes {
    total: usize,
    results: Vec<(A, [Option<usize>; 2])>,
}
/// Rules-only trial work (C9): time spent deriving implied inputs,
/// installing them (or replaying their cached effect), refining computed
/// readers, settling open readers and undoing; implied input sets seen,
/// distinct per ranking, shared by several arms; cache entries built, the
/// facts they hold, and hits.
#[derive(Default)]
struct TrialWork {
    derive: Duration,
    install: Duration,
    refine: Duration,
    settle: Duration,
    undo: Duration,
    sets: usize,
    distinct: usize,
    shared: usize,
    built: usize,
    stored: usize,
    hits: usize,
    declined: usize,
    incompatible: usize,
}
/// The effect of an implied input set on one ranking's parent state, with
/// no candidate installed (C9): the facts it refined and those it settled,
/// in order, and the counts after it. Replayed under another selector, its
/// inputs are bound to that selector.
struct InputEffect {
    /// The input set, compared in full on a hash match.
    key: Vec<(A, bool)>,
    refined: Vec<(A, Option<Known>)>,
    /// A settled fact keeps its formula only while computed.
    settled: Vec<(A, Option<Known>, Option<Rc<F>>)>,
    open: usize,
    settled_by: [usize; 3],
    /// Retained rows, as charged against the ranking's storage bound.
    rows: usize,
}
/// A turn's shortlist and the rules-only gains of its candidates, best
/// first, before peel or probes order them.
struct Scored {
    frontier: BTreeSet<A>,
    candidates: Vec<A>,
    rules: Vec<(A, [usize; 2])>,
}
impl Scored {
    fn empty() -> Self {
        Scored {
            frontier: BTreeSet::new(),
            candidates: vec![],
            rules: vec![],
        }
    }
    /// Leave out a candidate that cannot be taken, before it is probed.
    fn without(mut self, c: A) -> Self {
        self.candidates.retain(|x| *x != c);
        self.rules.retain(|(x, _)| *x != c);
        self
    }
}
/// What a locked frontier asks for (asks 31 and 32).
enum Unlock {
    None,
    Released,
    Branch(A),
}
/// One frontier fact as a trial arm leaves it (ask 32): its live residual
/// rules while open, its constant, or its computation and prerequisites.
#[derive(PartialEq)]
enum Observed {
    Open(Vec<Vec<(A, bool)>>),
    Constant(bool),
    Computed(Option<Rc<F>>, BTreeSet<AtomKey>),
}
/// A component whose own forcing (or single-scope discovery) supplied
/// literals, waiting for its original-witness and totality checks.
struct Forced {
    key: Vec<A>,
    targets: Vec<GroundAtom>,
    literals: Vec<(GroundAtom, bool)>,
    /// Discovery's agreement alone supplied the literals.
    direct_only: bool,
}
/// A retained run (ask 45): input values by fact, and H's witnessed value.
type RetainedRun = (Rc<BTreeMap<A, bool>>, Option<bool>);
/// Retained runs per path, at most.
const RETAINED_RUNS: usize = 16;
/// What identifies a state's wait graph (ask 45): outcomes, choices,
/// carried choices, settled and refined counts, and the context epoch.
type CycleKey = (Vec<(A, bool)>, Vec<(A, bool)>, usize, usize, usize, usize);
/// What identifies a ranking probe's question (ask 45).
type ProbeKey = (A, bool, Vec<(A, bool)>, Vec<(A, bool)>, usize, Vec<A>);
/// The wait-cycle pass's discovery (ask 41): its path context, the facts
/// of the components it covered, and what it found.
type CycleDiscovery = ((usize, usize), BTreeSet<A>, Option<Discovered>);
/// A coverage attempt (ask 42): the branch context, the fact, and each live
/// rule's position with its signed residual body.
type CoverageShape = ((usize, usize), A, Vec<(usize, Vec<(A, bool)>)>);
/// A formula proof's live rules (ask 43): per rule, its position, signed
/// computed operands and signed open premises.
type ImpliedRules = Vec<(usize, Vec<(A, bool)>, Vec<(A, bool)>)>;
/// A formula proof asked (ask 43), by branch context, fact and rule shape
/// (the rules with their operands and open premises sorted).
type ImpliedShape = ((usize, usize), A, ImpliedRules);
/// Forced components whose checks share one union question (ask 30).
const BATCH: usize = 64;
/// Scopes per batched forcing question of the wait-cycle pass (ask 41).
const BATCH_SCOPES: usize = 256;
/// The parent proof pass of a join (C7): offered targets, their scopes,
/// facts proved, and time in discovery, forcing, original-witness and
/// totality questions.
#[derive(Default)]
struct JoinProofs {
    eligible: usize,
    scopes: usize,
    proved: usize,
    spent: [Duration; 4],
    /// Ask 33: batched forcing questions, their solver calls, the scopes
    /// they left to their own question, and batches not asked because their
    /// context needs each scope's own encoding.
    batches: usize,
    batch_solves: usize,
    alone: usize,
    unsupported: usize,
}
/// A ranking: candidates best first, each with its rules-only gains and
/// whether a probe found it two-sided; whether any probe of this ranking
/// did (C5); and a near-complete split taken without probes (C8).
struct Ranking {
    order: Vec<(A, [usize; 2], bool)>,
    two_sided: bool,
    peel: Option<A>,
    /// What the order came from, for a retry without a failed peel.
    scored: Scored,
}
/// A turn's candidates: splits, and fixes asked in one question.
struct Shortlists {
    split: Vec<A>,
    fix: Vec<A>,
    /// Facts read once whose split weight passed to what they read (C3).
    through: Vec<A>,
}
struct Arm {
    state: State,
    steps: Vec<Step>,
    /// Facts open before the split that the arm settled.
    settled: BTreeSet<A>,
}
struct Flow<'e> {
    /// The caller's deadline cancelled the build: a cancellation is then a
    /// deadline stop, with the caller's time limit.
    expired: &'e AtomicBool,
    timeout: Duration,
    engine: &'e q::Engine,
    options: &'e Options,
    work: Work<'e>,
    /// At least one designated escape was removed from the planner's rules.
    has_omitted_escape: bool,
    facts: Vec<Fact>,
    index: BTreeMap<GroundAtom, A>,
    /// Only exclusive groups of raw inputs in this verification's contract.
    exclusive: Vec<Vec<A>>,
    /// Whether some declaration or selected assumption also requires one
    /// member of each exclusive group (at least one).
    covered: Vec<bool>,
    memberships: BTreeMap<A, Vec<usize>>,
    sources: Vec<RuleKey>,
    hypothesis: Option<A>,
    calls: usize,
    splits: usize,
    problems: Vec<Problem>,
    omitted: usize,
    /// Classification questions answered for every permitted assignment.
    existence_known: bool,
    ambiguity_known: bool,
    start: Instant,
    events: &'e mut Vec<Event>,
    /// Checker questions asked, by kind.
    asked: BTreeMap<&'static str, usize>,
    /// The path being planned and the last question asked, for a limit.
    at: PathFacts,
    last: &'static str,
    /// Calls made when the current sweep of optional proofs began.
    sweep: usize,
    /// A taken split's arms finish their proofs without yielding.
    finishing: bool,
    /// Proof questions by kind and literal, with the path of each ask: the
    /// work repeated across paths, for the scheduling comparison.
    ledger: BTreeMap<(&'static str, Vec<(AtomKey, Option<bool>)>), Vec<(PathFacts, bool)>>,
    /// Propagating a split candidate's trial arm.
    trial: bool,
    /// Classification existence questions answered by earlier evidence, by
    /// source.
    reused: BTreeMap<&'static str, usize>,
    /// The path being planned and its progress, for a stop.
    frontier: String,
    /// Classification questions owed by leaves and join arms, asked once
    /// scheduling has finished.
    pending: Vec<Obligation>,
    /// Rules-only split trials run, and their time.
    trials: (usize, std::time::Duration),
    /// Where rules-only trial time goes, and the input-set cache (C9).
    trial_work: TrialWork,
    /// Full trial arms run to choose a split (C5).
    full_trials: usize,
    /// Join attempts per selector (C7), to tell repeated ones apart.
    joins: BTreeMap<A, usize>,
    /// A confirmed lowering violation stopped the build.
    halted: bool,
    /// Reset at the start of convergence. An optional question can run
    /// out of work without interrupting the rest of the pass.
    pass_cut_off: bool,
    /// The last shortlist: frontier premises, and candidates before the cap.
    shortlist: (usize, usize),
    /// A shortlist in the current path context dropped a split candidate.
    truncated: bool,
    /// The rules-only gains of the last ranked turn, per arm (ask 35).
    turn_gains: Vec<(A, [usize; 2])>,
    /// Ask 45: facts whose grouped existence questions were asked again in
    /// their own scope.
    local_rechecks: usize,
    /// Ask 45: the wait cycles of the last state asked, by its outcomes,
    /// choices, settled and refined counts and context epoch.
    cycle_cache: Option<(CycleKey, Rc<BTreeSet<A>>)>,
    /// Ask 45: ranking probe answers by query (selector and value, outcomes,
    /// choices, carried choices and targets): the targets forced, or `None`
    /// for a question with no interpretation. Cut-off answers are not retained.
    probe_answers: BTreeMap<ProbeKey, Option<BTreeSet<A>>>,
    /// Ask 45: wait cycles and probe answers reused.
    reuses: [usize; 2],
    /// Ask 45: B2 candidates and acceptance questions answered by retained
    /// witnesses.
    retained_hits: [usize; 2],
    /// Facts the run and correspondence walks evaluated since last charged
    /// to the work allowance (asks 43, 45).
    evaluated: std::cell::Cell<usize>,
    /// Facts read once (C3) left out of a split shortlist in the current
    /// path context: a wait cycle they feed was not searched exhaustively.
    passed: BTreeSet<A>,
    /// The last ranking probes (B1) and the path context they were asked
    /// in: each probed candidate's weight resolved on its true and false
    /// arms, `None` where the probe gave no answer.
    probed: Option<(
        PathFacts,
        Context,
        Vec<(usize, A)>,
        Vec<(A, [Option<usize>; 2])>,
    )>,
    /// Paths a configured split limit stopped, by resource: the bound, the
    /// number of paths and the first few, for one summary event.
    limit_stops: BTreeMap<&'static str, (usize, usize, Vec<String>)>,
    /// The engine for value questions: the certified precedence constants
    /// substituted, or `None` with no precedence facts declared.
    values: Option<q::Engine>,
}

impl Planner<'_> {
    /// One whole-program plan for this verification. Scheduling starts from
    /// the program; no output list is needed. Facts of the relations in
    /// `options.hypothesis_settles` may be settled under H.
    pub fn build(&self, options: &Options) -> Result<Build> {
        self.build_inner(options, &mut vec![], None)
    }
    /// As `build`, with the timed steps of the build: probe answers and
    /// cutoffs, splits, witnesses and undecided questions, in order.
    pub fn build_with_events(&self, options: &Options) -> Result<(Build, Vec<Event>)> {
        let (build, events, _) = self.build_with_diagnostics(options)?;
        Ok((build, events))
    }
    /// As `build_with_events`, with warnings about program forms the planner
    /// accepts but may be unable to finish. The root scan uses the remaining
    /// budget after the verdict. It may be omitted if a limit is reached.
    pub fn build_with_diagnostics(
        &self,
        options: &Options,
    ) -> Result<(Build, Vec<Event>, Vec<Warning>)> {
        let (mut events, mut warnings) = (vec![], vec![]);
        let build = self.build_inner(options, &mut events, Some(&mut warnings))?;
        Ok((build, events, warnings))
    }
    /// The caller's time limit only cancels the build: its questions see no
    /// deadline, so what they do is decided by counted budgets, and a
    /// watchdog stops the build when the caller's time runs out or the
    /// caller cancels. Reaching the deadline is reported as a deadline stop.
    fn build_inner(
        &self,
        options: &Options,
        events: &mut Vec<Event>,
        warnings: Option<&mut Vec<Warning>>,
    ) -> Result<Build> {
        self.limits.cancellation.check()?;
        let mut limits = self.limits.clone();
        let deadline = match (
            Instant::now().checked_add(self.limits.timeout),
            self.limits.run_deadline,
        ) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (a, b) => a.or(b),
        };
        let deadline_stop = || {
            Ok(Build::Inconclusive(CheckError::deadline(
                "plan construction",
                self.limits.timeout,
            )))
        };
        if deadline.is_some_and(|d| Instant::now() >= d) {
            return deadline_stop();
        }
        limits.timeout = UNBOUNDED;
        limits.run_deadline = None;
        limits.cancellation = Default::default();
        let expired = AtomicBool::new(false);
        let result = std::thread::scope(|scope| {
            let (done, finished) = std::sync::mpsc::channel::<()>();
            let (build, caller) = (&limits.cancellation, &self.limits.cancellation);
            let expired = &expired;
            scope.spawn(move || {
                loop {
                    if caller.check().is_err() {
                        build.cancel();
                        return;
                    }
                    if deadline.is_some_and(|d| Instant::now() >= d) {
                        expired.store(true, Ordering::Relaxed);
                        build.cancel();
                        return;
                    }
                    let wait = deadline.map_or(WATCH, |d| {
                        d.saturating_duration_since(Instant::now()).min(WATCH)
                    });
                    match finished.recv_timeout(wait) {
                        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
                        _ => return,
                    }
                }
            });
            let result = self.build_program(&limits, expired, options, events, warnings);
            drop(done);
            result
        });
        // Before publication: a caller that cancelled gets no result, even
        // if the build finished before the watchdog saw it. Past the
        // deadline only a stop that names its findings is kept.
        self.limits.cancellation.check()?;
        let expired =
            expired.load(Ordering::Relaxed) || deadline.is_some_and(|d| Instant::now() >= d);
        match result {
            Err(e @ (CheckError::LimitExceeded { .. } | CheckError::Deadline { .. })) => {
                Ok(Build::Inconclusive(e))
            }
            Err(CheckError::Cancelled) if expired => deadline_stop(),
            Ok(Build::Problems(p)) => Ok(Build::Problems(p)),
            Ok(_) if expired => deadline_stop(),
            other => other,
        }
    }
    fn build_program(
        &self,
        limits: &Limits,
        expired: &AtomicBool,
        options: &Options,
        events: &mut Vec<Event>,
        warnings: Option<&mut Vec<Warning>>,
    ) -> Result<Build> {
        let start = Instant::now();
        let engine = match q::Engine::prepare_for_planning(
            self.corpus,
            &self.domains,
            self.keys,
            self.verification,
            limits,
            self.queries.clone(),
            &[],
        )? {
            q::Preparation::Ready(e) => e,
            q::Preparation::InputDomains(issues) => {
                return Ok(Build::Problems(vec![Problem::InputDomains(issues)]));
            }
            q::Preparation::Inconclusive(c) => return Ok(Build::OracleInconclusive(c)),
        };
        let audits = engine.assumption_analysis(&q::CheckOptions {
            max_worlds: options.meaning.max_worlds,
            ..Default::default()
        })?;
        if audits.iter().any(|a| !a.certified()) {
            let invalid = audits.iter().any(|a| a.failed());
            return Ok(Build::Problems(vec![Problem::Context(
                q::PlanningContext {
                    outcome: if invalid {
                        q::PathOutcome::Invalid
                    } else {
                        q::PathOutcome::Inconclusive
                    },
                    assumptions: audits,
                    classification: None,
                    inconclusive: None,
                },
            )]));
        }
        match engine.worlds(&q::WorldQuery::default())? {
            q::WorldAnswer::NoWorld => return Ok(Build::NoPermittedWorlds),
            q::WorldAnswer::Inconclusive(c) => return Ok(Build::OracleInconclusive(c)),
            q::WorldAnswer::World(_) => {}
        }
        let mut work = Work {
            limits,
            start: Instant::now(),
            work: 0,
        };
        let g = engine.original_program();
        let v = self.corpus.verification(self.verification).unwrap();
        let designated = |a: &GroundAtom| -> Result<bool> {
            Ok(match &options.hypothesis_settles {
                Some(rs) => rs.contains(self.keys.relation(a.relation)?),
                None => false,
            })
        };
        let mut facts = vec![];
        let mut index = BTreeMap::<GroundAtom, A>::new();
        let mut add = |a: &GroundAtom, input: bool, facts: &mut Vec<Fact>| -> Result<A> {
            if let Some(&i) = index.get(a) {
                return Ok(i);
            }
            let i = facts.len();
            facts.push(Fact {
                key: AtomKey::from_atom(self.keys, a)?,
                ground: a.clone(),
                input,
                designated: !input && designated(a)?,
                precedence: !input
                    && self
                        .corpus
                        .relation(a.relation)
                        .is_some_and(|r| r.precedence),
                event: !input && self.corpus.relation(a.relation).is_some_and(|r| r.event),
                result: input && self.corpus.relation(a.relation).is_some_and(|r| r.result),
                rules: vec![],
                left_out: vec![],
                readers: vec![],
                read_once: false,
            });
            index.insert(a.clone(), i);
            Ok(i)
        };
        let inputs: BTreeSet<&GroundAtom> = g.input_atoms().collect();
        for a in &inputs {
            work.tick(1)?;
            add(a, true, &mut facts)?;
        }
        let mut sources = vec![];
        let mut source_index = BTreeMap::new();
        let hypothesis = v.options.hypothesis.map(|r| GroundAtom::new(r, []));
        if let Some(h) = &hypothesis {
            add(h, false, &mut facts)?;
        }
        for r in g.rules() {
            work.tick(r.body.len() + 1)?;
            let head = add(&r.head.atom, false, &mut facts)?;
            let mut body = vec![];
            for l in &r.body {
                let b = add(&l.term.atom, inputs.contains(&l.term.atom), &mut facts)?;
                body.push((b, l.polarity == Polarity::Positive));
            }
            let key = self.keys.rule(r.source)?.clone();
            let source = *source_index.entry(key.clone()).or_insert_with(|| {
                sources.push(key);
                sources.len() - 1
            });
            facts[head].rules.push((body, source));
        }
        // Ask 39a: an escape of a designated fact, a rule reading H
        // negatively and the fact positively, is dead on every accepted run
        // and supports only a value the other rules give: left out.
        let mut has_omitted_escape = false;
        if let (true, Some(h)) = (
            options.escape_under_hypothesis,
            hypothesis.as_ref().and_then(|h| index.get(h).copied()),
        ) {
            for (a, fact) in facts.iter_mut().enumerate() {
                work.tick(fact.rules.len())?;
                if !fact.designated {
                    continue;
                }
                let (escapes, retained): (Vec<_>, Vec<_>) = fact
                    .rules
                    .drain(..)
                    .partition(|(body, _)| body.contains(&(h, false)) && body.contains(&(a, true)));
                fact.rules = retained;
                has_omitted_escape |= !escapes.is_empty();
                fact.left_out = escapes;
            }
        }
        // Ground rule instances mentioning each fact, and whether any
        // mentions it negatively; repeats within one body count once.
        let mut mentions = vec![(0usize, false); facts.len()];
        for a in 0..facts.len() {
            work.tick(facts[a].rules.len())?;
            let mut read: Vec<A> = facts[a]
                .rules
                .iter()
                .flat_map(|(b, _)| b.iter().map(|(x, _)| *x))
                .collect();
            read.sort_unstable();
            read.dedup();
            for x in read {
                facts[x].readers.push(a);
            }
            for (body, _) in &facts[a].rules {
                let mut once = BTreeSet::new();
                for &(x, positive) in body {
                    if once.insert(x) {
                        mentions[x].0 += 1;
                    }
                    mentions[x].1 |= !positive;
                }
            }
        }
        for (fact, (n, negative)) in facts.iter_mut().zip(mentions) {
            fact.read_once = n == 1 && !negative;
        }
        // Index each partition once. A declaration and a selected assumption
        // can both constrain the same input with different grouping columns.
        let mut partitions = BTreeMap::<_, BTreeSet<Vec<usize>>>::new();
        // Partitions some declaration or assumption also covers (at least
        // one member), for ask 32's accounting of outcomes.
        let mut covering = BTreeSet::new();
        for r in self.corpus.relations() {
            if let Some(c) = &r.input_cardinality {
                if c.kind.has_uniqueness() {
                    partitions
                        .entry(r.id)
                        .or_default()
                        .insert(c.group_by.clone());
                }
                if c.kind.has_coverage() {
                    covering.insert((r.id, c.group_by.clone()));
                }
            }
        }
        for id in &v.assumptions {
            let r = &self.corpus.assumption(*id).unwrap().restriction;
            if r.kind().has_uniqueness() {
                partitions
                    .entry(r.relation())
                    .or_default()
                    .insert(r.group_by().to_vec());
            }
            if r.kind().has_coverage() {
                covering.insert((r.relation(), r.group_by().to_vec()));
            }
        }
        let mut groups = BTreeMap::new();
        for (i, fact) in facts.iter().enumerate().filter(|(_, f)| f.input) {
            let atom = &fact.ground;
            if let Some(keys) = partitions.get(&atom.relation) {
                for (partition, columns) in keys.iter().enumerate() {
                    work.tick(columns.len() + 1)?;
                    let key: Vec<_> = columns.iter().map(|c| atom.arguments[*c]).collect();
                    let covered = covering.contains(&(atom.relation, columns.clone()));
                    groups
                        .entry((atom.relation, partition, key))
                        .or_insert_with(|| (Vec::new(), covered))
                        .0
                        .push(i);
                }
            }
        }
        let (exclusive, covered): (Vec<_>, Vec<_>) =
            groups.into_values().filter(|(g, _)| g.len() > 1).unzip();
        let mut memberships = BTreeMap::<_, Vec<usize>>::new();
        for (i, members) in exclusive.iter().enumerate() {
            work.tick(members.len())?;
            for a in members {
                memberships.entry(*a).or_default().push(i);
            }
        }
        let hypothesis = hypothesis.map(|h| index[&h]);
        let engine = engine.planning_configured(&q::CheckOptions {
            max_worlds: options.meaning.max_worlds,
            ..options.completion_search.clone()
        })?;
        let mut flow = Flow {
            expired,
            timeout: self.limits.timeout,
            engine: &engine,
            has_omitted_escape,
            options,
            work,
            facts,
            index,
            exclusive,
            covered,
            memberships,
            sources,
            hypothesis,
            calls: 0,
            splits: 0,
            problems: vec![],
            omitted: 0,
            existence_known: hypothesis.is_none(),
            ambiguity_known: hypothesis.is_none(),
            start,
            events,
            asked: BTreeMap::new(),
            at: vec![],
            last: "preparation",
            sweep: 0,
            finishing: false,
            ledger: BTreeMap::new(),
            trial: false,
            reused: BTreeMap::new(),
            frontier: String::new(),
            pending: vec![],
            trials: (0, std::time::Duration::ZERO),
            trial_work: TrialWork::default(),
            full_trials: 0,
            joins: BTreeMap::new(),
            halted: false,
            pass_cut_off: false,
            shortlist: (0, 0),
            truncated: false,
            turn_gains: vec![],
            local_rechecks: 0,
            cycle_cache: None,
            probe_answers: BTreeMap::new(),
            reuses: [0, 0],
            retained_hits: [0, 0],
            evaluated: std::cell::Cell::new(0),
            passed: BTreeSet::new(),
            limit_stops: BTreeMap::new(),
            probed: None,
            values: None,
        };
        let build = self.schedule(&mut flow)?;
        // A diagnostic may use remaining work after the verdict has been
        // determined. Exhausting that allowance preserves the build result.
        // A stopped build (deadline or caller) skips it, keeping its findings.
        if let Some(warnings) = warnings {
            if flow.invocation_over() || limits.cancellation.check().is_err() {
                flow.event("root cycle warning scan skipped: the build was stopped".into());
            } else {
                match flow.lowering_lints().and_then(|mut found| {
                    found.extend(flow.raw_input_cycles()?);
                    Ok(found)
                }) {
                    Ok(found) => *warnings = found,
                    Err(
                        e @ (CheckError::LimitExceeded { .. }
                        | CheckError::Deadline { .. }
                        | CheckError::Cancelled),
                    ) => {
                        flow.event(format!("root cycle warning scan incomplete: {e}"));
                    }
                    Err(e) => return Err(e),
                }
            }
        }
        Ok(build)
    }

    fn schedule(&self, flow: &mut Flow<'_>) -> Result<Build> {
        let entry = flow.entry();
        flow.mark(&entry);
        flow.event(
            if flow.options.validate_lowering {
                "lowering promises validated: ordinary totality and designated check 2"
            } else {
                "lowering promises trusted: ordinary totality and designated check 2"
            }
            .into(),
        );
        if let Err(e) = flow.probe() {
            return flow.stopped(e);
        }
        if flow.problems.is_empty() {
            if let Err(e) = flow.certify_precedence() {
                return flow.stopped(e);
            }
        }
        if !flow.problems.is_empty() {
            return Ok(Build::Problems(std::mem::take(&mut flow.problems)));
        }
        let root = match flow.plan(entry, vec![], 0) {
            Ok(root) => root,
            Err(e) => return flow.stopped(e),
        };
        // Scheduling finished on every path: certify what is still owed.
        if flow.problems.is_empty() {
            flow.certify_owed()?;
        }
        flow.limit_summary();
        let asked = format!("done: {:?}", flow.asked);
        flow.event(asked);
        flow.repeats();
        if !flow.problems.is_empty() {
            return Ok(Build::Problems(std::mem::take(&mut flow.problems)));
        }
        let root = root.expect("no problem recorded, so the root block exists");
        // Every step of the tree, arm steps and branch ends included.
        let nodes = size(&root);
        if nodes > flow.options.max_nodes {
            return Err(CheckError::limit(
                "plan construction",
                "plan nodes",
                flow.options.max_nodes,
                Some(nodes),
            ));
        }
        Ok(Build::Ready(Plan {
            verification: self.keys.verification(self.verification)?.clone(),
            assumptions: self
                .corpus
                .verification(self.verification)
                .unwrap()
                .assumptions
                .iter()
                .map(|a| Ok(self.keys.assumption(*a)?.clone()))
                .collect::<Result<_>>()?,
            hypothesis: flow.hypothesis.map(|h| flow.facts[h].key.clone()),
            left_out: flow
                .facts
                .iter()
                .filter(|f| !f.left_out.is_empty())
                .map(|f| {
                    (
                        f.key.clone(),
                        f.left_out
                            .iter()
                            .map(|(_, r)| flow.sources[*r].clone())
                            .collect(),
                    )
                })
                .collect(),
            inputs: flow
                .facts
                .iter()
                .filter(|f| f.input)
                .map(|f| f.key.clone())
                .collect(),
            facts: flow
                .facts
                .iter()
                .filter(|f| !f.input)
                .map(|f| f.key.clone())
                .collect(),
            precedence: flow
                .facts
                .iter()
                .filter(|f| f.precedence)
                .map(|f| f.key.clone())
                .collect(),
            events: flow
                .facts
                .iter()
                .filter(|f| f.event)
                .map(|f| f.key.clone())
                .collect(),
            root,
            oracle_calls: flow.calls,
        }))
    }
}

impl Flow<'_> {
    fn entry(&self) -> State {
        let n = self.facts.len();
        let mut s = State {
            known: vec![None; n],
            formula: vec![None; n],
            input_source: BTreeMap::new(),
            owed: Rc::default(),
            owners: Rc::default(),
            joined: Rc::default(),
            tags: 0,
            released: Rc::default(),
            order: vec![],
            unrefined: vec![],
            refined: vec![],
            dependents: Rc::default(),
            outcomes: vec![],
            assumed: vec![],
            guarded: vec![],
            checked: BTreeSet::new(),
            open: 0,
            settled_by: [0; 3],
            failed: BTreeMap::new(),
            acceptance_asked: false,
            rejected: false,
            certified: false,
            existence: false,
            paused: false,
            structural_none: None,
            one_sided: None,
            covered: Rc::new(BTreeSet::new()),
            coverage_tried: Rc::new(BTreeSet::new()),
            omits: false,
            converged: None,
            frontier_seen: None,
            frontier_skipped: false,
            implied_tried: Rc::new(BTreeSet::new()),
            retained_runs: Rc::new(vec![]),
            attempted: BTreeMap::new(),
            refusals: vec![],
            ordinary_discovery: None,
            cycle_discovery: None,
            discovery_models: Rc::new([]),
            downstream: false,
            downstream_tried: None,
            fallback_tried: None,
            bulk_tried: None,
            shown_varying: (0, BTreeSet::new()),
            fallback_paused: None,
            discovered: None,
        };
        for (a, f) in self.facts.iter().enumerate() {
            if f.input {
                s.known[a] = Some(Known::Computed);
                s.formula[a] = Some(Rc::new(F::Read(a)));
            } else {
                s.open += 1;
            }
        }
        s
    }
    /// The loop on one path. `None`: a problem was recorded.
    fn plan(&mut self, mut s: State, mut steps: Vec<Step>, depth: usize) -> Result<Option<Block>> {
        let mut shortlist_context = None;
        let mut waiting_split = None;
        loop {
            self.mark(&s);
            let propagated = self.propagate(&mut s, &mut steps, true)?;
            self.mark(&s);
            if self.halted {
                return Ok(None);
            }
            if let Err(cause) = propagated {
                let cause = self.soft(cause)?;
                self.record(Problem::Undecided {
                    path: self.path_facts(&s),
                    question: "settlement",
                    cause,
                });
                return Ok(None);
            }
            if s.open == 0 && !self.rejected(&s) {
                let traced = match self.whole_program(&s)? {
                    Ok(traced) => traced,
                    Err(cause) => {
                        let cause = self.soft(cause)?;
                        self.record(Problem::Undecided {
                            path: self.path_facts(&s),
                            question: "whole-program equations",
                            cause,
                        });
                        return Ok(None);
                    }
                };
                // Ask 39: omitted rules must not turn an accepted input into
                // a rejection the classification equations do not make.
                if self.has_omitted_escape || s.omits || !s.covered.is_empty() {
                    match self.rejection_kept(&s)? {
                        Ok(true) => {}
                        Ok(false) => return Ok(None),
                        Err(cause) => {
                            let cause = self.soft(cause)?;
                            self.record(Problem::Undecided {
                                path: self.path_facts(&s),
                                question: "rejection verdict",
                                cause,
                            });
                            return Ok(None);
                        }
                    }
                }
                let done = format!("complete {}: {}", self.path_label(&s), self.progress(&s));
                self.event(done);
                self.owe(&s, traced)?;
                return Ok(Some(Block {
                    steps,
                    end: End::Complete,
                }));
            }
            if self.rejected(&s) {
                // H already settled on the path must not be true on a run
                // reaching the rejection.
                match self.rejection_consistent(&s)? {
                    Ok(true) => {}
                    Ok(false) => return Ok(None),
                    Err(cause) => {
                        let cause = self.soft(cause)?;
                        self.record(Problem::Undecided {
                            path: self.path_facts(&s),
                            question: "rejected terminal",
                            cause,
                        });
                        return Ok(None);
                    }
                }
                let done = format!("rejected {}: {}", self.path_label(&s), self.progress(&s));
                self.event(done);
                self.owe(&s, false)?;
                return Ok(Some(Block {
                    steps,
                    end: End::Rejected,
                }));
            }
            let limit = if depth >= self.options.max_split_depth {
                Some(Blocked::SplitDepth {
                    bound: self.options.max_split_depth,
                })
            } else {
                self.options
                    .completion_splits()
                    .filter(|bound| self.splits >= *bound)
                    .map(|bound| Blocked::Splits { bound })
            };
            // Frontier, downstream and resumed turns all contribute to the
            // same decision until a fact or a path constraint changes.
            let context = s.context_key();
            if shortlist_context != Some(context) {
                waiting_split = None;
                self.truncated = false;
                self.passed.clear();
                shortlist_context = Some(context);
            }
            // B2: computed premises of the current turn that are constant on
            // every run reaching this path are fixed together, without a
            // branch and without depth, also at a split limit.
            if self.bulk_fixes(&mut s, false)? {
                continue;
            }
            // Asks 41 to 43: converge on the wait cycles before a split.
            match self.converge(&mut s, &mut steps)? {
                Ok(true) => continue,
                Ok(false) => {}
                Err(cause) => {
                    let cause = self.soft(cause)?;
                    self.record(Problem::Undecided {
                        path: self.path_facts(&s),
                        question: "convergence",
                        cause,
                    });
                    return Ok(None);
                }
            }
            if self.halted {
                return Ok(None);
            }
            // Ask 31: a locked frontier (owed frontier facts, no independent
            // splitter) branches on an owner before a paused structural
            // turn, a downstream peel or a choice under H can decide; ask 32
            // picks the owner at a class boundary, or releases one class
            // that covers every remaining outcome.
            if limit.is_none()
                && self.options.locked_owner_first
                && !self.options.owner_after_turns
                && !s.owners.is_empty()
            {
                match self.unlock(&mut s)? {
                    Unlock::None => {}
                    Unlock::Released => continue,
                    Unlock::Branch(owner) => match self.demand(&s, owner)? {
                        Ok(Some(split)) => match self.take(s, steps, split, depth)? {
                            Taken::Continue(next, more) => {
                                s = next;
                                steps = more;
                                continue;
                            }
                            Taken::Done(block) => return Ok(block),
                        },
                        Ok(None) => {}
                        Err(cause) => {
                            let cause = self.soft(cause)?;
                            self.record(Problem::Undecided {
                                path: self.path_facts(&s),
                                question: "split trial",
                                cause,
                            });
                            return Ok(None);
                        }
                    },
                }
                if self.halted {
                    return Ok(None);
                }
            }
            // A paused sweep: a split whose arm settles facts by rules alone
            // first; otherwise the proofs resume.
            if s.paused {
                if limit.is_some() || s.structural_none == Some(s.open) {
                    continue;
                }
                match self.structural(&s)? {
                    // Ask 35: a one-sided split waits; the proofs resume.
                    Some(split) if self.defers(&s, &split)? => {
                        self.deferred_event(&s, split.0, "the proofs");
                        s.one_sided = Some(s.context_key());
                        s.structural_none = Some(s.open);
                        continue;
                    }
                    Some(split) => match self.take(s, steps, split, depth)? {
                        Taken::Continue(next, more) => {
                            s = next;
                            steps = more;
                            continue;
                        }
                        Taken::Done(block) => return Ok(block),
                    },
                    None => {
                        s.structural_none = Some(s.open);
                        continue;
                    }
                }
            }
            // A paused last-resort sweep resumes in its own context before
            // any split is tried again.
            let resuming = s.fallback_paused == Some(s.context_key());
            let chosen = match limit {
                Some(_) => None,
                None if resuming || waiting_split.is_some() => None,
                None => match self.choose(&s)? {
                    Ok(c) => c,
                    Err(cause) => {
                        let cause = self.soft(cause)?;
                        self.record(Problem::Undecided {
                            path: self.path_facts(&s),
                            question: "split trial",
                            cause,
                        });
                        return Ok(None);
                    }
                },
            };
            if self.halted {
                return Ok(None);
            }
            let mut chosen = chosen;
            // Ask 35: a turn whose splits all settle nothing by rules on
            // one arm keeps its best split while the downstream turn and the
            // fallback under H get theirs.
            let mut saved = waiting_split.take();
            if let Some(split) = chosen.take() {
                if self.defers(&s, &split)? {
                    self.deferred_event(
                        &s,
                        split.0,
                        if self.options.hypothesis_before_downstream {
                            "the fallback under H"
                        } else {
                            "the downstream turn and the fallback under H"
                        },
                    );
                    s.one_sided = Some(s.context_key());
                    saved = Some(split);
                } else {
                    chosen = Some(split);
                }
            }
            if self.halted {
                return Ok(None);
            }
            // Ask 37: a split that waits as one-sided goes to the fallback
            // under H first; downstream splits cannot cut its knot.
            let skip_downstream = saved.is_some() && self.options.hypothesis_before_downstream;
            if chosen.is_none()
                && !resuming
                && !skip_downstream
                && s.downstream_tried != Some(s.open)
            {
                // Deferred downstream work gets a turn before the path
                // blocks: the splits only downstream rules read, then the
                // deferred proofs. Frontier scheduling resumes on progress.
                let deferred = self.deferred(&s)?;
                if deferred > 0 {
                    s.downstream = true;
                    s.downstream_tried = Some(s.open);
                    let turn = format!(
                        "downstream turn at {}: {deferred} deferred components",
                        self.path_label(&s)
                    );
                    self.event(turn);
                    if self.bulk_fixes(&mut s, false)? {
                        continue;
                    }
                    let tried = match limit {
                        Some(_) => Ok(None),
                        None => self.choose(&s)?,
                    };
                    chosen = match tried {
                        Ok(c) => c,
                        Err(cause) => {
                            let cause = self.soft(cause)?;
                            self.record(Problem::Undecided {
                                path: self.path_facts(&s),
                                question: "split trial",
                                cause,
                            });
                            return Ok(None);
                        }
                    };
                    if self.halted {
                        return Ok(None);
                    }
                    // A downstream turn of one-sided splits does not hold
                    // off the fallback under H either.
                    if let Some(split) = chosen.take() {
                        if self.defers(&s, &split)? {
                            self.deferred_event(&s, split.0, "the fallback under H");
                            s.one_sided = Some(s.context_key());
                            saved.get_or_insert(split);
                        } else {
                            chosen = Some(split);
                        }
                    }
                    if chosen.is_none() {
                        waiting_split = saved;
                        continue;
                    }
                }
            }
            let mut chosen = chosen;
            // The path would block: as a last resort, a designated fact of
            // the frontier may be settled under H (A8), also at a split
            // limit. Rules and ordinary scheduling resume after a choice; an
            // exhausted fallback is not repeated in the same path context.
            // When no choice holds here, a split whose arm makes one possible
            // is taken (ranked by H discovery in the arms).
            let key = s.context_key();
            if chosen.is_none() && s.fallback_tried != Some(key) {
                if !resuming {
                    let what = format!("fallback under H at {}", self.path_label(&s));
                    self.event(what);
                    self.sweep = self.calls;
                }
                s.fallback_paused = None;
                // Ask 39b: rules covered under H leave their facts to rules.
                if !resuming {
                    match self.cover_under_hypothesis(&mut s, &mut steps, None)? {
                        Ok(true) => continue,
                        Ok(false) => {}
                        Err(cause) => {
                            let cause = self.soft(cause)?;
                            self.record(Problem::Undecided {
                                path: self.path_facts(&s),
                                question: "coverage",
                                cause,
                            });
                            return Ok(None);
                        }
                    }
                    if self.halted {
                        return Ok(None);
                    }
                }
                let settled = self.settle_under_hypothesis(&mut s, &mut steps, None)?;
                if self.halted {
                    return Ok(None);
                }
                match settled {
                    Ok(true) => continue,
                    Ok(false) if s.paused => {
                        s.fallback_paused = Some(key);
                        waiting_split = saved;
                        continue;
                    }
                    Ok(false) => s.fallback_tried = Some(key),
                    Err(cause) => {
                        let cause = self.soft(cause)?;
                        self.record(Problem::Undecided {
                            path: self.path_facts(&s),
                            question: "settlement",
                            cause,
                        });
                        return Ok(None);
                    }
                }
                if limit.is_none() {
                    chosen = match self.guided(&s)? {
                        Ok(c) => c,
                        Err(cause) => {
                            let cause = self.soft(cause)?;
                            self.record(Problem::Undecided {
                                path: self.path_facts(&s),
                                question: "split trial",
                                cause,
                            });
                            return Ok(None);
                        }
                    };
                    if self.halted {
                        return Ok(None);
                    }
                }
            }
            // Ask 35: with no progress under H, the saved split is taken; a
            // turn that waited in an earlier pass is chosen again once.
            if chosen.is_none() && limit.is_none() {
                if let Some(split) = saved.take() {
                    self.event(format!(
                        "one-sided split on {} at {}: nothing under H progressed",
                        self.label(&self.facts[split.0].key),
                        self.path_label(&s)
                    ));
                    chosen = Some(split);
                } else if s.one_sided == Some(key) && s.fallback_tried == Some(key) {
                    s.one_sided = None;
                    continue;
                }
            }
            // Ask 38: a locked frontier's owner branch, with ask 32's classes,
            // once the downstream turn and the fallback under H found nothing.
            if chosen.is_none()
                && limit.is_none()
                && self.options.locked_owner_first
                && self.options.owner_after_turns
                && !s.owners.is_empty()
            {
                match self.unlock(&mut s)? {
                    Unlock::None => {}
                    Unlock::Released => continue,
                    Unlock::Branch(owner) => match self.demand(&s, owner)? {
                        Ok(split) => chosen = split,
                        Err(cause) => {
                            let cause = self.soft(cause)?;
                            self.record(Problem::Undecided {
                                path: self.path_facts(&s),
                                question: "split trial",
                                cause,
                            });
                            return Ok(None);
                        }
                    },
                }
                if self.halted {
                    return Ok(None);
                }
            }
            // C7: once the independent work is done, a selector that still
            // owes facts is branched on again as an ordinary split, first
            // joined first; it need not settle anything here, since its
            // real outcome can make an owed proof eligible. One already
            // fixed has been discharged and scheduling resumes with it.
            if chosen.is_none() && limit.is_none() {
                s.discharge();
                let owing = s.owing().first().copied();
                if let Some(owner) = owing.or_else(|| s.released_owner()) {
                    self.event(format!(
                        "split on {} again at {}: {}",
                        self.label(&self.facts[owner].key),
                        self.path_label(&s),
                        match owing {
                            Some(_) => format!("{} facts owed", s.owners[&owner]),
                            None => "its released facts are still open".to_string(),
                        }
                    ));
                    match self.demand(&s, owner)? {
                        Ok(split) => chosen = split,
                        Err(cause) => {
                            let cause = self.soft(cause)?;
                            self.record(Problem::Undecided {
                                path: self.path_facts(&s),
                                question: "split trial",
                                cause,
                            });
                            return Ok(None);
                        }
                    }
                    if self.halted {
                        return Ok(None);
                    }
                }
            }
            let Some(split) = chosen else {
                // Ask 41: a convergence pass deferred for an unchanged
                // frontier runs in full before the path stops.
                if s.frontier_skipped && !self.halted {
                    s.frontier_skipped = false;
                    s.frontier_seen = None;
                    s.converged = None;
                    self.event(format!(
                        "convergence at {}: the deferred pass is asked before the path stops",
                        self.path_label(&s)
                    ));
                    continue;
                }
                match limit {
                    // Limit stops are summarized once per resource.
                    Some(reason) => self.limited(&s, reason),
                    None => {
                        let done =
                            format!("blocked {}: {}", self.path_label(&s), self.progress(&s));
                        self.event(done);
                    }
                }
                self.blocked(&s, limit.unwrap_or(Blocked::NoSplit))?;
                return Ok(None);
            };
            match self.take(s, steps, split, depth)? {
                Taken::Continue(next, more) => {
                    s = next;
                    steps = more;
                }
                Taken::Done(block) => return Ok(block),
            }
        }
    }
    /// Take a split: join its arms when they settle the same stuck cycle,
    /// otherwise plan each feasible arm on its own.
    fn take(
        &mut self,
        mut s: State,
        mut steps: Vec<Step>,
        (on, mut arms): (A, [Option<Arm>; 2]),
        depth: usize,
    ) -> Result<Taken> {
        // One outcome is unreachable on this path, so the fact's value is
        // fixed here: continue on the same path with the feasible arm's
        // state, no branch and no depth. Its steps hold on every run
        // reaching the path.
        if arms.iter().filter(|a| a.is_some()).count() == 1 {
            let arm = arms.into_iter().flatten().next().unwrap();
            let value = arm.state.outcomes.last().map(|(_, v)| *v).unwrap_or(false);
            self.event(format!(
                "fixed {} = {value} at {}: the other outcome is unreachable",
                self.label(&self.facts[on].key),
                self.path_label(&s)
            ));
            steps.extend(arm.steps);
            // The inputs are unchanged, but the fixed outcome and its equations
            // now constrain interpretations. Keep the feasible arm's proof
            // results under that constraint.
            return Ok(Taken::Continue(arm.state, steps));
        }
        // A trial arm stops at its sweep budget. Once its split is taken, it
        // finishes its proofs, so the join sees what each arm settles.
        for arm in arms.iter_mut().flatten() {
            if arm.state.paused {
                self.mark(&arm.state);
                self.finishing = true;
                let finished = self.propagate(&mut arm.state, &mut arm.steps, false);
                self.finishing = false;
                if let Err(cause) = finished? {
                    self.soft(cause)?;
                }
                if self.halted {
                    return Ok(Taken::Done(None));
                }
            }
            arm.settled = arm.state.order[s.order.len()..].iter().copied().collect();
        }
        if self.splits == 0 {
            let (mut computed, mut proved, mut under_h) = (0, 0, 0);
            for step in &steps {
                match step {
                    Step::Compute { .. } => computed += 1,
                    Step::Settle {
                        hypothesis: true, ..
                    } => under_h += 1,
                    Step::Settle { .. } => proved += 1,
                    Step::Join { .. } => {}
                }
            }
            self.event(format!(
                "settled before the first split: {} ({computed} by rules, {proved} by proof, {under_h} under H; {} open)",
                computed + proved + under_h,
                s.open
            ));
        }
        self.splits += 1;
        let arm = |a: &Option<Arm>| match a {
            None => "infeasible".to_string(),
            Some(a) if a.state.rejected => format!(
                "{} (gain {}, rejected)",
                a.state.open,
                s.open - a.state.open
            ),
            Some(a) => format!("{} (gain {})", a.state.open, s.open - a.state.open),
        };
        let cyclic = self.cyclic(&s)?;
        let frontier = self.frontier_facts(&s)?;
        let cycle = |a: &Option<Arm>| {
            a.as_ref().map_or(0, |a| {
                a.settled.iter().filter(|f| frontier.contains(f)).count()
            })
        };
        // Computed facts each arm refined to a constant.
        let refined = |a: &Option<Arm>| {
            a.as_ref().map_or(0, |a| {
                a.state.refined[s.refined.len()..]
                    .iter()
                    .filter(|r| !self.facts[**r].input)
                    .count()
            })
        };
        let label = format!(
            "split on {} at {}: open {} -> arms {} / {}; frontier gain {} / {} of {}; shortlist {} frontier premises of {} eligible; {} candidates before cap {}; refined {} / {}",
            self.label(&self.facts[on].key),
            self.path_label(&s),
            s.open,
            arm(&arms[0]),
            arm(&arms[1]),
            cycle(&arms[0]),
            cycle(&arms[1]),
            frontier.len(),
            self.shortlist.0.min(self.options.max_split_candidates),
            self.shortlist.0,
            self.shortlist.1,
            self.options.max_split_candidates,
            refined(&arms[0]),
            refined(&arms[1])
        );
        self.event(label);
        // C7: two feasible arms that do not reject are joined at every split.
        // Facts settled on both arms are supplied by the join; a fact settled
        // on one arm only is offered for a proof on the parent path, and
        // otherwise owed by this selector, which is branched on again once
        // the independent work is done. The same selector never joins again
        // on this continuation.
        let feasible: Vec<&Arm> = arms.iter().flatten().collect();
        let rejects = feasible.iter().any(|a| self.rejected(&a.state));
        let [settled_t, settled_f] = [0, 1].map(|i| {
            arms[i]
                .as_ref()
                .map(|a| a.settled.clone())
                .unwrap_or_default()
        });
        let both: BTreeSet<A> = settled_t.intersection(&settled_f).copied().collect();
        let one_sided: BTreeSet<A> = settled_t
            .symmetric_difference(&settled_f)
            .copied()
            .collect();
        // A selector joined before on this continuation is an ordinary
        // branch here, not a join attempt.
        let again = self.options.join_every_split && s.joined.contains(&on);
        let occurrence = if again {
            0
        } else {
            let n = self.joins.entry(on).or_insert(0);
            *n += 1;
            *n
        };
        let mut needed: [Option<Vec<Step>>; 2] = [None, None];
        let both_cyclic: BTreeSet<A> = both.intersection(&cyclic).copied().collect();
        let mut refused = if again {
            None
        } else if rejects {
            Some("an arm rejects".to_string())
        } else if self.options.branch_complete_arms && feasible.iter().any(|a| a.state.open == 0) {
            // Ask 29: a complete arm is a leaf and has nothing to share.
            Some("an arm is complete".to_string())
        } else if !self.options.join_every_split && both_cyclic.is_empty() {
            Some("no stuck cycle settled on both arms (joins of every split off)".to_string())
        } else {
            None
        };
        // Joins of every split off: the facts of a stuck cycle settled on
        // both arms are joined, as before, with nothing owed.
        let both = if self.options.join_every_split {
            both
        } else {
            both_cyclic
        };
        let one_sided = if self.options.join_every_split {
            one_sided
        } else {
            BTreeSet::new()
        };
        if !again && refused.is_none() {
            // A proof or choice private to an arm behind a supply would be
            // checked only through the head's later value: branch instead.
            let audit = self.options.join_every_split;
            let supplies = self.keys(&both);
            'arms: for (i, arm) in arms.iter().enumerate() {
                let Some(arm) = arm else { continue };
                let retained = self.needed_steps(arm, &supplies)?;
                for step in &retained {
                    if let Step::Settle { fact, .. } = step {
                        if audit && !supplies.contains(fact) {
                            refused = Some(format!(
                                "a private proof of {} behind a supply",
                                self.label(fact)
                            ));
                            break 'arms;
                        }
                    }
                }
                needed[i] = Some(retained);
            }
        }
        if again {
            // A selector branched on again: no join attempt.
        } else if let Some(reason) = refused {
            self.event(format!(
                "join on {} at {} (#{occurrence}): branched, {reason}; settled on both arms {}, on one {} (eligible 0 in 0 scopes, proved 0, owed 0); questions discovery 0 (0.00s), forcing 0 (0.00s), original witness 0 (0.00s), totality 0 (0.00s) in 0.00s",
                self.label(&self.facts[on].key),
                self.path_label(&s),
                both.len(),
                one_sided.len()
            ));
        } else {
            let parent = s.clone();
            // Certification keeps the arms' input regions apart while
            // execution shares the continuation: the continuation is
            // certified only if every feasible arm is.
            if !s.certified {
                for arm in arms.iter().flatten() {
                    self.owe(&arm.state, false)?;
                }
                s.certified = true;
            }
            // Existence evidence combines over the arms: the continuation
            // is covered only if every feasible arm is.
            s.existence |= arms.iter().flatten().all(|a| a.state.existence);
            self.join(&mut s, &mut steps, on, arms, &both, needed)?;
            if self.halted {
                return Ok(Taken::Done(None));
            }
            let before = self.asked.clone();
            let started = Instant::now();
            let mut stats = JoinProofs::default();
            // With parent proofs off, every fact one arm settled is owed.
            let pass = if self.options.join_parent_proofs {
                self.prove_at_join(&parent, &mut s, &mut steps, &one_sided, &mut stats)
            } else {
                Ok(())
            };
            let elapsed = started.elapsed();
            let JoinProofs {
                eligible,
                scopes,
                proved,
                spent,
                batches,
                batch_solves,
                alone,
                unsupported,
            } = stats;
            let asked = |q: &str| {
                self.asked.get(q).copied().unwrap_or(0) - before.get(q).copied().unwrap_or(0)
            };
            let questions = format!(
                "discovery {} ({:.2}s), forcing {} ({:.2}s), original witness {} + {} union ({:.2}s), totality {} + {} union ({:.2}s)",
                asked("plan_forced (discovery)"),
                spent[0].as_secs_f64(),
                asked("plan_forced"),
                spent[1].as_secs_f64(),
                asked("plan_exists (original witness)"),
                asked("plan_exists (original witness, union)"),
                spent[2].as_secs_f64(),
                asked("plan_total"),
                asked("plan_total (union)"),
                spent[3].as_secs_f64()
            );
            let questions = if batches + unsupported > 0 {
                format!(
                    "{questions}; forcing batches {batches} ({batch_solves} solves, {alone} scopes on their own, {unsupported} batches unsupported)"
                )
            } else {
                questions
            };
            // A limit, stop or lowering violation during the pass still
            // leaves its record.
            let stopped = match &pass {
                Err(e) => Some(match self.cause(e) {
                    Some(c) => format!("stopped by {} during parent proofs", c.resource),
                    None => "stopped during parent proofs".to_string(),
                }),
                Ok(()) if self.halted => {
                    Some("stopped by a lowering violation during parent proofs".to_string())
                }
                Ok(()) => None,
            };
            if let Some(disposition) = stopped {
                self.event(format!(
                    "join on {} at {} (#{occurrence}): {disposition}; settled on both arms {}, on one {} (eligible {eligible} in {scopes} scopes, proved {proved}); questions {questions} in {:.2}s",
                    self.label(&self.facts[on].key),
                    self.path_label(&s),
                    both.len(),
                    one_sided.len(),
                    elapsed.as_secs_f64()
                ));
            }
            pass?;
            if self.halted {
                return Ok(Taken::Done(None));
            }
            let owed: Vec<A> = one_sided
                .iter()
                .copied()
                .filter(|a| s.known[*a].is_none())
                .collect();
            if !owed.is_empty() {
                let map = Rc::make_mut(&mut s.owed);
                for a in &owed {
                    map.entry(*a).or_default().insert(on);
                }
                *Rc::make_mut(&mut s.owners).entry(on).or_insert(0) += owed.len();
            }
            if self.options.join_every_split {
                Rc::make_mut(&mut s.joined).push(on);
                s.tags += 1;
            }
            self.event(format!(
                "join on {} at {} (#{occurrence}): joined; settled on both arms {}, on one {} (eligible {eligible} in {scopes} scopes, proved {proved}, owed {}); questions {questions} in {:.2}s",
                self.label(&self.facts[on].key),
                self.path_label(&s),
                both.len(),
                one_sided.len(),
                owed.len(),
                elapsed.as_secs_f64()
            ));
            return Ok(Taken::Continue(s, steps));
        }
        let [t, f] = arms;
        let mut blocks = [None, None];
        let mut ok = true;
        for (slot, arm) in blocks.iter_mut().zip([t, f]) {
            if self.halted {
                return Ok(Taken::Done(None));
            }
            if let Some(arm) = arm {
                match self.plan(arm.state, arm.steps, depth + 1)? {
                    Some(b) => *slot = Some(Box::new(b)),
                    None => ok = false,
                }
            }
        }
        if !ok {
            return Ok(Taken::Done(None));
        }
        let [when_true, when_false] = blocks;
        Ok(Taken::Done(Some(Block {
            steps,
            end: End::Branch {
                on: self.facts[on].key.clone(),
                when_true,
                when_false,
            },
        })))
    }
    fn rejected(&self, s: &State) -> bool {
        s.rejected
    }
    /// At a rejected terminal: no permitted assignment reaching it has H
    /// settled true by the plan (a constant, its computation, or an input H
    /// with that value). Unset, H is recorded false by the terminal.
    /// `false`: recorded as a problem.
    fn rejection_consistent(
        &mut self,
        s: &State,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let Some(h) = self.hypothesis else {
            return Ok(Ok(true));
        };
        let mut path = match s.known[h] {
            None | Some(Known::Constant(false)) => return Ok(Ok(true)),
            Some(Known::Constant(true)) => self.path(s)?,
            Some(Known::Computed) if self.facts[h].input => {
                let mut path = self.path(s)?;
                path.inputs.insert(self.facts[h].ground.clone(), true);
                path
            }
            Some(Known::Computed) => {
                let mut path = self.path_with(s, &[h])?;
                path.outcomes.push((self.facts[h].ground.clone(), true));
                path
            }
        };
        path.guarded.clear();
        self.ask("plan_reachable (rejected terminal)", s)?;
        match self.questions().plan_reachable(&path)? {
            Search::None => Ok(Ok(true)),
            Search::Exists(observation) => {
                self.event(format!(
                    "rejected terminal at {}: a reaching input computes H true",
                    self.path_label(s)
                ));
                self.record(Problem::ContradictoryRejection {
                    path: self.path_facts(s),
                    observation,
                });
                Ok(Ok(false))
            }
            Search::Inconclusive(c) => Ok(Err(c)),
            Search::NotAnalysed => unreachable!(),
        }
    }
    /// On a complete path with rules left out under H: no assignment the
    /// plan computes as rejected has an interpretation of H's original
    /// classification equations with H. The path's branch outcomes and the
    /// computed H = false restrict only which assignments reach the leaf;
    /// the classification interpretation stays open (no outcome or carried
    /// choice is pinned in it). A free H is its assignment's own value, so
    /// the plan never rejects an assignment H accepts. `false`: recorded.
    fn rejection_kept(&mut self, s: &State) -> Result<std::result::Result<bool, Inconclusive>> {
        let Some(h) = self.hypothesis else {
            return Ok(Ok(true));
        };
        if self.facts[h].input || s.known[h] == Some(Known::Constant(true)) {
            return Ok(Ok(true));
        }
        let mut path = self.path_with(s, &[h])?;
        path.outcomes.push((self.facts[h].ground.clone(), false));
        path.guarded.clear();
        self.ask("plan_hypothesis (rejection verdict)", s)?;
        let answer = self.questions().plan_hypothesis(&path, true)?;
        self.event(format!(
            "rejection verdict at {}: {}",
            self.path_label(s),
            match &answer {
                Search::None => "holds",
                Search::Exists(_) => "an accepted input is rejected",
                _ => "cut off",
            }
        ));
        match answer {
            Search::None => Ok(Ok(true)),
            Search::Exists(observation) => {
                self.record(Problem::RejectionViolation {
                    path: self.path_facts(s),
                    observation,
                });
                Ok(Ok(false))
            }
            Search::Inconclusive(c) => Ok(Err(c)),
            Search::NotAnalysed => unreachable!(),
        }
    }
    /// On a complete path, every run the plan accepts (every run without a
    /// hypothesis) must satisfy the whole program's equations with the values
    /// it computes.
    fn whole_program(&mut self, s: &State) -> Result<std::result::Result<bool, Inconclusive>> {
        let mut path = self.path(s)?;
        let accepted = self.hypothesis.is_some();
        // The heads whose equations are compared, and the plan formulas
        // their comparison reads: each head's value and every operand of its
        // original equation, the path's outcomes, carried guards and
        // computed acceptance, through the formulas those values read.
        let heads: Vec<A> = s
            .order
            .iter()
            .copied()
            .filter(|a| self.options.full_trace || s.checked.contains(a))
            .collect();
        let mut needed = BTreeSet::new();
        let mut pending: Vec<A> = heads.clone();
        // Every operand of the authored equation, rules left out under H
        // (ask 39a) included: the checker encodes the whole equation.
        for &a in &heads {
            for (body, _) in self.facts[a].rules.iter().chain(&self.facts[a].left_out) {
                pending.extend(body.iter().map(|(b, _)| *b));
            }
        }
        pending.extend(s.outcomes.iter().map(|(a, _)| *a));
        pending.extend(s.guarded.iter().map(|(_, _, g, _)| *g));
        pending.extend(self.hypothesis.filter(|_| accepted));
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if self.facts[a].input || !needed.insert(a) {
                continue;
            }
            if let Some(f) = &s.formula[a] {
                reads_of(f, &mut pending, &mut self.work)?;
            }
        }
        let mut computed = vec![];
        for &a in s.order.iter().filter(|a| needed.contains(a)) {
            self.work.tick(1)?;
            computed.push((
                self.facts[a].ground.clone(),
                self.path_formula(s.formula[a].as_ref().unwrap()),
            ));
        }
        self.event(format!(
            "trace check at {}: {} of {} equations compared, {} of {} formulas encoded",
            self.path_label(s),
            heads.len(),
            s.order.len(),
            computed.len(),
            s.order.len()
        ));
        path.computed = computed;
        let heads: Vec<GroundAtom> = heads
            .iter()
            .map(|a| self.facts[*a].ground.clone())
            .collect();
        self.ask("plan_violation", s)?;
        let engine = self.questions();
        let answer = if self.options.full_trace {
            engine.plan_violation(&path, accepted)?
        } else {
            engine.plan_violation_of(&path, accepted, &heads)?
        };
        match answer {
            Search::None => Ok(Ok(true)),
            Search::Exists(observation) => {
                let facts = self.violated(s, &observation);
                self.diagnose_trace(s, facts, observation)?;
                Ok(Ok(false))
            }
            Search::Inconclusive(c) => Ok(Err(c)),
            Search::NotAnalysed => unreachable!(),
        }
    }
    /// Explain a trace counterexample by the program's own semantics on
    /// that exact input (A9, `trace_diagnosis`). Otherwise, or on a cutoff,
    /// the trace violation stands, with the cut-off question. An invocation
    /// limit still records it before the build stops.
    fn diagnose_trace(
        &mut self,
        s: &State,
        facts: Vec<AtomKey>,
        observation: denotate_check::Observation,
    ) -> Result<()> {
        let engine = self.questions();
        let options = self.check_options();
        let answer = trace_diagnosis(&engine, &observation, &options, &mut |question| {
            self.ask(question, s)
        });
        let (diagnosis, stop) = match answer {
            Ok(TraceDiagnosis::ClassificationNoMeaning) => {
                self.event("witness: classification no-meaning on the trace input".into());
                self.record(Problem::NoMeaning {
                    path: self.path_facts(s),
                    observation,
                });
                return Ok(());
            }
            Ok(TraceDiagnosis::NoMeaning) => {
                self.event("witness: processing no-meaning on the trace input".into());
                self.record(Problem::ProcessingNoMeaning {
                    path: self.path_facts(s),
                    observation,
                });
                return Ok(());
            }
            Ok(TraceDiagnosis::Ambiguous(differing)) => {
                self.event("witness: processing ambiguity on the trace input".into());
                let differing = self.differing(&differing);
                self.record(Problem::ProcessingAmbiguous {
                    path: self.path_facts(s),
                    differing,
                    observation,
                });
                return Ok(());
            }
            Ok(TraceDiagnosis::Unexplained(None)) => (None, None),
            Ok(TraceDiagnosis::Unexplained(Some((question, cause)))) => {
                let (question, cause, stop) = self.unanswered(question, cause);
                (Some((question, cause)), stop)
            }
            Err(e) => {
                let cause = self.cause(&e).ok_or(e.clone())?;
                let question = match self.last {
                    "plan_classification_gap" => "classification existence",
                    "plan_processing_pair" => "processing ambiguity",
                    _ => "processing existence",
                };
                (Some((question, cause)), Some(e))
            }
        };
        self.record(Problem::TraceViolation {
            path: self.path_facts(s),
            facts,
            observation,
            diagnosis,
        });
        match stop {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
    /// A diagnostic question's cutoff, and the invocation's stop when its
    /// limit is the invocation's own.
    fn unanswered(
        &mut self,
        question: &'static str,
        cause: Inconclusive,
    ) -> (&'static str, Inconclusive, Option<CheckError>) {
        match self.soft(cause.clone()) {
            Ok(cause) => (question, cause, None),
            Err(e) => (question, cause, Some(e)),
        }
    }
    /// The settled facts whose rules disagree with the plan's computed
    /// values on `w` (an input it omits is false); at most eight.
    fn violated(&self, s: &State, w: &denotate_check::Observation) -> Vec<AtomKey> {
        let value = self.values_on(s, w);
        s.order
            .iter()
            .filter(|a| {
                let defined = self.facts[**a]
                    .rules
                    .iter()
                    .any(|(body, _)| body.iter().all(|(b, p)| value[*b] == Some(*p)));
                value[**a] != Some(defined)
            })
            .take(8)
            .map(|a| self.facts[*a].key.clone())
            .collect()
    }
    /// Progress on a path in facts: settled by kind, and still open.
    fn progress(&self, s: &State) -> String {
        let [rules, proof, h] = s.settled_by;
        format!(
            "settled {} of {} (rules {rules}, proof {proof}, under H {h}); open {}",
            rules + proof + h,
            rules + proof + h + s.open,
            s.open
        )
    }
    /// A path's branch outcomes, readably.
    fn path_label(&self, s: &State) -> String {
        let outcomes: Vec<String> = s
            .outcomes
            .iter()
            .map(|(a, v)| format!("{} = {v}", self.label(&self.facts[*a].key)))
            .collect();
        format!("[{}]", outcomes.join(", "))
    }
    /// Record where planning is, for a stop.
    fn mark(&mut self, s: &State) {
        let at = self.path_facts(s);
        self.snapshot(at, s);
    }
    /// The path of the question about to be asked and the path's progress
    /// at that moment, together: the stop event and the structured finding
    /// read the same snapshot.
    fn snapshot(&mut self, at: PathFacts, s: &State) {
        let outcomes: Vec<String> = at
            .iter()
            .map(|(k, v)| format!("{} = {v}", self.label(k)))
            .collect();
        self.frontier = format!("[{}]: {}", outcomes.join(", "), self.progress(s));
        self.at = at;
    }
    /// A region's location and `s`'s progress, as a stop reports them.
    fn located(&self, at: &PathFacts, s: &State) -> String {
        let outcomes: Vec<String> = at
            .iter()
            .map(|(k, v)| format!("{} = {v}", self.label(k)))
            .collect();
        format!("[{}]: {}", outcomes.join(", "), self.progress(s))
    }
    /// Ask a checker question about `s`'s path.
    fn ask(&mut self, question: &'static str, s: &State) -> Result<()> {
        self.mark(s);
        self.call(question)
    }
    /// The plan's values on `w` for the inputs and the facts settled on the
    /// path (an input `w` omits is false).
    fn values_on(&self, s: &State, w: &denotate_check::Observation) -> Vec<Option<bool>> {
        fn eval(f: &F, value: &[Option<bool>]) -> bool {
            match f {
                F::Const(v) => *v,
                F::Read(a) => value[*a].unwrap_or(false),
                F::Not(f) => !eval(f, value),
                F::And(fs) => fs.iter().all(|f| eval(f, value)),
                F::Or(fs) => fs.iter().any(|f| eval(f, value)),
                F::If(a, t, e) => eval(if value[*a] == Some(true) { t } else { e }, value),
            }
        }
        let mut value: Vec<Option<bool>> = self
            .facts
            .iter()
            .map(|f| f.input.then(|| w.present.contains(&f.ground)))
            .collect();
        for &a in &s.order {
            value[a] = Some(eval(s.formula[a].as_ref().unwrap(), &value));
        }
        value
    }
    /// A readable name for an event: `relation(arguments)`.
    fn label(&self, key: &AtomKey) -> String {
        let relation = match &key.relation {
            denotate_ir::RelationKey::Named(q) => q.name.to_string(),
            other => format!("{other:?}"),
        };
        if key.arguments.is_empty() {
            relation
        } else {
            // A constant's name may be its encoded [namespace, name].
            let args: Vec<String> = key
                .arguments
                .iter()
                .map(|c| {
                    serde_json::from_str::<Vec<String>>(&c.name)
                        .ok()
                        .and_then(|parts| parts.last().cloned())
                        .unwrap_or_else(|| c.name.to_string())
                })
                .collect();
            format!("{relation}({})", args.join(", "))
        }
    }
    /// An input for an event: its true and false atoms, at most eight each.
    fn input_label(&self, w: &denotate_check::Observation) -> String {
        let names = |atoms: &BTreeSet<GroundAtom>| -> Vec<String> {
            atoms
                .iter()
                .take(8)
                .map(|g| match self.index(g) {
                    Ok(a) => self.label(&self.facts[a].key),
                    Err(_) => format!("{g:?}"),
                })
                .collect()
        };
        format!("true {:?}, false {:?}", names(&w.present), names(&w.absent))
    }
    fn event(&mut self, what: String) {
        self.events.push(Event {
            at: self.start.elapsed(),
            what,
        });
    }
    /// A cutoff of an optional question leaves it open; the invocation's own
    /// deadline stops the build.
    fn soft(&mut self, cause: Inconclusive) -> Result<Inconclusive> {
        self.pass_cut_off = true;
        if self.invocation_over() {
            return Err(CheckError::deadline(
                "plan construction",
                self.work.limits.timeout,
            ));
        }
        Ok(cause)
    }
    /// Scheduling questions use the invocation deadline without a planner
    /// time slice. The checker retains its own counted and elapsed limits.
    /// The checker for a value question: forcing and discovery may use the
    /// certified precedence constants; existence, totality, check 2,
    /// classification and trace questions keep the original equations.
    fn value_questions(&self) -> q::Engine {
        self.questions_on(self.values.as_ref().unwrap_or(self.engine))
    }
    fn questions(&self) -> q::Engine {
        self.questions_on(self.engine)
    }
    fn questions_on(&self, engine: &q::Engine) -> q::Engine {
        let e = engine.planning_probe(usize::MAX, Instant::now() + self.remaining());
        match self.options.question_work {
            Some(work) => e.with_work_pool(work),
            None => e,
        }
    }
    /// Time left before the invocation's own deadline.
    fn remaining(&self) -> std::time::Duration {
        let limits = self.work.limits;
        let local = limits.timeout.saturating_sub(self.work.start.elapsed());
        match limits.run_deadline {
            Some(d) => local.min(d.saturating_duration_since(Instant::now())),
            None => local,
        }
    }
    fn invocation_over(&self) -> bool {
        self.remaining().is_zero()
    }
    /// A limit of the invocation (its deadline or a plan allowance) stops the
    /// build: the operation and path it stopped are reported with every
    /// finding so far.
    fn stopped(&mut self, error: CheckError) -> Result<Build> {
        let error = match error {
            CheckError::Cancelled if self.expired.load(Ordering::Relaxed) => {
                CheckError::deadline("plan construction", self.timeout)
            }
            other => other,
        };
        let (phase, resource, details) = match error {
            CheckError::Deadline { phase, details } => (phase, "deadline", details),
            CheckError::LimitExceeded {
                phase,
                resource,
                details,
            } => (phase, resource, details),
            other => return Err(other),
        };
        self.limit_summary();
        self.event(format!(
            "stopped: {} by {resource} at {}; asked {:?}",
            self.last, self.frontier, self.asked
        ));
        self.repeats();
        let p = Problem::Undecided {
            path: self.at.clone(),
            question: self.last,
            cause: Inconclusive {
                phase,
                resource,
                details,
            },
        };
        self.record(p);
        Ok(Build::Problems(std::mem::take(&mut self.problems)))
    }
    fn differing(&self, atoms: &[GroundAtom]) -> Vec<AtomKey> {
        atoms
            .iter()
            .filter_map(|a| self.index.get(a).map(|i| self.facts[*i].key.clone()))
            .collect()
    }
    /// Certify the declared precedence facts constant in one question before
    /// any value question substitutes them. Anything short of a complete
    /// certificate blocks export, in both lowering modes.
    fn certify_precedence(&mut self) -> Result<()> {
        let facts: Vec<GroundAtom> = self
            .facts
            .iter()
            .filter(|f| f.precedence)
            .map(|f| f.ground.clone())
            .collect();
        if facts.is_empty() {
            return Ok(());
        }
        self.call("precedence constancy")?;
        let answer = self.questions().plan_constancy(&facts)?;
        self.event(format!(
            "precedence constancy: {} constant, {} vary, {} empty, {} unresolved, {} solves",
            answer.constant.len(),
            answer.varies.len(),
            answer.empty.len(),
            answer.unresolved.len(),
            answer.solves
        ));
        if answer.certified() {
            self.values = Some(self.engine.with_constants(&answer.constant)?);
            return Ok(());
        }
        let key = |a: &GroundAtom| self.facts[self.index[a]].key.clone();
        self.record(Problem::Precedence {
            varies: answer
                .varies
                .iter()
                .map(|(a, t, f)| (key(a), t.clone(), f.clone()))
                .collect(),
            empty: answer.empty.iter().map(key).collect(),
            unresolved: answer.unresolved.iter().map(key).collect(),
            cutoff: answer.cutoff,
        });
        Ok(())
    }
    /// With precedence constants substituted, one interpretation of the
    /// original question's scope on a run of the path, so that a proof
    /// found on the reduced equations is not witnessed by their models
    /// alone. Without substitution the proof's own model is the witness.
    fn original_witness(
        &mut self,
        s: &State,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
    ) -> Result<std::result::Result<(), Unsettled>> {
        if self.values.is_none() {
            return Ok(Ok(()));
        }
        self.ask("plan_exists (original witness)", s)?;
        Ok(
            match self
                .questions()
                .plan_exists(path, scope, literals, hypothesis)?
            {
                Search::Exists(_) => Ok(()),
                Search::None => Err(Unsettled::Unforced),
                Search::Inconclusive(c) => Err(Unsettled::Inconclusive(self.soft(c)?)),
                Search::NotAnalysed => unreachable!(),
            },
        )
    }
    /// A proof, fix or choice under H may settle `a` to `value`: never a
    /// precedence fact, and an event only to false. An event is observed,
    /// not inferred.
    fn may_prove(&self, a: A, value: bool) -> bool {
        !self.facts[a].precedence && !(self.facts[a].event && value)
    }
    /// Probe classification on every permitted assignment. A cutoff leaves
    /// the question to each complete or rejecting path.
    fn probe(&mut self) -> Result<()> {
        if self.hypothesis.is_none() {
            return Ok(());
        }
        // A counted share of the solves, so the planner keeps questions to
        // split whatever the runaway guards allow.
        let solves = self
            .options
            .classification_probe
            .unwrap_or((self.engine.planning_solves() / 8).clamp(1, 1024));
        if solves == 0 {
            self.event("probe skipped".into());
            return Ok(());
        }
        // The probes' searches share one counted work allowance.
        let probe = self
            .engine
            .planning_probe(solves, Instant::now() + self.remaining())
            .with_work_pool(self.options.classification_probe_work);
        let options = self.check_options();
        self.call("planning_classification_total")?;
        match probe.planning_classification_total(&q::RuntimePath::new(), &options)? {
            Search::None => self.existence_known = true,
            Search::Exists(observation) => {
                self.event("witness: classification no-meaning".into());
                self.record(Problem::NoMeaning {
                    path: vec![],
                    observation,
                });
                return Ok(());
            }
            // An inconclusive probe leaves existence to the paths.
            Search::Inconclusive(c) => {
                let c = self.soft(c)?;
                self.event(format!(
                    "probe cutoff: classification existence ({} {})",
                    c.phase, c.resource
                ));
            }
            Search::NotAnalysed => unreachable!(),
        }
        self.searched("classification existence");
        self.call("planning_ambiguity")?;
        match probe.planning_ambiguity(&q::RuntimePath::new(), None, None, &options)? {
            q::PathAmbiguity::None => self.ambiguity_known = true,
            q::PathAmbiguity::Pair {
                differing,
                observation,
            } => {
                self.event("witness: classification ambiguity".into());
                let differing = self.differing(&differing);
                self.record(Problem::Ambiguous {
                    path: vec![],
                    differing,
                    observation: Some(observation),
                });
            }
            q::PathAmbiguity::Inconclusive(c) => {
                let c = self.soft(c)?;
                self.event(format!(
                    "probe cutoff: classification ambiguity ({} {})",
                    c.phase, c.resource
                ));
            }
        }
        self.searched("classification ambiguity");
        Ok(())
    }
    /// What the configured split search recorded, after a question.
    fn searched(&mut self, question: &str) {
        if let Some(r) = self.engine.planning_branches() {
            self.event(format!(
                "checker splits after {question}: {} splits, {} leaves, {} records",
                r.splits,
                r.leaves,
                r.records.len() + r.omitted_records
            ));
        }
    }
    /// Record the classification questions a region still owes: the leaf
    /// or join arm `s`, whose region its path's outcomes describe. Evidence
    /// covers only the question and assignments it proves: the root probe,
    /// a proved check 2 on the path (existence), or a checked trace
    /// (`traced`: existence on the runs the leaf computes accepted, every
    /// run without H). A mixed leaf owes existence on its rejected runs.
    fn owe(&mut self, s: &State, traced: bool) -> Result<()> {
        if s.certified {
            return Ok(());
        }
        let h = self.hypothesis.map(|h| (h, s.known[h]));
        let (covered, remainder) = match h {
            _ if self.existence_known => (Some("root"), None),
            _ if s.existence => (Some("check 2"), None),
            None if traced => (Some("trace"), None),
            Some((_, Some(Known::Constant(true)))) if traced => (Some("trace"), None),
            Some((h, Some(Known::Computed))) if traced => (None, Some(h)),
            _ => (None, None),
        };
        if let Some(source) = covered.filter(|s| *s != "root") {
            *self.reused.entry(source).or_default() += 1;
        }
        let ambiguity = !self.ambiguity_known && !s.rejected;
        if covered.is_some() && !ambiguity {
            return Ok(());
        }
        let path = self.path(s)?;
        if covered.is_none() {
            let mut at = self.path_facts(s);
            let region = match remainder {
                Some(h) => {
                    *self.reused.entry("trace, rejected runs owed").or_default() += 1;
                    at.push((self.facts[h].key.clone(), false));
                    if self.facts[h].input {
                        let mut rest = path.clone();
                        rest.inputs.insert(self.facts[h].ground.clone(), false);
                        rest
                    } else {
                        let mut rest = s.clone();
                        rest.outcomes.push((h, false));
                        self.path(&rest)?
                    }
                }
                None => path.clone(),
            };
            let frontier = self.located(&at, s);
            self.pending.push(Obligation {
                at,
                path: region,
                frontier,
                owed: Owed::Existence,
            });
        }
        // A rejecting path has no interpretation with H to compare.
        if ambiguity {
            let at = self.path_facts(s);
            let frontier = self.located(&at, s);
            self.pending.push(Obligation {
                at,
                path,
                frontier,
                owed: Owed::Ambiguity,
            });
        }
        Ok(())
    }
    /// The final certification, once every path is scheduled: each owed
    /// question under the invocation's own limits. A witness ends it; a
    /// cutoff is reported as incomplete certification of that region.
    fn certify_owed(&mut self) -> Result<()> {
        let owed = std::mem::take(&mut self.pending);
        if owed.is_empty() {
            return Ok(());
        }
        let options = self.check_options();
        let existence = owed.iter().filter(|o| o.owed == Owed::Existence).count();
        self.event(format!(
            "scheduling finished; certifying {existence} existence and {} ambiguity regions (direct cover and pair search, max_worlds {}, pruning views as configured; no checker split or force)",
            owed.len() - existence,
            options.max_worlds
        ));
        for o in owed {
            self.at = o.at.clone();
            self.frontier = o.frontier.clone();
            let (question, call) = match o.owed {
                Owed::Existence => ("classification existence", "plan_classification_gap"),
                Owed::Ambiguity => ("classification ambiguity", "plan_classification_pair"),
            };
            let answer = self.call(call).and_then(|()| match o.owed {
                Owed::Existence => Ok(
                    match self
                        .questions()
                        .plan_classification_gap(&o.path, &options)?
                    {
                        Search::None => Search::None,
                        Search::Exists(w) => Search::Exists((w, None)),
                        Search::Inconclusive(c) => Search::Inconclusive(c),
                        Search::NotAnalysed => Search::NotAnalysed,
                    },
                ),
                Owed::Ambiguity => {
                    Ok(match self.questions().plan_classification_pair(&o.path)? {
                        Search::None => Search::None,
                        Search::Exists((w, d)) => Search::Exists((w, Some(d))),
                        Search::Inconclusive(c) => Search::Inconclusive(c),
                        Search::NotAnalysed => Search::NotAnalysed,
                    })
                }
            });
            let cause = match answer {
                Ok(Search::None) => continue,
                Ok(Search::Exists((observation, None))) => {
                    self.event("witness: classification no-meaning on a path".into());
                    self.record(Problem::NoMeaning {
                        path: o.at,
                        observation,
                    });
                    return Ok(());
                }
                Ok(Search::Exists((observation, Some(differing)))) => {
                    self.event("witness: classification ambiguity on a path".into());
                    let differing = self.differing(&differing);
                    self.record(Problem::Ambiguous {
                        path: o.at,
                        differing,
                        observation: Some(observation),
                    });
                    return Ok(());
                }
                Ok(Search::Inconclusive(c)) => c,
                Ok(Search::NotAnalysed) => unreachable!(),
                Err(e) => self.cause(&e).ok_or(e)?,
            };
            self.event(format!(
                "certification incomplete: {question} at {} by {}",
                self.frontier, cause.resource
            ));
            self.record(Problem::CertificationIncomplete {
                path: o.at,
                question,
                cause,
            });
            return Ok(());
        }
        Ok(())
    }
    fn rejection(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
    ) -> Result<std::result::Result<(), Inconclusive>> {
        let Some(h) = self.hypothesis.filter(|_| !s.acceptance_asked) else {
            return Ok(Ok(()));
        };
        s.acceptance_asked = true;
        let path = self.path(s)?;
        for value in [true, false] {
            if !value
                && (s.known[h].is_some() || s.owed.contains_key(&h) || !self.may_prove(h, true))
            {
                break;
            }
            // Ask 45: a retained run with H = value answers "can H be value".
            if self.options.retained_witnesses
                && s.retained_runs.iter().any(|(_, w)| *w == Some(value))
            {
                self.retained_hits[1] += 1;
                continue;
            }
            self.ask("plan_hypothesis", s)?;
            match self.questions().plan_hypothesis(&path, value)? {
                Search::None if value => {
                    s.rejected = true;
                    break;
                }
                Search::None => self.settle_proved(s, h, true, false, false, steps),
                Search::Exists(observation) => self.retain_run(s, &observation, Some(value)),
                // Not established here: the path continues, and its end
                // answers for the assignments reaching it.
                Search::Inconclusive(c) => {
                    self.soft(c)?;
                    break;
                }
                Search::NotAnalysed => unreachable!(),
            }
        }
        Ok(Ok(()))
    }
    /// A configured split limit left this path owing a branch.
    fn limited(&mut self, s: &State, reason: Blocked) {
        let (resource, bound) = match reason {
            Blocked::SplitDepth { bound } => ("split depth", bound),
            Blocked::Splits { bound } => ("splits", bound),
            Blocked::NoSplit => return,
        };
        let label = format!("{}: {}", self.path_label(s), self.progress(s));
        let (_, count, paths) = self
            .limit_stops
            .entry(resource)
            .or_insert((bound, 0, vec![]));
        *count += 1;
        if paths.len() < 8 {
            paths.push(label);
        }
    }
    /// One event per split limit that stopped paths.
    fn limit_summary(&mut self) {
        for (resource, (bound, count, paths)) in std::mem::take(&mut self.limit_stops) {
            let more = count - paths.len();
            self.event(format!(
                "{resource} limit {bound} reached: {count} paths left owing a split: {}{}",
                paths.join("; "),
                if more > 0 {
                    format!("; … {more} more")
                } else {
                    String::new()
                }
            ));
        }
    }
    fn record(&mut self, p: Problem) {
        if self.problems.len() < 16 {
            self.problems.push(p);
        } else {
            self.omitted += 1;
        }
    }
    /// A path that cannot settle every fact. Where it may accept, the
    /// checker's processing questions come first: an accepted assignment
    /// with no whole-program model, or two models differing on a selected
    /// decision, is the finding; otherwise the blocking facts and rules.
    fn blocked(&mut self, s: &State, reason: Blocked) -> Result<()> {
        // No classification question here: export is already impossible,
        // and the block report comes first (010).
        let mut diagnosis = None;
        // An invocation limit during the diagnosis still reports the block,
        // with the cut-off question, before the build stops.
        let mut stop = None;
        if !s.rejected {
            match self.processing(s, &mut diagnosis) {
                Ok(true) => return Ok(()),
                Ok(false) => {}
                Err(e) => match self.cause(&e) {
                    Some(cause) => {
                        let question = match self.last {
                            "plan_processing_gap" => "processing existence",
                            "plan_processing_pair" => "processing ambiguity",
                            other => other,
                        };
                        diagnosis.get_or_insert((question, cause));
                        stop = Some(e);
                    }
                    None => return Err(e),
                },
            }
        }
        if stop.is_none() && self.values.is_some() && reason == Blocked::NoSplit && !self.truncated
        {
            // With every split tried, a cycle of live waits through a
            // precedence fact cannot be ordered on this path. At a split
            // limit, or with candidates cut from the shortlist, the block
            // stays a search limit.
            let waiting = self
                .open_graph(s, true)?
                .into_iter()
                .filter(|g| g.iter().any(|a| self.facts[*a].precedence))
                .find(|g| self.is_cycle(s, g));
            // A fact read once that was left out of the split shortlists
            // (C3) and feeds the cycle leaves its search incomplete.
            let waiting = match waiting {
                Some(cycle) if self.feeds(s, &cycle, &self.passed.clone())? => None,
                other => other,
            };
            if let Some(cycle) = waiting {
                let mut rules = vec![];
                for &a in &cycle {
                    for (body, source) in &self.facts[a].rules {
                        if !self.dead(s, body) {
                            rules.push((self.facts[a].key.clone(), self.sources[*source].clone()));
                        }
                    }
                }
                self.record(Problem::CannotSequence {
                    path: self.path_facts(s),
                    facts: cycle.iter().map(|a| self.facts[*a].key.clone()).collect(),
                    rules,
                });
                return Ok(());
            }
        }
        let open: Vec<A> = (0..self.facts.len())
            .filter(|a| !self.facts[*a].input && s.known[*a].is_none())
            .collect();
        let mut rules = vec![];
        for &a in &open {
            for (body, source) in &self.facts[a].rules {
                if !self.dead(s, body) {
                    rules.push((self.facts[a].key.clone(), self.sources[*source].clone()));
                }
            }
        }
        let mut unsettled = vec![];
        let mut explained = 0;
        for (k, why) in &s.failed {
            if !k.iter().any(|a| s.known[*a].is_none()) {
                continue;
            }
            let mut why = why.clone();
            // With lowering validation, an unforced component is explained
            // here, at most eight per path: both values, a run without an
            // interpretation, or a cutoff. A stop keeps the block with what
            // is known. Otherwise it stays unforced: that alone shows neither.
            if matches!(why, Unsettled::Unforced)
                && self.options.validate_lowering
                && stop.is_none()
                && explained < 8
            {
                explained += 1;
                match self.explain(s, k) {
                    Ok(w) => why = w,
                    Err(e) => match self.cause(&e) {
                        Some(cause) => {
                            diagnosis.get_or_insert(("unforced component", cause));
                            stop = Some(e);
                        }
                        None => return Err(e),
                    },
                }
            }
            let facts = k
                .iter()
                .filter(|a| s.known[**a].is_none())
                .map(|a| self.facts[*a].key.clone())
                .collect();
            unsettled.push((facts, why));
        }
        let p = Problem::Blocked {
            path: self.path_facts(s),
            facts: open.iter().map(|a| self.facts[*a].key.clone()).collect(),
            rules,
            reason,
            unsettled,
            diagnosis,
        };
        self.record(p);
        match stop {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }
    /// Whether any of `facts` lies in the live cone of `group`.
    fn feeds(&mut self, s: &State, group: &[A], facts: &BTreeSet<A>) -> Result<bool> {
        if facts.is_empty() {
            return Ok(false);
        }
        let mut pending = group.to_vec();
        let mut visited: BTreeSet<A> = group.iter().copied().collect();
        while let Some(a) = pending.pop() {
            self.work.tick(self.facts[a].rules.len() + 1)?;
            for (body, _) in &self.facts[a].rules {
                if self.dead(s, body) {
                    continue;
                }
                for (b, _) in body {
                    if facts.contains(b) {
                        return Ok(true);
                    }
                    if visited.insert(*b) {
                        pending.push(*b);
                    }
                }
            }
        }
        Ok(false)
    }
    /// Why forcing found no constant for a component: totality on its own
    /// cone tells both values from a run with no interpretation.
    fn explain(&mut self, s: &State, key: &[A]) -> Result<Unsettled> {
        let path = self.path(s)?;
        let targets = self.grounds(key);
        let assumed = self.literals(&s.assumed);
        self.ask("plan_total (explanation)", s)?;
        Ok(
            match self.questions().plan_total(
                &path,
                &targets,
                &assumed,
                PlanHypothesis::Omitted,
                &self.check_options(),
            )? {
                Search::Exists(w) => Unsettled::NoInterpretation(w),
                Search::None => Unsettled::BothValues,
                Search::Inconclusive(c) => Unsettled::Inconclusive(self.soft(c)?),
                Search::NotAnalysed => unreachable!(),
            },
        )
    }
    /// The processing questions on a blocked path that may accept: `true`
    /// when a witness was recorded. A cutoff becomes the diagnosis.
    fn processing(
        &mut self,
        s: &State,
        diagnosis: &mut Option<(&'static str, Inconclusive)>,
    ) -> Result<bool> {
        let path = self.path(s)?;
        let options = self.check_options();
        self.ask("plan_processing_gap", s)?;
        match self.questions().plan_processing_gap(&path, &options)? {
            Search::Exists(observation) => {
                self.event("witness: processing no-meaning".into());
                self.record(Problem::ProcessingNoMeaning {
                    path: self.path_facts(s),
                    observation,
                });
                return Ok(true);
            }
            Search::None => {}
            Search::Inconclusive(c) => {
                *diagnosis = Some(("processing existence", self.soft(c)?));
            }
            Search::NotAnalysed => unreachable!(),
        }
        self.ask("plan_processing_pair", s)?;
        match self.questions().plan_processing_pair(&path)? {
            Search::Exists((observation, differing)) => {
                self.event("witness: processing ambiguity".into());
                let differing = self.differing(&differing);
                self.record(Problem::ProcessingAmbiguous {
                    path: self.path_facts(s),
                    differing,
                    observation,
                });
                return Ok(true);
            }
            Search::None => {}
            Search::Inconclusive(c) => {
                let c = self.soft(c)?;
                diagnosis.get_or_insert(("processing ambiguity", c));
            }
            Search::NotAnalysed => unreachable!(),
        }
        Ok(false)
    }
    fn path_facts(&self, s: &State) -> PathFacts {
        s.outcomes
            .iter()
            .map(|(a, v)| (self.facts[*a].key.clone(), *v))
            .collect()
    }
    fn dead(&self, s: &State, body: &[(A, bool)]) -> bool {
        body.iter()
            .any(|(b, p)| matches!(s.known[*b], Some(Known::Constant(v)) if v != *p))
    }

    /// Rules, then ordinary proofs, until nothing more settles. Settling
    /// under H is the plan loop's last resort, never part of this (A8), so
    /// split trials and the finishing of trial arms make no choices under
    /// H. `Err`: a checker question was cut off.
    ///
    /// On a real path (`real`) with no frontier knot, bulk fixing gets its
    /// turn before the proofs over every open fact (C2); speculative arms
    /// keep proofs only.
    fn propagate(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        real: bool,
    ) -> Result<std::result::Result<(), Inconclusive>> {
        self.sweep = self.calls;
        s.paused = false;
        loop {
            self.evaluate(s, steps)?;
            s.discharge();
            if s.downstream && s.downstream_tried != Some(s.open) {
                s.downstream = false;
            }
            if s.open == 0 {
                return Ok(Ok(()));
            }
            // A proven rejection finishes the arm; later facts may stay open.
            let open_before = s.open;
            if let Err(c) = self.rejection(s, steps)? {
                return Ok(Err(c));
            }
            if s.rejected {
                return Ok(Ok(()));
            }
            if s.open < open_before {
                // A proof of H may have made rule bodies ready.
                continue;
            }
            if real && self.bulk_fixes(s, true)? {
                continue;
            }
            // A sweep of optional proofs gets a fixed number of questions,
            // then gives a split by rules alone its turn.
            if self.swept() {
                s.paused = true;
                return Ok(Ok(()));
            }
            let proved = self.prove(s, steps)?;
            if self.halted {
                return Ok(Ok(()));
            }
            match proved {
                Ok(true) => continue,
                // The pass stopped at the sweep budget with components left.
                Ok(false) => return Ok(Ok(())),
                Err(c) => return Ok(Err(c)),
            }
        }
    }
    /// Settle every open fact whose rules can be evaluated on this path.
    fn evaluate(&mut self, s: &mut State, steps: &mut Vec<Step>) -> Result<()> {
        self.evaluate_from(s, self.open_facts(s), steps, |work, n| work.tick(n))?;
        #[cfg(debug_assertions)]
        {
            let mut full = s.clone();
            self.refine_all(&mut full)?;
            assert!(
                full.known == s.known,
                "seeded refinement missed a computed fact a full fixed point folds"
            );
        }
        Ok(())
    }
    fn open_facts(&self, s: &State) -> Vec<A> {
        (0..self.facts.len())
            .rev()
            .filter(|a| !self.facts[*a].input && s.known[*a].is_none())
            .collect()
    }
    /// `evaluate` from `pending` (popped last first) and what their progress
    /// reaches. On a state at a rules fixpoint, seeded with the readers of
    /// the only fact changed since, it settles what `evaluate` would.
    fn evaluate_from(
        &mut self,
        s: &mut State,
        mut pending: Vec<A>,
        steps: &mut Vec<Step>,
        mut charge: impl FnMut(&mut Work<'_>, usize) -> Result<()>,
    ) -> Result<()> {
        // New constants reach computed facts first. Evaluation settles only
        // open facts, from premises it leaves out of their formulas once
        // constant, so it makes no further refinement.
        self.refine(s, &mut pending, &mut charge)?;
        while let Some(a) = pending.pop() {
            charge(&mut self.work, 1)?;
            if s.known[a].is_some() {
                continue;
            }
            charge(
                &mut self.work,
                self.facts[a].rules.iter().map(|(b, _)| b.len() + 1).sum(),
            )?;
            if !self.evaluate_one(s, a, steps) {
                continue;
            }
            pending.extend(
                self.facts[a]
                    .readers
                    .iter()
                    .copied()
                    .filter(|r| s.known[*r].is_none()),
            );
        }
        Ok(())
    }
    /// Follow the saved computation under an established outcome. Collect
    /// requirements against a single snapshot: an inconsistent speculative
    /// arm supplies no input information and still owes reachability.
    fn apply_outcome(&mut self, s: &mut State, on: A, value: bool) -> Result<()> {
        let inputs = self.implied_inputs(s, on, value)?;
        s.make_constant(on, value);
        self.install_inputs(s, on, &inputs);
        Ok(())
    }
    /// The raw input literals `on = value` requires on every run, with the
    /// siblings of a true member of an exclusive group false, that are not
    /// yet constant here. Empty when the requirements conflict, with each
    /// other or with the path.
    fn implied_inputs(&mut self, s: &State, on: A, value: bool) -> Result<Vec<(A, bool)>> {
        let root = s.formula[on]
            .clone()
            .expect("a split candidate is computed");
        let inputs = required_inputs(
            root,
            value,
            &s.known,
            &s.formula,
            |a| self.facts[a].input,
            |n| self.work.tick(n),
        )?;
        let Some(mut inputs) = inputs else {
            return Ok(vec![]);
        };
        let positive: Vec<A> = inputs
            .iter()
            .filter_map(|(a, value)| value.then_some(*a))
            .collect();
        for a in positive {
            for &group in self.memberships.get(&a).into_iter().flatten() {
                self.work.tick(self.exclusive[group].len())?;
                for &other in &self.exclusive[group] {
                    if other != a && inputs.insert(other, false) == Some(true) {
                        return Ok(vec![]);
                    }
                }
            }
        }
        if inputs
            .iter()
            .any(|(a, v)| s.known[*a] == Some(Known::Constant(!*v)))
        {
            return Ok(vec![]);
        }
        Ok(inputs
            .into_iter()
            .filter(|(a, _)| s.known[*a] == Some(Known::Computed))
            .collect())
    }
    /// Make implied raw inputs constant, established by the selector `on`.
    fn install_inputs(&self, s: &mut State, on: A, inputs: &[(A, bool)]) {
        for &(a, v) in inputs {
            s.make_constant(a, v);
            s.refined.push(a);
            s.input_source.insert(a, on);
        }
    }
    /// Propagate the constants computed facts acquired on this path through
    /// the saved computations of their computed readers, to a fixed point.
    /// A reader whose formula folds to one value becomes that constant with
    /// no step: its computation already yields the value on every run
    /// reaching the path. Open readers join `pending` for the evaluator.
    fn refine(
        &mut self,
        s: &mut State,
        pending: &mut Vec<A>,
        charge: &mut impl FnMut(&mut Work<'_>, usize) -> Result<()>,
    ) -> Result<()> {
        while let Some(c) = s.unrefined.pop() {
            let joined = s.dependents.get(&c).map(Vec::as_slice).unwrap_or_default();
            charge(
                &mut self.work,
                self.facts[c].readers.len() + joined.len() + 1,
            )?;
            for &r in self.facts[c].readers.iter().chain(joined) {
                match s.known[r] {
                    None => pending.push(r),
                    Some(Known::Computed) => {
                        let f = s.formula[r].clone().expect("a computed fact has a formula");
                        let value = fold(&f, &s.known, &mut BTreeMap::new(), &mut || {
                            charge(&mut self.work, 1)
                        })?;
                        if let Some(v) = value {
                            s.known[r] = Some(Known::Constant(v));
                            s.refined.push(r);
                            s.unrefined.push(r);
                        }
                    }
                    Some(Known::Constant(_)) => {}
                }
            }
        }
        Ok(())
    }
    /// The refinements an independent pass over every computed fact finds,
    /// for comparison with the seeded propagation.
    #[cfg(debug_assertions)]
    fn refine_all(&self, s: &mut State) -> Result<()> {
        s.unrefined.clear();
        loop {
            let mut changed = false;
            let mut memo = BTreeMap::new();
            for a in 0..s.known.len() {
                if s.known[a] != Some(Known::Computed) {
                    continue;
                }
                let f = s.formula[a].clone().expect("a computed fact has a formula");
                if let Some(v) = fold(&f, &s.known, &mut memo, &mut || {
                    self.work.limits.cancellation.check()
                })? {
                    s.known[a] = Some(Known::Constant(v));
                    changed = true;
                    // Folds memoised under the old value are stale.
                    memo.clear();
                }
            }
            if !changed {
                return Ok(());
            }
        }
    }
    fn evaluate_one(&self, s: &mut State, a: A, steps: &mut Vec<Step>) -> bool {
        let mut live = vec![];
        let mut prerequisites = BTreeSet::new();
        let mut killed = BTreeSet::new();
        let mut waiting = false;
        let mut holds = None;
        for (i, (body, source)) in self.facts[a].rules.iter().enumerate() {
            // Covered under H on this path (ask 39b): not part of the
            // definition the computation decides.
            if s.covered.contains(&(a, i)) {
                continue;
            }
            if self.dead(s, body) {
                // The settled literals that eliminate this rule.
                killed.extend(eliminating_constants(s, body));
                continue;
            }
            let rest: Vec<(A, bool)> = body
                .iter()
                .copied()
                .filter(|(b, _)| !matches!(s.known[*b], Some(Known::Constant(_))))
                .collect();
            if rest.is_empty() {
                holds = Some((constants(s, body), *source));
                break;
            }
            waiting |= rest.iter().any(|(b, _)| s.known[*b].is_none());
            prerequisites.extend(constants(s, body));
            live.push((rest, *source));
        }
        if let Some((pre, source)) = holds {
            self.settle_constant(s, a, true, pre, BTreeSet::from([source]), steps);
            return true;
        }
        if waiting {
            return false;
        }
        if live.is_empty() {
            let sources = self.facts[a]
                .rules
                .iter()
                .enumerate()
                .filter(|(i, _)| !s.covered.contains(&(a, *i)))
                .map(|(_, (_, r))| *r)
                .collect();
            self.settle_constant(s, a, false, killed, sources, steps);
            return true;
        }
        // A runtime OR also waits for what eliminated its sibling rules.
        prerequisites.extend(killed);
        let mut terms = vec![];
        let mut alternatives = vec![];
        let mut formula = vec![];
        let mut reads = BTreeMap::new();
        for (body, _) in &live {
            let mut conjunction = vec![];
            let mut f = vec![];
            // A run consumes a conjunction in order and stops at the first
            // false operand: settled facts first, so a guard is read before
            // the inputs it guards, and declared results last.
            let mut body = body.clone();
            body.sort_by_key(|(b, _)| (self.facts[*b].input, self.facts[*b].result));
            for (b, p) in &body {
                if !self.facts[*b].input {
                    prerequisites.insert(*b);
                }
                let read = *reads.entry(*b).or_insert_with(|| {
                    terms.push(Term::Read(self.facts[*b].key.clone()));
                    terms.len() - 1
                });
                conjunction.push(if *p {
                    read
                } else {
                    terms.push(Term::Not(read));
                    terms.len() - 1
                });
                let r = Rc::new(F::Read(*b));
                f.push(if *p { r } else { Rc::new(F::Not(r)) });
            }
            terms.push(Term::And(conjunction));
            alternatives.push(terms.len() - 1);
            formula.push(Rc::new(F::And(f)));
        }
        terms.push(Term::Or(alternatives));
        let root = terms.len() - 1;
        let (definition, covered) = self.path_definition(s, a);
        s.known[a] = Some(Known::Computed);
        s.formula[a] = Some(Rc::new(F::Or(formula)));
        s.order.push(a);
        s.open -= 1;
        s.settled_by[0] += 1;
        if !covered.is_empty() {
            // Its whole equation is compared on accepted runs.
            s.checked.insert(a);
        }
        steps.push(Step::Compute {
            fact: self.facts[a].key.clone(),
            expression: Expression { nodes: terms, root },
            prerequisites: self.keys(&prerequisites),
            definition,
            sources: live.iter().map(|(_, r)| self.sources[*r].clone()).collect(),
            covered,
            implied: vec![],
        });
        true
    }
    /// The definition a computation of `a` decides on this path, without
    /// the rules covered under H there (ask 39b), and those rules' sources.
    fn path_definition(&self, s: &State, a: A) -> (Expression, BTreeSet<RuleKey>) {
        let rules = &self.facts[a].rules;
        let covered: BTreeSet<RuleKey> = (0..rules.len())
            .filter(|i| s.covered.contains(&(a, *i)))
            .map(|i| self.sources[rules[i].1].clone())
            .collect();
        let definition = self.disjunction(
            rules
                .iter()
                .enumerate()
                .filter(|(i, _)| !s.covered.contains(&(a, *i)))
                .map(|(_, r)| r),
        );
        (definition, covered)
    }
    fn keys(&self, atoms: &BTreeSet<A>) -> BTreeSet<AtomKey> {
        atoms.iter().map(|a| self.facts[*a].key.clone()).collect()
    }
    /// A constant from the rules: a rule whose tests all hold, or none left.
    fn settle_constant(
        &self,
        s: &mut State,
        a: A,
        value: bool,
        prerequisites: BTreeSet<A>,
        sources: BTreeSet<usize>,
        steps: &mut Vec<Step>,
    ) {
        let (definition, covered) = self.path_definition(s, a);
        s.known[a] = Some(Known::Constant(value));
        s.formula[a] = Some(Rc::new(F::Const(value)));
        s.order.push(a);
        s.open -= 1;
        s.settled_by[0] += 1;
        if !covered.is_empty() {
            s.checked.insert(a);
        }
        steps.push(Step::Compute {
            fact: self.facts[a].key.clone(),
            expression: Expression {
                nodes: vec![Term::Constant(value)],
                root: 0,
            },
            prerequisites: self.keys(&prerequisites),
            definition,
            sources: sources.iter().map(|r| self.sources[*r].clone()).collect(),
            covered,
            implied: vec![],
        });
    }
    /// A constant proved by the checker on this path.
    fn settle_proved(
        &self,
        s: &mut State,
        a: A,
        value: bool,
        hypothesis: bool,
        promised: bool,
        steps: &mut Vec<Step>,
    ) {
        self.settle_proved_from(s, None, a, value, hypothesis, promised, steps)
    }
    /// `settle_proved`, with the prerequisites of a proof made on `basis`
    /// (the parent of a join) when one is passed.
    #[allow(clippy::too_many_arguments)]
    fn settle_proved_from(
        &self,
        s: &mut State,
        basis: Option<&State>,
        a: A,
        value: bool,
        hypothesis: bool,
        promised: bool,
        steps: &mut Vec<Step>,
    ) {
        s.known[a] = Some(Known::Constant(value));
        s.formula[a] = Some(Rc::new(F::Const(value)));
        s.order.push(a);
        s.open -= 1;
        s.settled_by[if hypothesis { 2 } else { 1 }] += 1;
        s.checked.insert(a);
        if hypothesis {
            s.assumed.push((a, value));
            s.failed.clear();
            s.retained_runs = Rc::new(vec![]);
        }
        // The branch outcomes and the choices under H the proof relies on.
        let on = basis.unwrap_or(s);
        let prerequisites: BTreeSet<A> = on
            .outcomes
            .iter()
            .chain(&on.assumed)
            .map(|(b, _)| *b)
            .chain(on.guarded.iter().flat_map(|(b, _, g, _)| [*b, *g]))
            .filter(|b| *b != a)
            .collect();
        steps.push(Step::Settle {
            fact: self.facts[a].key.clone(),
            value,
            hypothesis,
            promised,
            prerequisites: self.keys(&prerequisites),
            definition: self.full_definition(a),
            sources: self.facts[a]
                .rules
                .iter()
                .chain(&self.facts[a].left_out)
                .map(|(_, r)| self.sources[*r].clone())
                .collect(),
        });
    }

    /// All the fact's original rules, those left out under H included.
    fn full_definition(&self, a: A) -> Expression {
        self.disjunction(self.facts[a].rules.iter().chain(&self.facts[a].left_out))
    }
    fn disjunction<'r>(
        &self,
        rules: impl Iterator<Item = &'r (Vec<(A, bool)>, usize)>,
    ) -> Expression {
        let mut terms = vec![];
        let mut alternatives = vec![];
        for (body, _) in rules {
            let mut conjunction = vec![];
            for (b, p) in body {
                terms.push(Term::Read(self.facts[*b].key.clone()));
                if !*p {
                    terms.push(Term::Not(terms.len() - 1));
                }
                conjunction.push(terms.len() - 1);
            }
            terms.push(Term::And(conjunction));
            alternatives.push(terms.len() - 1);
        }
        terms.push(Term::Or(alternatives));
        Expression {
            root: terms.len() - 1,
            nodes: terms,
        }
    }
    /// Open facts grouped by strongly connected component of their remaining
    /// rules, components that read no other open component first.
    fn open_components(&mut self, s: &State) -> Result<Vec<Vec<A>>> {
        self.open_graph(s, false)
    }
    /// The open facts' strongly connected components over live rules. Value
    /// questions see certified precedence facts as constants, so these
    /// facts and their timing edges are left out unless `timing` asks for
    /// the order of computation.
    fn open_graph(&mut self, s: &State, timing: bool) -> Result<Vec<Vec<A>>> {
        let substituted = !timing && self.values.is_some();
        let open: Vec<A> = (0..self.facts.len())
            .filter(|a| {
                !self.facts[*a].input
                    && s.known[*a].is_none()
                    && !(substituted && self.facts[*a].precedence)
            })
            .collect();
        let local: BTreeMap<A, usize> = open.iter().enumerate().map(|(i, a)| (*a, i)).collect();
        let mut edges = vec![vec![]; open.len()];
        for (i, a) in open.iter().enumerate() {
            self.work.tick(self.facts[*a].rules.len() + 1)?;
            for (n, (body, _)) in self.facts[*a].rules.iter().enumerate() {
                if self.dead(s, body) || s.covered.contains(&(*a, n)) {
                    continue;
                }
                let escape = self.escape(*a, body);
                for (b, _) in body {
                    if escape && b == a {
                        continue;
                    }
                    if let Some(j) = local.get(b) {
                        edges[i].push(*j);
                    }
                }
            }
        }
        let component = components(&edges);
        let count = component.iter().copied().max().map_or(0, |m| m + 1);
        let mut groups = vec![vec![]; count];
        for (i, c) in component.iter().enumerate() {
            groups[*c].push(open[i]);
        }
        // Kosaraju numbers readers before what they read.
        groups.reverse();
        Ok(groups)
    }
    /// The wait cycles (asks 41 to 44): the members of every cyclic
    /// component of the live wait graph, precedence facts included, with
    /// escape self-edges and dead or covered rules absent.
    fn wait_cycle(&mut self, s: &State) -> Result<BTreeSet<A>> {
        let key: CycleKey = (
            s.outcomes.clone(),
            s.assumed.clone(),
            s.guarded.len(),
            s.order.len(),
            s.refined.len(),
            s.tags,
        );
        if self.options.reuse_cycle_and_probes {
            if let Some((at, cycle)) = &self.cycle_cache {
                if *at == key {
                    self.reuses[0] += 1;
                    return Ok(cycle.as_ref().clone());
                }
            }
        }
        let mut out = BTreeSet::new();
        for group in self.open_graph(s, true)? {
            if self.is_cycle(s, &group) {
                out.extend(group);
            }
        }
        if self.options.reuse_cycle_and_probes {
            self.cycle_cache = Some((key, Rc::new(out.clone())));
        }
        Ok(out)
    }
    /// Open facts on a cycle of their remaining rules.
    fn cyclic(&mut self, s: &State) -> Result<BTreeSet<A>> {
        let mut out = BTreeSet::new();
        for group in self.open_components(s)? {
            if self.is_cycle(s, &group) {
                out.extend(group);
            }
        }
        Ok(out)
    }
    /// The open components, each marked when it is a frontier knot: a cycle
    /// whose open dependencies, followed through any component, reach no
    /// other cycle. Work on the knot is directed at the frontier; cutting it
    /// settles or reshapes what depends on it.
    fn frontier(&mut self, s: &State) -> Result<Vec<(Vec<A>, bool)>> {
        let groups = self.open_components(s)?;
        let mut values = self.mark_frontier(s, groups)?;
        if self.values.is_none() || values.iter().any(|(_, marked)| *marked) {
            return Ok(values);
        }
        // A timing SCC can span independent value components. Use timing
        // only to select members; retain the original groups for forcing.
        let timing = self.open_graph(s, true)?;
        let waits: BTreeSet<A> = self
            .mark_frontier(s, timing)?
            .into_iter()
            .filter(|(_, marked)| *marked)
            .flat_map(|(group, _)| group)
            .collect();
        for (group, marked) in &mut values {
            *marked = waits.contains(&group[0]);
        }
        // Their live rules supply split candidates too. The waits
        // themselves have certified values and are never proof targets.
        values.extend(
            waits
                .into_iter()
                .filter(|a| self.facts[*a].precedence)
                .map(|a| (vec![a], true)),
        );
        Ok(values)
    }
    fn mark_frontier(&mut self, s: &State, groups: Vec<Vec<A>>) -> Result<Vec<(Vec<A>, bool)>> {
        let mut group = BTreeMap::new();
        for (g, members) in groups.iter().enumerate() {
            for a in members {
                group.insert(*a, g);
            }
        }
        // The components each one reads through live rules.
        let mut reads = vec![BTreeSet::new(); groups.len()];
        for (g, members) in groups.iter().enumerate() {
            for &a in members {
                self.work.tick(self.facts[a].rules.len() + 1)?;
                for (n, (body, _)) in self.facts[a].rules.iter().enumerate() {
                    if self.dead(s, body) || s.covered.contains(&(a, n)) {
                        continue;
                    }
                    for (b, _) in body {
                        if let Some(&h) = group.get(b).filter(|h| **h != g) {
                            reads[g].insert(h);
                        }
                    }
                }
            }
        }
        let cycle: Vec<bool> = groups.iter().map(|g| self.is_cycle(s, g)).collect();
        // Whether a cycle lies upstream, through any component. The
        // condensation is acyclic: resolve each component after all it reads.
        let mut upstream: Vec<Option<bool>> = vec![None; groups.len()];
        for start in 0..groups.len() {
            let mut stack = vec![start];
            while let Some(&g) = stack.last() {
                if upstream[g].is_some() {
                    stack.pop();
                    continue;
                }
                let pending: Vec<usize> = reads[g]
                    .iter()
                    .copied()
                    .filter(|h| upstream[*h].is_none())
                    .collect();
                if pending.is_empty() {
                    upstream[g] = Some(
                        reads[g]
                            .iter()
                            .any(|h| cycle[*h] || upstream[*h] == Some(true)),
                    );
                    stack.pop();
                } else {
                    stack.extend(pending);
                }
            }
        }
        Ok(groups
            .into_iter()
            .enumerate()
            .map(|(g, members)| (members, cycle[g] && upstream[g] == Some(false)))
            .collect())
    }
    /// The facts of the frontier knots.
    fn frontier_facts(&mut self, s: &State) -> Result<BTreeSet<A>> {
        Ok(self
            .frontier(s)?
            .into_iter()
            .filter(|(_, f)| *f)
            .flat_map(|(g, _)| g)
            .collect())
    }
    /// Inspect the root after rule settlement, independently of branch choices.
    /// Timing declarations the lowering could state more precisely, one
    /// warning per pair of source rules. They are advisory: a proof
    /// restriction comes only from a declaration.
    fn lowering_lints(&mut self) -> Result<Vec<Warning>> {
        let guard = |f: &Fact| f.precedence || f.event;
        let (mut hidden, mut unguarded) = (BTreeMap::new(), BTreeMap::new());
        for (e, fact) in self.facts.iter().enumerate() {
            for (body, source) in &fact.rules {
                self.work.tick(body.len() + 1)?;
                let guarded_read = body.iter().any(|&(b, positive)| {
                    self.facts[b].precedence || (positive && self.facts[b].event)
                });
                if !guarded_read {
                    if let Some((r, _)) = body.iter().find(|(b, _)| self.facts[*b].result) {
                        unguarded.entry(*source).or_insert(*r);
                    }
                }
                if !fact.event {
                    continue;
                }
                // A wait the event rule also reads directly is not hidden.
                for &(alias, _) in body {
                    let a = &self.facts[alias];
                    if a.input || guard(a) {
                        continue;
                    }
                    for (definition, d) in &a.rules {
                        self.work.tick(definition.len() * body.len())?;
                        if definition.iter().any(|(b, _)| {
                            self.facts[*b].precedence && !body.iter().any(|(x, _)| x == b)
                        }) {
                            hidden.entry((*source, *d)).or_insert((e, alias));
                        }
                    }
                }
            }
        }
        let mut warnings = vec![];
        for ((rule, definition), (event, alias)) in hidden {
            self.event(format!(
                "event {} reads {}, an undeclared alias of a wait",
                self.label(&self.facts[event].key),
                self.label(&self.facts[alias].key)
            ));
            warnings.push(Warning::HiddenWait {
                event: self.facts[event].key.clone(),
                rule: self.sources[rule].clone(),
                alias: self.facts[alias].key.clone(),
                definition: self.sources[definition].clone(),
            });
        }
        for (rule, input) in unguarded {
            self.event(format!(
                "result {} is read with no positive event or wait in the same rule",
                self.label(&self.facts[input].key)
            ));
            warnings.push(Warning::UnguardedRead {
                rule: self.sources[rule].clone(),
                input: self.facts[input].key.clone(),
            });
        }
        Ok(warnings)
    }
    fn raw_input_cycles(&mut self) -> Result<Vec<Warning>> {
        let mut s = self.entry();
        self.evaluate(&mut s, &mut vec![])?;
        if s.open == 0 {
            return Ok(vec![]);
        }
        let mut warnings = vec![];
        'component: for group in self.open_components(&s)? {
            if !self.is_cycle(&s, &group) {
                continue;
            }
            let members: BTreeSet<A> = group.iter().copied().collect();
            let (mut rules, mut inputs) = (BTreeSet::new(), BTreeSet::new());
            for &a in &group {
                for (body, source) in &self.facts[a].rules {
                    self.work.tick(body.len() + 1)?;
                    if self.dead(&s, body) {
                        continue;
                    }
                    for (b, _) in body {
                        if self.facts[*b].input {
                            rules.insert(*source);
                            inputs.insert(*b);
                        } else if !members.contains(b)
                            && !matches!(s.known[*b], Some(Known::Constant(_)))
                        {
                            // A derived premise, computed now or later: a
                            // split candidate that may cut the cycle.
                            continue 'component;
                        }
                    }
                }
            }
            if inputs.is_empty() {
                continue;
            }
            warnings.push(Warning::InputOnlyCycle {
                facts: group.len(),
                rules: rules.iter().map(|r| self.sources[*r].clone()).collect(),
                inputs: inputs
                    .iter()
                    .take(8)
                    .map(|i| self.facts[*i].key.clone())
                    .collect(),
                count: inputs.len(),
            });
        }
        for w in &warnings {
            let Warning::InputOnlyCycle {
                facts,
                rules,
                count,
                ..
            } = w
            else {
                continue;
            };
            let what = format!(
                "input-only cycle at root (facts={facts}, input-reading rules={}, distinct inputs={count}): all external derived premises in live rules are constant",
                rules.len()
            );
            self.event(what);
        }
        Ok(warnings)
    }
    /// An open component with a live cycle: several facts, or a live
    /// self-loop.
    fn is_cycle(&self, s: &State, group: &[A]) -> bool {
        let a = group[0];
        group.len() > 1
            || self.facts[a].rules.iter().enumerate().any(|(n, (b, _))| {
                !self.dead(s, b)
                    && !s.covered.contains(&(a, n))
                    && !self.escape(a, b)
                    && b.iter().any(|(x, _)| *x == a)
            })
    }
    /// An escape rule of `a`: its body supports `a` by `a` itself and needs
    /// the hypothesis false. It permits `a` without other support on runs H
    /// rejects and is dead under H, so its self-edge makes no cycle. While it
    /// is live, `a` stays open; once H is known true it is dead and rules
    /// compute `a`. A designated fact's escape is left out of its rules
    /// altogether (ask 39a): its other rules' value is one the escape
    /// permits on every run.
    fn escape(&self, a: A, body: &[(A, bool)]) -> bool {
        self.hypothesis
            .is_some_and(|h| h != a && body.contains(&(a, true)) && body.contains(&(h, false)))
    }
    /// Open components outside the frontier: their proofs and the split
    /// candidates only they read wait while the frontier is worked on.
    fn deferred(&mut self, s: &State) -> Result<usize> {
        let groups = self.frontier(s)?;
        if !groups.iter().any(|(_, f)| *f) {
            return Ok(0);
        }
        // H's component counts too: it is never proved ordinarily, but its
        // rules' premises are split candidates.
        Ok(groups.into_iter().filter(|(_, f)| !*f).count())
    }
    /// Ordinary forcing is proved in the scope of each open component, with
    /// the path outcomes and earlier choices. Totality of that scope for each
    /// input reaching the path is promised by the lowering and checked in
    /// validation mode. Classification existence is certified separately.
    /// Ordinary discovery over the open facts of `groups`, targeting
    /// `targets`, for the frontier pass or the wait-cycle pass (`over`
    /// names it in the event). Its models are retained on the path.
    #[allow(clippy::too_many_arguments)]
    #[inline(never)]
    fn discover(
        &mut self,
        s: &mut State,
        path: &PlanPath,
        assumed: &[(GroundAtom, bool)],
        groups: &[Vec<A>],
        targets: &[A],
        over: &str,
    ) -> Result<Option<Discovered>> {
        let all = self.grounds(&groups.concat());
        let asked = self.grounds(targets);
        self.ask("plan_forced (discovery)", s)?;
        let started = Instant::now();
        let found = self.value_questions().plan_discovery_reusing_with_phase(
            path,
            &all,
            assumed,
            PlanHypothesis::Omitted,
            &asked,
            self.options.discovery_width,
            self.options.discovery_patience,
            &s.discovery_models,
            self.options.discovery_directed_phase,
        )?;
        if !found.models.is_empty() {
            s.discovery_models = found.models.into();
            // Ask 45: the models were found on this path, so their inputs
            // reach it.
            if self.options.retained_witnesses && s.retained_runs.len() < RETAINED_RUNS {
                let inputs: Vec<A> = (0..self.facts.len())
                    .filter(|a| self.facts[*a].input)
                    .collect();
                let take = (RETAINED_RUNS - s.retained_runs.len()).min(s.discovery_models.len());
                let values = self
                    .value_questions()
                    .discovery_values(&s.discovery_models[..take], &self.grounds(&inputs));
                for row in values {
                    let run: BTreeMap<A, bool> = inputs
                        .iter()
                        .zip(row)
                        .filter_map(|(a, v)| v.map(|v| (*a, v)))
                        .collect();
                    Rc::make_mut(&mut s.retained_runs).push((Rc::new(run), None));
                }
            }
        }
        let cause = match &found.cutoff {
            Some(c) => {
                self.soft(c.clone())?;
                format!("; stopped by {}", c.resource)
            }
            None if found.yielded => format!(
                "; yielded after {} rounds without a confirmed chunk",
                self.options.discovery_patience.unwrap_or(0)
            ),
            None => String::new(),
        };
        self.event(format!(
            "discovery at {} over {}: {} open facts: {} vary, {} agreed, {} unanswered{} in {:.2}s ({} rounds, widest {}, longest gap {}, reused {} of {} replayed models{cause})",
            self.path_label(s),
            over,
            asked.len(),
            found.varies.len(),
            found.agreed.len(),
            found.unanswered.len(),
            if found.empty { ", no interpretation" } else { "" },
            started.elapsed().as_secs_f64(),
            found.rounds,
            found.widest,
            found.longest_gap,
            found.reused,
            found.replayed
        ));
        // An empty family shows nothing.
        let discovered = if found.empty {
            None
        } else {
            Some(Discovered {
                scope: groups.concat().into_iter().collect(),
                varies: found
                    .varies
                    .iter()
                    .map(|a| self.index(a))
                    .collect::<Result<_>>()?,
                agreed: found
                    .agreed
                    .iter()
                    .map(|(a, v)| Ok((self.index(a)?, *v)))
                    .collect::<Result<_>>()?,
            })
        };
        Ok(discovered)
    }
    /// Ask 41: one ordinary proof pass over the value components that meet
    /// the wait cycles, with the frontier's own work already exhausted.
    /// Discovery over the selected components, then each component's forcing
    /// in its own scope (batched as ask 33 does), checked and installed as
    /// batches finish. It does not stop at its first progress. `true`:
    /// something was installed. A pause stops the pass with its components
    /// left for the next one.
    /// Force `groups` in their own scopes after `discovered` (asks 41 and
    /// 45): a single-scope discovery's agreed facts directly, the rest batched
    /// as ask 33's (`plan_forced_batch`, `BATCH_SCOPES` scopes) with each
    /// scope the batch leaves asked alone, checked and installed by `flush`
    /// as batches finish. `None` once a lowering violation stopped the
    /// build; otherwise the components planned, batches, components asked
    /// alone, whether something was installed, and whether a pause stopped
    /// the pass.
    #[inline(never)]
    #[allow(clippy::type_complexity)]
    fn force_groups(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        path: &PlanPath,
        assumed: &[(GroundAtom, bool)],
        groups: Vec<Vec<A>>,
        discovered: &Option<Discovered>,
    ) -> Result<Option<(usize, usize, usize, bool, bool)>> {
        // Each component's agreed facts (a single-scope discovery), and the
        // targets left for its own forcing.
        let mut planned: Vec<(Vec<A>, Vec<(GroundAtom, bool)>, Vec<A>)> = vec![];
        for key in groups {
            if key.iter().any(|a| s.known[*a].is_some()) {
                continue;
            }
            let (direct, open): (Vec<(GroundAtom, bool)>, Vec<A>) = match discovered {
                Some(d) => {
                    let open: Vec<A> = key
                        .iter()
                        .copied()
                        .filter(|a| !d.varies.contains(a))
                        .collect();
                    if open.is_empty() {
                        s.failed.insert(key, Unsettled::Unforced);
                        continue;
                    }
                    if d.scope.len() == key.len() && key.iter().all(|a| d.scope.contains(a)) {
                        let (agreed, rest): (Vec<A>, Vec<A>) =
                            open.into_iter().partition(|a| d.agreed.contains_key(a));
                        let direct = agreed
                            .iter()
                            .map(|a| (self.facts[*a].ground.clone(), d.agreed[a]))
                            .collect();
                        (direct, rest)
                    } else {
                        (vec![], open)
                    }
                }
                None => (vec![], key.clone()),
            };
            let open: Vec<A> = open
                .into_iter()
                .filter(|a| !s.owed.contains_key(a))
                .collect();
            let direct: Vec<(GroundAtom, bool)> = direct
                .into_iter()
                .filter(|(atom, _)| {
                    self.index
                        .get(atom)
                        .is_some_and(|a| !s.owed.contains_key(a))
                })
                .collect();
            if open.is_empty() && direct.is_empty() {
                continue;
            }
            planned.push((key, direct, open));
        }
        let mut progress = false;
        let mut pause = false;
        let (mut batches, mut alone) = (0, 0);
        for chunk in planned.chunks(BATCH_SCOPES) {
            if self.swept() {
                pause = true;
                break;
            }
            let asking: Vec<usize> = (0..chunk.len())
                .filter(|k| !chunk[*k].2.is_empty())
                .collect();
            let mut batched: BTreeMap<usize, Vec<(GroundAtom, bool)>> = BTreeMap::new();
            if self.options.batch_forcing && asking.len() > 1 {
                let scopes: Vec<ScopeTargets> = asking
                    .iter()
                    .map(|k| ScopeTargets {
                        scope: self.grounds(&chunk[*k].0),
                        targets: self.grounds(&chunk[*k].2),
                    })
                    .collect();
                self.ask("plan_forced (batch)", s)?;
                self.asked_about(
                    "plan_forced (batch)",
                    asking
                        .iter()
                        .flat_map(|k| chunk[*k].2.iter().map(|a| (*a, None)))
                        .collect(),
                );
                let answer = self
                    .value_questions()
                    .plan_forced_batch(path, assumed, &scopes)?;
                if let Some(c) = answer.cutoff.clone() {
                    self.soft(c)?;
                }
                batches += 1;
                for (k, forced) in asking.iter().zip(answer.scopes) {
                    if let Some(forced) = forced {
                        batched.insert(*k, forced);
                    }
                }
            }
            let mut pending: Vec<Forced> = vec![];
            for (k, (key, direct, open)) in chunk.iter().enumerate() {
                let targets = self.grounds(key);
                let mut forced = direct.clone();
                if let Some(found) = batched.remove(&k) {
                    forced.extend(found);
                } else if !open.is_empty() {
                    if self.options.batch_forcing && asking.len() > 1 {
                        alone += 1;
                    }
                    self.ask("plan_forced", s)?;
                    self.asked_about("plan_forced", open.iter().map(|a| (*a, None)).collect());
                    match self.value_questions().plan_forced(
                        path,
                        &targets,
                        assumed,
                        PlanHypothesis::Omitted,
                        &self.grounds(open),
                    )? {
                        PathForced::Forced(f) => forced.extend(f),
                        PathForced::Empty => {}
                        PathForced::Inconclusive(c) => {
                            let c = self.soft(c)?;
                            if forced.is_empty() {
                                s.failed.insert(key.clone(), Unsettled::Inconclusive(c));
                                continue;
                            }
                        }
                    }
                }
                forced.retain(|(atom, value)| {
                    self.index
                        .get(atom)
                        .is_some_and(|a| self.may_prove(*a, *value) && !s.owed.contains_key(a))
                });
                if forced.is_empty() {
                    s.failed.insert(key.clone(), Unsettled::Unforced);
                    continue;
                }
                pending.push(Forced {
                    key: key.clone(),
                    targets,
                    literals: forced,
                    direct_only: open.is_empty(),
                });
            }
            let Some(installed) = self.flush(s, steps, path, assumed, pending, false)? else {
                return Ok(None);
            };
            progress |= installed;
        }
        Ok(Some((planned.len(), batches, alone, progress, pause)))
    }
    #[inline(never)]
    fn prove_cycle(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        cycle: &BTreeSet<A>,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let mut groups: Vec<Vec<A>> = self
            .open_components(s)?
            .into_iter()
            .filter(|g| g.iter().any(|a| cycle.contains(a)))
            .collect();
        for g in &mut groups {
            g.retain(|a| Some(*a) != self.hypothesis && !self.facts[*a].precedence);
        }
        groups.retain(|g| !g.is_empty() && !s.failed.contains_key(g));
        groups.retain(|g| !g.iter().all(|a| s.owed.contains_key(a)));
        if groups.is_empty() {
            return Ok(Ok(false));
        }
        let path = self.path(s)?;
        let assumed = self.literals(&s.assumed);
        let context = s.context();
        let scope: BTreeSet<A> = groups.concat().into_iter().collect();
        let targets: Vec<A> = scope
            .iter()
            .copied()
            .filter(|a| !s.owed.contains_key(a))
            .collect();
        let discovered = match s.cycle_discovery.as_deref() {
            Some((at, over, found)) if *at == context && *over == scope => found.clone(),
            _ => {
                let found =
                    self.discover(s, &path, &assumed, &groups, &targets, "the wait cycle")?;
                s.cycle_discovery = Some(Rc::new((context, scope, found.clone())));
                found
            }
        };
        let Some((planned, batches, alone, progress, pause)) =
            self.force_groups(s, steps, &path, &assumed, groups, &discovered)?
        else {
            return Ok(Ok(false));
        };
        self.event(format!(
            "cycle proofs at {}: {} components, {} forcing batches, {} components on their own{}",
            self.path_label(s),
            planned,
            batches,
            alone,
            match (progress, pause) {
                (_, true) => ", paused",
                (true, false) => ", installed",
                (false, false) => ", nothing forced",
            }
        ));
        if pause && !progress {
            s.paused = true;
        }
        Ok(Ok(progress))
    }
    fn prove(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let components = self.frontier(s)?;
        // While a frontier knot remains, only its components are proved;
        // the rest, downstream cycles included, wait for evaluation after a
        // cut, or for their turn before the path blocks.
        let frontier = components.iter().any(|(_, f)| *f);
        let focus = frontier && !s.downstream;
        if !self.trial && s.ordinary_discovery.is_none() {
            let size: usize = components
                .iter()
                .filter(|(_, f)| *f)
                .map(|(g, _)| g.len())
                .sum();
            let timing = components
                .iter()
                .any(|(g, f)| *f && self.facts[g[0]].precedence);
            self.event(format!(
                "frontier at {}: {} value-knot facts, {} wait-knot facts",
                self.path_label(s),
                if timing { 0 } else { size },
                if timing { size } else { 0 }
            ));
        }
        let mut groups: Vec<Vec<A>> = components
            .into_iter()
            .filter(|(_, f)| *f || !focus)
            .map(|(g, _)| g)
            .collect();
        for g in &mut groups {
            g.retain(|a| Some(*a) != self.hypothesis && !self.facts[*a].precedence);
        }
        groups.retain(|g| !g.is_empty() && !s.failed.contains_key(g));
        if groups.is_empty() {
            return Ok(Ok(false));
        }
        let path = self.path(s)?;
        let assumed = self.literals(&s.assumed);
        // Discovery over every open fact at once. Each interpretation of that
        // larger scope restricts to one of a component's own scope, so a fact
        // with two values there has two values in its own scope too: a
        // component is skipped only when all its facts are shown to vary, and
        // its forcing question targets only the facts not shown to vary.
        // Agreement does not carry down to a smaller scope, except when the
        // component is discovery's whole scope: then its agreed facts are
        // already the forcing answer and are installed as they are. Discovery is
        // asked in bounded chunks, once per path and choices, with counted
        // work and solve allowances; what it concluded survives a cutoff.
        let context = s.context();
        // Owed facts stay in the scope but are not targets (C7).
        let targets: Vec<A> = groups
            .concat()
            .into_iter()
            .filter(|a| !s.owed.contains_key(a))
            .collect();
        let discovered = match &s.ordinary_discovery {
            Some((at, scope, found)) if *at == context && *scope == focus => found.clone(),
            _ if targets.is_empty() => None,
            _ => {
                let over = if focus {
                    "the frontier"
                } else {
                    "every open fact"
                };
                let discovered = self.discover(s, &path, &assumed, &groups, &targets, over)?;
                s.ordinary_discovery = Some((context, focus, discovered.clone()));
                discovered
            }
        };
        // Ask 45: the frontier's forcing batched as ask 33's. A downstream
        // turn keeps its own order: it ends at its first progress.
        if self.options.batch_frontier_forcing && focus {
            let Some((_, _, _, progress, pause)) =
                self.force_groups(s, steps, &path, &assumed, groups, &discovered)?
            else {
                return Ok(Ok(false));
            };
            if pause {
                s.paused = !progress;
            }
            return Ok(Ok(progress));
        }
        let mut progress = false;
        let mut asked = vec![];
        let mut pause = false;
        // Components whose own forcing or single-scope discovery supplied
        // literals; their witness and totality checks are asked together
        // (ask 30) before anything is installed.
        let mut pending: Vec<Forced> = vec![];
        for key in groups {
            if key.iter().any(|a| s.known[*a].is_some()) {
                continue;
            }
            // Facts a joined selector owes are not proof targets (C7); the
            // component keeps its scope.
            if key.iter().all(|a| s.owed.contains_key(a)) {
                continue;
            }
            if self.swept() {
                pause = true;
                break;
            }
            let (direct, open): (Vec<(GroundAtom, bool)>, Vec<A>) = match &discovered {
                Some(d) => {
                    let open: Vec<A> = key
                        .iter()
                        .copied()
                        .filter(|a| !d.varies.contains(a))
                        .collect();
                    if open.is_empty() {
                        s.failed.insert(key, Unsettled::Unforced);
                        continue;
                    }
                    if d.scope.len() == key.len() && key.iter().all(|a| d.scope.contains(a)) {
                        let (agreed, rest): (Vec<A>, Vec<A>) =
                            open.into_iter().partition(|a| d.agreed.contains_key(a));
                        let direct = agreed
                            .iter()
                            .map(|a| (self.facts[*a].ground.clone(), d.agreed[a]))
                            .collect();
                        (direct, rest)
                    } else {
                        (vec![], open)
                    }
                }
                None => (vec![], key.clone()),
            };
            let open: Vec<A> = open
                .into_iter()
                .filter(|a| !s.owed.contains_key(a))
                .collect();
            let direct: Vec<(GroundAtom, bool)> = direct
                .into_iter()
                .filter(|(atom, _)| {
                    self.index
                        .get(atom)
                        .is_some_and(|a| !s.owed.contains_key(a))
                })
                .collect();
            if open.is_empty() && direct.is_empty() {
                continue;
            }
            let targets = self.grounds(&key);
            let direct_only = open.is_empty();
            let mut forced = direct;
            if !open.is_empty() {
                self.ask("plan_forced", s)?;
                self.asked_about("plan_forced", open.iter().map(|a| (*a, None)).collect());
                asked.extend(open.iter().copied());
                match self.value_questions().plan_forced(
                    &path,
                    &targets,
                    &assumed,
                    PlanHypothesis::Omitted,
                    &self.grounds(&open),
                )? {
                    PathForced::Forced(f) => forced.extend(f),
                    PathForced::Empty => {}
                    // The facts stay open; another split may still settle them.
                    PathForced::Inconclusive(c) => {
                        let c = self.soft(c)?;
                        if forced.is_empty() {
                            s.failed.insert(key, Unsettled::Inconclusive(c));
                            continue;
                        }
                    }
                }
            }
            // A true event waits for its computation.
            forced.retain(|(atom, value)| {
                self.index
                    .get(atom)
                    .is_some_and(|a| self.may_prove(*a, *value))
            });
            if forced.is_empty() {
                // Why is asked only if a blocked path needs explaining.
                s.failed.insert(key, Unsettled::Unforced);
                continue;
            }
            pending.push(Forced {
                key,
                targets,
                literals: forced,
                direct_only,
            });
            // A downstream turn ends at its first progress: rules settle
            // what follows, and the frontier is scheduled again. Without
            // batching, each component is checked and installed at once.
            let downstream = frontier && !focus;
            if downstream || !self.options.batch_proof_checks || pending.len() >= BATCH {
                let Some(installed) = self.flush(
                    s,
                    steps,
                    &path,
                    &assumed,
                    std::mem::take(&mut pending),
                    focus,
                )?
                else {
                    return Ok(Ok(false));
                };
                progress |= installed;
                if installed && downstream {
                    break;
                }
            }
        }
        let Some(installed) = self.flush(s, steps, &path, &assumed, pending, focus)? else {
            return Ok(Ok(false));
        };
        progress |= installed;
        if pause {
            s.paused = !progress;
        }
        self.asked_event("proofs", focus, s, &asked);
        Ok(Ok(progress))
    }
    /// The targets one pass asked, apart from the facts merely in their
    /// scope; at most eight are named.
    fn asked_event(&mut self, what: &str, focus: bool, s: &State, asked: &[A]) {
        if asked.is_empty() {
            return;
        }
        let mut names: Vec<String> = asked
            .iter()
            .take(8)
            .map(|a| self.label(&self.facts[*a].key))
            .collect();
        if asked.len() > 8 {
            names.push("…".into());
        }
        self.event(format!(
            "{what} at {} over {}: {} targets asked: {}",
            self.path_label(s),
            if focus {
                "the frontier"
            } else {
                "every open fact"
            },
            asked.len(),
            names.join(", ")
        ));
    }
    /// Checks 1 and 2 of the design for the open designated facts.
    /// Ask 39b: for an open frontier fact whose live rules each have one
    /// premise left, rules whose premise is open are asked against its
    /// decided ones: is there an H-model on this path with the premise true
    /// and every decided rule false? None: the rule is covered and is left
    /// out on this path and below, and the fact follows its other rules.
    /// `true` when a fact was computed.
    fn cover_under_hypothesis(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        cycle: Option<&BTreeSet<A>>,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let Some(h) = self
            .hypothesis
            .filter(|_| self.options.covered_under_hypothesis && !self.rejected(s))
        else {
            return Ok(Ok(false));
        };
        // At the fallback, the frontier's facts; at a converged state (ask
        // 42), the wait cycles', each fact once per branch and rule shape.
        let pool = match cycle {
            Some(cycle) => cycle.clone(),
            None => self.frontier_facts(s)?,
        };
        let context = s.context();
        let mut shapes = vec![];
        // (fact, rule position, the open premise, the decided premises).
        let mut asks: Vec<(A, usize, (A, bool), Vec<(A, bool)>)> = vec![];
        for &f in &pool {
            if f == h || s.known[f].is_some() || self.facts[f].precedence || self.facts[f].event {
                continue;
            }
            let mut decided = vec![];
            let mut open = vec![];
            let mut other = false;
            for (i, (body, _)) in self.facts[f].rules.iter().enumerate() {
                self.work.tick(body.len() + 1)?;
                if s.covered.contains(&(f, i)) || self.dead(s, body) {
                    continue;
                }
                let rest: Vec<(A, bool)> = body
                    .iter()
                    .copied()
                    .filter(|(b, _)| !matches!(s.known[*b], Some(Known::Constant(_))))
                    .collect();
                match rest.as_slice() {
                    [(x, p)] if s.known[*x] == Some(Known::Computed) => decided.push((*x, *p)),
                    [(x, p)] if s.known[*x].is_none() && *x != f => open.push((i, (*x, *p))),
                    _ => other = true,
                }
            }
            if other || open.is_empty() {
                continue;
            }
            if cycle.is_some() {
                // A computed guard to compare against, and a shape not yet
                // asked in this branch context.
                if decided.is_empty() {
                    continue;
                }
                let mut shape: Vec<(usize, Vec<(A, bool)>)> = open
                    .iter()
                    .map(|(i, g)| (*i, vec![*g]))
                    .chain(decided.iter().map(|d| (usize::MAX, vec![*d])))
                    .collect();
                shape.sort();
                let key = (context, f, shape);
                if s.coverage_tried.contains(&key) {
                    continue;
                }
                shapes.push(key);
            }
            for (i, g) in open {
                asks.push((f, i, g, decided.clone()));
            }
        }
        if !shapes.is_empty() {
            Rc::make_mut(&mut s.coverage_tried).extend(shapes);
        }
        if asks.is_empty() {
            return Ok(Ok(false));
        }
        // One batch per fact: each question over that fact's own cone and
        // H's, never over another fact's, so a component with no
        // interpretation elsewhere cannot make a rule look covered.
        let assumed = self.literals(&s.assumed);
        let path = self.path(s)?;
        let mut ranges: Vec<(A, std::ops::Range<usize>)> = vec![];
        let mut start = 0;
        while start < asks.len() {
            let f = asks[start].0;
            let end = start + asks[start..].iter().take_while(|(g, ..)| *g == f).count();
            ranges.push((f, start..end));
            start = end;
        }
        let per_fact: Vec<(A, Vec<Vec<(GroundAtom, bool)>>)> = ranges
            .iter()
            .map(|(f, range)| {
                let questions = asks[range.clone()]
                    .iter()
                    .map(|(_, _, (g, p), decided)| {
                        std::iter::once((self.facts[*g].ground.clone(), *p))
                            .chain(
                                decided
                                    .iter()
                                    .map(|(d, q)| (self.facts[*d].ground.clone(), !*q)),
                            )
                            .chain(assumed.iter().cloned())
                            .collect()
                    })
                    .collect();
                (*f, questions)
            })
            .collect();
        let (answers, solves) =
            self.exists_by_fact(s, &path, &per_fact, PlanHypothesis::Holds, "coverage")?;
        let mut facts = BTreeSet::new();
        let mut left = 0;
        for ((f, range), found) in ranges.iter().zip(answers) {
            for ((_, i, ..), found) in asks[range.clone()].iter().zip(found) {
                if found == Some(false) {
                    s.omits = true;
                    Rc::make_mut(&mut s.covered).insert((*f, *i));
                    facts.insert(*f);
                    left += 1;
                }
            }
        }
        self.event(format!(
            "coverage under H at {}: {left} of {} rules covered in {} facts, {} solves",
            self.path_label(s),
            asks.len(),
            facts.len(),
            solves
        ));
        if facts.is_empty() {
            return Ok(Ok(false));
        }
        // A newly covered rule is progress even while its fact stays open:
        // it can break a cycle, so scheduling starts again in a new context.
        s.tags += 1;
        let mut done = vec![];
        self.evaluate_from(s, facts.into_iter().collect(), &mut done, |work, n| {
            work.tick(n)
        })?;
        steps.extend(done);
        Ok(Ok(true))
    }
    /// Asks 41 to 43, on a real path at a fixed point of rules and the
    /// frontier's own work: ordinary proofs over the wait cycles' value
    /// components (41), one designated choice under H over the cycles, then
    /// rule coverage under H for their facts (42), then formula proofs by
    /// implied premises (43). `true` at the first progress, which goes back
    /// to propagation; a pause, cutoff or stop is not an exhausted pass.
    /// Existence questions per fact, each in the fact's own scope: one
    /// batch per fact, or with `grouped_existence` (ask 45) up to 64 facts
    /// per union encoding, a "no run" there asked again locally. Returns
    /// each fact's answers and the solves.
    fn exists_by_fact(
        &mut self,
        s: &State,
        path: &PlanPath,
        per_fact: &[(A, Vec<Vec<(GroundAtom, bool)>>)],
        hypothesis: PlanHypothesis,
        what: &str,
    ) -> Result<(Vec<Vec<Option<bool>>>, usize)> {
        const GROUP: usize = 64;
        let mut out = vec![];
        let mut solves = 0;
        let label: &'static str = match what {
            "coverage" => "plan_exists (coverage)",
            _ => "plan_exists (implied)",
        };
        if self.options.grouped_existence {
            for chunk in per_fact.chunks(GROUP) {
                let groups: Vec<(Vec<GroundAtom>, Vec<Vec<(GroundAtom, bool)>>)> = chunk
                    .iter()
                    .map(|(f, q)| (vec![self.facts[*f].ground.clone()], q.clone()))
                    .collect();
                self.ask(label, s)?;
                let (answers, local) = self
                    .value_questions()
                    .plan_exists_groups(path, &groups, hypothesis)?;
                self.local_rechecks += local;
                for a in answers {
                    if let Some(c) = a.cutoff.clone() {
                        self.soft(c)?;
                    }
                    solves += a.solves;
                    out.push(a.answers);
                }
            }
        } else {
            for (f, questions) in per_fact {
                self.ask(label, s)?;
                let answer = self.value_questions().plan_exists_batch(
                    path,
                    std::slice::from_ref(&self.facts[*f].ground),
                    questions,
                    hypothesis,
                )?;
                if let Some(c) = answer.cutoff.clone() {
                    self.soft(c)?;
                }
                solves += answer.solves;
                out.push(answer.answers);
            }
        }
        Ok((out, solves))
    }
    /// A fact's value on a run reaching this path (ask 45): an input's own
    /// value, a constant of the path, or its computation evaluated; `None`
    /// where an input is missing or the fact is open. Iterative, with an
    /// explicit stack over facts and formula nodes, so a long chain of
    /// computations cannot exhaust the thread's stack.
    fn run_value(
        &self,
        s: &State,
        a: A,
        inputs: &BTreeMap<A, bool>,
        memo: &mut BTreeMap<A, Option<bool>>,
    ) -> Option<bool> {
        let count = memo.len();
        let value = self.run_value_uncounted(s, a, inputs, memo);
        self.evaluated
            .set(self.evaluated.get() + memo.len() - count + 1);
        value
    }
    fn run_value_uncounted(
        &self,
        s: &State,
        a: A,
        inputs: &BTreeMap<A, bool>,
        memo: &mut BTreeMap<A, Option<bool>>,
    ) -> Option<bool> {
        // Facts whose formulas read only valued facts are evaluated after
        // them: an explicit post-order over the reads.
        let leaf = |b: A, memo: &BTreeMap<A, Option<bool>>| -> Option<Option<bool>> {
            if self.facts[b].input {
                return Some(inputs.get(&b).copied());
            }
            match s.known[b] {
                Some(Known::Constant(v)) => Some(Some(v)),
                None => Some(None),
                Some(Known::Computed) => memo.get(&b).copied(),
            }
        };
        let mut stack = vec![(a, false)];
        while let Some((b, expanded)) = stack.pop() {
            if leaf(b, memo).is_some() {
                continue;
            }
            let Some(f) = s.formula[b].clone() else {
                memo.insert(b, None);
                continue;
            };
            if expanded {
                let v = formula_value(&f, |x| leaf(x, memo).flatten());
                memo.insert(b, v);
                continue;
            }
            stack.push((b, true));
            for x in formula_reads(&f) {
                if leaf(x, memo).is_none() {
                    stack.push((x, false));
                }
            }
        }
        leaf(a, memo).flatten()
    }
    /// Charge the facts the run and correspondence walks evaluated.
    fn charge_evaluated(&mut self) -> Result<()> {
        let n = self.evaluated.replace(0);
        self.work.tick(n)
    }
    /// The retained runs of `s` that take the arm `c = value` (ask 45): the
    /// parent's own computation of `c` has that value on them.
    fn runs_on(&self, s: &State, c: A, value: bool) -> Rc<Vec<RetainedRun>> {
        if s.retained_runs.is_empty() {
            return s.retained_runs.clone();
        }
        Rc::new(
            s.retained_runs
                .iter()
                .filter(|(inputs, _)| {
                    self.run_value(s, c, inputs, &mut BTreeMap::new()) == Some(value)
                })
                .cloned()
                .collect(),
        )
    }
    /// Retain a run reaching this path (ask 45), from an observation.
    fn retain_run(
        &self,
        s: &mut State,
        observation: &denotate_check::Observation,
        h: Option<bool>,
    ) {
        if !self.options.retained_witnesses || s.retained_runs.len() >= RETAINED_RUNS {
            return;
        }
        let inputs: BTreeMap<A, bool> = observation
            .present
            .iter()
            .map(|a| (a, true))
            .chain(observation.absent.iter().map(|a| (a, false)))
            .filter_map(|(a, v)| self.index.get(a).map(|i| (*i, v)))
            .filter(|(i, _)| self.facts[*i].input)
            .collect();
        Rc::make_mut(&mut s.retained_runs).push((Rc::new(inputs), h));
    }
    #[inline(never)]
    fn converge(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let o = self.options;
        if !(o.converge_before_split || o.cycle_under_hypothesis || o.implied_premises)
            || self.trial
            || s.paused
            || s.rejected
            || s.open == 0
        {
            return Ok(Ok(false));
        }
        let key = s.context_key();
        if s.converged == Some(key) {
            return Ok(Ok(false));
        }
        self.pass_cut_off = false;
        let result = self.converge_pass(s, steps, key)?;
        // A soft cutoff ends this turn, but cannot defer work in a new
        // context. Keep any outstanding deferred pass due before a stop.
        if self.pass_cut_off {
            s.frontier_seen = None;
        }
        // A pass that settled something or paused is asked again in full.
        if s.converged != Some(key) {
            s.frontier_seen = None;
            s.frontier_skipped = false;
        }
        Ok(result)
    }
    #[inline(never)]
    fn converge_pass(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        key: Context,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let o = self.options;
        let cycle = self.wait_cycle(s)?;
        // Ask 41: on the frontier of the last full pass on this path (a
        // peel's other arm, say), only the choice under H is made. The
        // frontier is compared fact by fact; a skip settles nothing.
        s.frontier_skipped = false;
        if !cycle.is_empty() && o.converge_once_per_frontier {
            let frontier = self.frontier_facts(s)?;
            if s.frontier_seen.as_deref() == Some(&frontier) {
                s.frontier_skipped = true;
                self.event(format!(
                    "convergence at {}: frontier of {} facts unchanged, the cycle's proofs, coverage and formula proofs deferred",
                    self.path_label(s),
                    frontier.len()
                ));
                if o.cycle_under_hypothesis {
                    match self.settle_under_hypothesis(s, steps, Some(&cycle))? {
                        Ok(true) => return Ok(Ok(true)),
                        Ok(false) => {}
                        Err(c) => return Ok(Err(c)),
                    }
                    if self.halted || s.paused {
                        return Ok(Ok(false));
                    }
                }
                s.converged = Some(key);
                return Ok(Ok(false));
            }
            s.frontier_seen = Some(Rc::new(frontier));
        }
        if !cycle.is_empty() {
            if o.converge_before_split {
                match self.prove_cycle(s, steps, &cycle)? {
                    Ok(true) => return Ok(Ok(true)),
                    Ok(false) => {}
                    Err(c) => return Ok(Err(c)),
                }
                if self.halted || s.paused {
                    return Ok(Ok(false));
                }
            }
            if o.cycle_under_hypothesis {
                match self.settle_under_hypothesis(s, steps, Some(&cycle))? {
                    Ok(true) => return Ok(Ok(true)),
                    Ok(false) => {}
                    Err(c) => return Ok(Err(c)),
                }
                if self.halted || s.paused {
                    return Ok(Ok(false));
                }
                match self.cover_under_hypothesis(s, steps, Some(&cycle))? {
                    Ok(true) => return Ok(Ok(true)),
                    Ok(false) => {}
                    Err(c) => return Ok(Err(c)),
                }
                if self.halted {
                    return Ok(Ok(false));
                }
            }
            if o.implied_premises {
                match self.implied_premises(s, steps, &cycle)? {
                    Ok(true) => return Ok(Ok(true)),
                    Ok(false) => {}
                    Err(c) => return Ok(Err(c)),
                }
                // A paused pass is not an exhausted one: it resumes.
                if self.halted || s.paused {
                    return Ok(Ok(false));
                }
            }
        }
        s.converged = Some(key);
        Ok(Ok(false))
    }
    /// Whether a computed fact's executed value is its value in every local
    /// interpretation (ask 43): an input, or a fact computed by its own
    /// rules from such values, with nothing proved, chosen, joined or left
    /// out under H on the way (`s.checked`, escapes).
    fn corresponds(&self, s: &State, a: A, memo: &mut BTreeMap<A, bool>) -> bool {
        let count = memo.len();
        let ok = self.corresponds_uncounted(s, a, memo);
        self.evaluated
            .set(self.evaluated.get() + memo.len() - count + 1);
        ok
    }
    fn corresponds_uncounted(&self, s: &State, a: A, memo: &mut BTreeMap<A, bool>) -> bool {
        // An explicit post-order over the formulas' reads: no recursion.
        let known = |b: A, memo: &BTreeMap<A, bool>| -> Option<bool> {
            if self.facts[b].input {
                return Some(true);
            }
            memo.get(&b).copied()
        };
        let mut stack = vec![(a, false)];
        while let Some((b, expanded)) = stack.pop() {
            if known(b, memo).is_some() {
                continue;
            }
            let eligible = s.known[b] == Some(Known::Computed)
                && !s.checked.contains(&b)
                && self.facts[b].left_out.is_empty();
            let Some(f) = s.formula[b].clone().filter(|_| eligible) else {
                memo.insert(b, false);
                continue;
            };
            let reads = formula_reads(&f);
            if expanded {
                let ok = reads.iter().all(|x| known(*x, memo) == Some(true));
                memo.insert(b, ok);
                continue;
            }
            stack.push((b, true));
            stack.extend(
                reads
                    .into_iter()
                    .filter(|x| known(*x, memo).is_none())
                    .map(|x| (x, false)),
            );
        }
        known(a, memo) == Some(true)
    }
    /// Ask 43: formula proofs by implied premises. A wait-cycle fact f (not
    /// H, an event or a precedence fact, unowed) whose live rules each have
    /// computed operands and, if partial, at most `implied_max_open` open
    /// premises: for each partial rule and open premise, is there a run of
    /// the path, in f's own scope without H, with the rule's operands at
    /// their literals and that premise against its literal? None for all,
    /// and a witness of f's scope (on the original equations as well when
    /// precedence was substituted; totality when validating): f is computed
    /// as the OR of its rules over their operands, equal to its rules on
    /// every run of the path. `true` when a fact was computed.
    #[inline(never)]
    fn implied_premises(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        cycle: &BTreeSet<A>,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let bound = self.options.implied_max_open;
        let memory = self.options.implied_shape_memory;
        let context = s.context();
        let (mut skipped, mut declined, mut remembered, mut computed) = (0, 0, 0, 0);
        let mut memo = BTreeMap::new();
        let mut candidates: Vec<(A, ImpliedRules, Option<ImpliedShape>)> = vec![];
        for &f in cycle {
            if s.known[f].is_some()
                || self.facts[f].input
                || Some(f) == self.hypothesis
                || self.facts[f].precedence
                || self.facts[f].event
                || s.owed.contains_key(&f)
            {
                continue;
            }
            let mut rules: ImpliedRules = vec![];
            let (mut partial, mut over, mut refused) = (false, false, false);
            for (i, (body, _)) in self.facts[f].rules.iter().enumerate() {
                self.work.tick(body.len() + 1)?;
                if s.covered.contains(&(f, i)) || self.dead(s, body) {
                    continue;
                }
                let mut operands = vec![];
                let mut open = vec![];
                for &(b, p) in body {
                    match s.known[b] {
                        Some(Known::Constant(_)) => {}
                        Some(Known::Computed) => operands.push((b, p)),
                        None => open.push((b, p)),
                    }
                }
                if !open.is_empty() {
                    partial = true;
                    // A self-read, a rule with nothing computed to keep, or
                    // an erased premise that guards a declared result read.
                    if open.iter().any(|(b, _)| *b == f)
                        || operands.is_empty()
                        || operands.iter().any(|(b, _)| self.facts[*b].result)
                    {
                        refused = true;
                    }
                    over |= open.len() > bound;
                }
                rules.push((i, operands, open));
            }
            if !partial {
                continue;
            }
            if over {
                skipped += 1;
                continue;
            }
            if refused {
                declined += 1;
                continue;
            }
            // Within a branch context, a shape already asked has its answer.
            let key = memory.then(|| implied_shape(context, f, &rules));
            if key.as_ref().is_some_and(|k| s.implied_tried.contains(k)) {
                remembered += 1;
                continue;
            }
            // The executed operands must be the interpretation's values.
            let shared = rules
                .iter()
                .flat_map(|(_, operands, _)| operands)
                .all(|(b, _)| self.corresponds(s, *b, &mut memo));
            self.charge_evaluated()?;
            if !shared {
                declined += 1;
                continue;
            }
            candidates.push((f, rules, key));
        }
        self.charge_evaluated()?;
        if candidates.is_empty() {
            if skipped + declined + remembered > 0 {
                self.event(format!(
                    "implied premises at {}: 0 asked, {skipped} skipped over {bound} open premises, {declined} declined, {remembered} remembered",
                    self.path_label(s)
                ));
            }
            return Ok(Ok(false));
        }
        // A pause comes before the counterexample questions are asked, never
        // between asking them and using their answers.
        if self.swept() {
            s.paused = true;
            return Ok(Ok(false));
        }
        let path = self.path(s)?;
        let assumed = self.literals(&s.assumed);
        // The counterexample questions of every candidate, each in its own
        // fact's scope (grouped with ask 45).
        let per_fact: Vec<(A, Vec<Vec<(GroundAtom, bool)>>)> = candidates
            .iter()
            .map(|(f, rules, _)| {
                let questions = rules
                    .iter()
                    .flat_map(|(_, operands, open)| open.iter().map(move |o| (operands, *o)))
                    .map(|(operands, (o, p))| {
                        operands
                            .iter()
                            .map(|(b, q)| (self.facts[*b].ground.clone(), *q))
                            .chain(std::iter::once((self.facts[o].ground.clone(), !p)))
                            .chain(assumed.iter().cloned())
                            .collect()
                    })
                    .collect();
                (*f, questions)
            })
            .collect();
        let asked = per_fact.len();
        let (answers, _) =
            self.exists_by_fact(s, &path, &per_fact, PlanHypothesis::Omitted, "implied")?;
        let mut installed = false;
        for ((f, rules, key), answers) in candidates.into_iter().zip(answers) {
            // Only a conclusive refusal needs remembering. A successful
            // proof leaves the candidate set. With no counterexample, the
            // witness and totality checks can still run out of work.
            let remember = |s: &mut State| {
                if let Some(key) = key {
                    Rc::make_mut(&mut s.implied_tried).insert(key);
                }
            };
            if answers.iter().any(Option::is_none) {
                continue;
            }
            if answers.contains(&Some(true)) {
                remember(s);
                continue;
            }
            let scope = vec![self.facts[f].ground.clone()];
            let scope = scope.as_slice();
            // No counterexample: f's scope must still have a run at all.
            self.ask("plan_exists (implied witness)", s)?;
            let witness = self.value_questions().plan_exists(
                &path,
                scope,
                &assumed,
                PlanHypothesis::Omitted,
            )?;
            if !matches!(witness, Search::Exists(_)) {
                if let Search::Inconclusive(c) = witness {
                    self.soft(c)?;
                } else if matches!(witness, Search::None) {
                    remember(s);
                }
                continue;
            }
            if self.values.is_some() {
                self.ask("plan_exists (implied witness, original)", s)?;
                let original = self.questions().plan_exists(
                    &path,
                    scope,
                    &assumed,
                    PlanHypothesis::Omitted,
                )?;
                if !matches!(original, Search::Exists(_)) {
                    if let Search::Inconclusive(c) = original {
                        self.soft(c)?;
                    } else if matches!(original, Search::None) {
                        remember(s);
                    }
                    continue;
                }
            }
            if self.options.validate_lowering {
                let entry = Forced {
                    key: vec![f],
                    targets: scope.to_vec(),
                    literals: vec![],
                    direct_only: false,
                };
                let Some(checked) =
                    self.confirm(s, &path, &assumed, &[entry], &mut [Duration::ZERO; 4])?
                else {
                    return Ok(Ok(false));
                };
                if checked.iter().any(|c| c.is_err()) {
                    continue;
                }
            }
            self.install_implied(s, steps, f, &rules);
            computed += 1;
            installed = true;
        }
        self.event(format!(
            "implied premises at {}: {asked} asked, {computed} computed, {skipped} skipped over {bound} open premises, {declined} declined, {remembered} remembered",
            self.path_label(s)
        ));
        Ok(Ok(installed))
    }
    /// Compute `f` as the OR of its live rules over their computed operands
    /// (ask 43), with the implied premises of each rule recorded.
    #[inline(never)]
    fn install_implied(
        &self,
        s: &mut State,
        steps: &mut Vec<Step>,
        f: A,
        rules: &[(usize, Vec<(A, bool)>, Vec<(A, bool)>)],
    ) {
        let mut terms = vec![];
        let mut alternatives = vec![];
        let mut formula = vec![];
        let mut reads = BTreeMap::new();
        let mut prerequisites = BTreeSet::new();
        // Folding constants out of the formula does not remove their
        // ordering dependencies. In particular a true event must fire
        // before a decided alternative can consume its result.
        for (i, (body, _)) in self.facts[f].rules.iter().enumerate() {
            if !s.covered.contains(&(f, i)) && self.dead(s, body) {
                prerequisites.extend(eliminating_constants(s, body));
            }
        }
        for (i, operands, _) in rules {
            prerequisites.extend(constants(s, &self.facts[f].rules[*i].0));
            let mut body = operands.clone();
            body.sort_by_key(|(b, _)| (self.facts[*b].input, self.facts[*b].result));
            let mut conjunction = vec![];
            let mut conj = vec![];
            for (b, p) in &body {
                if !self.facts[*b].input {
                    prerequisites.insert(*b);
                }
                let read = *reads.entry(*b).or_insert_with(|| {
                    terms.push(Term::Read(self.facts[*b].key.clone()));
                    terms.len() - 1
                });
                conjunction.push(if *p {
                    read
                } else {
                    terms.push(Term::Not(read));
                    terms.len() - 1
                });
                let r = Rc::new(F::Read(*b));
                conj.push(if *p { r } else { Rc::new(F::Not(r)) });
            }
            terms.push(Term::And(conjunction));
            alternatives.push(terms.len() - 1);
            formula.push(Rc::new(F::And(conj)));
        }
        terms.push(Term::Or(alternatives));
        let root = terms.len() - 1;
        let expression = Expression { nodes: terms, root };
        let implied = rules
            .iter()
            .filter(|(_, _, open)| !open.is_empty())
            .map(|(i, _, open)| {
                (
                    self.sources[self.facts[f].rules[*i].1].clone(),
                    open.iter()
                        .map(|(o, p)| (self.facts[*o].key.clone(), *p))
                        .collect(),
                )
            })
            .collect();
        s.known[f] = Some(Known::Computed);
        s.formula[f] = Some(Rc::new(F::Or(formula)));
        s.order.push(f);
        s.open -= 1;
        s.settled_by[0] += 1;
        // Its whole equation is compared on accepted runs, and its rejected
        // inputs are checked against H at the leaf.
        s.checked.insert(f);
        s.omits = true;
        steps.push(Step::Compute {
            fact: self.facts[f].key.clone(),
            expression: expression.clone(),
            prerequisites: self.keys(&prerequisites),
            definition: expression,
            sources: rules
                .iter()
                .map(|(i, ..)| self.sources[self.facts[f].rules[*i].1].clone())
                .collect(),
            covered: BTreeSet::new(),
            implied,
        });
    }
    fn settle_under_hypothesis(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        cycle: Option<&BTreeSet<A>>,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let Some(h) = self.hypothesis.filter(|_| !self.rejected(s)) else {
            return Ok(Ok(false));
        };
        // Only designated facts of a frontier knot may be chosen, also on a
        // downstream turn; the others follow their rules once it is cut.
        // At a converged state (ask 42), the wait cycles' designated facts
        // too.
        let mut frontier = self.frontier_facts(s)?;
        frontier.extend(cycle.into_iter().flatten().copied());
        let open: Vec<A> = frontier
            .into_iter()
            .filter(|a| {
                *a != h
                    && self.facts[*a].designated
                    && !self.facts[*a].precedence
                    && !s.owed.contains_key(a)
            })
            .collect();
        if open.is_empty() || s.failed.contains_key(&[vec![h], open.clone()].concat()) {
            return Ok(Ok(false));
        }
        if self.swept() {
            s.paused = true;
            return Ok(Ok(false));
        }
        let path = self.path(s)?;
        // Discovery: the values every H-model on the path gives these facts
        // together. A candidate is installed only after both checks pass in
        // its own scope, one literal at a time, so each recorded proof is
        // exactly the one validated. One choice is installed per turn: rules
        // and ordinary scheduling come before the next. The discovery is
        // reused while the outcomes and carried choices stand.
        let context = (s.outcomes.len(), s.guarded.len());
        let covered = |targets: &BTreeSet<A>| open.iter().all(|a| targets.contains(a));
        let candidates = match &s.discovered {
            Some((at, targets, found)) if *at == context && covered(targets) => found.clone(),
            _ => {
                let targets: Vec<GroundAtom> =
                    open.iter().map(|a| self.facts[*a].ground.clone()).collect();
                self.ask("plan_forced", s)?;
                let found = match self.value_questions().plan_forced(
                    &path,
                    &[],
                    &self.literals(&s.assumed),
                    PlanHypothesis::Holds,
                    &targets,
                )? {
                    PathForced::Forced(f) => f,
                    PathForced::Empty => vec![],
                    PathForced::Inconclusive(c) => {
                        let c = self.soft(c)?;
                        s.failed
                            .insert([vec![h], open].concat(), Unsettled::Inconclusive(c));
                        return Ok(Ok(false));
                    }
                };
                s.discovered = Some((context, open.iter().copied().collect(), found.clone()));
                found
            }
        };
        let mut asked = vec![];
        let failed_key = [vec![h], open.clone()].concat();
        for (atom, value) in candidates {
            let a = self.index(&atom)?;
            // A check 1 disagreement or a cutoff stands until S grows; a
            // candidate off the frontier follows its rules.
            if s.known[a].is_some()
                || !open.contains(&a)
                || !self.may_prove(a, value)
                || s.attempted.get(&(a, value)) == Some(&s.order.len())
            {
                continue;
            }
            // The sweep budget: yield to a split by rules alone, and resume
            // with the candidates left.
            if self.swept() {
                s.paused = true;
                self.asked_event("check 1", true, s, &asked);
                return Ok(Ok(false));
            }
            asked.push(a);
            let assumed = self.literals(&s.assumed);
            let scope = std::slice::from_ref(&atom);
            // Check 1: some run of the path has an H-model, and all give L.
            self.ask("plan_forced", s)?;
            self.asked_about("check 1", vec![(a, Some(value))]);
            match self.value_questions().plan_forced(
                &path,
                scope,
                &assumed,
                PlanHypothesis::Holds,
                scope,
            )? {
                PathForced::Forced(f) if f.contains(&(atom.clone(), value)) => {}
                PathForced::Forced(_) | PathForced::Empty => {
                    s.attempted.insert((a, value), s.order.len());
                    continue;
                }
                PathForced::Inconclusive(c) => {
                    self.soft(c)?;
                    s.attempted.insert((a, value), s.order.len());
                    continue;
                }
            }
            // The positive part of check 1 needs an H-model in the original
            // scope, not only in the substituted one.
            let mut chosen = assumed.clone();
            chosen.push((atom.clone(), value));
            match self.original_witness(s, &path, scope, &chosen, PlanHypothesis::Holds)? {
                Ok(()) => {}
                Err(_) => {
                    s.attempted.insert((a, value), s.order.len());
                    continue;
                }
            }
            // Check 2 is the lowering's promise for a designated relation:
            // trusted unless validation is asked for. Only a proof of it
            // covers classification existence.
            if !self.options.validate_lowering {
                self.settle_proved(s, a, value, true, true, steps);
                self.asked_event("check 1", true, s, &asked);
                return Ok(Ok(true));
            }
            // Check 2: with H's equations but its truth open, every run of
            // the path has an interpretation with the earlier choices and L.
            let mut literals = assumed;
            literals.push((atom.clone(), value));
            self.ask("plan_total (check 2)", s)?;
            self.asked_about("check 2", vec![(a, Some(value))]);
            match self.questions().plan_total(
                &path,
                scope,
                &literals,
                PlanHypothesis::Unconstrained,
                &self.check_options(),
            )? {
                // Every run of the path has an interpretation holding H's
                // equations: classification existence on the path.
                Search::None => s.existence = true,
                // The promise fails on this input: validation stops here,
                // with the earlier choices in force on the path.
                Search::Exists(observation) => {
                    let fact = self.facts[a].key.clone();
                    self.violated_promise(s, "check 2", vec![(fact, value)], observation);
                    return Ok(Ok(false));
                }
                // Unverified: the choice stays open, as for a check 1 cutoff.
                Search::Inconclusive(c) => {
                    let cause = self.soft(c)?;
                    s.attempted.insert((a, value), s.order.len());
                    let fact = self.facts[a].key.clone();
                    self.event(format!(
                        "check 2 cut off: {} = {value} by {}",
                        self.label(&fact),
                        cause.resource
                    ));
                    self.refuse(
                        s,
                        Refusal::Cutoff {
                            path: self.path_facts(s),
                            fact,
                            value,
                            cause,
                        },
                    );
                    continue;
                }
                Search::NotAnalysed => unreachable!(),
            }
            self.settle_proved(s, a, value, true, false, steps);
            self.asked_event("check 1", true, s, &asked);
            return Ok(Ok(true));
        }
        self.asked_event("check 1", true, s, &asked);
        s.failed
            .insert(failed_key, Unsettled::HypothesisChecks(s.refusals.clone()));
        Ok(Ok(false))
    }
    /// Stop the build on a confirmed lowering violation, reporting the
    /// input, the path, the earlier choices and the proposed literals.
    fn violated_promise(
        &mut self,
        s: &State,
        promise: &'static str,
        literals: PathFacts,
        observation: denotate_check::Observation,
    ) {
        let path = self.path_facts(s);
        // The earlier choices in force on the witness: those of the path,
        // and carried ones whose guard holds there.
        let value = self.values_on(s, &observation);
        let choices: PathFacts = s
            .assumed
            .iter()
            .copied()
            .chain(
                s.guarded
                    .iter()
                    .filter(|(_, _, g, gv)| value[*g] == Some(*gv))
                    .map(|(a, v, _, _)| (*a, *v)),
            )
            .map(|(a, v)| (self.facts[a].key.clone(), v))
            .collect();
        self.event(format!(
            "lowering violation: {promise} for {:?} at {}; input {}",
            literals
                .iter()
                .map(|(k, v)| format!("{} = {v}", self.label(k)))
                .collect::<Vec<_>>(),
            self.path_label(s),
            self.input_label(&observation)
        ));
        // Always return the witness that stopped validation, even after
        // the limit on earlier path diagnostics has been reached.
        self.problems.push(Problem::LoweringViolation {
            promise,
            path,
            choices,
            literals,
            observation,
        });
        self.halted = true;
    }
    /// Keep a check 2 refusal as evidence: one per path and literal, at most
    /// eight per path.
    fn refuse(&self, s: &mut State, refusal: Refusal) {
        fn site(r: &Refusal) -> (&PathFacts, &AtomKey, bool) {
            match r {
                Refusal::Cutoff {
                    path, fact, value, ..
                } => (path, fact, *value),
            }
        }
        let new = site(&refusal);
        if s.refusals.len() < 8 && !s.refusals.iter().any(|r| site(r) == new) {
            s.refusals.push(refusal);
        }
    }
    /// One search configuration for every checker question of the build.
    fn check_options(&self) -> q::CheckOptions {
        q::CheckOptions {
            max_worlds: self.options.meaning.max_worlds,
            ..self.options.completion_search.clone()
        }
    }
    /// The current sweep of optional proofs has used its questions.
    fn swept(&self) -> bool {
        // A deterministic budget in questions, not time; `None` settles first.
        !self.finishing
            && self
                .options
                .sweep_questions
                // A sweep asks at least one question, so a resumed sweep
                // always moves.
                .is_some_and(|n| self.calls - self.sweep >= n.max(1))
    }
    /// Record a proof question about `literal` on the current path.
    fn asked_about(&mut self, question: &'static str, literal: Vec<(A, Option<bool>)>) {
        let literal = literal
            .into_iter()
            .map(|(a, v)| (self.facts[a].key.clone(), v))
            .collect();
        self.ledger
            .entry((question, literal))
            .or_default()
            .push((self.at.clone(), self.trial));
    }
    /// Proof questions asked again: on the same path (a resumed sweep or a
    /// trial), or on paths neither of which extends the other (sibling arms,
    /// whose path constraints differ).
    fn repeats(&mut self) {
        let count = |trials: bool| {
            let (mut asks, mut same, mut literals, mut sibling) = (0, 0, 0, 0);
            for asked in self.ledger.values() {
                let paths: Vec<&PathFacts> = asked
                    .iter()
                    .filter(|(_, trial)| trials || !trial)
                    .map(|(p, _)| p)
                    .collect();
                asks += paths.len();
                let distinct: BTreeSet<BTreeSet<(AtomKey, bool)>> =
                    paths.iter().map(|p| p.iter().cloned().collect()).collect();
                same += paths.len() - distinct.len();
                let apart = distinct
                    .iter()
                    .filter(|p| distinct.iter().any(|q| !p.is_subset(q) && !q.is_subset(p)))
                    .count();
                if apart > 0 {
                    literals += 1;
                    sibling += apart - 1;
                }
            }
            format!(
                "{asks} asked; {same} repeated on the same path; {literals} literals asked on sibling paths, {sibling} extra asks there"
            )
        };
        let (all, planned) = (count(true), count(false));
        self.event(format!(
            "proof questions about {} literals: {all}; outside split trials: {planned}",
            self.ledger.len()
        ));
        self.event(format!(
            "classification existence from earlier evidence: {:?}",
            self.reused
        ));
        let w = &self.trial_work;
        self.event(format!(
            "rules-only split trials: {} in {:.2}s (implied inputs {:.2}s, install {:.2}s, refine {:.2}s, settle {:.2}s, undo {:.2}s; input sets {}, distinct {}, shared by several arms {}, cache entries {} holding {} rows, declined {}, hits {}, not used against the candidate {}); full split trial arms: {}",
            self.trials.0,
            self.trials.1.as_secs_f64(),
            w.derive.as_secs_f64(),
            w.install.as_secs_f64(),
            w.refine.as_secs_f64(),
            w.settle.as_secs_f64(),
            w.undo.as_secs_f64(),
            w.sets,
            w.distinct,
            w.shared,
            w.built,
            w.stored,
            w.declined,
            w.hits,
            w.incompatible,
            self.full_trials
        ));
        let o = self.options;
        if o.grouped_existence || o.reuse_cycle_and_probes || o.retained_witnesses {
            self.event(format!(
                "cheaper questions: {} facts asked again in their own scope, {} wait cycles and {} probe answers reused, {} B2 candidates and {} acceptance questions answered by retained witnesses",
                self.local_rechecks,
                self.reuses[0],
                self.reuses[1],
                self.retained_hits[0],
                self.retained_hits[1]
            ));
        }
    }
    fn call(&mut self, question: &'static str) -> Result<()> {
        self.last = question;
        if let Err(e) = room(
            self.calls,
            self.options.completion_oracle_calls(),
            "oracle calls",
        ) {
            self.event(format!("calls exhausted: {:?}", self.asked));
            return Err(e);
        }
        self.calls += 1;
        *self.asked.entry(question).or_default() += 1;
        Ok(())
    }
    fn index(&self, atom: &GroundAtom) -> Result<A> {
        self.index
            .get(atom)
            .copied()
            .ok_or(CheckError::Internal("a proved fact is not in the plan"))
    }
    fn grounds(&self, atoms: &[A]) -> Vec<GroundAtom> {
        atoms
            .iter()
            .map(|a| self.facts[*a].ground.clone())
            .collect()
    }
    fn literals(&self, ls: &[(A, bool)]) -> Vec<(GroundAtom, bool)> {
        ls.iter()
            .map(|(a, v)| (self.facts[*a].ground.clone(), *v))
            .collect()
    }
    /// The checker's view of this path: the computation of each outcome.
    fn path(&mut self, s: &State) -> Result<PlanPath> {
        self.path_with(s, &[])
    }
    /// The path, with the computations of `extra` settled facts as well.
    fn path_with(&mut self, s: &State, extra: &[A]) -> Result<PlanPath> {
        let mut needed = BTreeSet::new();
        let mut pending: Vec<A> = s
            .outcomes
            .iter()
            .map(|(a, _)| *a)
            .chain(s.guarded.iter().map(|(_, _, g, _)| *g))
            .chain(extra.iter().copied())
            .collect();
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if self.facts[a].input || !needed.insert(a) {
                continue;
            }
            let mut reads = vec![];
            reads_of(
                s.formula[a].as_ref().expect("an outcome is settled"),
                &mut reads,
                &mut self.work,
            )?;
            pending.extend(reads);
        }
        let mut computed = vec![];
        for &a in &s.order {
            if needed.contains(&a) {
                self.work.tick(1)?;
                computed.push((
                    self.facts[a].ground.clone(),
                    self.path_formula(s.formula[a].as_ref().unwrap()),
                ));
            }
        }
        Ok(PlanPath {
            inputs: BTreeMap::new(),
            computed,
            outcomes: self.literals(&s.outcomes),
            guarded: s
                .guarded
                .iter()
                .map(|(a, v, g, gv)| {
                    (
                        self.facts[*a].ground.clone(),
                        *v,
                        self.facts[*g].ground.clone(),
                        *gv,
                    )
                })
                .collect(),
        })
    }
    fn path_formula(&self, f: &Rc<F>) -> PathFormula {
        fn go(
            f: &Rc<F>,
            facts: &[Fact],
            nodes: &mut Vec<PathTerm>,
            memo: &mut BTreeMap<*const F, usize>,
        ) -> usize {
            if let Some(i) = memo.get(&Rc::as_ptr(f)) {
                return *i;
            }
            let t = match &**f {
                F::Const(v) => PathTerm::Constant(*v),
                F::Read(a) => PathTerm::Read(facts[*a].ground.clone()),
                F::Not(x) => PathTerm::Not(go(x, facts, nodes, memo)),
                F::And(xs) => PathTerm::And(xs.iter().map(|x| go(x, facts, nodes, memo)).collect()),
                F::Or(xs) => PathTerm::Or(xs.iter().map(|x| go(x, facts, nodes, memo)).collect()),
                F::If(a, t, e) => PathTerm::If {
                    atom: facts[*a].ground.clone(),
                    when_true: go(t, facts, nodes, memo),
                    when_false: go(e, facts, nodes, memo),
                },
            };
            nodes.push(t);
            memo.insert(Rc::as_ptr(f), nodes.len() - 1);
            nodes.len() - 1
        }
        let mut nodes = vec![];
        let root = go(f, &self.facts, &mut nodes, &mut BTreeMap::new());
        PathFormula { nodes, root }
    }

    /// B2: fix the computed split candidates of the current turn whose
    /// value is the same on every permitted run reaching the path. One
    /// reachable run proposes each value; then each solve in the same question looks
    /// for a run reaching the path whose computation contradicts any
    /// proposal, and drops every proposal it contradicts. When none is
    /// left to contradict, the survivors are certified together. The plan's
    /// own computation decides, never an interpretation, and no proposal is
    /// assumed while it is tested.
    ///
    /// `without_frontier`: only when no frontier knot remains, the early
    /// turn before the proofs over every open fact (C2). The attempt record
    /// is shared with the plan loop's turn, so a context is asked once.
    fn bulk_fixes(&mut self, s: &mut State, without_frontier: bool) -> Result<bool> {
        let turn = (s.context_key(), s.downstream);
        if s.bulk_tried == Some(turn) {
            return Ok(false);
        }
        let frontier = self.frontier_facts(s)?;
        if without_frontier && !frontier.is_empty() {
            return Ok(false);
        }
        s.bulk_tried = Some(turn);
        let widened = frontier.is_empty() || s.downstream;
        let candidates = self.candidates(s, &frontier, widened)?.fix;
        if candidates.is_empty() {
            return Ok(false);
        }
        // Candidates an earlier fix on this path showed to vary still vary:
        // they are not proposed again.
        if s.shown_varying.0 != s.outcomes.len() {
            s.shown_varying = (s.outcomes.len(), BTreeSet::new());
        }
        // Ask 45: two retained runs reaching this path that compute a candidate
        // differently show it varies.
        if self.options.retained_witnesses && s.retained_runs.len() > 1 {
            let mut shown = vec![];
            for &c in &candidates {
                let mut seen = [false, false];
                for (inputs, _) in s.retained_runs.iter() {
                    if let Some(v) = self.run_value(s, c, inputs, &mut BTreeMap::new()) {
                        seen[v as usize] = true;
                    }
                }
                if seen == [true, true] {
                    shown.push(c);
                }
            }
            self.charge_evaluated()?;
            self.retained_hits[0] += shown
                .iter()
                .filter(|c| !s.shown_varying.1.contains(c))
                .count();
            s.shown_varying.1.extend(shown);
        }
        let asked: Vec<A> = candidates
            .iter()
            .copied()
            .filter(|c| !s.shown_varying.1.contains(c))
            .collect();
        let skipped = candidates.len() - asked.len();
        if asked.is_empty() {
            return Ok(false);
        }
        let path = self.path_with(s, &asked)?;
        // One question: a reachable assignment proposes each candidate's
        // value, and further solves on the same encoding drop every proposal
        // some reachable assignment contradicts.
        self.ask("plan_constants", s)?;
        let found = self
            .questions()
            .plan_constants(&path, &self.grounds(&asked))?;
        if let Some(cause) = found.cutoff {
            self.soft(cause)?;
            return Ok(false);
        }
        let proposals: Vec<(A, bool)> = found
            .constants
            .iter()
            .map(|(atom, v)| Ok((self.index(atom)?, *v)))
            .collect::<Result<_>>()?;
        if found.reachable {
            let constant: BTreeSet<A> = proposals.iter().map(|(c, _)| *c).collect();
            s.shown_varying
                .1
                .extend(asked.iter().copied().filter(|c| !constant.contains(c)));
        }
        if proposals.is_empty() {
            return Ok(false);
        }
        let rounds = found.solves;
        let mut names: Vec<String> = proposals
            .iter()
            .take(8)
            .map(|(c, v)| format!("{} = {v}", self.label(&self.facts[*c].key)))
            .collect();
        if proposals.len() > 8 {
            names.push("…".into());
        }
        self.event(format!(
            "fixed {} of {} candidates at {}{} in one question, {rounds} solves: {}",
            proposals.len(),
            candidates.len(),
            self.path_label(s),
            if skipped > 0 {
                format!(" ({skipped} shown to vary earlier, not asked)")
            } else {
                String::new()
            },
            names.join(", ")
        ));
        // The fixed outcomes extend every later question's scope: proof
        // results found without them are asked again.
        for (c, v) in proposals {
            self.apply_outcome(s, c, v)?;
            s.outcomes.push((c, v));
        }
        // Fixed outcomes keep the reachable inputs: the memo stays valid.
        s.shown_varying.0 = s.outcomes.len();
        s.failed.clear();
        s.attempted.clear();
        s.discovered = None;
        s.downstream = false;
        s.downstream_tried = None;
        s.acceptance_asked = false;
        Ok(true)
    }
    /// The last resort when no choice under H holds on this path (A8): the
    /// split whose arms let H force the most open designated frontier facts,
    /// asked by H discovery in each arm and installing nothing. Each real
    /// arm then schedules normally, its own fallback included.
    #[allow(clippy::type_complexity)]
    fn guided(
        &mut self,
        s: &State,
    ) -> Result<std::result::Result<Option<(A, [Option<Arm>; 2])>, Inconclusive>> {
        let Some(h) = self.hypothesis.filter(|_| !self.rejected(s)) else {
            return Ok(Ok(None));
        };
        let frontier = self.frontier_facts(s)?;
        let designated: Vec<A> = frontier
            .iter()
            .copied()
            .filter(|a| {
                *a != h
                    && self.facts[*a].designated
                    && !self.facts[*a].precedence
                    && !s.owed.contains_key(a)
            })
            .collect();
        if designated.is_empty() {
            return Ok(Ok(None));
        }
        // Both turns' shortlists, each under its own cap.
        let mut list = self.candidates(s, &frontier, false)?.split;
        for c in self.candidates(s, &frontier, true)?.split {
            if !list.contains(&c) {
                list.push(c);
            }
        }
        let mut best: Option<((bool, usize), A, [usize; 2])> = None;
        for c in list {
            let mut forced = [0; 2];
            for (slot, value) in forced.iter_mut().zip([true, false]) {
                let mut t = s.clone();
                self.apply_outcome(&mut t, c, value)?;
                t.outcomes.push((c, value));
                self.evaluate(&mut t, &mut vec![])?;
                t.discharge();
                let path = self.path(&t)?;
                self.ask("plan_reachable", &t)?;
                match self.questions().plan_reachable(&path)? {
                    Search::None => continue,
                    Search::Exists(_) => {}
                    Search::Inconclusive(cause) => return Ok(Err(cause)),
                    Search::NotAnalysed => unreachable!(),
                }
                // The open designated facts on this arm's own frontier that
                // a choice could settle there: not owed (C7).
                let targets: Vec<GroundAtom> = self
                    .frontier_facts(&t)?
                    .into_iter()
                    .filter(|a| {
                        *a != h
                            && self.facts[*a].designated
                            && !self.facts[*a].precedence
                            && !t.owed.contains_key(a)
                    })
                    .map(|a| self.facts[a].ground.clone())
                    .collect();
                if targets.is_empty() {
                    continue;
                }
                self.ask("plan_forced (guided)", &t)?;
                match self.value_questions().plan_forced(
                    &path,
                    &[],
                    &self.literals(&t.assumed),
                    PlanHypothesis::Holds,
                    &targets,
                )? {
                    PathForced::Forced(f) => *slot = f.len(),
                    PathForced::Empty => {}
                    PathForced::Inconclusive(cause) => return Ok(Err(cause)),
                }
            }
            let score = (forced.iter().all(|n| *n > 0), forced[0] + forced[1]);
            if score.1 > 0 && best.as_ref().is_none_or(|(b, ..)| score > *b) {
                best = Some((score, c, forced));
            }
        }
        let Some((_, c, forced)) = best else {
            return Ok(Ok(None));
        };
        self.event(format!(
            "guided split on {} at {}: H forces {} / {} designated facts",
            self.label(&self.facts[c].key),
            self.path_label(s),
            forced[0],
            forced[1]
        ));
        let mut arms = [None, None];
        for (slot, value) in arms.iter_mut().zip([true, false]) {
            match self.arm(s, c, value)? {
                Ok(arm) => *slot = arm,
                Err(cause) => return Ok(Err(cause)),
            }
        }
        if arms.iter().all(Option::is_none) {
            return Ok(Ok(None));
        }
        Ok(Ok(Some((c, arms))))
    }
    /// The split: a settled derived fact whose arms settle open facts. Facts
    /// the open rules test come first, then H, then the rest of their cone.
    #[allow(clippy::type_complexity)]
    /// Ask 35: whether a selected split waits for the fallback under H. Its
    /// turn has no split that rules alone make progress with on both arms,
    /// it is no split on H and fixes nothing, and a designated choice under
    /// H is still untried in this path context.
    fn defers(&mut self, s: &State, split: &(A, [Option<Arm>; 2])) -> Result<bool> {
        let (c, arms) = split;
        if !self.options.one_sided_after_hypothesis
            || self.turn_gains.iter().any(|(_, g)| g[0] > 0 && g[1] > 0)
            || Some(*c) == self.hypothesis
            || arms.iter().any(Option::is_none)
            || s.fallback_tried == Some(s.context_key())
        {
            return Ok(false);
        }
        self.choice_open(s)
    }
    /// A designated frontier fact the fallback under H may still settle.
    fn choice_open(&mut self, s: &State) -> Result<bool> {
        let Some(h) = self.hypothesis.filter(|_| !self.rejected(s)) else {
            return Ok(false);
        };
        let open: Vec<A> = self
            .frontier_facts(s)?
            .into_iter()
            .filter(|a| {
                *a != h
                    && self.facts[*a].designated
                    && !self.facts[*a].precedence
                    && !s.owed.contains_key(a)
            })
            .collect();
        Ok(!open.is_empty() && !s.failed.contains_key(&[vec![h], open].concat()))
    }
    /// The event of a one-sided split that waits, with the turn's gains.
    fn deferred_event(&mut self, s: &State, c: A, first: &str) {
        let gains = |this: &Self, (a, g): &(A, [usize; 2])| {
            format!("{} {} / {}", this.label(&this.facts[*a].key), g[0], g[1])
        };
        let mut shown: Vec<String> = self
            .turn_gains
            .iter()
            .take(8)
            .map(|x| gains(self, x))
            .collect();
        if self.turn_gains.len() > 8 {
            shown.push(format!("… {} more", self.turn_gains.len() - 8));
        }
        self.event(format!(
            "one-sided turn at {}: {} waits for {first} (rules-only gains: {})",
            self.path_label(s),
            self.label(&self.facts[c].key),
            shown.join(", ")
        ));
    }
    fn choose(
        &mut self,
        s: &State,
    ) -> Result<std::result::Result<Option<(A, [Option<Arm>; 2])>, Inconclusive>> {
        // Cheap first: candidates ranked by what rules alone settle in their
        // arms, asking the checker nothing.
        let mut ranking = self.ranked(s, self.options.ranking_peel)?;
        self.turn_gains = ranking.order.iter().map(|(c, g, _)| (*c, *g)).collect();
        // C5: unless a probe of this ranking found a two-sided candidate,
        // the first candidate whose full trial makes progress is taken; the
        // rest are not tried. This only stops the search sooner.
        let mut fallback = None;
        let mut next = 0;
        while next < ranking.order.len() {
            let c = ranking.order[next].0;
            next += 1;
            let mut arms = [None, None];
            let mut progress = [false, false];
            for (i, value) in [true, false].into_iter().enumerate() {
                self.trial = true;
                self.full_trials += 1;
                let tried = self.arm(s, c, value);
                self.trial = false;
                if self.halted {
                    return Ok(Ok(None));
                }
                match tried? {
                    Ok(Some(arm)) => {
                        progress[i] = !arm.settled.is_empty() || self.rejected(&arm.state);
                        arms[i] = Some(arm);
                    }
                    Ok(None) => progress[i] = true,
                    Err(cause) => return Ok(Err(cause)),
                }
            }
            if arms.iter().all(Option::is_none) {
                // A peel that cannot be taken: the rest of its turn is
                // ranked as usual, without it, before any probe.
                if ranking.peel == Some(c) {
                    let scored = std::mem::replace(&mut ranking.scored, Scored::empty());
                    ranking = self.retry_peel(s, scored, c)?;
                    next = 0;
                }
                continue;
            }
            // An unreachable outcome fixes the fact on this path, whatever
            // the other arm settles: no branch.
            if arms.iter().any(Option::is_none) {
                return Ok(Ok(Some((c, arms))));
            }
            if progress.iter().all(|p| *p) {
                return Ok(Ok(Some((c, arms))));
            }
            if !ranking.two_sided && progress.iter().any(|p| *p) {
                return Ok(Ok(Some((c, arms))));
            }
            if fallback.is_none()
                && arms
                    .iter()
                    .flatten()
                    .any(|a| !a.settled.is_empty() || self.rejected(&a.state))
            {
                fallback = Some((c, arms));
            }
        }
        Ok(Ok(fallback))
    }
    /// Settled derived facts that may split or be fixed on this turn,
    /// through live rules only, each list under its own cap. On the
    /// frontier's own turn: the computed premises of its live rules, most
    /// read first. On a downstream turn (`widened` with a frontier): the
    /// premises the other open facts' live rules read, then the rest of
    /// their live cone, without the frontier's exhausted ones. With no
    /// frontier: every open fact's premises, most read first (C2), then H,
    /// then the rest of their live cone. A computed H follows a frontier or
    /// downstream list outside the cap: a split on H is its own
    /// classification step.
    ///
    /// A fact read once (C3) is no split candidate: the rule reading it is
    /// credited to the eligible premises of its live rules instead, most
    /// credited first. The fix list keeps it and reaches what it reads.
    fn candidates(
        &mut self,
        s: &State,
        frontier: &BTreeSet<A>,
        widened: bool,
    ) -> Result<Shortlists> {
        let cap = self.options.max_split_candidates;
        let hypothesis = self.hypothesis.filter(|h| self.eligible(s, *h));
        let classification = |candidates: &mut Vec<A>, splitting: bool| {
            if let Some(h) = hypothesis.filter(|h| !splitting || !s.owners.contains_key(h)) {
                if !candidates.contains(&h) {
                    candidates.push(h);
                }
            }
        };
        let none = BTreeSet::new();
        // The frontier's computed premises by the live ground rules that
        // read them, so the cap cannot drop a widely read premise.
        let heads: Vec<A> = frontier.iter().copied().collect();
        let ranked = self.by_readers(s, &heads, &none)?;
        let frontier_premises = ranked.len();
        if !widened {
            let (credited, through) = self.split_weights(s, &heads, &none)?;
            self.shortlist = (frontier_premises, credited.len());
            let mut split = credited.clone();
            self.truncated |= split.len() > cap;
            split.truncate(cap);
            classification(&mut split, true);
            let mut fix = ranked;
            let mut listed: BTreeSet<A> = fix.iter().copied().collect();
            let passed = through.clone();
            for a in through.into_iter().chain(credited) {
                if listed.insert(a) {
                    fix.push(a);
                }
            }
            fix.truncate(cap);
            classification(&mut fix, false);
            return Ok(Shortlists {
                split,
                fix,
                through: passed,
            });
        }
        // A downstream turn starts where the frontier's candidates failed;
        // with no frontier every open fact takes part.
        let turn = !frontier.is_empty();
        let open: Vec<A> = (0..self.facts.len())
            .filter(|a| !self.facts[*a].input && s.known[*a].is_none() && !frontier.contains(a))
            .collect();
        let exhausted: BTreeSet<A> = ranked.iter().copied().collect();
        let (credited, mut through) = self.split_weights(s, &open, &exhausted)?;
        // The fix list: on a downstream turn the premises in the order the
        // open rules read them; with no frontier, most read first (C2).
        let mut fix = if turn {
            let mut direct = vec![];
            let mut seen = exhausted.clone();
            for &a in &open {
                for (n, (body, _)) in self.facts[a].rules.iter().enumerate() {
                    if self.dead(s, body) || s.covered.contains(&(a, n)) {
                        continue;
                    }
                    for (b, _) in body {
                        if self.eligible(s, *b) && seen.insert(*b) {
                            direct.push(*b);
                        }
                    }
                }
            }
            direct
        } else {
            self.by_readers(s, &open, &none)?
        };
        let mut split = credited;
        if !turn {
            classification(&mut fix, false);
            classification(&mut split, true);
        }
        // The rest of the live cone, for both lists.
        let mut in_fix: BTreeSet<A> = fix.iter().chain(&exhausted).copied().collect();
        let mut in_split: BTreeSet<A> = split.iter().chain(&exhausted).copied().collect();
        let mut in_through: BTreeSet<A> = through.iter().copied().collect();
        let mut pending = open.clone();
        let mut visited: BTreeSet<A> = open.iter().copied().collect();
        while let Some(a) = pending.pop() {
            for (n, (body, _)) in self.facts[a].rules.iter().enumerate() {
                if self.dead(s, body) || s.covered.contains(&(a, n)) {
                    continue;
                }
                for (b, _) in body {
                    if visited.insert(*b) {
                        pending.push(*b);
                        if self.eligible(s, *b) {
                            if in_fix.insert(*b) {
                                fix.push(*b);
                            }
                            if self.passes(s, *b) {
                                if in_through.insert(*b) {
                                    through.push(*b);
                                }
                            } else if !s.owners.contains_key(b) && in_split.insert(*b) {
                                split.push(*b);
                            }
                        }
                    }
                }
            }
        }
        self.work.tick(visited.len())?;
        self.passed.extend(through.iter().copied());
        self.shortlist = (if turn { 0 } else { frontier_premises }, split.len());
        self.truncated |= split.len() > cap;
        split.truncate(cap);
        fix.truncate(cap);
        classification(&mut split, true);
        if turn {
            classification(&mut fix, false);
        }
        Ok(Shortlists {
            split,
            fix,
            through,
        })
    }
    /// A computed derived fact a split or fix may use. A precedence fact is
    /// constant: splitting on it decides nothing.
    fn eligible(&self, s: &State, a: A) -> bool {
        let f = &self.facts[a];
        !f.input && !f.precedence && s.known[a] == Some(Known::Computed)
    }
    /// An eligible fact read once (C3), H excepted, whose live rules read an
    /// eligible fact: its split weight passes to what it reads. With only
    /// raw inputs or open facts behind it, the fact itself stays a candidate.
    fn passes(&self, s: &State, a: A) -> bool {
        self.facts[a].read_once
            && Some(a) != self.hypothesis
            && self.eligible(s, a)
            && self.facts[a]
                .rules
                .iter()
                .enumerate()
                .any(|(n, (body, _))| {
                    !self.dead(s, body)
                        && !s.covered.contains(&(a, n))
                        && body.iter().any(|(b, _)| self.eligible(s, *b))
                })
    }
    /// The eligible premises the live rules of `heads` read, outside `skip`,
    /// by the number of those rules reading each (a rule counts once per
    /// premise, either polarity), first encounter breaking ties.
    fn by_readers(&mut self, s: &State, heads: &[A], skip: &BTreeSet<A>) -> Result<Vec<A>> {
        let mut readers: Vec<(A, usize)> = vec![];
        let mut at = BTreeMap::new();
        for &a in heads {
            self.work.tick(self.facts[a].rules.len() + 1)?;
            for (n, (body, _)) in self.facts[a].rules.iter().enumerate() {
                if self.dead(s, body) || s.covered.contains(&(a, n)) {
                    continue;
                }
                let mut counted = BTreeSet::new();
                for &(b, _) in body {
                    if self.eligible(s, b) && !skip.contains(&b) && counted.insert(b) {
                        let i = *at.entry(b).or_insert_with(|| {
                            readers.push((b, 0));
                            readers.len() - 1
                        });
                        readers[i].1 += 1;
                    }
                }
            }
        }
        readers.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
        Ok(readers.into_iter().map(|(b, _)| b).collect())
    }
    /// C3's split weights over the live rules of `heads`: each rule credits
    /// once every eligible fact outside `skip` that it reads, passing
    /// through facts read once to the eligible premises of their live rules,
    /// also by several routes. The credited facts, most credited first with
    /// first encounter breaking ties, and the facts passed through, in
    /// encounter order; these are recorded in `passed`.
    fn split_weights(
        &mut self,
        s: &State,
        heads: &[A],
        skip: &BTreeSet<A>,
    ) -> Result<(Vec<A>, Vec<A>)> {
        let mut credit: Vec<(A, usize)> = vec![];
        let mut at = BTreeMap::new();
        let mut through = vec![];
        let mut passed = BTreeSet::new();
        for &a in heads {
            for (n, (body, _)) in self.facts[a].rules.iter().enumerate() {
                if self.dead(s, body) || s.covered.contains(&(a, n)) {
                    continue;
                }
                // Facts this rule reached, so it credits each once.
                let mut reached = BTreeSet::new();
                let mut todo: Vec<A> = body.iter().rev().map(|(b, _)| *b).collect();
                while let Some(b) = todo.pop() {
                    self.work.tick(1)?;
                    if skip.contains(&b) || !self.eligible(s, b) || !reached.insert(b) {
                        continue;
                    }
                    // An owner of owed facts is branched on only once the
                    // independent work is done (C7).
                    if s.owners.contains_key(&b) {
                        continue;
                    }
                    if self.passes(s, b) {
                        if passed.insert(b) {
                            through.push(b);
                        }
                        for (inner, _) in self.facts[b].rules.iter().rev() {
                            if !self.dead(s, inner) {
                                todo.extend(inner.iter().rev().map(|(c, _)| *c));
                            }
                        }
                        continue;
                    }
                    let i = *at.entry(b).or_insert_with(|| {
                        credit.push((b, 0));
                        credit.len() - 1
                    });
                    credit[i].1 += 1;
                }
            }
        }
        self.passed.extend(passed);
        credit.sort_by_key(|(_, count)| std::cmp::Reverse(*count));
        Ok((credit.into_iter().map(|(b, _)| b).collect(), through))
    }
    /// A split whose arm settles facts by rules alone, asking the checker
    /// only whether each arm is reachable: one-sided progress suffices, and
    /// every feasible arm is planned.
    fn structural(&mut self, s: &State) -> Result<Option<(A, [Option<Arm>; 2])>> {
        let mut ranking = self.ranked(s, self.options.ranking_peel)?;
        self.turn_gains = ranking.order.iter().map(|(c, g, _)| (*c, *g)).collect();
        let mut next = 0;
        while next < ranking.order.len() {
            let (c, gains, probed) = ranking.order[next];
            next += 1;
            // The shared score decides eligibility: progress by rules on an
            // arm, or forcing on both arms in its probe (B1).
            if gains == [0, 0] && !probed {
                continue;
            }
            let mut trials = vec![];
            for value in [true, false] {
                let mut t = s.clone();
                t.retained_runs = self.runs_on(s, c, value);
                self.charge_evaluated()?;
                self.apply_outcome(&mut t, c, value)?;
                t.outcomes.push((c, value));
                t.failed.clear();
                t.attempted.clear();
                t.discovered = None;
                t.acceptance_asked = false;
                t.paused = false;
                t.structural_none = None;
                t.downstream = false;
                t.downstream_tried = None;
                let mut steps = vec![];
                self.evaluate(&mut t, &mut steps)?;
                trials.push((t, steps));
            }
            let mut arms = [None, None];
            for (slot, (state, steps)) in arms.iter_mut().zip(trials) {
                let path = self.path(&state)?;
                self.ask("plan_reachable", &state)?;
                let reachable = match self.questions().plan_reachable(&path)? {
                    Search::None => false,
                    Search::Exists(_) => true,
                    // Unreachable only when no permitted assignment takes it.
                    Search::Inconclusive(c) => {
                        self.soft(c)?;
                        true
                    }
                    Search::NotAnalysed => unreachable!(),
                };
                if reachable {
                    let settled = state.order[s.order.len()..].iter().copied().collect();
                    *slot = Some(Arm {
                        state,
                        steps,
                        settled,
                    });
                }
            }
            // Two unreachable outcomes supply no split; a peel that cannot be
            // taken leaves the rest of its turn ranked as usual. One fixes
            // the fact on this path; otherwise a split needs progress on a
            // feasible arm, or its probe.
            match arms.iter().flatten().count() {
                0 => {
                    if ranking.peel == Some(c) {
                        let scored = std::mem::replace(&mut ranking.scored, Scored::empty());
                        ranking = self.retry_peel(s, scored, c)?;
                        next = 0;
                    }
                    continue;
                }
                1 => return Ok(Some((c, arms))),
                _ => {}
            }
            if probed || arms.iter().flatten().any(|a| a.state.open < s.open) {
                return Ok(Some((c, arms)));
            }
        }
        Ok(None)
    }
    /// The shortlisted candidates, best first by what rules alone settle
    /// when each is fixed: progress on both arms, then the most facts
    /// settled in all, then candidate order. Candidates that settle nothing
    /// either way follow, in candidate order.
    /// Each candidate with its score: the facts rules alone settle on each
    /// arm (the basis both decision paths share).
    /// `peel`: a candidate whose rules-only trial settles at least 90% of
    /// the open facts on one arm comes first, without ranking probes (C8).
    fn ranked(&mut self, s: &State, peel: bool) -> Result<Ranking> {
        let scored = self.scored(s, peel && self.options.first_peel)?;
        self.ordered(s, scored, peel)
    }
    /// A failed first peel can leave untried candidates on the shortlist.
    /// Finish scoring before B1 looks up their rules-only gains.
    fn retry_peel(&mut self, s: &State, mut scored: Scored, failed: A) -> Result<Ranking> {
        if scored.rules.len() < scored.candidates.len() {
            scored = self.scored(s, false)?;
        }
        let ranking = self.ordered(s, scored.without(failed), false)?;
        self.turn_gains = ranking.order.iter().map(|(c, g, _)| (*c, *g)).collect();
        Ok(ranking)
    }
    /// The shortlist of this turn and its rules-only trials.
    fn scored(&mut self, s: &State, stop_at_peel: bool) -> Result<Scored> {
        let started = Instant::now();
        // The parent's frontier knots, live self-loops included: a split is
        // ranked first by the frontier facts it settles in each arm.
        let frontier = self.frontier_facts(s)?;
        let widened = frontier.is_empty() || s.downstream;
        let lists = self.candidates(s, &frontier, widened)?;
        let names = |list: &[A]| {
            let mut names: Vec<String> = list
                .iter()
                .take(8)
                .map(|a| self.label(&self.facts[*a].key))
                .collect();
            if list.len() > 8 {
                names.push(format!("… {} more", list.len() - 8));
            }
            names.join(", ")
        };
        self.event(format!(
            "split candidates at {}: {}; read once, passed through: {}",
            self.path_label(s),
            names(&lists.split),
            names(&lists.through)
        ));
        let candidates = lists.split;
        let mut scored = vec![];
        let mut rest = vec![];
        // C9: with the cache on, the input literals each trial arm implies
        // are derived once on the parent and counted by a hash of the set;
        // the sets themselves are derived again at each trial. The effect of
        // a set several arms imply is computed once without a candidate and
        // replayed: each trial still installs its own candidate and
        // propagates its consequences to the same fixed point. An effect
        // that makes the candidate constant the other way is not used for
        // that arm: the plain trial pins the candidate first.
        let caching = self.options.trial_cache;
        let mut counts: BTreeMap<u64, usize> = BTreeMap::new();
        let mut hashes: Vec<[Option<u64>; 2]> = vec![];
        if caching {
            let derived = Instant::now();
            for &c in &candidates {
                let mut arm_hashes = [None, None];
                for (slot, value) in arm_hashes.iter_mut().zip([true, false]) {
                    let set = self.implied_inputs(s, c, value)?;
                    if !set.is_empty() {
                        let h = set_hash(&set);
                        *counts.entry(h).or_default() += 1;
                        *slot = Some(h);
                    }
                }
                hashes.push(arm_hashes);
            }
            self.trial_work.derive += derived.elapsed();
            self.trial_work.sets += counts.values().sum::<usize>();
            self.trial_work.distinct += counts.len();
            self.trial_work.shared += counts.values().filter(|n| **n > 1).count();
        }
        // Retained per ranking, in stored rows: each effect's key, refined
        // and settled facts, and the rule size behind each formula it keeps.
        // 16 times the program's facts, at most 2M (provisional).
        let room = (16 * self.facts.len()).min(1 << 21);
        let mut stored = 0;
        let mut cache: BTreeMap<u64, InputEffect> = BTreeMap::new();
        let mut declined: BTreeSet<u64> = BTreeSet::new();
        // The path is at a rules fixpoint here, so setting a candidate can
        // only settle its readers and what follows from them: each trial is
        // evaluated from those readers on one working copy, then undone.
        let mut t = s.clone();
        for (order, &c) in candidates.iter().enumerate() {
            self.trials.0 += 2;
            let mut gains = [0; 2];
            let mut cycle = [0; 2];
            for (arm, value) in [true, false].into_iter().enumerate() {
                let derived = Instant::now();
                let inputs = self.implied_inputs(s, c, value)?;
                self.trial_work.derive += derived.elapsed();
                let installed = Instant::now();
                let shared = caching
                    .then(|| hashes[order][arm])
                    .flatten()
                    .filter(|h| counts[h] > 1 && !declined.contains(h));
                let mut placed = false;
                if let Some(h) = shared {
                    match cache.get(&h) {
                        Some(effect) if effect.key == inputs => {
                            self.work.tick(effect.rows)?;
                            for &(a, k) in &effect.refined {
                                t.known[a] = k;
                                t.refined.push(a);
                            }
                            for (a, k, f) in &effect.settled {
                                t.known[*a] = *k;
                                // A constant's formula is its value, as settled.
                                t.formula[*a] = match (k, f) {
                                    (Some(Known::Constant(v)), _) => Some(Rc::new(F::Const(*v))),
                                    (_, f) => f.clone(),
                                };
                                t.order.push(*a);
                            }
                            (t.open, t.settled_by) = (effect.open, effect.settled_by);
                            placed = true;
                            self.trial_work.hits += 1;
                        }
                        // A different set under the same hash: no reuse.
                        Some(_) => {}
                        None => {
                            // The inputs alone, to their fixed point.
                            self.install_inputs(&mut t, c, &inputs);
                            self.evaluate_from(&mut t, vec![], &mut vec![], |work, n| {
                                work.tick(n)
                            })?;
                            placed = true;
                            let refined: Vec<(A, Option<Known>)> = t.refined[s.refined.len()..]
                                .iter()
                                .map(|a| (*a, t.known[*a]))
                                .collect();
                            // A constant needs no formula to fold its readers.
                            let mut rows = inputs.len() + refined.len();
                            let settled: Vec<(A, Option<Known>, Option<Rc<F>>)> = t.order
                                [s.order.len()..]
                                .iter()
                                .map(|a| {
                                    rows += 1;
                                    let f = (t.known[*a] == Some(Known::Computed)).then(|| {
                                        rows += self.facts[*a]
                                            .rules
                                            .iter()
                                            .map(|(b, _)| b.len() + 1)
                                            .sum::<usize>();
                                        t.formula[*a].clone()
                                    });
                                    (*a, t.known[*a], f.flatten())
                                })
                                .collect();
                            self.work.tick(rows)?;
                            if stored + rows <= room {
                                stored += rows;
                                self.trial_work.built += 1;
                                self.trial_work.stored += rows;
                                cache.insert(
                                    h,
                                    InputEffect {
                                        key: inputs.clone(),
                                        refined,
                                        settled,
                                        open: t.open,
                                        settled_by: t.settled_by,
                                        rows,
                                    },
                                );
                            } else {
                                // Not retained: later arms with this set run plainly.
                                declined.insert(h);
                                self.trial_work.declined += 1;
                            }
                        }
                    }
                }
                if placed {
                    if t.known[c] == Some(Known::Constant(!value)) {
                        // The inputs alone decide the candidate the other
                        // way: back to the untouched parent.
                        self.trial_work.incompatible += 1;
                        undo(&mut t, s, c);
                        placed = false;
                    } else {
                        for &(a, _) in &inputs {
                            t.input_source.insert(a, c);
                        }
                        t.make_constant(c, value);
                    }
                }
                if !placed {
                    t.make_constant(c, value);
                    self.install_inputs(&mut t, c, &inputs);
                }
                self.trial_work.install += installed.elapsed();
                #[cfg(debug_assertions)]
                let mut full = t.clone();
                // The candidate's readers, and those of the computed facts
                // it refines, are evaluated from that change.
                let refined = Instant::now();
                let mut pending = vec![];
                self.refine(&mut t, &mut pending, &mut |work, n| work.tick(n))?;
                self.trial_work.refine += refined.elapsed();
                let settled = Instant::now();
                let evaluated =
                    self.evaluate_from(&mut t, pending, &mut vec![], |work, n| work.tick(n));
                self.trial_work.settle += settled.elapsed();
                let gain = s.open - t.open;
                // A computed wait is progress, like a frontier fact.
                let progress = t.order[s.order.len()..]
                    .iter()
                    .filter(|a| frontier.contains(a) || self.facts[**a].precedence)
                    .count();
                (gains[arm], cycle[arm]) = (gain, progress);
                #[cfg(debug_assertions)]
                let seeded = t.known.clone();
                #[cfg(debug_assertions)]
                if evaluated.is_ok() {
                    // An independent trial without the cache: the outcome
                    // and its inputs installed on the parent, propagated.
                    // Its work belongs to the assertion.
                    let mut plain = s.clone();
                    plain.make_constant(c, value);
                    self.install_inputs(&mut plain, c, &inputs);
                    self.evaluate_from(&mut plain, vec![], &mut vec![], |work, _| {
                        work.limits.cancellation.check()
                    })?;
                    let plain_progress = plain.order[s.order.len()..]
                        .iter()
                        .filter(|a| frontier.contains(a) || self.facts[**a].precedence)
                        .count();
                    assert_eq!(
                        (gain, progress),
                        (s.open - plain.open, plain_progress),
                        "a cached trial scores differently from an uncached one"
                    );
                    assert!(
                        seeded == plain.known,
                        "a cached trial's values differ from an uncached one"
                    );
                }
                // Undo: t is s again, refinements of facts settled before
                // the trial included.
                let undone = Instant::now();
                undo(&mut t, s, c);
                self.trial_work.undo += undone.elapsed();
                evaluated?;
                #[cfg(debug_assertions)]
                {
                    debug_assert!(t.known == s.known, "a trial left a refinement behind");
                    debug_assert_eq!(t.input_source, s.input_source);
                    self.refine_all(&mut full)?;
                    let pending = self.open_facts(&full);
                    // The reference calculation still polls caller cancellation.
                    // Its work belongs to the assertion, outside the planner allowance.
                    self.evaluate_from(&mut full, pending, &mut vec![], |work, _| {
                        work.limits.cancellation.check()
                    })?;
                    let full_cycle = full.order[s.order.len()..]
                        .iter()
                        .filter(|a| frontier.contains(a) || self.facts[**a].precedence)
                        .count();
                    assert_eq!(
                        (gain, progress),
                        (s.open - full.open, full_cycle),
                        "a reader-seeded trial differs from full evaluation"
                    );
                    assert!(
                        seeded == full.known,
                        "a reader-seeded trial's refinements differ from a full fixed point"
                    );
                }
            }
            if gains == [0, 0] {
                rest.push((order, c, gains));
            } else {
                // Frontier progress on both arms, then total frontier
                // progress; the all-fact score breaks ties.
                let key = (
                    cycle.iter().all(|g| *g > 0),
                    cycle[0] + cycle[1],
                    gains.iter().all(|g| *g > 0),
                    gains[0] + gains[1],
                );
                scored.push((std::cmp::Reverse(key), order, c, gains));
            }
            // An experiment (`first_peel`): the first candidate in listing
            // order whose trial qualifies as a peel ends the trials, so it
            // is the peel taken; a later candidate could rank before it.
            if stop_at_peel && gains.iter().any(|g| *g >= s.open - s.open / 10) {
                break;
            }
        }
        scored.sort();
        self.trials.1 += started.elapsed();
        let rules: Vec<(A, [usize; 2])> = scored
            .into_iter()
            .map(|(_, _, c, g)| (c, g))
            .chain(rest.into_iter().map(|(_, c, g)| (c, g)))
            .collect();
        Ok(Scored {
            frontier,
            candidates,
            rules,
        })
    }
    /// Order a scored turn: a peel first without probes (C8), or B1.
    fn ordered(&mut self, s: &State, scored: Scored, peel: bool) -> Result<Ranking> {
        let Scored {
            frontier,
            candidates,
            rules,
        } = &scored;
        // C8: a split whose arm settles nearly every open fact is a peel,
        // taken first without probes; the first in rules-only order wins.
        if peel {
            let threshold = s.open - s.open / 10;
            if let Some(&(c, g)) = rules
                .iter()
                .find(|(_, g)| s.open > 0 && g[0].max(g[1]) >= threshold)
            {
                self.event(format!(
                    "peel at {}: {} settles {} / {} of {} open facts; ranking probes skipped",
                    self.path_label(s),
                    self.label(&self.facts[c].key),
                    g[0],
                    g[1],
                    s.open
                ));
                let mut order = vec![(c, g, false)];
                order.extend(
                    rules
                        .iter()
                        .filter(|(r, _)| *r != c)
                        .map(|(r, g)| (*r, *g, false)),
                );
                return Ok(Ranking {
                    order,
                    two_sided: false,
                    peel: Some(c),
                    scored,
                });
            }
        }
        // B1: the first shortlisted candidates, probed on both arms. Those
        // resolving frontier weight on both come first, by the lowest
        // average weight left open. A conclusive zero on one arm only
        // demotes a candidate to the end; an unanswered probe leaves it in
        // the rules-only order.
        let probes = self.ranking_probes(s, frontier, candidates)?;
        let total = probes.total;
        let mut two_sided: Vec<(usize, usize, A)> = vec![];
        let mut one_sided = BTreeSet::new();
        for (c, [t, f]) in &probes.results {
            match (t, f) {
                (Some(t), Some(f)) if *t > 0 && *f > 0 => {
                    let open_left = 2 * total - (t + f);
                    let order = rules.iter().position(|(r, _)| r == c).unwrap_or(usize::MAX);
                    two_sided.push((open_left, order, *c));
                }
                (Some(0), _) | (_, Some(0)) => {
                    one_sided.insert(*c);
                }
                _ => {}
            }
        }
        two_sided.sort();
        let gains: BTreeMap<A, [usize; 2]> = rules.iter().copied().collect();
        let first: BTreeSet<A> = two_sided.iter().map(|(_, _, c)| *c).collect();
        let mut out: Vec<(A, [usize; 2], bool)> = two_sided
            .iter()
            .map(|(_, _, c)| (*c, gains[c], true))
            .collect();
        out.extend(
            rules
                .iter()
                .filter(|(c, _)| !first.contains(c) && !one_sided.contains(c))
                .map(|(c, g)| (*c, *g, false)),
        );
        out.extend(
            rules
                .iter()
                .filter(|(c, _)| one_sided.contains(c))
                .map(|(c, g)| (*c, *g, false)),
        );
        Ok(Ranking {
            order: out,
            two_sided: !first.is_empty(),
            peel: None,
            scored,
        })
    }
    /// The B1 probes of a ranking, cached for the path context: the first
    /// `ranking_probes` candidates, each arm propagated by rules and then
    /// asked one forcing question over the heaviest open frontier facts. A
    /// fact's weight is the number of live frontier rules that read it; an
    /// arm resolves the weight of the heavy facts rules settle there and of
    /// those the question forces. A cut-off or empty question answers
    /// nothing for that arm.
    fn ranking_probes(
        &mut self,
        s: &State,
        frontier: &BTreeSet<A>,
        candidates: &[A],
    ) -> Result<Probes> {
        const HEAVY: usize = 100;
        let n = self.options.ranking_probes.min(candidates.len());
        if n == 0 || frontier.is_empty() {
            return Ok(Probes::default());
        }
        // Ask 44: the targets are the wait cycles' facts by their readers
        // there, where most of what a split buys lies; the frontier's
        // without a wait cycle.
        let cycle = if self.options.cycle_probes {
            self.wait_cycle(s)?
        } else {
            BTreeSet::new()
        };
        let pool = if cycle.is_empty() { frontier } else { &cycle };
        let mut weight = BTreeMap::<A, usize>::new();
        for &a in pool {
            for (n, (body, _)) in self.facts[a].rules.iter().enumerate() {
                if self.dead(s, body) || s.covered.contains(&(a, n)) {
                    continue;
                }
                let read: BTreeSet<A> = body
                    .iter()
                    .map(|(b, _)| *b)
                    .filter(|b| {
                        pool.contains(b)
                            && !self.facts[*b].precedence
                            && (cycle.is_empty() || Some(*b) != self.hypothesis)
                    })
                    .collect();
                for b in read {
                    *weight.entry(b).or_default() += 1;
                }
            }
        }
        let mut heavy: Vec<(usize, A)> = weight.iter().map(|(a, w)| (*w, *a)).collect();
        heavy.sort_by_key(|(w, a)| (std::cmp::Reverse(*w), *a));
        heavy.truncate(HEAVY);
        let total: usize = heavy.iter().map(|(w, _)| w).sum();
        if total == 0 {
            return Ok(Probes::default());
        }
        let key = (self.path_facts(s), s.context_key());
        let probed = &candidates[..n];
        if let Some((at, context, targets, results)) = &self.probed {
            if (at, context, targets) == (&key.0, &key.1, &heavy)
                && results.iter().map(|(c, _)| c).eq(probed)
            {
                return Ok(Probes {
                    total,
                    results: results.clone(),
                });
            }
        }
        let mut results = vec![];
        for &c in probed {
            let mut resolved = [None, None];
            for (slot, value) in resolved.iter_mut().zip([true, false]) {
                let mut t = s.clone();
                self.apply_outcome(&mut t, c, value)?;
                t.outcomes.push((c, value));
                self.evaluate(&mut t, &mut vec![])?;
                let settled: usize = heavy
                    .iter()
                    .filter(|(_, a)| t.known[*a].is_some())
                    .map(|(w, _)| w)
                    .sum();
                let open: Vec<(usize, A)> = heavy
                    .iter()
                    .copied()
                    .filter(|(_, a)| t.known[*a].is_none())
                    .collect();
                if open.is_empty() {
                    *slot = Some(settled);
                    continue;
                }
                // Ask 45: the same question asked before gives its answer
                // again; the gain is counted with the current weights.
                let probe: ProbeKey = (
                    c,
                    value,
                    t.outcomes.clone(),
                    t.assumed.clone(),
                    t.guarded.len(),
                    open.iter().map(|(_, a)| *a).collect(),
                );
                let known = self
                    .options
                    .reuse_cycle_and_probes
                    .then(|| self.probe_answers.get(&probe).cloned())
                    .flatten();
                let answer: Option<Option<BTreeSet<A>>> = match known {
                    Some(answer) => {
                        self.reuses[1] += 1;
                        Some(answer)
                    }
                    None => {
                        let targets: Vec<GroundAtom> = open
                            .iter()
                            .map(|(_, a)| self.facts[*a].ground.clone())
                            .collect();
                        let path = self.path(&t)?;
                        self.ask("plan_forced (ranking)", &t)?;
                        let found = match self
                            .value_questions()
                            .with_work_pool(self.options.ranking_probe_work)
                            .plan_forced(
                                &path,
                                &[],
                                &self.literals(&t.assumed),
                                PlanHypothesis::Omitted,
                                &targets,
                            )? {
                            PathForced::Forced(f) => {
                                let forced: BTreeSet<A> = f
                                    .iter()
                                    .filter_map(|(a, _)| self.index.get(a).copied())
                                    .collect();
                                Some(Some(forced))
                            }
                            PathForced::Empty => Some(None),
                            PathForced::Inconclusive(cause) => {
                                self.soft(cause)?;
                                None
                            }
                        };
                        if let (true, Some(found)) = (self.options.reuse_cycle_and_probes, &found) {
                            self.probe_answers.insert(probe, found.clone());
                        }
                        found
                    }
                };
                if let Some(Some(forced)) = answer {
                    let gained: usize = open
                        .iter()
                        .filter(|(_, a)| forced.contains(a))
                        .map(|(w, _)| w)
                        .sum();
                    *slot = Some(settled + gained);
                }
            }
            results.push((c, resolved));
        }
        let shown: Vec<String> = results
            .iter()
            .take(8)
            .map(|(c, [t, f])| {
                let n = |v: &Option<usize>| v.map_or("?".to_string(), |v| v.to_string());
                format!("{} {} / {}", self.label(&self.facts[*c].key), n(t), n(f))
            })
            .collect();
        self.event(format!(
            "ranking probes at {} over {} heavy {} facts of weight {total}: {}",
            self.path_label(s),
            heavy.len(),
            if cycle.is_empty() {
                "frontier"
            } else {
                "cycle"
            },
            shown.join(", ")
        ));
        self.probed = Some((key.0, key.1, heavy, results.clone()));
        Ok(Probes { total, results })
    }
    /// The arm `c = value` of this path, propagated; `None` if no permitted
    /// assignment reaches it.
    fn arm(
        &mut self,
        s: &State,
        c: A,
        value: bool,
    ) -> Result<std::result::Result<Option<Arm>, Inconclusive>> {
        let mut state = s.clone();
        state.retained_runs = self.runs_on(s, c, value);
        self.charge_evaluated()?;
        self.apply_outcome(&mut state, c, value)?;
        state.outcomes.push((c, value));
        state.failed.clear();
        state.attempted.clear();
        state.discovered = None;
        state.downstream = false;
        state.downstream_tried = None;
        state.acceptance_asked = false;
        let path = self.path(&state)?;
        self.ask("plan_reachable", &state)?;
        match self.questions().plan_reachable(&path)? {
            Search::Exists(_) => {}
            Search::None => return Ok(Ok(None)),
            // Unreachable only when no permitted assignment takes it.
            Search::Inconclusive(cause) => {
                self.soft(cause)?;
            }
            Search::NotAnalysed => unreachable!(),
        }
        let mut steps = vec![];
        if let Err(cause) = self.propagate(&mut state, &mut steps, false)? {
            return Ok(Err(cause));
        }
        let settled = state.order[s.order.len()..].iter().copied().collect();
        Ok(Ok(Some(Arm {
            state,
            steps,
            settled,
        })))
    }
    /// Install the forced components of a proof sweep that pass their
    /// checks, in stable order and in bounded batches; record why the
    /// others stay open. `None`: a confirmed lowering violation stopped the
    /// build. Forcing and discovery on the substituted equations cover every
    /// original interpretation, but their models may be the reduced family's
    /// only, so one original interpretation must exist; totality in each
    /// component's scope is the lowering's promise, trusted or verified.
    fn flush(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        path: &PlanPath,
        assumed: &[(GroundAtom, bool)],
        pending: Vec<Forced>,
        focus: bool,
    ) -> Result<Option<bool>> {
        let validated = self.options.validate_lowering;
        let mut installed = false;
        for chunk in pending.chunks(BATCH) {
            let Some(checked) = self.confirm(s, path, assumed, chunk, &mut [Duration::ZERO; 4])?
            else {
                return Ok(None);
            };
            for (entry, why) in chunk.iter().zip(checked) {
                if let Err(why) = why {
                    s.failed.insert(entry.key.clone(), why);
                    continue;
                }
                // Settled facts are implied by the path and its choices, so
                // the other components' proofs in this pass stay valid.
                if entry.direct_only {
                    let mut names: Vec<String> = entry
                        .literals
                        .iter()
                        .take(8)
                        .map(|(atom, _)| match self.index.get(atom) {
                            Some(i) => self.label(&self.facts[*i].key),
                            None => format!("{atom:?}"),
                        })
                        .collect();
                    if entry.literals.len() > 8 {
                        names.push("…".into());
                    }
                    self.event(format!(
                        "installed at {} over {}: {} facts agreed by discovery, no forcing question: {}",
                        self.path_label(s),
                        if focus { "the frontier" } else { "every open fact" },
                        entry.literals.len(),
                        names.join(", ")
                    ));
                }
                for (atom, value) in &entry.literals {
                    let a = self.index(atom)?;
                    if s.known[a].is_none() {
                        self.settle_proved(s, a, *value, false, !validated, steps);
                    }
                }
                installed = true;
            }
        }
        Ok(Some(installed))
    }
    /// Check forced components before installation: an original witness
    /// (with precedence constants substituted) and, with lowering
    /// validation, totality in each component's scope. With
    /// `batch_proof_checks` (ask 30), each check is asked once over the
    /// union of the scopes first. A model of the union restricts to a model
    /// of every member scope, and union totality on an input gives each
    /// member a model there; an empty union, a union gap or a cutoff only
    /// sends the members to their own questions, since adding equations can
    /// remove models. Forcing itself stays per scope. Returns each
    /// component's result, or `None` once a confirmed individual totality
    /// gap has stopped the build.
    fn confirm(
        &mut self,
        s: &State,
        path: &PlanPath,
        assumed: &[(GroundAtom, bool)],
        pending: &[Forced],
        spent: &mut [Duration; 4],
    ) -> Result<Option<Vec<std::result::Result<(), Unsettled>>>> {
        let mut out: Vec<std::result::Result<(), Unsettled>> =
            pending.iter().map(|_| Ok(())).collect();
        let union = |members: &[&Forced]| {
            let mut seen = BTreeSet::new();
            members
                .iter()
                .flat_map(|f| f.targets.iter())
                .filter(|t| seen.insert((*t).clone()))
                .cloned()
                .collect::<Vec<GroundAtom>>()
        };
        let batch = self.options.batch_proof_checks;
        if self.values.is_some() {
            let mut shared = false;
            if batch && pending.len() > 1 {
                let scope = union(&pending.iter().collect::<Vec<_>>());
                self.ask("plan_exists (original witness, union)", s)?;
                let clock = Instant::now();
                let found =
                    self.questions()
                        .plan_exists(path, &scope, assumed, PlanHypothesis::Omitted);
                spent[2] += clock.elapsed();
                match found? {
                    Search::Exists(_) => shared = true,
                    Search::None => {}
                    Search::Inconclusive(c) => {
                        self.soft(c)?;
                    }
                    Search::NotAnalysed => unreachable!(),
                }
            }
            if !shared {
                for (entry, slot) in pending.iter().zip(out.iter_mut()) {
                    let clock = Instant::now();
                    let witnessed = self.original_witness(
                        s,
                        path,
                        &entry.targets,
                        assumed,
                        PlanHypothesis::Omitted,
                    );
                    spent[2] += clock.elapsed();
                    *slot = witnessed?;
                }
            }
        }
        if self.options.validate_lowering {
            let alive: Vec<usize> = (0..pending.len()).filter(|i| out[*i].is_ok()).collect();
            let mut shared = false;
            if batch && alive.len() > 1 {
                let scope = union(&alive.iter().map(|i| &pending[*i]).collect::<Vec<_>>());
                self.ask("plan_total (union)", s)?;
                let clock = Instant::now();
                let total = self.questions().plan_total(
                    path,
                    &scope,
                    assumed,
                    PlanHypothesis::Omitted,
                    &self.check_options(),
                );
                spent[3] += clock.elapsed();
                let total = total?;
                match total {
                    Search::None => shared = true,
                    Search::Exists(_) => {}
                    Search::Inconclusive(c) => {
                        self.soft(c)?;
                    }
                    Search::NotAnalysed => unreachable!(),
                }
            }
            if !shared {
                for i in alive {
                    let entry = &pending[i];
                    self.ask("plan_total", s)?;
                    self.asked_about("plan_total", entry.key.iter().map(|a| (*a, None)).collect());
                    let clock = Instant::now();
                    let total = self.questions().plan_total(
                        path,
                        &entry.targets,
                        assumed,
                        PlanHypothesis::Omitted,
                        &self.check_options(),
                    );
                    spent[3] += clock.elapsed();
                    let total = total?;
                    match total {
                        Search::None => {}
                        Search::Exists(w) => {
                            let mut literals = vec![];
                            for (atom, value) in &entry.literals {
                                literals.push((self.facts[self.index(atom)?].key.clone(), *value));
                            }
                            self.violated_promise(s, "ordinary totality", literals, w);
                            return Ok(None);
                        }
                        // Unverified: the candidate is not installed.
                        Search::Inconclusive(c) => {
                            out[i] = Err(Unsettled::Inconclusive(self.soft(c)?));
                        }
                        Search::NotAnalysed => unreachable!(),
                    }
                }
            }
        }
        Ok(Some(out))
    }
    /// C7: each fact settled on one arm of a join only is offered once for an
    /// ordinary proof on the parent path (`parent`, before the split: no value
    /// of the selector, no child choice, evidence or input refinement), in
    /// its own component's scope. The batched discovery rules out a fact it
    /// shows to vary; its agreement installs directly only when it covered
    /// exactly one component; otherwise forcing confirms in that component's
    /// scope. Original-witness and validation checks are as for any proof.
    /// A proved value is installed in the joined state `s` with the parent's
    /// prerequisites. Its counts and times accumulate in `stats`, which
    /// stays with the caller when a limit stops the pass.
    fn prove_at_join(
        &mut self,
        parent: &State,
        s: &mut State,
        steps: &mut Vec<Step>,
        targets: &BTreeSet<A>,
        stats: &mut JoinProofs,
    ) -> Result<()> {
        let eligible: BTreeSet<A> = targets
            .iter()
            .copied()
            .filter(|a| {
                s.known[*a].is_none()
                    && parent.known[*a].is_none()
                    && Some(*a) != self.hypothesis
                    && !self.facts[*a].precedence
                    && !parent.owed.contains_key(a)
            })
            .collect();
        stats.eligible = eligible.len();
        if eligible.is_empty() {
            return Ok(());
        }
        let mut groups: Vec<Vec<A>> = self
            .open_components(parent)?
            .into_iter()
            .filter(|g| g.iter().any(|a| eligible.contains(a)))
            .collect();
        for g in &mut groups {
            g.retain(|a| Some(*a) != self.hypothesis && !self.facts[*a].precedence);
        }
        stats.scopes = groups.len();
        let path = self.path(parent)?;
        let assumed = self.literals(&parent.assumed);
        let roots: Vec<A> = groups.concat();
        let asked: Vec<A> = roots
            .iter()
            .copied()
            .filter(|a| eligible.contains(a))
            .collect();
        self.ask("plan_forced (discovery)", parent)?;
        let clock = Instant::now();
        let found = self.value_questions().plan_discovery_reusing_with_phase(
            &path,
            &self.grounds(&roots),
            &assumed,
            PlanHypothesis::Omitted,
            &self.grounds(&asked),
            self.options.discovery_width,
            self.options.discovery_patience,
            &parent.discovery_models,
            self.options.discovery_directed_phase,
        );
        stats.spent[0] += clock.elapsed();
        let found = found?;
        if let Some(c) = &found.cutoff {
            self.soft(c.clone())?;
        }
        // An empty family shows nothing.
        let (varies, agreed): (BTreeSet<A>, BTreeMap<A, bool>) = if found.empty {
            (BTreeSet::new(), BTreeMap::new())
        } else {
            (
                found
                    .varies
                    .iter()
                    .map(|a| self.index(a))
                    .collect::<Result<_>>()?,
                found
                    .agreed
                    .iter()
                    .map(|(a, v)| Ok((self.index(a)?, *v)))
                    .collect::<Result<_>>()?,
            )
        };
        let single = groups.len() == 1;
        let mut pending: Vec<Forced> = vec![];
        // Each scope's literals proposed by discovery and the targets left
        // for forcing, in stable batches of scopes.
        let mut planned: Vec<(&Vec<A>, Vec<(GroundAtom, bool)>, Vec<A>)> = vec![];
        for key in &groups {
            let open: Vec<A> = key
                .iter()
                .copied()
                .filter(|a| eligible.contains(a) && !varies.contains(a))
                .collect();
            if open.is_empty() {
                continue;
            }
            let (direct, rest): (Vec<A>, Vec<A>) = if single {
                open.into_iter().partition(|a| agreed.contains_key(a))
            } else {
                (vec![], open)
            };
            let forced: Vec<(GroundAtom, bool)> = direct
                .iter()
                .map(|a| (self.facts[*a].ground.clone(), agreed[a]))
                .collect();
            planned.push((key, forced, rest));
        }
        for chunk in planned.chunks(BATCH) {
            // Ask 33: one batched question whether some scope has a model of
            // its own in which a proposed literal differs.
            let asking: Vec<usize> = (0..chunk.len())
                .filter(|k| !chunk[*k].2.is_empty())
                .collect();
            let mut batched: BTreeMap<usize, Vec<(GroundAtom, bool)>> = BTreeMap::new();
            if self.options.batch_forcing && asking.len() > 1 {
                let scopes: Vec<ScopeTargets> = asking
                    .iter()
                    .map(|k| ScopeTargets {
                        scope: self.grounds(chunk[*k].0),
                        targets: self.grounds(&chunk[*k].2),
                    })
                    .collect();
                self.ask("plan_forced (batch)", parent)?;
                self.asked_about(
                    "plan_forced (batch)",
                    asking
                        .iter()
                        .flat_map(|k| chunk[*k].2.iter().map(|a| (*a, None)))
                        .collect(),
                );
                let clock = Instant::now();
                let answer = self
                    .value_questions()
                    .plan_forced_batch(&path, &assumed, &scopes);
                stats.spent[1] += clock.elapsed();
                let answer = answer?;
                if let Some(c) = answer.cutoff {
                    self.soft(c)?;
                }
                if answer.unsupported {
                    stats.unsupported += 1;
                } else {
                    stats.batches += 1;
                }
                stats.batch_solves += answer.solves;
                for (k, forced) in asking.iter().zip(answer.scopes) {
                    if let Some(forced) = forced {
                        batched.insert(*k, forced);
                    }
                }
            }
            for (k, (key, direct, rest)) in chunk.iter().enumerate() {
                let key: &Vec<A> = key;
                let mut forced = direct.clone();
                let targets = self.grounds(key);
                if let Some(found) = batched.remove(&k) {
                    forced.extend(found);
                } else if !rest.is_empty() {
                    if self.options.batch_forcing && asking.len() > 1 {
                        stats.alone += 1;
                    }
                    self.ask("plan_forced", parent)?;
                    self.asked_about("plan_forced", rest.iter().map(|a| (*a, None)).collect());
                    let clock = Instant::now();
                    let answer = self.value_questions().plan_forced(
                        &path,
                        &targets,
                        &assumed,
                        PlanHypothesis::Omitted,
                        &self.grounds(rest),
                    );
                    stats.spent[1] += clock.elapsed();
                    let answer = answer?;
                    match answer {
                        PathForced::Forced(f) => forced.extend(f),
                        PathForced::Empty => {}
                        PathForced::Inconclusive(c) => {
                            self.soft(c)?;
                        }
                    }
                }
                // Only the offered facts, and a true event waits for its
                // computation.
                forced.retain(|(atom, value)| {
                    self.index
                        .get(atom)
                        .is_some_and(|a| eligible.contains(a) && self.may_prove(*a, *value))
                });
                if forced.is_empty() {
                    continue;
                }
                pending.push(Forced {
                    key: key.clone(),
                    targets,
                    literals: forced,
                    direct_only: false,
                });
                // Without batching, each scope is checked and installed at once;
                // with it, each full batch as it fills.
                if !self.options.batch_proof_checks || pending.len() >= BATCH {
                    if !self.install_at_join(parent, s, steps, &path, &assumed, &pending, stats)? {
                        return Ok(());
                    }
                    pending.clear();
                }
            }
        }
        // The witness and totality checks of the forced scopes, batched
        // (ask 30); installation in stable order with the parent's
        // prerequisites.
        self.install_at_join(parent, s, steps, &path, &assumed, &pending, stats)?;
        Ok(())
    }
    /// Check forced scopes of a join's parent pass and install those that
    /// pass, with the parent's prerequisites. `false`: a confirmed lowering
    /// violation stopped the build.
    #[allow(clippy::too_many_arguments)]
    fn install_at_join(
        &mut self,
        parent: &State,
        s: &mut State,
        steps: &mut Vec<Step>,
        path: &PlanPath,
        assumed: &[(GroundAtom, bool)],
        pending: &[Forced],
        stats: &mut JoinProofs,
    ) -> Result<bool> {
        let validated = self.options.validate_lowering;
        for chunk in pending.chunks(BATCH) {
            let Some(checked) = self.confirm(parent, path, assumed, chunk, &mut stats.spent)?
            else {
                return Ok(false);
            };
            for (entry, why) in chunk.iter().zip(checked) {
                if why.is_err() {
                    continue;
                }
                for (atom, value) in &entry.literals {
                    let a = self.index(atom)?;
                    if s.known[a].is_none() {
                        self.settle_proved_from(
                            s,
                            Some(parent),
                            a,
                            *value,
                            false,
                            !validated,
                            steps,
                        );
                        stats.proved += 1;
                    }
                }
            }
        }
        Ok(true)
    }
    /// An owner branched on again (C7): its full trial arms for an ordinary
    /// branch, which `take` does not join on a selector joined before.
    /// `Ok(None)`: no arm is reachable.
    #[allow(clippy::type_complexity)]
    fn demand(
        &mut self,
        s: &State,
        owner: A,
    ) -> Result<std::result::Result<Option<(A, [Option<Arm>; 2])>, Inconclusive>> {
        let mut arms = [None, None];
        for (slot, value) in arms.iter_mut().zip([true, false]) {
            self.trial = true;
            self.full_trials += 1;
            let tried = self.arm(s, owner, value);
            self.trial = false;
            if self.halted {
                return Ok(Ok(None));
            }
            match tried? {
                Ok(arm) => *slot = arm,
                Err(cause) => return Ok(Err(cause)),
            }
        }
        Ok(Ok(arms
            .iter()
            .any(Option::is_some)
            .then_some((owner, arms))))
    }
    /// Ask 31: a locked frontier has an open owed fact, an owner of one that
    /// is still computed, and no independent eligible computed splitter on
    /// its turn, before any cap (owners do not count). Its owners rank by
    /// the distinct open owed frontier facts each owns, ties in join order.
    /// Ask 32 then decides between them by class, or releases one.
    fn unlock(&mut self, s: &mut State) -> Result<Unlock> {
        s.discharge();
        let frontier = self.frontier_facts(s)?;
        let owed: Vec<A> = frontier
            .iter()
            .copied()
            .filter(|a| s.known[*a].is_none() && s.owed.contains_key(a))
            .collect();
        if owed.is_empty() {
            return Ok(Unlock::None);
        }
        let mut counts = BTreeMap::<A, usize>::new();
        for a in &owed {
            for o in &s.owed[a] {
                if s.known[*o] == Some(Known::Computed) {
                    *counts.entry(*o).or_default() += 1;
                }
            }
        }
        if counts.is_empty() {
            return Ok(Unlock::None);
        }
        let heads: Vec<A> = frontier.iter().copied().collect();
        let (splitters, _) = self.split_weights(s, &heads, &BTreeSet::new())?;
        if !splitters.is_empty() {
            return Ok(Unlock::None);
        }
        let order = |o: &A| s.joined.iter().position(|j| j == o).unwrap_or(usize::MAX);
        let mut owners: Vec<(A, usize)> = counts.into_iter().collect();
        owners.sort_by_key(|(o, n)| (std::cmp::Reverse(*n), order(o)));
        let (first, n) = owners[0];
        let names = |list: &mut dyn Iterator<Item = String>| {
            let all: Vec<String> = list.collect();
            let mut shown: Vec<String> = all.iter().take(8).cloned().collect();
            if all.len() > 8 {
                shown.push(format!("… {} more", all.len() - 8));
            }
            shown.join(", ")
        };
        let facts = names(&mut owed.iter().map(|a| self.label(&self.facts[*a].key)));
        let by = names(
            &mut owners
                .iter()
                .map(|(o, k)| format!("{} {k}", self.label(&self.facts[*o].key))),
        );
        self.event(format!(
            "locked frontier at {}: {} facts, {} owed; {} owes {n} (owed: {facts}; owners: {by})",
            self.path_label(s),
            frontier.len(),
            owed.len(),
            self.label(&self.facts[first].key)
        ));
        if !self.options.owner_classes {
            return Ok(Unlock::Branch(first));
        }
        let lock: Vec<A> = owners.iter().map(|(o, _)| *o).collect();
        self.classes(s, &frontier, &lock)
    }
    /// The residual guard G when the live definition has the form
    /// value(column) = input(column) AND G. The owner tests that same input.
    fn value_projection_guard(
        &self,
        s: &State,
        head: A,
        owner: A,
        input: A,
    ) -> Option<BTreeSet<Vec<(A, bool)>>> {
        let mut clauses = BTreeSet::new();
        for (body, _) in &self.facts[head].rules {
            if self.dead(s, body) {
                continue;
            }
            let mut literals: BTreeSet<_> = body.iter().copied().collect();
            if literals.iter().any(|(b, p)| literals.contains(&(*b, !*p))) {
                continue;
            }
            if !literals.contains(&(owner, true)) && !literals.contains(&(input, true)) {
                return None;
            }
            literals.remove(&(owner, true));
            literals.remove(&(input, true));
            literals.retain(|(b, _)| !matches!(s.known[*b], Some(Known::Constant(_))));
            clauses.insert(literals.into_iter().collect());
        }
        (!clauses.is_empty()).then_some(clauses)
    }
    /// Ask 32: among the lock's owners (ranked, `lock[0]` first), those that
    /// test values of the exclusive input `lock[0]` tests, each equivalent
    /// to one value on this path. Every outcome still possible for that
    /// input must be one of those values: otherwise (a value with no owner
    /// at this lock, or no value at all on an uncovered input) `lock[0]` is
    /// branched on as in ask 31. Each value owner's true arm is tried by
    /// rules alone, and the arms are compared on the frontier's facts other
    /// than the field's own value projections. Their common guards stay
    /// in the comparison. Owners with equal rows
    /// form a class. A single class is released together, with no branch;
    /// otherwise the branch is at a class boundary: a singleton class
    /// first, else the smallest class's first owner.
    fn classes(&mut self, s: &mut State, frontier: &BTreeSet<A>, lock: &[A]) -> Result<Unlock> {
        let first = lock[0];
        // The owner's value: a raw input it requires when true and excludes
        // when false, in an exclusive group.
        let value = |this: &mut Self, o: A| -> Result<Option<(A, usize)>> {
            let yes = this.implied_inputs(s, o, true)?;
            let no = this.implied_inputs(s, o, false)?;
            let mut found = vec![];
            for (x, v) in &yes {
                if *v && no.contains(&(*x, false)) {
                    for g in this.memberships.get(x).into_iter().flatten() {
                        found.push((*x, *g));
                    }
                }
            }
            Ok((found.len() == 1).then(|| found[0]))
        };
        let Some((_, group)) = value(self, first)? else {
            return Ok(Unlock::Branch(first));
        };
        // The family: the lock's owners that are value tests of that group.
        let mut family: Vec<(A, A)> = vec![];
        for &o in lock {
            if let Some((x, g)) = value(self, o)? {
                if g == group {
                    family.push((o, x));
                }
            }
        }
        // Every outcome still possible: each member value not yet false, and
        // no value at all unless the group is covered.
        let possible: Vec<A> = self.exclusive[group]
            .iter()
            .copied()
            .filter(|x| s.known[*x] != Some(Known::Constant(false)))
            .collect();
        let values = possible
            .iter()
            .all(|x| family.iter().any(|(_, fx)| fx == x));
        // Ask 34: on an uncovered group, absence (every member false) is one
        // more outcome. A known true member excludes it; exclusivity alone
        // never proves that some member holds.
        let absent = !self.covered[group]
            && !self.exclusive[group]
                .iter()
                .any(|x| s.known[*x] == Some(Known::Constant(true)));
        if !values || (absent && !self.options.absence_classes) {
            return Ok(Unlock::Branch(first));
        }
        // A value's distinguishing constants: its input's arguments where the
        // family's inputs differ.
        let arguments: Vec<_> = family
            .iter()
            .map(|(_, x)| self.facts[*x].ground.arguments.clone())
            .collect();
        let distinct: Vec<usize> = (0..arguments.first().map_or(0, |a| a.len()))
            .filter(|i| arguments.iter().any(|a| a.get(*i) != arguments[0].get(*i)))
            .collect();
        // A matching tuple is only a candidate. Each counterpart must have
        // the same complete guard after its own positive value test is removed.
        let projection = |c: A, member: usize| {
            let atom = &self.facts[c].ground;
            let names = distinct
                .iter()
                .any(|i| atom.arguments.contains(&arguments[member][*i]));
            if !names {
                return None;
            }
            let (owner, input) = family[member];
            let guard = self.value_projection_guard(s, c, owner, input)?;
            for (w, &(other_owner, other_input)) in family.iter().enumerate() {
                if w == member {
                    continue;
                }
                let substituted = GroundAtom::new(
                    atom.relation,
                    atom.arguments.iter().map(|a| {
                        distinct
                            .iter()
                            .find(|i| arguments[member][**i] == *a)
                            .map_or(*a, |i| arguments[w][*i])
                    }),
                );
                let counterpart = *self.index.get(&substituted)?;
                if self.value_projection_guard(s, counterpart, other_owner, other_input)? != guard {
                    return None;
                }
            }
            Some(guard)
        };
        // Ask 34: the field's presence, `(v0 OR ... OR vn) AND G`: one live
        // rule per possible value, each reading that value positively (its
        // input, its owner or a verified value projection), with an equal
        // signed residual guard for every value and no other live rule.
        let member = |b: A| -> Option<(usize, Option<BTreeSet<Vec<(A, bool)>>>)> {
            match family.iter().position(|(o, x)| *o == b || *x == b) {
                Some(m) => Some((m, None)),
                None => (0..family.len()).find_map(|m| projection(b, m).map(|g| (m, Some(g)))),
            }
        };
        let presence = |c: A| -> Option<BTreeSet<Vec<(A, bool)>>> {
            let mut guards: Vec<Option<BTreeSet<Vec<(A, bool)>>>> = vec![None; family.len()];
            for (body, _) in &self.facts[c].rules {
                if self.dead(s, body) {
                    continue;
                }
                let mut literals: BTreeSet<(A, bool)> = body.iter().copied().collect();
                if literals.iter().any(|(b, p)| literals.contains(&(*b, !*p))) {
                    continue;
                }
                let hits: Vec<(A, (usize, Option<BTreeSet<Vec<(A, bool)>>>))> = literals
                    .iter()
                    .filter(|(_, p)| *p)
                    .filter_map(|(b, _)| member(*b).map(|h| (*b, h)))
                    .collect();
                let [(b, (m, inner))] = <[_; 1]>::try_from(hits).ok()?;
                literals.remove(&(b, true));
                literals.retain(|(x, _)| !matches!(s.known[*x], Some(Known::Constant(_))));
                let clauses: Vec<Vec<(A, bool)>> = match inner {
                    None => vec![literals.into_iter().collect()],
                    Some(inner) => inner
                        .into_iter()
                        .map(|g| {
                            let mut all: BTreeSet<(A, bool)> = g.into_iter().collect();
                            all.extend(literals.iter().copied());
                            all.into_iter().collect()
                        })
                        .collect(),
                };
                guards[m].get_or_insert_with(BTreeSet::new).extend(clauses);
            }
            let guard = guards[0].clone()?;
            guards
                .iter()
                .all(|g| g.as_ref() == Some(&guard))
                .then_some(guard)
        };
        let mut columns = BTreeSet::new();
        for &c in frontier {
            if Some(c) != self.hypothesis && !self.facts[c].precedence && !self.facts[c].event {
                let guard = (0..family.len())
                    .find_map(|m| projection(c, m))
                    .or_else(|| absent.then(|| presence(c)).flatten());
                if let Some(guard) = guard {
                    // A shared guard can itself distinguish two arms.
                    columns.extend(guard.into_iter().flatten().map(|(b, _)| b));
                    continue;
                }
            }
            columns.insert(c);
        }
        let columns: Vec<A> = columns.into_iter().collect();
        // One private rules-only trial per value owner, and for absence one
        // with every member of the group false together.
        let mut rows: Vec<(Option<A>, Vec<Observed>)> = vec![];
        for o in family
            .iter()
            .map(|(o, _)| Some(*o))
            .chain(absent.then_some(None))
        {
            let mut t = s.clone();
            if let Some(owner) = o {
                self.apply_outcome(&mut t, owner, true)?;
            } else {
                for &x in &self.exclusive[group] {
                    if t.known[x] == Some(Known::Computed) {
                        t.make_constant(x, false);
                        t.refined.push(x);
                    }
                }
            }
            let mut pending = vec![];
            self.refine(&mut t, &mut pending, &mut |work, n| work.tick(n))?;
            let mut steps = vec![];
            self.evaluate_from(&mut t, pending, &mut steps, |work, n| work.tick(n))?;
            let prerequisites: BTreeMap<AtomKey, BTreeSet<AtomKey>> = steps
                .iter()
                .filter_map(|step| match step {
                    Step::Compute {
                        fact,
                        prerequisites,
                        ..
                    } => Some((fact.clone(), prerequisites.clone())),
                    _ => None,
                })
                .collect();
            self.work.tick(columns.len())?;
            let row = columns
                .iter()
                .map(|c| match t.known[*c] {
                    None => Observed::Open(
                        self.facts[*c]
                            .rules
                            .iter()
                            .filter(|(body, _)| !self.dead(&t, body))
                            .map(|(body, _)| {
                                body.iter()
                                    .copied()
                                    .filter(|(b, _)| {
                                        !matches!(t.known[*b], Some(Known::Constant(_)))
                                    })
                                    .collect()
                            })
                            .collect(),
                    ),
                    Some(Known::Constant(v)) => Observed::Constant(v),
                    Some(Known::Computed) => Observed::Computed(
                        t.formula[*c].clone(),
                        prerequisites
                            .get(&self.facts[*c].key)
                            .cloned()
                            .unwrap_or_default(),
                    ),
                })
                .collect();
            rows.push((o, row));
        }
        let absence = absent.then(|| rows.pop().expect("the absence row").1);
        // Classes of equal rows among the value owners, in owner order.
        // Absence has no owner: it is compared, never branched on.
        let mut classes: Vec<(Vec<A>, &Vec<Observed>)> = vec![];
        for (o, row) in &rows {
            let o = o.expect("a value row");
            match classes.iter_mut().find(|(_, r)| *r == row) {
                Some((members, _)) => members.push(o),
                None => classes.push((vec![o], row)),
            }
        }
        let names = |this: &Self, members: &[A]| {
            let mut shown: Vec<String> = members
                .iter()
                .take(8)
                .map(|o| this.label(&this.facts[*o].key))
                .collect();
            if members.len() > 8 {
                shown.push(format!("… {} more", members.len() - 8));
            }
            shown.join(", ")
        };
        let mut shown: Vec<String> = classes
            .iter()
            .map(|(m, _)| format!("{{{}}}", names(self, m)))
            .collect();
        let absence_class = absence
            .as_ref()
            .map(|r| classes.iter().position(|(_, c)| *c == r));
        if let Some(None) = absence_class {
            shown.push("{absence}".into());
        }
        // The differing heads, one line per class: readable on a field with
        // many values.
        let differing = |this: &Self, a: &[Observed], b: &[Observed]| {
            let heads: Vec<A> = columns
                .iter()
                .zip(a.iter().zip(b))
                .filter(|(_, (x, y))| x != y)
                .map(|(c, _)| *c)
                .collect();
            let mut text: Vec<String> = heads
                .iter()
                .take(8)
                .map(|c| this.label(&this.facts[*c].key))
                .collect();
            if heads.len() > 8 {
                text.push(format!("… {} more", heads.len() - 8));
            }
            text.join(", ")
        };
        let at = self.path_label(s);
        let reference = classes[0].1;
        let mut details = vec![];
        for (m, row) in &classes[1..] {
            details.push(format!(
                "owner class of {} at {at}: differs from {} on {}",
                self.label(&self.facts[m[0]].key),
                self.label(&self.facts[classes[0].0[0]].key),
                differing(self, row, reference)
            ));
        }
        match (&absence, absence_class) {
            (Some(row), Some(None)) => details.push(format!(
                "absence at {at}: differs from {} on {}",
                self.label(&self.facts[classes[0].0[0]].key),
                differing(self, row, reference)
            )),
            (Some(_), Some(Some(i))) => details.push(format!(
                "absence at {at}: equal to the class of {}",
                self.label(&self.facts[classes[i].0[0]].key)
            )),
            _ => {}
        }
        if classes.len() == 1 {
            let members: BTreeSet<A> = classes[0].0.iter().copied().collect();
            let how = match absence_class {
                Some(None) => "the values form one class apart from absence: released",
                _ => "one class covers every outcome: released",
            };
            self.event(format!("owner classes at {at}: {}; {how}", shown.join(" ")));
            for d in details {
                self.event(d);
            }
            s.release(&members);
            return Ok(Unlock::Released);
        }
        let (owner, how) = match classes.iter().find(|(m, _)| m.len() == 1) {
            Some((m, _)) => (m[0], "a singleton class"),
            None => {
                let smallest = classes.iter().min_by_key(|(m, _)| m.len()).unwrap();
                (smallest.0[0], "the smallest class, one owner at a time")
            }
        };
        self.event(format!(
            "owner classes at {at}: {}; branch on {} ({how})",
            shown.join(" "),
            self.label(&self.facts[owner].key)
        ));
        for d in details {
            self.event(d);
        }
        Ok(Unlock::Branch(owner))
    }
    /// An arm's steps that the supplied heads need, in their order; arm
    /// private intermediates included.
    fn needed_steps(&mut self, arm: &Arm, supplies: &BTreeSet<AtomKey>) -> Result<Vec<Step>> {
        let mut needed = supplies.clone();
        let mut needed_steps = vec![];
        for step in arm.steps.iter().rev() {
            self.work.tick(1)?;
            let (fact, pre) = match step {
                Step::Compute {
                    fact,
                    prerequisites,
                    ..
                }
                | Step::Settle {
                    fact,
                    prerequisites,
                    ..
                } => (fact, prerequisites),
                Step::Join { .. } => unreachable!("arms do not split while propagating"),
            };
            if needed.contains(fact) {
                needed.extend(pre.iter().cloned());
                needed_steps.push(step.clone());
            }
        }
        needed_steps.reverse();
        Ok(needed_steps)
    }
    /// Run the arms for the joined facts, then continue once with them settled.
    fn join(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        on: A,
        arms: [Option<Arm>; 2],
        joined: &BTreeSet<A>,
        mut needed: [Option<Vec<Step>>; 2],
    ) -> Result<()> {
        let mut arm_steps = [None, None];
        let mut formulas: [Option<Vec<Rc<F>>>; 2] = [None, None];
        let mut prerequisites = BTreeSet::from([self.facts[on].key.clone()]);
        let joined_keys = self.keys(joined);
        // Supplied heads in the first feasible arm's settlement order: one
        // may read a head placed before it, which keeps shared chains
        // shared; a read of a later one is inlined, so the continuation
        // can evaluate them in this order.
        let first = arms
            .iter()
            .flatten()
            .next()
            .expect("a join has a feasible arm");
        let position: BTreeMap<A, usize> = first.state.order[s.order.len()..]
            .iter()
            .enumerate()
            .map(|(i, a)| (*a, i))
            .collect();
        let mut ordered: Vec<A> = joined.iter().copied().collect();
        ordered.sort_by_key(|a| position.get(a).copied().unwrap_or(usize::MAX));
        // An omission on an arm reaches the continuation's leaves too.
        s.omits |= arms
            .iter()
            .flatten()
            .any(|a| a.state.omits || !a.state.covered.is_empty());
        for (i, arm) in arms.iter().enumerate() {
            let Some(arm) = arm else { continue };
            let needed_steps = needed[i].take().unwrap_or_default();
            let inside: BTreeSet<&AtomKey> = needed_steps
                .iter()
                .map(|s| match s {
                    Step::Compute { fact, .. } | Step::Settle { fact, .. } => fact,
                    Step::Join { .. } => unreachable!(),
                })
                .collect();
            for step in &needed_steps {
                if let Step::Compute {
                    prerequisites: p, ..
                }
                | Step::Settle {
                    prerequisites: p, ..
                } = step
                {
                    prerequisites.extend(p.iter().filter(|k| !inside.contains(k)).cloned());
                }
            }
            arm_steps[i] = Some(needed_steps);
            let mut memo = BTreeMap::new();
            let mut placed = BTreeSet::new();
            let mut arm_formulas = vec![];
            for a in &ordered {
                self.work.tick(1)?;
                arm_formulas.push(inline(
                    arm.state.formula[*a].as_ref().unwrap(),
                    &arm.state,
                    s,
                    &placed,
                    &mut memo,
                ));
                placed.insert(*a);
            }
            formulas[i] = Some(arm_formulas);
        }
        for (n, a) in ordered.iter().enumerate() {
            let f = match (&formulas[0], &formulas[1]) {
                (Some(t), Some(e)) => Rc::new(F::If(on, t[n].clone(), e[n].clone())),
                (Some(x), None) | (None, Some(x)) => x[n].clone(),
                (None, None) => unreachable!("a join has a feasible arm"),
            };
            s.known[*a] = Some(Known::Computed);
            s.formula[*a] = Some(f);
            s.order.push(*a);
            s.open -= 1;
            s.settled_by[0] += 1;
            // An arm may hold a proof or a private value: keep the check.
            s.checked.insert(*a);
        }
        // A joined value, or one the continuation already had, is constant
        // where every feasible arm has the same constant: each run takes one
        // of them. Arm-private facts stay private.
        let feasible: Vec<&State> = arms.iter().flatten().map(|a| &a.state).collect();
        let agreed = |a: A| match feasible[0].known[a] {
            Some(Known::Constant(v))
                if feasible
                    .iter()
                    .all(|t| t.known[a] == Some(Known::Constant(v))) =>
            {
                Some(v)
            }
            _ => None,
        };
        let parent = feasible[0].refined[s.refined.len()..]
            .iter()
            .copied()
            .filter(|a| s.known[*a] == Some(Known::Computed) && !joined.contains(a));
        let mut constant: Vec<(A, bool)> = vec![];
        for a in joined.iter().copied().chain(parent) {
            self.work.tick(feasible.len())?;
            if let Some(v) = agreed(a) {
                constant.push((a, v));
            }
        }
        for (a, v) in constant {
            if !joined.contains(&a) {
                s.refined.push(a);
                if self.facts[a].input {
                    s.input_source.insert(a, on);
                }
            }
            s.known[a] = Some(Known::Constant(v));
            s.unrefined.push(a);
        }
        // A computation that still varies reads the selector and the arms'
        // values: a later constant among them reaches it.
        for a in joined {
            if s.known[*a] != Some(Known::Computed) {
                continue;
            }
            let mut reads = vec![];
            reads_of(s.formula[*a].as_ref().unwrap(), &mut reads, &mut self.work)?;
            reads.sort_unstable();
            reads.dedup();
            self.work.tick(reads.len())?;
            let dependents = Rc::make_mut(&mut s.dependents);
            for r in reads {
                // Each newly joined head is indexed once on this path.
                dependents.entry(r).or_default().push(*a);
            }
        }
        // A choice under H made on an arm and joined holds, with its value,
        // on the runs that took that arm: later questions and steps keep it.
        let earlier_guards = s.guarded.len();
        for (arm, taken) in arms.iter().zip([true, false]) {
            let Some(arm) = arm else { continue };
            for (a, v) in &arm.state.assumed[s.assumed.len()..] {
                if joined.contains(a) {
                    s.guarded.push((*a, *v, on, taken));
                }
            }
        }
        if s.guarded.len() != earlier_guards {
            s.failed.clear();
        }
        // A join that supplies and executes nothing needs no runtime step.
        if joined.is_empty() {
            return Ok(());
        }
        let [when_true, when_false] = arm_steps;
        steps.push(Step::Join {
            on: self.facts[on].key.clone(),
            when_true,
            when_false,
            supplies: joined_keys,
            prerequisites,
        });
        Ok(())
    }
}
/// The memo key of a formula proof (ask 43): its rules with their
/// operands and open premises sorted.
fn implied_shape(context: (usize, usize), f: A, rules: &ImpliedRules) -> ImpliedShape {
    let mut shape: ImpliedRules = rules
        .iter()
        .map(|(i, operands, open)| {
            let (mut operands, mut open) = (operands.clone(), open.clone());
            operands.sort();
            open.sort();
            (*i, operands, open)
        })
        .collect();
    shape.sort();
    (context, f, shape)
}
/// The facts a formula reads, conditions included (ask 45), without
/// recursion.
fn formula_reads(f: &Rc<F>) -> Vec<A> {
    let mut reads = vec![];
    let mut pending = vec![f.clone()];
    let mut seen = BTreeSet::new();
    while let Some(f) = pending.pop() {
        if !seen.insert(Rc::as_ptr(&f)) {
            continue;
        }
        match &*f {
            F::Const(_) => {}
            F::Read(b) => reads.push(*b),
            F::Not(x) => pending.push(x.clone()),
            F::And(xs) | F::Or(xs) => pending.extend(xs.iter().cloned()),
            F::If(b, t, e) => {
                reads.push(*b);
                pending.push(t.clone());
                pending.push(e.clone());
            }
        }
    }
    reads.sort_unstable();
    reads.dedup();
    reads
}
/// A formula's three-valued value given its reads' values (ask 45),
/// evaluated bottom-up with an explicit stack.
fn formula_value(f: &Rc<F>, mut read: impl FnMut(A) -> Option<bool>) -> Option<bool> {
    let mut done: BTreeMap<*const F, Option<bool>> = BTreeMap::new();
    let mut stack = vec![(f.clone(), false)];
    while let Some((g, expanded)) = stack.pop() {
        let key = Rc::as_ptr(&g);
        if done.contains_key(&key) {
            continue;
        }
        let children: Vec<Rc<F>> = match &*g {
            F::Const(_) | F::Read(_) => vec![],
            F::Not(x) => vec![x.clone()],
            F::And(xs) | F::Or(xs) => xs.clone(),
            F::If(_, t, e) => vec![t.clone(), e.clone()],
        };
        if !expanded && children.iter().any(|c| !done.contains_key(&Rc::as_ptr(c))) {
            stack.push((g.clone(), true));
            stack.extend(children.into_iter().map(|c| (c, false)));
            continue;
        }
        let value = |c: &Rc<F>| done[&Rc::as_ptr(c)];
        let v = match &*g {
            F::Const(v) => Some(*v),
            F::Read(b) => read(*b),
            F::Not(x) => value(x).map(|v| !v),
            F::And(xs) => {
                if xs.iter().any(|x| value(x) == Some(false)) {
                    Some(false)
                } else if xs.iter().all(|x| value(x) == Some(true)) {
                    Some(true)
                } else {
                    None
                }
            }
            F::Or(xs) => {
                if xs.iter().any(|x| value(x) == Some(true)) {
                    Some(true)
                } else if xs.iter().all(|x| value(x) == Some(false)) {
                    Some(false)
                } else {
                    None
                }
            }
            F::If(b, t, e) => match read(*b) {
                Some(true) => value(t),
                Some(false) => value(e),
                None => None,
            },
        };
        done.insert(key, v);
    }
    done[&Rc::as_ptr(f)]
}
/// A deterministic hash of an implied input set, for counting how many
/// trial arms share it (FNV-1a); a match is confirmed on the full set.
fn set_hash(set: &[(A, bool)]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &(a, v) in set {
        for byte in (a as u64).to_le_bytes().into_iter().chain([v as u8]) {
            h ^= byte as u64;
            h = h.wrapping_mul(0x0100_0000_01b3);
        }
    }
    h
}
/// Undo a rules-only trial of `c` on the working copy `t` of `s`,
/// refinements of facts settled before the trial included.
fn undo(t: &mut State, s: &State, c: A) {
    for a in t.order.drain(s.order.len()..) {
        t.known[a] = s.known[a];
        t.formula[a] = s.formula[a].clone();
    }
    for a in t.refined.drain(s.refined.len()..) {
        t.input_source.remove(&a);
        t.known[a] = s.known[a];
    }
    t.unrefined.clear();
    (t.open, t.settled_by) = (s.open, s.settled_by);
    t.known[c] = s.known[c];
}
/// Steps of the tree, arm steps and branch ends included.
fn size(b: &Block) -> usize {
    fn steps(s: &[Step]) -> usize {
        s.iter()
            .map(|s| match s {
                Step::Join {
                    when_true,
                    when_false,
                    ..
                } => {
                    1 + [when_true, when_false]
                        .into_iter()
                        .flatten()
                        .map(|a| steps(a))
                        .sum::<usize>()
                }
                _ => 1,
            })
            .sum()
    }
    steps(&b.steps)
        + match &b.end {
            End::Branch {
                when_true,
                when_false,
                ..
            } => {
                1 + [when_true, when_false]
                    .into_iter()
                    .flatten()
                    .map(|b| size(b))
                    .sum::<usize>()
            }
            _ => 0,
        }
}
/// An arm's formula over what the continuation knows: facts the outer state
/// already has and heads the same join supplies stay reads (on an arm's
/// runs a supplied head has that arm's value); arm-private facts are
/// replaced by their computations, shared through `memo`.
fn inline(
    f: &Rc<F>,
    arm: &State,
    outer: &State,
    supplied: &BTreeSet<A>,
    memo: &mut BTreeMap<*const F, Rc<F>>,
) -> Rc<F> {
    if let Some(x) = memo.get(&Rc::as_ptr(f)) {
        return x.clone();
    }
    let outside = |a: A| outer.known[a].is_some() || supplied.contains(&a);
    let out = match &**f {
        F::Const(_) => f.clone(),
        F::Read(a) if outside(*a) => f.clone(),
        F::Read(a) => inline(
            arm.formula[*a].as_ref().unwrap(),
            arm,
            outer,
            supplied,
            memo,
        ),
        F::Not(x) => Rc::new(F::Not(inline(x, arm, outer, supplied, memo))),
        F::And(xs) => Rc::new(F::And(
            xs.iter()
                .map(|x| inline(x, arm, outer, supplied, memo))
                .collect(),
        )),
        F::Or(xs) => Rc::new(F::Or(
            xs.iter()
                .map(|x| inline(x, arm, outer, supplied, memo))
                .collect(),
        )),
        F::If(a, t, e) => {
            let (t, e) = (
                inline(t, arm, outer, supplied, memo),
                inline(e, arm, outer, supplied, memo),
            );
            if outside(*a) {
                Rc::new(F::If(*a, t, e))
            } else {
                let c = inline(
                    arm.formula[*a].as_ref().unwrap(),
                    arm,
                    outer,
                    supplied,
                    memo,
                );
                Rc::new(F::Or(vec![
                    Rc::new(F::And(vec![c.clone(), t])),
                    Rc::new(F::And(vec![Rc::new(F::Not(c)), e])),
                ]))
            }
        }
    };
    memo.insert(Rc::as_ptr(f), out.clone());
    out
}
/// What a path's discovery concluded: its scope (every fact it was asked
/// about), the facts shown to vary there, and the facts agreed there.
#[derive(Debug, Clone)]
struct Discovered {
    scope: BTreeSet<A>,
    varies: BTreeSet<A>,
    agreed: BTreeMap<A, bool>,
}
fn eliminating_constants<'a>(s: &'a State, body: &'a [(A, bool)]) -> impl Iterator<Item = A> + 'a {
    body.iter().filter_map(|(b, p)| match s.known[*b] {
        Some(Known::Constant(v)) if v != *p => Some(s.input_source.get(b).copied().unwrap_or(*b)),
        _ => None,
    })
}
fn constants(s: &State, body: &[(A, bool)]) -> BTreeSet<A> {
    body.iter()
        .filter(|(b, _)| matches!(s.known[*b], Some(Known::Constant(_))))
        .map(|(b, _)| s.input_source.get(b).copied().unwrap_or(*b))
        .collect()
}
/// An invocation limit as a cutoff cause; `None` for any other error.
impl Flow<'_> {
    /// A stop that leaves the build's findings standing: a counted limit,
    /// or the caller's deadline.
    fn cause(&self, e: &CheckError) -> Option<Inconclusive> {
        match e {
            CheckError::Cancelled if self.expired.load(Ordering::Relaxed) => {
                cutoff(&CheckError::deadline("plan construction", self.timeout))
            }
            e => cutoff(e),
        }
    }
}
fn cutoff(e: &CheckError) -> Option<Inconclusive> {
    match e {
        CheckError::Deadline { phase, details } => Some(Inconclusive {
            phase,
            resource: "deadline",
            details: details.clone(),
        }),
        CheckError::LimitExceeded {
            phase,
            resource,
            details,
        } => Some(Inconclusive {
            phase,
            resource,
            details: details.clone(),
        }),
        _ => None,
    }
}
/// The value `f` takes on every run reaching the path, from the constants
/// settled there, in three values: `None` when the fold is undecided. An unknown `If`
/// selector still decides when both arms give the same value.
fn fold(
    f: &Rc<F>,
    known: &[Option<Known>],
    memo: &mut BTreeMap<*const F, Option<bool>>,
    tick: &mut impl FnMut() -> Result<()>,
) -> Result<Option<bool>> {
    tick()?;
    if let Some(v) = memo.get(&Rc::as_ptr(f)) {
        return Ok(*v);
    }
    let v = match &**f {
        F::Const(v) => Some(*v),
        F::Read(a) => match known[*a] {
            Some(Known::Constant(v)) => Some(v),
            _ => None,
        },
        F::Not(x) => fold(x, known, memo, tick)?.map(|v| !v),
        F::And(xs) | F::Or(xs) => {
            // The deciding value: false for AND, true for OR.
            let decides = matches!(&**f, F::Or(_));
            let mut all = Some(!decides);
            for x in xs {
                match fold(x, known, memo, tick)? {
                    Some(v) if v == decides => {
                        all = Some(decides);
                        break;
                    }
                    Some(_) => {}
                    None => all = None,
                }
            }
            all
        }
        F::If(a, t, e) => match known[*a] {
            Some(Known::Constant(true)) => fold(t, known, memo, tick)?,
            Some(Known::Constant(false)) => fold(e, known, memo, tick)?,
            _ => match (fold(t, known, memo, tick)?, fold(e, known, memo, tick)?) {
                (Some(t), Some(e)) if t == e => Some(t),
                _ => None,
            },
        },
    };
    memo.insert(Rc::as_ptr(f), v);
    Ok(v)
}
/// Input literals required by the saved computation of one outcome. A
/// constant proof has no input premises. A contradiction returns None and
/// supplies no reachability evidence.
fn required_inputs(
    root: Rc<F>,
    value: bool,
    known: &[Option<Known>],
    formulas: &[Option<Rc<F>>],
    is_input: impl Fn(A) -> bool,
    mut tick: impl FnMut(usize) -> Result<()>,
) -> Result<Option<BTreeMap<A, bool>>> {
    let mut todo = vec![(root, value)];
    let mut seen = BTreeSet::new();
    let mut folded = BTreeMap::new();
    let mut inputs = BTreeMap::new();
    while let Some((node, value)) = todo.pop() {
        tick(1)?;
        if !seen.insert((Rc::as_ptr(&node), value)) {
            continue;
        }
        match &*node {
            F::Const(v) if *v != value => return Ok(None),
            F::Const(_) => {}
            F::Read(a) if is_input(*a) => {
                if inputs.insert(*a, value) == Some(!value) {
                    return Ok(None);
                }
            }
            F::Read(a) => {
                let source = formulas[*a]
                    .as_ref()
                    .expect("a saved formula reads a settled fact");
                todo.push((source.clone(), value));
            }
            F::Not(x) => todo.push((x.clone(), !value)),
            F::If(a, yes, no) => {
                if let Some(Known::Constant(test)) = known[*a] {
                    todo.push((if test { yes } else { no }.clone(), value));
                }
            }
            F::And(xs) | F::Or(xs) => {
                if xs.len() == 1 || value != matches!(&*node, F::Or(_)) {
                    tick(xs.len())?;
                    todo.extend(xs.iter().map(|x| (x.clone(), value)));
                } else {
                    // A true OR or false AND may have several causes.
                    let mut possible = None;
                    let mut several = false;
                    for x in xs {
                        if fold(x, known, &mut folded, &mut || tick(1))? != Some(!value) {
                            if possible.is_some() {
                                several = true;
                                break;
                            }
                            possible = Some(x);
                        }
                    }
                    if !several {
                        let Some(x) = possible else {
                            return Ok(None);
                        };
                        todo.push((x.clone(), value));
                    }
                }
            }
        }
    }
    Ok(Some(inputs))
}
/// Collect reads from a saved formula. Inlining preserves shared subexpressions,
/// so visit each distinct node once even when several arms reference it.
fn reads_of(f: &Rc<F>, out: &mut Vec<A>, work: &mut Work<'_>) -> Result<()> {
    let mut todo = vec![f];
    let mut seen = BTreeSet::new();
    while let Some(node) = todo.pop() {
        work.tick(1)?;
        if !seen.insert(Rc::as_ptr(node)) {
            continue;
        }
        match &**node {
            F::Const(_) => {}
            F::Read(a) => out.push(*a),
            F::Not(x) => todo.push(x),
            F::And(xs) | F::Or(xs) => {
                work.tick(xs.len())?;
                todo.extend(xs.iter().rev());
            }
            F::If(a, yes, no) => {
                out.push(*a);
                todo.extend([no, yes]);
            }
        }
    }
    Ok(())
}
/// Strongly connected component per node (Kosaraju, iterative); a node's
/// component number is lower than those of the components it reaches.
fn components(edges: &[Vec<usize>]) -> Vec<usize> {
    let n = edges.len();
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    for start in 0..n {
        if seen[start] {
            continue;
        }
        let mut stack = vec![(start, 0)];
        seen[start] = true;
        while let Some((v, i)) = stack.pop() {
            if i < edges[v].len() {
                stack.push((v, i + 1));
                let w = edges[v][i];
                if !seen[w] {
                    seen[w] = true;
                    stack.push((w, 0));
                }
            } else {
                order.push(v);
            }
        }
    }
    let mut reverse = vec![vec![]; n];
    for (v, ws) in edges.iter().enumerate() {
        for w in ws {
            reverse[*w].push(v);
        }
    }
    let mut component = vec![usize::MAX; n];
    let mut next = 0;
    for &start in order.iter().rev() {
        if component[start] != usize::MAX {
            continue;
        }
        let mut stack = vec![start];
        component[start] = next;
        while let Some(v) = stack.pop() {
            for w in &reverse[v] {
                if component[*w] == usize::MAX {
                    component[*w] = next;
                    stack.push(*w);
                }
            }
        }
        next += 1;
    }
    component
}
#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_failed_peel_leaves_the_shortlist_and_rules_order_before_probing() {
        let scored = Scored {
            frontier: BTreeSet::new(),
            candidates: vec![3, 1, 2],
            rules: vec![(1, [5, 0]), (3, [1, 1]), (2, [0, 0])],
        }
        .without(1);
        assert_eq!(scored.candidates, vec![3, 2]);
        assert_eq!(scored.rules, vec![(3, [1, 1]), (2, [0, 0])]);
    }

    #[test]
    fn dependency_collection_visits_shared_join_formulas_within_its_work_limit() {
        let mut f = Rc::new(F::Read(1));
        for _ in 0..20 {
            f = Rc::new(F::If(0, f.clone(), f));
        }
        let limits = Limits {
            max_work: 200,
            ..Limits::default()
        };
        let mut work = Work {
            limits: &limits,
            start: Instant::now(),
            work: 0,
        };
        let mut reads = vec![];
        reads_of(&f, &mut reads, &mut work).unwrap();
        assert_eq!(formula_reads(&f), vec![0, 1]);
        assert_eq!(reads.iter().filter(|&&r| r == 1).count(), 1);
        assert!(reads.contains(&0));
        work.work = limits.max_work;
        reads.clear();
        assert!(matches!(
            reads_of(&f, &mut reads, &mut work),
            Err(CheckError::LimitExceeded { .. })
        ));
        assert!(reads.is_empty());
    }

    #[test]
    fn input_implications_follow_only_required_formula_operands() {
        let read = |a| Rc::new(F::Read(a));
        let known = [
            Some(Known::Computed),
            Some(Known::Computed),
            Some(Known::Constant(true)),
            Some(Known::Computed),
        ];
        let formulas = [
            Some(read(0)),
            Some(read(1)),
            Some(Rc::new(F::Const(true))),
            Some(Rc::new(F::Not(read(0)))),
        ];
        let infer = |f: F, value| {
            required_inputs(Rc::new(f), value, &known, &formulas, |a| a < 2, |_| Ok(())).unwrap()
        };
        let empty = Some(BTreeMap::new());
        let one = |a, v| Some(BTreeMap::from([(a, v)]));
        assert_eq!(infer(F::Read(2), true), empty);
        assert_eq!(infer(F::Read(3), true), one(0, false));
        assert_eq!(infer(F::Or(vec![read(0), read(1)]), true), empty);
        assert_eq!(infer(F::And(vec![read(0), read(1)]), false), empty);
        assert_eq!(infer(F::And(vec![read(0), read(2)]), false), one(0, false));
        assert_eq!(
            infer(F::Or(vec![read(3), read(1)]), false),
            Some(BTreeMap::from([(0, true), (1, false)]))
        );
        assert_eq!(infer(F::If(2, read(0), read(1)), true), one(0, true));
        assert_eq!(infer(F::If(1, read(0), read(1)), true), empty);
        assert_eq!(infer(F::And(vec![read(0), read(3)]), true), None);
    }

    #[test]
    fn folding_decides_only_what_the_constants_decide() {
        // 0 constant true, 1 constant false, 2 computed.
        let known = [
            Some(Known::Constant(true)),
            Some(Known::Constant(false)),
            Some(Known::Computed),
        ];
        let read = |a| Rc::new(F::Read(a));
        let fold =
            |f: F| super::fold(&Rc::new(f), &known, &mut BTreeMap::new(), &mut || Ok(())).unwrap();
        assert_eq!(fold(F::And(vec![read(2), read(1)])), Some(false));
        assert_eq!(fold(F::And(vec![read(2), read(0)])), None);
        assert_eq!(fold(F::Or(vec![read(2), read(0)])), Some(true));
        assert_eq!(fold(F::Or(vec![read(2), read(1)])), None);
        assert_eq!(fold(F::Not(read(1))), Some(true));
        // An unknown selector decides when both arms agree.
        assert_eq!(fold(F::If(2, read(0), Rc::new(F::Const(true)))), Some(true));
        assert_eq!(fold(F::If(2, read(0), read(1))), None);
        assert_eq!(fold(F::If(1, read(2), read(0))), Some(true));
    }
}
