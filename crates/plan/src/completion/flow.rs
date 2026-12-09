//! One planner loop (plan 010): a whole-program plan for one verification.
//! On each path the loop settles derived facts from their rules once the
//! facts those rules test are settled, proves constants with H unconstrained,
//! settles designated facts under H (checks 1 and 2), and otherwise branches
//! on a settled derived fact. Free inputs are read, never branched on. Arms
//! that settle the same stuck facts join, and the rest is planned once.
use super::*;
use crate::build::{Work, room};
use denotate_check::completion_query::{PathForced, PathFormula, PathTerm, PlanPath, Search};
use denotate_check::{Inconclusive, Polarity};
use denotate_ir::RuleKey;
use std::rc::Rc;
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
    },
    /// A value proved for every run reaching this step: with H unconstrained,
    /// or directly under H for a designated fact (`hypothesis`).
    Settle {
        fact: AtomKey,
        value: bool,
        hypothesis: bool,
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
    root: Block,
    oracle_calls: usize,
}
impl Plan {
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
    SplitDepth,
    Splits,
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
    },
    /// A run on this complete path whose computed values contradict the
    /// whole program's equations (accepted, or without a hypothesis).
    NoWholeMeaning {
        path: PathFacts,
        observation: denotate_check::Observation,
    },
    Inconclusive {
        path: PathFacts,
        cause: Inconclusive,
    },
    /// A permitted assignment whose classification equations have no
    /// interpretation.
    NoMeaning(denotate_check::Observation),
    /// A permitted assignment with two interpretations under H that differ on
    /// a selected decision; `differing` names facts where they differ.
    Ambiguous {
        differing: Vec<AtomKey>,
    },
}
/// Why a proof left a group of facts open on a path.
#[derive(Debug, Clone)]
pub enum Unsettled {
    /// A run of the path has no interpretation of the group's scope.
    NoInterpretation(denotate_check::Observation),
    /// Both values occur on the path.
    BothValues,
    /// The designated facts failed check 1 or check 2 under H.
    HypothesisChecks,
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
    rules: Vec<(Vec<(A, bool)>, usize)>,
    readers: Vec<A>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Known {
    Constant(bool),
    /// Computed on this path; the value differs between runs.
    Computed,
}
/// The plan's computation of a fact, over inputs and settled facts.
#[derive(Debug)]
enum F {
    Const(bool),
    Read(A),
    Not(Rc<F>),
    And(Vec<Rc<F>>),
    Or(Vec<Rc<F>>),
    If(A, Rc<F>, Rc<F>),
}
#[derive(Clone)]
struct State {
    known: Vec<Option<Known>>,
    formula: Vec<Option<Rc<F>>>,
    /// Settled derived facts in the order they were settled.
    order: Vec<A>,
    outcomes: Vec<(A, bool)>,
    /// Literals settled directly under H on this path.
    assumed: Vec<(A, bool)>,
    open: usize,
    /// Proof scopes that failed on this path's outcomes and choices, and why.
    failed: BTreeMap<Vec<A>, Unsettled>,
    /// Whether the path's acceptance was asked; the answer depends only on
    /// the outcomes.
    acceptance_asked: bool,
    /// Rejection is established on H's cone for every run of the path.
    rejected: bool,
}
struct Arm {
    state: State,
    steps: Vec<Step>,
    /// Facts open before the split that the arm settled.
    settled: BTreeSet<A>,
}
struct Flow<'e> {
    engine: &'e q::Engine,
    options: &'e Options,
    work: Work<'e>,
    facts: Vec<Fact>,
    index: BTreeMap<GroundAtom, A>,
    sources: Vec<RuleKey>,
    hypothesis: Option<A>,
    calls: usize,
    splits: usize,
    problems: Vec<Problem>,
    omitted: usize,
}

impl Planner<'_> {
    /// One whole-program plan for this verification. Scheduling starts from
    /// the program; no output list is needed. Facts of the relations in
    /// `options.hypothesis_settles` may be settled under H.
    pub fn build(&self, options: &Options) -> Result<Build> {
        match self.build_inner(options) {
            Err(e @ (CheckError::LimitExceeded { .. } | CheckError::Deadline { .. })) => {
                Ok(Build::Inconclusive(e))
            }
            other => other,
        }
    }
    fn build_inner(&self, options: &Options) -> Result<Build> {
        let engine = match q::Engine::prepare_for_planning(
            self.corpus,
            &self.domains,
            self.keys,
            self.verification,
            &self.limits,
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
            limits: &self.limits,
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
                rules: vec![],
                readers: vec![],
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
        }
        let hypothesis = hypothesis.map(|h| index[&h]);
        let mut flow = Flow {
            engine: &engine,
            options,
            work,
            facts,
            index,
            sources,
            hypothesis,
            calls: 0,
            splits: 0,
            problems: vec![],
            omitted: 0,
        };
        if let Err(cause) = flow.classification()? {
            flow.record(Problem::Inconclusive {
                path: vec![],
                cause,
            });
        }
        if !flow.problems.is_empty() {
            return Ok(Build::Problems(flow.problems));
        }
        let root = flow.plan(flow.entry(), vec![], 0)?;
        if !flow.problems.is_empty() {
            return Ok(Build::Problems(flow.problems));
        }
        let root = root.expect("no problem recorded, so the root block exists");
        // Every step of the tree, arm steps and branch ends included.
        let nodes = size(&root);
        if nodes > options.max_nodes {
            return Err(CheckError::limit(
                "plan construction",
                "plan nodes",
                options.max_nodes,
                Some(nodes),
            ));
        }
        Ok(Build::Ready(Plan {
            verification: self.keys.verification(self.verification)?.clone(),
            assumptions: v
                .assumptions
                .iter()
                .map(|a| Ok(self.keys.assumption(*a)?.clone()))
                .collect::<Result<_>>()?,
            hypothesis: hypothesis.map(|h| flow.facts[h].key.clone()),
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
            order: vec![],
            outcomes: vec![],
            assumed: vec![],
            open: 0,
            failed: BTreeMap::new(),
            acceptance_asked: false,
            rejected: false,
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
        loop {
            if let Err(cause) = self.propagate(&mut s, &mut steps)? {
                self.record(Problem::Inconclusive {
                    path: self.path_facts(&s),
                    cause,
                });
                return Ok(None);
            }
            if s.open == 0 && !self.rejected(&s) {
                if let Err(cause) = self.whole_program(&s)? {
                    self.record(Problem::Inconclusive {
                        path: self.path_facts(&s),
                        cause,
                    });
                    return Ok(None);
                }
                return Ok(Some(Block {
                    steps,
                    end: End::Complete,
                }));
            }
            if self.rejected(&s) {
                return Ok(Some(Block {
                    steps,
                    end: End::Rejected,
                }));
            }
            let limit = if depth >= self.options.max_split_depth {
                Some(Blocked::SplitDepth)
            } else if self.splits >= self.options.max_splits {
                Some(Blocked::Splits)
            } else {
                None
            };
            let chosen = match limit {
                Some(_) => None,
                None => match self.choose(&s)? {
                    Ok(c) => c,
                    Err(cause) => {
                        self.record(Problem::Inconclusive {
                            path: self.path_facts(&s),
                            cause,
                        });
                        return Ok(None);
                    }
                },
            };
            let Some((on, arms)) = chosen else {
                self.blocked(&s, limit.unwrap_or(Blocked::NoSplit));
                return Ok(None);
            };
            self.splits += 1;
            let feasible: Vec<&Arm> = arms.iter().flatten().collect();
            let rejects = feasible.iter().any(|a| self.rejected(&a.state));
            let mut joined: Option<BTreeSet<A>> = None;
            for a in &feasible {
                joined = Some(match joined {
                    None => a.settled.clone(),
                    Some(j) => j.intersection(&a.settled).copied().collect(),
                });
            }
            // Only the stuck cycles' facts join; what they feed is planned once
            // after the join.
            let cyclic = self.cyclic(&s)?;
            let joined: BTreeSet<A> = joined
                .unwrap_or_default()
                .intersection(&cyclic)
                .copied()
                .collect();
            if !rejects && !joined.is_empty() {
                self.join(&mut s, &mut steps, on, arms, &joined)?;
                continue;
            }
            let [t, f] = arms;
            let mut blocks = [None, None];
            let mut ok = true;
            for (slot, arm) in blocks.iter_mut().zip([t, f]) {
                if let Some(arm) = arm {
                    match self.plan(arm.state, arm.steps, depth + 1)? {
                        Some(b) => *slot = Some(Box::new(b)),
                        None => ok = false,
                    }
                }
            }
            if !ok {
                return Ok(None);
            }
            let [when_true, when_false] = blocks;
            return Ok(Some(Block {
                steps,
                end: End::Branch {
                    on: self.facts[on].key.clone(),
                    when_true,
                    when_false,
                },
            }));
        }
    }
    fn rejected(&self, s: &State) -> bool {
        s.rejected
    }
    /// On a complete path, every run the plan accepts (every run without a
    /// hypothesis) must satisfy the whole program's equations with the values
    /// it computes.
    fn whole_program(&mut self, s: &State) -> Result<std::result::Result<(), Inconclusive>> {
        let mut path = self.path(s)?;
        let mut computed = vec![];
        for &a in &s.order {
            self.work.tick(1)?;
            computed.push((
                self.facts[a].ground.clone(),
                self.path_formula(s.formula[a].as_ref().unwrap()),
            ));
        }
        path.computed = computed;
        self.call()?;
        match self
            .engine
            .plan_violation(&path, self.hypothesis.is_some())?
        {
            Search::None => {}
            Search::Exists(observation) => self.record(Problem::NoWholeMeaning {
                path: self.path_facts(s),
                observation,
            }),
            Search::Inconclusive(c) => return Ok(Err(c)),
            Search::NotAnalysed => unreachable!(),
        }
        Ok(Ok(()))
    }
    /// Classification no-meaning and ambiguity block export: asked once, over
    /// every permitted assignment.
    fn classification(&mut self) -> Result<std::result::Result<(), Inconclusive>> {
        if self.hypothesis.is_none() {
            return Ok(Ok(()));
        }
        self.call()?;
        match self
            .engine
            .planning_classification_total(&q::RuntimePath::new(), &self.check_options())?
        {
            Search::None => {}
            Search::Exists(w) => self.record(Problem::NoMeaning(w)),
            Search::Inconclusive(c) => return Ok(Err(c)),
            Search::NotAnalysed => unreachable!(),
        }
        self.call()?;
        match self
            .engine
            .planning_ambiguity(&q::RuntimePath::new(), None, None)?
        {
            q::PathAmbiguity::None => {}
            q::PathAmbiguity::Pair { differing } => {
                let differing = differing
                    .iter()
                    .filter_map(|a| self.index.get(a).map(|i| self.facts[*i].key.clone()))
                    .collect();
                self.record(Problem::Ambiguous { differing })
            }
            q::PathAmbiguity::Inconclusive(c) => return Ok(Err(c)),
        }
        Ok(Ok(()))
    }
    /// H on its own classification cone, once per path: no run with an
    /// interpretation making H true establishes rejection; none making it
    /// false proves H true. Classification existence holds on all of W.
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
            if !value && s.known[h].is_some() {
                break;
            }
            self.call()?;
            match self.engine.plan_hypothesis(&path, value)? {
                Search::None if value => {
                    s.rejected = true;
                    break;
                }
                Search::None => self.settle_proved(s, h, true, false, steps),
                Search::Exists(_) => {}
                Search::Inconclusive(c) => return Ok(Err(c)),
                Search::NotAnalysed => unreachable!(),
            }
        }
        Ok(Ok(()))
    }
    fn record(&mut self, p: Problem) {
        if self.problems.len() < 16 {
            self.problems.push(p);
        } else {
            self.omitted += 1;
        }
    }
    fn blocked(&mut self, s: &State, reason: Blocked) {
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
        let unsettled = s
            .failed
            .iter()
            .filter(|(k, _)| k.iter().any(|a| s.known[*a].is_none()))
            .map(|(k, why)| {
                let facts = k
                    .iter()
                    .filter(|a| s.known[**a].is_none())
                    .map(|a| self.facts[*a].key.clone())
                    .collect();
                (facts, why.clone())
            })
            .collect();
        let p = Problem::Blocked {
            path: self.path_facts(s),
            facts: open.iter().map(|a| self.facts[*a].key.clone()).collect(),
            rules,
            reason,
            unsettled,
        };
        self.record(p);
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

    /// Rules, then proofs with H unconstrained, then settling under H, until
    /// nothing more settles. `Err`: a checker question was cut off.
    fn propagate(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
    ) -> Result<std::result::Result<(), Inconclusive>> {
        loop {
            self.evaluate(s, steps)?;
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
            match self.prove(s, steps)? {
                Ok(true) => continue,
                Ok(false) => {}
                Err(c) => return Ok(Err(c)),
            }
            match self.settle_under_hypothesis(s, steps)? {
                Ok(true) => continue,
                Ok(false) => return Ok(Ok(())),
                Err(c) => return Ok(Err(c)),
            }
        }
    }
    /// Settle every open fact whose rules can be evaluated on this path.
    fn evaluate(&mut self, s: &mut State, steps: &mut Vec<Step>) -> Result<()> {
        let mut pending: Vec<A> = (0..self.facts.len())
            .rev()
            .filter(|a| !self.facts[*a].input && s.known[*a].is_none())
            .collect();
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if s.known[a].is_some() || !self.evaluate_one(s, a, steps)? {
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
    fn evaluate_one(&mut self, s: &mut State, a: A, steps: &mut Vec<Step>) -> Result<bool> {
        self.work
            .tick(self.facts[a].rules.iter().map(|(b, _)| b.len() + 1).sum())?;
        let mut live = vec![];
        let mut prerequisites = BTreeSet::new();
        let mut killed = BTreeSet::new();
        let mut waiting = false;
        let mut holds = None;
        for (body, source) in &self.facts[a].rules {
            if self.dead(s, body) {
                // The settled literals that eliminate this rule.
                killed.extend(body.iter().filter_map(|(b, p)| match s.known[*b] {
                    Some(Known::Constant(v)) if v != *p => Some(*b),
                    _ => None,
                }));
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
            return Ok(true);
        }
        if waiting {
            return Ok(false);
        }
        if live.is_empty() {
            let sources = self.facts[a].rules.iter().map(|(_, r)| *r).collect();
            self.settle_constant(s, a, false, killed, sources, steps);
            return Ok(true);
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
            for (b, p) in body {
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
        s.known[a] = Some(Known::Computed);
        s.formula[a] = Some(Rc::new(F::Or(formula)));
        s.order.push(a);
        s.open -= 1;
        steps.push(Step::Compute {
            fact: self.facts[a].key.clone(),
            expression: Expression { nodes: terms, root },
            prerequisites: self.keys(&prerequisites),
            definition: self.definition(a),
            sources: live.iter().map(|(_, r)| self.sources[*r].clone()).collect(),
        });
        Ok(true)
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
        s.known[a] = Some(Known::Constant(value));
        s.formula[a] = Some(Rc::new(F::Const(value)));
        s.order.push(a);
        s.open -= 1;
        steps.push(Step::Compute {
            fact: self.facts[a].key.clone(),
            expression: Expression {
                nodes: vec![Term::Constant(value)],
                root: 0,
            },
            prerequisites: self.keys(&prerequisites),
            definition: self.definition(a),
            sources: sources.iter().map(|r| self.sources[*r].clone()).collect(),
        });
    }
    /// A constant proved by the checker on this path.
    fn settle_proved(
        &self,
        s: &mut State,
        a: A,
        value: bool,
        hypothesis: bool,
        steps: &mut Vec<Step>,
    ) {
        s.known[a] = Some(Known::Constant(value));
        s.formula[a] = Some(Rc::new(F::Const(value)));
        s.order.push(a);
        s.open -= 1;
        if hypothesis {
            s.assumed.push((a, value));
            s.failed.clear();
        }
        // The branch outcomes and the choices under H the proof relies on.
        let prerequisites: BTreeSet<A> = s
            .outcomes
            .iter()
            .chain(&s.assumed)
            .map(|(b, _)| *b)
            .filter(|b| *b != a)
            .collect();
        steps.push(Step::Settle {
            fact: self.facts[a].key.clone(),
            value,
            hypothesis,
            prerequisites: self.keys(&prerequisites),
            definition: self.definition(a),
            sources: self.facts[a]
                .rules
                .iter()
                .map(|(_, r)| self.sources[*r].clone())
                .collect(),
        });
    }

    /// The fact's original rules as one disjunction.
    fn definition(&self, a: A) -> Expression {
        let mut terms = vec![];
        let mut alternatives = vec![];
        for (body, _) in &self.facts[a].rules {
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
        let open: Vec<A> = (0..self.facts.len())
            .filter(|a| !self.facts[*a].input && s.known[*a].is_none())
            .collect();
        let local: BTreeMap<A, usize> = open.iter().enumerate().map(|(i, a)| (*a, i)).collect();
        let mut edges = vec![vec![]; open.len()];
        for (i, a) in open.iter().enumerate() {
            self.work.tick(self.facts[*a].rules.len() + 1)?;
            for (body, _) in &self.facts[*a].rules {
                if self.dead(s, body) {
                    continue;
                }
                for (b, _) in body {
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
    /// Open facts on a cycle of their remaining rules.
    fn cyclic(&mut self, s: &State) -> Result<BTreeSet<A>> {
        let mut out = BTreeSet::new();
        for group in self.open_components(s)? {
            let looped = group.len() > 1
                || self.facts[group[0]]
                    .rules
                    .iter()
                    .any(|(b, _)| !self.dead(s, b) && b.iter().any(|(x, _)| *x == group[0]));
            if looped {
                out.extend(group);
            }
        }
        Ok(out)
    }
    /// Proofs with H unconstrained, one open component at a time. For every
    /// run of the path, E(R) with the outcomes and choices under H has an
    /// interpretation, and all of them agree on the forced facts. R is the
    /// component, the outcomes, the choices and H (the checker adds the rest).
    /// H itself is checked separately on its classification cone.
    fn prove(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let mut groups = self.open_components(s)?;
        for g in &mut groups {
            g.retain(|a| Some(*a) != self.hypothesis);
        }
        groups.retain(|g| !g.is_empty() && !s.failed.contains_key(g));
        if groups.is_empty() {
            return Ok(Ok(false));
        }
        let path = self.path(s)?;
        let assumed = self.literals(&s.assumed);
        // Discovery over every open fact at once. Each interpretation of that
        // larger scope restricts to one of a component's own scope, so a fact
        // with two values there has two values in its own scope too: only
        // components holding a forced fact are asked on their own.
        let all = self.grounds(&groups.concat());
        self.call()?;
        let discovered: Option<BTreeSet<A>> = match self
            .engine
            .plan_forced(&path, &all, &assumed, false, &all)?
        {
            PathForced::Forced(f) => Some(
                f.iter()
                    .map(|(a, _)| self.index(a))
                    .collect::<Result<_>>()?,
            ),
            // No run has an interpretation of every open fact together:
            // nothing follows for one component.
            PathForced::Empty => None,
            PathForced::Inconclusive(c) => return Ok(Err(c)),
        };
        for key in groups {
            if discovered
                .as_ref()
                .is_some_and(|d| !key.iter().any(|a| d.contains(a)))
            {
                s.failed.insert(key, Unsettled::BothValues);
                continue;
            }
            let targets = self.grounds(&key);
            self.call()?;
            let forced = match self
                .engine
                .plan_forced(&path, &targets, &assumed, false, &targets)?
            {
                PathForced::Forced(f) => f,
                PathForced::Empty => vec![],
                PathForced::Inconclusive(c) => return Ok(Err(c)),
            };
            if forced.is_empty() {
                // Both values, or no run with an interpretation: the totality
                // question below names such a run.
                self.call()?;
                let why = match self.engine.plan_total(
                    &path,
                    &targets,
                    &assumed,
                    &self.check_options(),
                )? {
                    Search::Exists(w) => Unsettled::NoInterpretation(w),
                    Search::None => Unsettled::BothValues,
                    Search::Inconclusive(c) => return Ok(Err(c)),
                    Search::NotAnalysed => unreachable!(),
                };
                s.failed.insert(key, why);
                continue;
            }
            self.call()?;
            match self
                .engine
                .plan_total(&path, &targets, &assumed, &self.check_options())?
            {
                Search::None => {}
                Search::Exists(w) => {
                    s.failed.insert(key, Unsettled::NoInterpretation(w));
                    continue;
                }
                Search::Inconclusive(c) => return Ok(Err(c)),
                Search::NotAnalysed => unreachable!(),
            }
            for (atom, value) in forced {
                let a = self.index(&atom)?;
                if s.known[a].is_none() {
                    self.settle_proved(s, a, value, false, steps);
                }
            }
            return Ok(Ok(true));
        }
        Ok(Ok(false))
    }
    /// Checks 1 and 2 of the design for the open designated facts.
    fn settle_under_hypothesis(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
    ) -> Result<std::result::Result<bool, Inconclusive>> {
        let Some(h) = self.hypothesis.filter(|_| !self.rejected(s)) else {
            return Ok(Ok(false));
        };
        let open: Vec<A> = (0..self.facts.len())
            .filter(|a| *a != h && self.facts[*a].designated && s.known[*a].is_none())
            .collect();
        if open.is_empty() || s.failed.contains_key(&[vec![h], open.clone()].concat()) {
            return Ok(Ok(false));
        }
        let path = self.path(s)?;
        let targets: Vec<GroundAtom> = open.iter().map(|a| self.facts[*a].ground.clone()).collect();
        // Discovery: the values every H-model on the path gives these facts
        // together. A candidate is installed only after both checks pass in
        // its own scope, one literal at a time, so each recorded proof is
        // exactly the one validated.
        self.call()?;
        let candidates =
            match self
                .engine
                .plan_forced(&path, &[], &self.literals(&s.assumed), true, &targets)?
            {
                PathForced::Forced(f) => f,
                PathForced::Empty => vec![],
                PathForced::Inconclusive(c) => return Ok(Err(c)),
            };
        let mut installed = false;
        for (atom, value) in candidates {
            let assumed = self.literals(&s.assumed);
            let scope = std::slice::from_ref(&atom);
            // Check 1: some run of the path has an H-model, and all give L.
            self.call()?;
            match self
                .engine
                .plan_forced(&path, scope, &assumed, true, scope)?
            {
                PathForced::Forced(f) if f.contains(&(atom.clone(), value)) => {}
                PathForced::Forced(_) | PathForced::Empty => continue,
                PathForced::Inconclusive(c) => return Ok(Err(c)),
            }
            // Check 2: with H unconstrained, every run of the path has an
            // interpretation with the earlier choices and L.
            let mut literals = assumed;
            literals.push((atom.clone(), value));
            self.call()?;
            match self
                .engine
                .plan_total(&path, scope, &literals, &self.check_options())?
            {
                Search::None => {}
                Search::Exists(_) => continue,
                Search::Inconclusive(c) => return Ok(Err(c)),
                Search::NotAnalysed => unreachable!(),
            }
            let a = self.index(&atom)?;
            self.settle_proved(s, a, value, true, steps);
            installed = true;
        }
        if !installed {
            s.failed
                .insert([vec![h], open].concat(), Unsettled::HypothesisChecks);
        }
        Ok(Ok(installed))
    }
    fn check_options(&self) -> q::CheckOptions {
        q::CheckOptions {
            max_worlds: self.options.meaning.max_worlds,
            ..Default::default()
        }
    }
    fn call(&mut self) -> Result<()> {
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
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
        let mut needed = BTreeSet::new();
        let mut pending: Vec<A> = s.outcomes.iter().map(|(a, _)| *a).collect();
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if self.facts[a].input || !needed.insert(a) {
                continue;
            }
            let mut reads = vec![];
            reads_of(
                s.formula[a].as_ref().expect("an outcome is settled"),
                &mut reads,
            );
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

    /// The split: a settled derived fact whose arms settle open facts. Facts
    /// the open rules test come first, then H, then the rest of their cone.
    #[allow(clippy::type_complexity)]
    fn choose(
        &mut self,
        s: &State,
    ) -> Result<std::result::Result<Option<(A, [Option<Arm>; 2])>, Inconclusive>> {
        let open: Vec<A> = (0..self.facts.len())
            .filter(|a| !self.facts[*a].input && s.known[*a].is_none())
            .collect();
        let facts = &self.facts;
        let eligible = |a: A| !facts[a].input && s.known[a] == Some(Known::Computed);
        let mut candidates = vec![];
        let mut seen = BTreeSet::new();
        for &a in &open {
            for (body, _) in &facts[a].rules {
                if body
                    .iter()
                    .any(|(b, p)| matches!(s.known[*b], Some(Known::Constant(v)) if v != *p))
                {
                    continue;
                }
                for (b, _) in body {
                    if eligible(*b) && seen.insert(*b) {
                        candidates.push(*b);
                    }
                }
            }
        }
        if let Some(h) = self.hypothesis.filter(|h| eligible(*h)) {
            if seen.insert(h) {
                candidates.push(h);
            }
        }
        let mut pending = open.clone();
        let mut visited: BTreeSet<A> = open.iter().copied().collect();
        while let Some(a) = pending.pop() {
            for (body, _) in &facts[a].rules {
                for (b, _) in body {
                    if visited.insert(*b) {
                        pending.push(*b);
                        if eligible(*b) && seen.insert(*b) {
                            candidates.push(*b);
                        }
                    }
                }
            }
        }
        self.work.tick(visited.len())?;
        candidates.truncate(self.options.max_split_candidates);
        let mut fallback = None;
        for c in candidates {
            let mut arms = [None, None];
            let mut progress = [false, false];
            for (i, value) in [true, false].into_iter().enumerate() {
                match self.arm(s, c, value)? {
                    Ok(Some(arm)) => {
                        progress[i] = !arm.settled.is_empty() || self.rejected(&arm.state);
                        arms[i] = Some(arm);
                    }
                    Ok(None) => progress[i] = true,
                    Err(cause) => return Ok(Err(cause)),
                }
            }
            if arms.iter().all(Option::is_none) {
                continue;
            }
            if progress.iter().all(|p| *p) {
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
    /// The arm `c = value` of this path, propagated; `None` if no permitted
    /// assignment reaches it.
    fn arm(
        &mut self,
        s: &State,
        c: A,
        value: bool,
    ) -> Result<std::result::Result<Option<Arm>, Inconclusive>> {
        let mut state = s.clone();
        state.known[c] = Some(Known::Constant(value));
        state.outcomes.push((c, value));
        state.failed.clear();
        state.acceptance_asked = false;
        let path = self.path(&state)?;
        self.call()?;
        match self.engine.plan_reachable(&path)? {
            Search::Exists(_) => {}
            Search::None => return Ok(Ok(None)),
            Search::Inconclusive(cause) => return Ok(Err(cause)),
            Search::NotAnalysed => unreachable!(),
        }
        let mut steps = vec![];
        if let Err(cause) = self.propagate(&mut state, &mut steps)? {
            return Ok(Err(cause));
        }
        let settled = state.order[s.order.len()..].iter().copied().collect();
        Ok(Ok(Some(Arm {
            state,
            steps,
            settled,
        })))
    }
    /// Run the arms for the joined facts, then continue once with them settled.
    fn join(
        &mut self,
        s: &mut State,
        steps: &mut Vec<Step>,
        on: A,
        arms: [Option<Arm>; 2],
        joined: &BTreeSet<A>,
    ) -> Result<()> {
        let mut arm_steps = [None, None];
        let mut formulas: [Option<Vec<Rc<F>>>; 2] = [None, None];
        let mut prerequisites = BTreeSet::from([self.facts[on].key.clone()]);
        let joined_keys = self.keys(joined);
        for (i, arm) in arms.iter().enumerate() {
            let Some(arm) = arm else { continue };
            // Only the steps the joined facts need.
            let mut needed = joined_keys.clone();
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
            formulas[i] = Some(
                joined
                    .iter()
                    .map(|a| {
                        inline(
                            arm.state.formula[*a].as_ref().unwrap(),
                            &arm.state,
                            s,
                            &mut memo,
                        )
                    })
                    .collect(),
            );
        }
        for (n, a) in joined.iter().enumerate() {
            let f = match (&formulas[0], &formulas[1]) {
                (Some(t), Some(e)) => Rc::new(F::If(on, t[n].clone(), e[n].clone())),
                (Some(x), None) | (None, Some(x)) => x[n].clone(),
                (None, None) => unreachable!("a join has a feasible arm"),
            };
            s.known[*a] = Some(Known::Computed);
            s.formula[*a] = Some(f);
            s.order.push(*a);
            s.open -= 1;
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
/// An arm's formula over the facts settled before the split.
fn inline(f: &Rc<F>, arm: &State, outer: &State, memo: &mut BTreeMap<*const F, Rc<F>>) -> Rc<F> {
    if let Some(x) = memo.get(&Rc::as_ptr(f)) {
        return x.clone();
    }
    let outside = |a: A| outer.known[a].is_some();
    let out = match &**f {
        F::Const(_) => f.clone(),
        F::Read(a) if outside(*a) => f.clone(),
        F::Read(a) => inline(arm.formula[*a].as_ref().unwrap(), arm, outer, memo),
        F::Not(x) => Rc::new(F::Not(inline(x, arm, outer, memo))),
        F::And(xs) => Rc::new(F::And(
            xs.iter().map(|x| inline(x, arm, outer, memo)).collect(),
        )),
        F::Or(xs) => Rc::new(F::Or(
            xs.iter().map(|x| inline(x, arm, outer, memo)).collect(),
        )),
        F::If(a, t, e) => {
            let (t, e) = (inline(t, arm, outer, memo), inline(e, arm, outer, memo));
            if outside(*a) {
                Rc::new(F::If(*a, t, e))
            } else {
                let c = inline(arm.formula[*a].as_ref().unwrap(), arm, outer, memo);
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
fn constants(s: &State, body: &[(A, bool)]) -> BTreeSet<A> {
    body.iter()
        .filter(|(b, _)| matches!(s.known[*b], Some(Known::Constant(_))))
        .map(|(b, _)| *b)
        .collect()
}
fn reads_of(f: &Rc<F>, out: &mut Vec<A>) {
    match &**f {
        F::Const(_) => {}
        F::Read(a) => out.push(*a),
        F::Not(x) => reads_of(x, out),
        F::And(xs) | F::Or(xs) => xs.iter().for_each(|x| reads_of(x, out)),
        F::If(a, t, e) => {
            out.push(*a);
            reads_of(t, out);
            reads_of(e, out);
        }
    }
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
