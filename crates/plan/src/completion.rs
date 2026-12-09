//! Completion plans keep runtime classification separate from H-conditional values.
//! A path driver walks forward from entry: it sequences what each runtime path
//! determines, substitutes constants the checker proves on the path, splits on an
//! input when stuck, and ends every path in an explicit terminal. Constants proved
//! under H whose definitions are not implied keep a runtime check, so no-meaning
//! and genuinely rejected messages both reject (024.38).
use crate::build::{Work, dependencies, room};
use crate::{AtomKey, Expression, Node, Operation, Options, Output, Rule, Term};
use denotate_check::{CheckError, Domains, GroundAtom, Limits, Polarity, completion_query as q};
use denotate_ir::{Corpus, SemanticKeys, Semantics, VerificationId};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Instant,
};
mod driver;
mod export;
pub mod flow;
mod run;
pub use run::{Execution, Outcome};
type Result<T> = std::result::Result<T, CheckError>;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Terminal {
    Accept,
    Reject,
    /// The actual equation value, computed without H-based substitutions.
    Test(AtomKey),
}
/// A constant substituted on this path whose definition was not shown implied:
/// the message is rejected unless the definition, evaluated on the computed
/// values, gives the constant.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Check {
    pub atom: AtomKey,
    pub value: bool,
    pub definition: Expression,
}
/// Classification part of the plan: a region, then a split or a terminal.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Region {
    pub nodes: BTreeMap<AtomKey, Node>,
    pub next: Next,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Next {
    /// On the actual value of an input.
    Split {
        on: AtomKey,
        then: Box<Region>,
        otherwise: Box<Region>,
    },
    /// Checks, then the terminal; an accepting terminal continues into this
    /// leaf's own accepted region, with the leaf's path facts and values.
    Leaf {
        checks: Vec<Check>,
        terminal: Terminal,
        accepted: Option<Box<Accepted>>,
    },
}
/// Processing after acceptance, per accepted leaf.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Accepted {
    pub nodes: BTreeMap<AtomKey, Node>,
    pub next: AcceptedNext,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AcceptedNext {
    Return,
    /// No accepted message reaches this arm.
    Unreachable,
    Split {
        on: AtomKey,
        then: Box<Accepted>,
        otherwise: Box<Accepted>,
    },
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Plan {
    verification: denotate_ir::VerificationKey,
    assumptions: BTreeSet<denotate_ir::AssumptionKey>,
    hypothesis: Option<AtomKey>,
    decisions: Option<BTreeSet<denotate_ir::RelationKey>>,
    classification_scope: usize,
    output_scope: usize,
    inputs: BTreeSet<AtomKey>,
    /// Task results: inputs of the relational model, published by calls.
    produced_inputs: BTreeSet<AtomKey>,
    outputs: BTreeMap<AtomKey, u32>,
    root: Region,
    assumed: Vec<(PathFacts, PathFacts)>,
    oracle_calls: usize,
}
impl Plan {
    /// Entry inputs: available before any operation runs.
    pub fn inputs(&self) -> &BTreeSet<AtomKey> {
        &self.inputs
    }
    /// Task results: never supplied at entry; readable once their call runs.
    pub fn produced_inputs(&self) -> &BTreeSet<AtomKey> {
        &self.produced_inputs
    }
    pub fn outputs(&self) -> &BTreeMap<AtomKey, u32> {
        &self.outputs
    }
    pub fn root(&self) -> &Region {
        &self.root
    }
    /// Experimental report: the constants classification substituted on each
    /// leaf's path (pins), before acceptance. Not exported.
    pub fn assumed_before_acceptance(&self) -> &[(PathFacts, PathFacts)] {
        &self.assumed
    }
    /// Experimental report: the checker questions construction asked.
    pub fn oracle_calls(&self) -> usize {
        self.oracle_calls
    }
    /// The terminal when the plan has no split (a single path).
    pub fn terminal(&self) -> Option<&Terminal> {
        match &self.root.next {
            Next::Leaf { terminal, .. } => Some(terminal),
            Next::Split { .. } => None,
        }
    }
    /// Number of splits, in classification and in accepted regions.
    pub fn splits(&self) -> usize {
        fn region(r: &Region) -> usize {
            match &r.next {
                Next::Split {
                    then, otherwise, ..
                } => 1 + region(then) + region(otherwise),
                Next::Leaf { accepted, .. } => accepted.as_deref().map_or(0, accepted_splits),
            }
        }
        fn accepted_splits(a: &Accepted) -> usize {
            match &a.next {
                AcceptedNext::Split {
                    then, otherwise, ..
                } => 1 + accepted_splits(then) + accepted_splits(otherwise),
                _ => 0,
            }
        }
        region(&self.root)
    }
    /// Joins in accepted regions, nested ones included: splits whose arms
    /// continue into one shared continuation.
    pub fn joins(&self) -> usize {
        self.joined().len()
    }
    fn joined(&self) -> Vec<&Node> {
        let mut nodes = vec![];
        collect(self.root_nodes(), &mut nodes, true);
        nodes
    }
    fn root_nodes(&self) -> Vec<&BTreeMap<AtomKey, Node>> {
        fn region<'a>(r: &'a Region, out: &mut Vec<&'a BTreeMap<AtomKey, Node>>) {
            out.push(&r.nodes);
            match &r.next {
                Next::Split {
                    then, otherwise, ..
                } => {
                    region(then, out);
                    region(otherwise, out);
                }
                Next::Leaf { accepted, .. } => {
                    if let Some(a) = accepted {
                        accepted_nodes(a, out);
                    }
                }
            }
        }
        fn accepted_nodes<'a>(a: &'a Accepted, out: &mut Vec<&'a BTreeMap<AtomKey, Node>>) {
            out.push(&a.nodes);
            if let AcceptedNext::Split {
                then, otherwise, ..
            } = &a.next
            {
                accepted_nodes(then, out);
                accepted_nodes(otherwise, out);
            }
        }
        let mut out = vec![];
        region(&self.root, &mut out);
        out
    }
    /// Every computation node of the plan, inside joins too, for source
    /// lookups.
    pub fn nodes(&self) -> Vec<&Node> {
        let mut nodes = vec![];
        collect(self.root_nodes(), &mut nodes, false);
        nodes
    }
}
/// The nodes of these node maps and of the arms of their joins: the joins
/// themselves (`joins`), or every other node.
fn collect<'a>(maps: Vec<&'a BTreeMap<AtomKey, Node>>, out: &mut Vec<&'a Node>, joins: bool) {
    for nodes in maps {
        for n in nodes.values() {
            if let Operation::Split {
                when_true,
                when_false,
                ..
            } = &n.operation
            {
                if joins {
                    out.push(n);
                }
                let arms = [when_true, when_false].into_iter().flatten();
                collect(arms.map(|r| &r.nodes).collect(), out, joins);
            } else if !joins {
                out.push(n);
            }
        }
    }
}
/// A runtime path: input pins along the splits taken.
pub type PathFacts = Vec<(AtomKey, bool)>;
#[derive(Debug)]
pub enum Problem {
    InputDomains(Vec<q::InputDomainIssue>),
    /// The selected input contract is invalid or could not be certified.
    Context(q::PlanningContext),
    /// Targets that neither sequence, settle by a constant nor admit a cutting
    /// input split on this path, or an unsequenced remainder with an odd loop.
    Unresolved {
        phase: &'static str,
        path: PathFacts,
        atoms: Vec<AtomKey>,
        dependencies: Vec<(AtomKey, AtomKey, bool)>,
    },
    /// An accepted message on this path has no processing interpretation.
    MeaningFailure {
        path: PathFacts,
    },
    /// A stuck component on this path has no split of its own, and the checker
    /// confirmed an observation in the path's input region with two
    /// interpretations differing on the decisions (`phase` classification) or
    /// the outputs (processing): no complete plan exists. `differing` names
    /// atoms where they differ (bounded).
    Ambiguous {
        phase: &'static str,
        path: PathFacts,
        differing: Vec<AtomKey>,
    },
    /// The checker's path question was cut off.
    PathInconclusive {
        path: PathFacts,
        cause: denotate_check::Inconclusive,
    },
    /// Several paths had problems (at most 16 recorded); `resolved` paths ended
    /// without one. Siblings of a problem path are still explored.
    Paths {
        problems: Vec<Problem>,
        omitted: usize,
        resolved: usize,
    },
}
#[derive(Debug)]
pub enum Build {
    Ready(Plan),
    NoPermittedWorlds,
    Problem(Box<Problem>),
    Inconclusive(CheckError),
    OracleInconclusive(denotate_check::Inconclusive),
}
pub struct Planner<'a> {
    corpus: &'a Corpus,
    domains: Domains,
    keys: &'a SemanticKeys,
    verification: VerificationId,
    limits: Limits,
    queries: q::QueryLimits,
}
impl<'a> Planner<'a> {
    pub fn prepare(
        corpus: &'a Corpus,
        domains: &Domains,
        keys: &'a SemanticKeys,
        verification: VerificationId,
        limits: &Limits,
        queries: q::QueryLimits,
    ) -> Result<Self> {
        let v = corpus
            .verification(verification)
            .ok_or(CheckError::InvalidRequest("unknown plan verification"))?;
        if v.options.semantics != Semantics::Completion {
            return Err(CheckError::InvalidRequest(
                "completion planner requires completion semantics",
            ));
        }
        Ok(Self {
            corpus,
            domains: domains.clone(),
            keys,
            verification,
            limits: limits.clone(),
            queries,
        })
    }
    pub fn relation_outputs(
        &self,
        relation: denotate_ir::RelationId,
        priority: u32,
    ) -> Result<Vec<Output>> {
        crate::relation_outputs(self.corpus, &self.domains, &self.limits, relation, priority)
    }
    pub fn build(&self, outputs: &[Output], options: &Options) -> Result<Build> {
        self.build_with_tasks(outputs, &[], options)
    }
    /// As `build`, with lowerer-supplied task descriptors. A task's results are
    /// inputs of the relational model, but the plan reads them only after a
    /// call on a path where the task's guard is known true; a skipped task
    /// writes nothing. Its guard and arguments join the atoms the driver
    /// sequences (transitively); the checker's meaning scopes are unchanged.
    pub fn build_with_tasks(
        &self,
        outputs: &[Output],
        tasks: &[crate::Task],
        options: &Options,
    ) -> Result<Build> {
        self.build_with_tasks_and_waits(outputs, tasks, &[], options)
    }
    /// As `build_with_tasks`, with lowerer-supplied waits: each `(reader,
    /// writer)` pair (task keys) says the reader's call reads a workspace
    /// element the writer can write, so it runs only after the writer has
    /// resolved on its path (returned, guard tested false, or skipped by the
    /// path). Writers impose no order among themselves. A reached reader
    /// reaches its writers. The wait is a prerequisite of the reader's call
    /// node (`Node::inputs`, the writer's smallest result), not an argument.
    pub fn build_with_tasks_and_waits(
        &self,
        outputs: &[Output],
        tasks: &[crate::Task],
        waits: &[(denotate_ir::QualifiedKey, denotate_ir::QualifiedKey)],
        options: &Options,
    ) -> Result<Build> {
        match self.build_inner(outputs, tasks, waits, options) {
            Err(e @ (CheckError::LimitExceeded { .. } | CheckError::Deadline { .. })) => {
                Ok(Build::Inconclusive(e))
            }
            other => other,
        }
    }
    fn build_inner(
        &self,
        outputs: &[Output],
        task_declarations: &[crate::Task],
        wait_pairs: &[(denotate_ir::QualifiedKey, denotate_ir::QualifiedKey)],
        options: &Options,
    ) -> Result<Build> {
        if outputs.is_empty() {
            return Err(CheckError::InvalidRequest("plan requires explicit outputs"));
        }
        if options.meaning.meaning != denotate_check::stable_query::MeaningMode::Full {
            return Err(CheckError::InvalidRequest(
                "completion planning requires full meaning checks",
            ));
        }
        // Explicit descriptor ports can be the only readers of a bounded input.
        // Prepare their input domains without adding them to the decision scopes.
        let planning_roots: Vec<_> = outputs
            .iter()
            .map(|o| &o.atom)
            .chain(
                task_declarations
                    .iter()
                    .flat_map(|t| t.when.iter().chain(&t.arguments).chain(&t.results)),
            )
            .cloned()
            .collect();
        let engine = match q::Engine::prepare_for_planning(
            self.corpus,
            &self.domains,
            self.keys,
            self.verification,
            &self.limits,
            self.queries.clone(),
            &planning_roots,
        )? {
            q::Preparation::Ready(e) => e,
            q::Preparation::InputDomains(issues) => {
                return Ok(Build::Problem(Box::new(Problem::InputDomains(issues))));
            }
            q::Preparation::Inconclusive(c) => return Ok(Build::OracleInconclusive(c)),
        };
        let mut work = Work {
            limits: &self.limits,
            start: Instant::now(),
            work: 0,
        };
        let tasks =
            crate::task::Tasks::prepare(self.corpus, self.keys, task_declarations, &mut work)?;
        // The writers each reader waits for, by declaration index; deduplicated.
        let index_of: BTreeMap<&denotate_ir::QualifiedKey, usize> = task_declarations
            .iter()
            .enumerate()
            .map(|(n, t)| (&t.key, n))
            .collect();
        let mut waits = BTreeMap::<usize, BTreeSet<usize>>::new();
        for (reader, writer) in wait_pairs {
            work.tick(1)?;
            let (Some(&r), Some(&w)) = (index_of.get(reader), index_of.get(writer)) else {
                return Err(CheckError::InvalidRequest("a wait names an unknown task"));
            };
            if r == w {
                return Err(CheckError::InvalidRequest("a task cannot wait for itself"));
            }
            waits.entry(r).or_default().insert(w);
        }
        let opts = q::CheckOptions {
            max_worlds: options.meaning.max_worlds,
            ..Default::default()
        };
        // Only the certified input contract is a prerequisite; classification
        // and output meaning are established path by path.
        let audits = engine.assumption_analysis(&opts)?;
        if audits.iter().any(|a| !a.certified()) {
            let invalid = audits.iter().any(|a| a.failed());
            return Ok(Build::Problem(Box::new(Problem::Context(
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
            ))));
        }
        match engine.worlds(&q::WorldQuery::default())? {
            q::WorldAnswer::NoWorld => return Ok(Build::NoPermittedWorlds),
            q::WorldAnswer::Inconclusive(c) => return Ok(Build::OracleInconclusive(c)),
            q::WorldAnswer::World(_) => {}
        }
        let g = engine.original_program();
        for a in tasks.atoms.values() {
            work.tick(a.arguments.len() + 1)?;
            g.is_possible(a)?;
        }
        let v = self.corpus.verification(self.verification).unwrap();
        let hypothesis = v.options.hypothesis.map(|r| GroundAtom::new(r, []));
        let mut requested = BTreeMap::<AtomKey, u32>::new();
        let mut roots = BTreeSet::new();
        for o in outputs {
            work.tick(1)?;
            g.is_possible(&o.atom)?;
            roots.insert(o.atom.clone());
            requested
                .entry(AtomKey::from_atom(self.keys, &o.atom)?)
                .and_modify(|p| *p = (*p).min(o.priority))
                .or_insert(o.priority);
        }
        let classification_scope = match &hypothesis {
            Some(h) => g.dependency_cone([h.clone()], &self.limits)?.facts,
            None => BTreeSet::new(),
        };
        let mut output_scope = g
            .dependency_cone(roots.iter().cloned(), &self.limits)?
            .facts;
        output_scope.extend(classification_scope.iter().cloned());
        // The facts leading to the requested outputs and to the acceptance
        // decision, whatever the request: each one a path settles is recorded
        // there, in its source order.
        let input_atoms: BTreeSet<&GroundAtom> = g.input_atoms().collect();
        let record = output_scope
            .iter()
            .filter(|a| !input_atoms.contains(a))
            .map(|a| AtomKey::from_atom(self.keys, a))
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        // The driver sequences the output scope and the guards and arguments
        // of all declared tasks. Checker scopes use the live cones.
        // Tasks reached from C(H) can be
        // called during classification, also on messages that reject: their
        // guards' and arguments' cones are the call dependencies, which
        // classification never substitutes under H. A processing-only call runs
        // after acceptance, where H holds.
        let mut sequenced = classification_scope.clone();
        let mut call_dependencies = BTreeSet::new();
        let mut reached = vec![];
        let mut reached_index = vec![None; task_declarations.len()];
        let mut pending_writers = BTreeSet::new();
        for classification in [true, false] {
            if !classification {
                sequenced.extend(output_scope.iter().cloned());
            }
            loop {
                let mut more = vec![];
                // After classification every declared task is reached: an
                // applicable task runs whether or not its results are read.
                for (n, t) in task_declarations.iter().enumerate() {
                    work.tick(1)?;
                    let writer = pending_writers.remove(&n);
                    if reached_index[n].is_some()
                        || !(writer
                            || !classification
                            || t.results.iter().any(|a| sequenced.contains(a)))
                    {
                        continue;
                    }
                    reached_index[n] = Some(reached.len());
                    reached.push(n);
                    more.extend(t.when.iter().chain(&t.arguments).cloned());
                    if let Some(writers) = waits.get(&n) {
                        work.tick(writers.len())?;
                        pending_writers.extend(
                            writers
                                .iter()
                                .copied()
                                .filter(|&w| reached_index[w].is_none()),
                        );
                    }
                }
                if more.is_empty() {
                    if pending_writers.is_empty() {
                        break;
                    }
                    continue;
                }
                let dependencies = g.dependency_cone(more.iter().cloned(), &self.limits)?.facts;
                for atom in more.into_iter().chain(dependencies) {
                    work.tick(1)?;
                    if classification {
                        call_dependencies.insert(AtomKey::from_atom(self.keys, &atom)?);
                    }
                    sequenced.insert(atom);
                }
            }
        }
        let mut atoms = BTreeMap::new();
        for a in sequenced
            .iter()
            .chain(roots.iter())
            .chain(hypothesis.iter())
        {
            work.tick(1)?;
            atoms.insert(AtomKey::from_atom(self.keys, a)?, a.clone());
        }
        let mut inputs = BTreeSet::new();
        for a in g.input_atoms() {
            work.tick(1)?;
            let k = AtomKey::from_atom(self.keys, a)?;
            atoms.insert(k.clone(), a.clone());
            inputs.insert(k);
        }
        // Task results are never entry inputs, reached or not.
        let produced: BTreeSet<AtomKey> = tasks.by_result.keys().cloned().collect();
        for result in &produced {
            work.tick(1)?;
            if !inputs.contains(result) {
                return Err(CheckError::InvalidRequest(
                    "task result is outside the eligible input universe",
                ));
            }
        }
        let mut rules = BTreeMap::<AtomKey, Vec<Rule>>::new();
        for r in g.rules() {
            work.tick(1)?;
            if !sequenced.contains(&r.head.atom) {
                continue;
            }
            work.tick(r.body.len())?;
            let head = AtomKey::from_atom(self.keys, &r.head.atom)?;
            rules.entry(head.clone()).or_default().push(Rule {
                head,
                source: self.keys.rule(r.source)?.clone(),
                body: r
                    .body
                    .iter()
                    .map(|l| {
                        Ok((
                            AtomKey::from_atom(self.keys, &l.term.atom)?,
                            l.polarity == Polarity::Positive,
                        ))
                    })
                    .collect::<Result<_>>()?,
            });
        }
        let key = |a: &GroundAtom| AtomKey::from_atom(self.keys, a);
        let class_keys = classification_scope
            .iter()
            .map(key)
            .collect::<std::result::Result<BTreeSet<_>, _>>()?;
        let hypothesis_key = hypothesis.as_ref().map(key).transpose()?;
        // Targets: H and the declared decisions in C(H) (every head of C(H) when
        // decisions are undeclared). Unused helpers stay free.
        let mut class_targets: BTreeSet<AtomKey> = hypothesis_key.iter().cloned().collect();
        for a in &classification_scope {
            work.tick(1)?;
            let k = key(a)?;
            let decision = match &v.options.decisions {
                None => rules.contains_key(&k),
                Some(ds) => ds.contains(&a.relation),
            };
            if decision {
                class_targets.insert(k);
            }
        }
        let keys_of: BTreeMap<GroundAtom, AtomKey> =
            atoms.iter().map(|(k, a)| (a.clone(), k.clone())).collect();
        let mut groups = vec![];
        for (exact, members) in engine.planning_input_groups()? {
            work.tick(members.len() + 1)?;
            let all = members.len();
            let members: Vec<_> = members
                .iter()
                .filter_map(|a| keys_of.get(a).cloned())
                .collect();
            // Exactly-one says nothing about a subset: downgrade it then.
            let exact = exact && members.len() == all;
            if members.len() > 1 {
                groups.push((exact, members));
            }
        }
        let mut driver = driver::Driver::new(driver::Inputs {
            engine: &engine,
            atoms,
            rules,
            inputs: inputs.clone(),
            hypothesis: hypothesis_key.clone(),
            class_targets,
            class_scope: class_keys,
            output_scope: output_scope
                .iter()
                .map(key)
                .collect::<std::result::Result<_, _>>()?,
            outputs: requested.keys().cloned().collect(),
            output_atoms: roots,
            options,
            work,
            groups,
            call_dependencies,
            record,
            owned: produced.clone(),
            tasks: reached
                .iter()
                .map(|&n| {
                    let t = &task_declarations[n];
                    Ok(driver::TaskIn {
                        key: t.key.clone(),
                        when: t.when.as_ref().map(key).transpose()?,
                        arguments: t
                            .arguments
                            .iter()
                            .map(key)
                            .collect::<std::result::Result<_, _>>()?,
                        results: t
                            .results
                            .iter()
                            .map(key)
                            .collect::<std::result::Result<_, _>>()?,
                        sources: t.sources.iter().cloned().collect(),
                        waits: waits
                            .get(&n)
                            .into_iter()
                            .flatten()
                            .map(|&w| {
                                reached_index[w].expect("a reached reader reaches its writers")
                            })
                            .collect(),
                    })
                })
                .collect::<Result<_>>()?,
        });
        let root = match driver.classify(driver.entry())? {
            Ok(r) => Some(r),
            Err(p) => {
                driver.record(p);
                None
            }
        };
        if !driver.problems.is_empty() {
            let mut problems = std::mem::take(&mut driver.problems);
            // A confirmed ambiguity decides the build on its own.
            if driver.stopped {
                if let Some(i) = problems
                    .iter()
                    .position(|p| matches!(p, Problem::Ambiguous { .. }))
                {
                    return Ok(Build::Problem(Box::new(problems.swap_remove(i))));
                }
            }
            if problems.len() == 1 && driver.omitted_problems == 0 {
                return Ok(Build::Problem(Box::new(problems.remove(0))));
            }
            return Ok(Build::Problem(Box::new(Problem::Paths {
                problems,
                omitted: driver.omitted_problems,
                resolved: driver.resolved,
            })));
        }
        let root = root.expect("no problem recorded, so the root region exists");
        driver.work.tick(1)?;
        Ok(Build::Ready(Plan {
            verification: self.keys.verification(self.verification)?.clone(),
            assumptions: v
                .assumptions
                .iter()
                .map(|a| Ok(self.keys.assumption(*a)?.clone()))
                .collect::<Result<_>>()?,
            hypothesis: hypothesis_key,
            decisions: v
                .options
                .decisions
                .as_ref()
                .map(|rs| {
                    rs.iter()
                        .map(|r| Ok(self.keys.relation(*r)?.clone()))
                        .collect::<Result<_>>()
                })
                .transpose()?,
            classification_scope: classification_scope.len(),
            output_scope: output_scope.len(),
            inputs: inputs.difference(&produced).cloned().collect(),
            produced_inputs: produced,
            outputs: requested,

            root,
            assumed: std::mem::take(&mut driver.assumed),
            oracle_calls: driver.calls_made(),
        }))
    }
}
