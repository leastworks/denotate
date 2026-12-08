#![allow(dead_code)]
//! Shared layer-1 harness. Layer 1: a completion plan's meaning, with every free variable given.
//! On each complete observation the plan runs once (a test-only value
//! trace); its verdict and requested values agree with the checker, the
//! signed values it publishes before acceptance extend to one interpretation
//! of C(H) without H, and on accepted observations those values with the
//! processing ones extend to one interpretation under H. A split on a free
//! variable needs a reading rule of the split's phase (in the program cone of
//! H before acceptance, of H and the requested outputs after) whose derived
//! premises (its gate) are published with that rule's polarity before the
//! split; a split on a derived fact needs its value published before the
//! split. "Before" is the exported partial order: everything earlier regions
//! published, and inside a region the nodes a join reaches through its inputs.
use denotate_check::{AtomKey, GroundAtom, Limits, completion_query::*};
use denotate_ir_text::*;
use denotate_plan::{
    Expression, Node, Operation, Options, Output, Term,
    completion::{AcceptedNext, Build, Next, Plan, Planner, Terminal},
};
use std::collections::{BTreeMap, BTreeSet};

pub fn loaded(text: &str) -> LoadedProgram {
    let s = SourceFile::new("file:///layer-one.den", 1, text);
    load(
        &ProgramMembership::single("layer-one", [s.uri.clone()]),
        &[s],
    )
    .unwrap()
}
pub fn ground(p: &LoadedProgram, relation: &str, args: &[&str]) -> GroundAtom {
    GroundAtom::new(
        p.corpus
            .relations()
            .find(|r| r.name == relation)
            .unwrap()
            .id,
        args.iter()
            .map(|n| p.corpus.constants().find(|c| c.name == *n).unwrap().id),
    )
}
pub fn key(p: &LoadedProgram, relation: &str, args: &[&str]) -> AtomKey {
    AtomKey::from_atom(&p.keys, &ground(p, relation, args)).unwrap()
}
pub fn build(p: &LoadedProgram, outputs: &[GroundAtom], options: &Options) -> Build {
    Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build(
        &outputs
            .iter()
            .map(|a| Output {
                atom: a.clone(),
                priority: 0,
            })
            .collect::<Vec<_>>(),
        options,
    )
    .unwrap()
}
pub fn label(k: &AtomKey) -> String {
    let rel = denotate_plan::atom_json(k)["relation"]["named"]["name"]
        .as_str()
        .unwrap_or("?")
        .to_owned();
    let args: Vec<String> = k
        .arguments
        .iter()
        .map(|c| {
            serde_json::from_str::<(String, String)>(&c.name)
                .map(|(_, n)| n)
                .unwrap_or_else(|_| c.name.to_string())
        })
        .collect();
    if args.is_empty() {
        rel
    } else {
        format!("{rel}({})", args.join(","))
    }
}

fn evaluate(e: &Expression, values: &BTreeMap<AtomKey, bool>) -> bool {
    let mut parts: Vec<bool> = Vec::new();
    for t in &e.nodes {
        let v = match t {
            Term::Constant(v) => *v,
            Term::Read(k) => *values
                .get(k)
                .unwrap_or_else(|| panic!("{} read before it was published", label(k))),
            Term::Not(i) => !parts[*i],
            Term::And(xs) => xs.iter().all(|i| parts[*i]),
            Term::Or(xs) => xs.iter().any(|i| parts[*i]),
            Term::If {
                atom,
                when_true,
                when_false,
            } => {
                if values[atom] {
                    parts[*when_true]
                } else {
                    parts[*when_false]
                }
            }
        };
        parts.push(v);
    }
    parts[e.root]
}

/// The program's rules in key terms, with which atoms are free variables.
pub struct Rules {
    rules: Vec<(AtomKey, Vec<(AtomKey, bool)>)>,
    inputs: BTreeSet<AtomKey>,
    of_key: BTreeMap<AtomKey, GroundAtom>,
}
impl Rules {
    pub fn new(p: &LoadedProgram, engine: &Engine) -> Self {
        let g = engine.original_program();
        let key = |a: &GroundAtom| AtomKey::from_atom(&p.keys, a).unwrap();
        Self {
            rules: g
                .rules()
                .map(|r| {
                    (
                        key(&r.head.atom),
                        r.body
                            .iter()
                            .map(|l| {
                                (
                                    key(&l.term.atom),
                                    matches!(l.polarity, denotate_check::Polarity::Positive),
                                )
                            })
                            .collect(),
                    )
                })
                .collect(),
            inputs: g.input_atoms().map(key).collect(),
            of_key: g.atoms().map(|a| (key(a), a.clone())).collect(),
        }
    }
    /// The derived facts whose rules `roots` depend on, the roots included.
    fn cone(&self, roots: impl IntoIterator<Item = AtomKey>) -> BTreeSet<AtomKey> {
        let mut seen = BTreeSet::new();
        let mut stack: Vec<AtomKey> = roots.into_iter().collect();
        while let Some(a) = stack.pop() {
            if self.inputs.contains(&a) || !seen.insert(a.clone()) {
                continue;
            }
            for (head, body) in &self.rules {
                if *head == a {
                    stack.extend(body.iter().map(|(b, _)| b.clone()));
                }
            }
        }
        seen
    }
    /// Whether a split on `on` is justified by the facts published before it,
    /// with reading rules whose heads are in `heads`.
    fn split_ok(
        &self,
        on: &AtomKey,
        before: &BTreeMap<AtomKey, bool>,
        heads: &BTreeSet<AtomKey>,
    ) -> bool {
        if !self.inputs.contains(on) {
            return before.contains_key(on);
        }
        self.rules.iter().any(|(head, body)| {
            heads.contains(head)
                && body.iter().any(|(b, _)| b == on)
                && body
                    .iter()
                    .all(|(c, p)| self.inputs.contains(c) || before.get(c) == Some(p))
        })
    }
}

/// One run of the plan on a complete observation.
#[derive(Debug, Default)]
pub struct Trace {
    pub accepted: bool,
    pub classification: BTreeMap<AtomKey, bool>,
    pub processing: BTreeMap<AtomKey, bool>,
    /// Splits with no justified read: (kind, variable).
    pub unjustified: Vec<String>,
    pub splits: usize,
}
struct Runner<'a> {
    rules: &'a Rules,
    /// Heads of the reading rules before acceptance (the cone of H) and after
    /// it (the cones of H and the requested outputs).
    classifying: BTreeSet<AtomKey>,
    accepting: BTreeSet<AtomKey>,
}
impl Runner<'_> {
    /// Every node of a region, in one order its inputs allow; a join runs its
    /// selected arm (whose facts are published too) after checking its split
    /// against `before` (the facts published before the region started) and
    /// the region's nodes it reaches through its inputs, whatever this order.
    fn nodes(
        &self,
        nodes: &BTreeMap<AtomKey, Node>,
        values: &mut BTreeMap<AtomKey, bool>,
        published: &mut BTreeMap<AtomKey, bool>,
        before: &BTreeMap<AtomKey, bool>,
        heads: &BTreeSet<AtomKey>,
        t: &mut Trace,
    ) {
        // Facts each executed node published (a join: its arm's too).
        let mut by_node: BTreeMap<&AtomKey, BTreeMap<AtomKey, bool>> = BTreeMap::new();
        let mut open: Vec<&Node> = nodes.values().collect();
        while !open.is_empty() {
            let i = open
                .iter()
                .position(|n| n.inputs.iter().all(|k| values.contains_key(k)))
                .expect("a ready node");
            let n = open.remove(i);
            match &n.operation {
                Operation::Compute { output, expression } => {
                    let v = evaluate(expression, values);
                    values.insert(output.clone(), v);
                    published.insert(output.clone(), v);
                    by_node.insert(&n.id, BTreeMap::from([(output.clone(), v)]));
                }
                Operation::Split {
                    on,
                    outputs,
                    when_true,
                    when_false,
                } => {
                    t.splits += 1;
                    // The region's nodes this join reaches through its inputs.
                    let mut preceding = before.clone();
                    let mut stack: Vec<&AtomKey> = n.inputs.iter().collect();
                    let mut seen = BTreeSet::new();
                    while let Some(k) = stack.pop() {
                        let Some(m) = nodes.values().find(|m| m.outputs().contains(k)) else {
                            continue;
                        };
                        if seen.insert(&m.id) {
                            preceding.extend(by_node.get(&m.id).cloned().unwrap_or_default());
                            stack.extend(m.inputs.iter());
                        }
                    }
                    if !self.rules.split_ok(on, &preceding, heads) {
                        t.unjustified.push(format!("join on {}", label(on)));
                    }
                    let arm = if values[on] { when_true } else { when_false };
                    let arm = arm.as_ref().expect("a feasible arm");
                    let mut local = values.clone();
                    let mut inner = BTreeMap::new();
                    self.nodes(&arm.nodes, &mut local, &mut inner, &preceding, heads, t);
                    for k in outputs {
                        values.insert(k.clone(), local[k]);
                    }
                    published.extend(inner.clone());
                    by_node.insert(&n.id, inner);
                }
                other => panic!("unexpected {other:?}"),
            }
        }
    }
    fn run(&self, plan: &Plan, observation: &BTreeMap<AtomKey, bool>) -> Trace {
        let mut t = Trace::default();
        let mut values = observation.clone();
        let mut published = BTreeMap::new();
        let mut region = plan.root();
        let accepted = loop {
            let before = published.clone();
            let heads = &self.classifying;
            self.nodes(
                &region.nodes,
                &mut values,
                &mut published,
                &before,
                heads,
                &mut t,
            );
            match &region.next {
                Next::Split {
                    on,
                    then,
                    otherwise,
                } => {
                    t.splits += 1;
                    if !self.rules.split_ok(on, &published, &self.classifying) {
                        t.unjustified
                            .push(format!("classification split on {}", label(on)));
                    }
                    region = if values[on] { then } else { otherwise };
                }
                Next::Leaf {
                    checks,
                    terminal,
                    accepted,
                } => {
                    let pass = checks
                        .iter()
                        .all(|c| evaluate(&c.definition, &values) == c.value)
                        && match terminal {
                            Terminal::Accept => true,
                            Terminal::Reject => false,
                            Terminal::Test(h) => values[h],
                        };
                    t.classification = std::mem::take(&mut published);
                    if !pass {
                        return t;
                    }
                    break accepted.as_deref().expect("an accepted region");
                }
            }
        };
        t.accepted = true;
        let mut part = accepted;
        let earlier = t.classification.clone();
        let mut processing = earlier.clone();
        loop {
            let before = processing.clone();
            let heads = &self.accepting;
            self.nodes(
                &part.nodes,
                &mut values,
                &mut processing,
                &before,
                heads,
                &mut t,
            );
            match &part.next {
                AcceptedNext::Return => break,
                AcceptedNext::Unreachable => {
                    panic!("an accepted observation reached an unreachable arm")
                }
                AcceptedNext::Split {
                    on,
                    then,
                    otherwise,
                } => {
                    t.splits += 1;
                    if !self.rules.split_ok(on, &processing, &self.accepting) {
                        t.unjustified
                            .push(format!("accepted split on {}", label(on)));
                    }
                    part = if values[on] { then } else { otherwise };
                }
            }
        }
        t.processing = processing
            .into_iter()
            .filter(|(k, _)| !earlier.contains_key(k))
            .collect();
        t
    }
}

/// The checks of one complete observation.
#[derive(Debug, Default, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct Verdict {
    pub no_meaning: bool,
    pub accepted: bool,
    pub failures: Vec<String>,
}
pub fn check(
    p: &LoadedProgram,
    engine: &Engine,
    rules: &Rules,
    plan: &Plan,
    observation: &BTreeMap<GroundAtom, bool>,
    cache: &mut BTreeMap<(Vec<(AtomKey, bool)>, Vec<(AtomKey, bool)>), bool>,
) -> (Verdict, Trace) {
    let key = |a: &GroundAtom| AtomKey::from_atom(&p.keys, a).unwrap();
    let options = CheckOptions::default();
    let obs: RuntimePath = observation.clone();
    let by_key: BTreeMap<AtomKey, bool> = observation.iter().map(|(a, v)| (key(a), *v)).collect();
    // The hypothesis by its exported key; without one, nothing classifies.
    let h = plan.to_json()["hypothesis"].clone();
    let h: Vec<AtomKey> = rules
        .of_key
        .keys()
        .filter(|k| !h.is_null() && denotate_plan::atom_json(k) == h)
        .cloned()
        .collect();
    let runner = Runner {
        rules,
        classifying: rules.cone(h.iter().cloned()),
        accepting: rules.cone(h.iter().chain(plan.outputs().keys()).cloned()),
    };
    let trace = runner.run(plan, &by_key);
    let mut v = Verdict::default();
    for u in &trace.unjustified {
        v.failures.push(format!("unjustified {u}"));
    }
    let checker = engine.planning_context(&obs, &options).unwrap().outcome;
    let accepts = match checker {
        PathOutcome::Accept => true,
        PathOutcome::Reject => false,
        other => panic!("checker {other:?}"),
    };
    v.accepted = accepts;
    if trace.accepted != accepts {
        v.failures.push(format!(
            "verdict: plan {} checker {accepts}",
            trace.accepted
        ));
    }
    // A published fact outside the checker's ground program stays free.
    let ground_of = |k: &AtomKey| rules.of_key.get(k).cloned();
    // Without H every permitted message is accepted: no classification.
    let hypothesis = !plan.to_json()["hypothesis"].is_null();
    // A message with no classification interpretation: rejected, no trace.
    v.no_meaning = hypothesis
        && matches!(
            engine.planning_nonempty(&obs, None, false).unwrap(),
            PathStep::Empty
        );
    if v.no_meaning {
        if trace.accepted {
            v.failures
                .push("accepted a message with no classification meaning".into());
        }
        return (v, trace);
    }
    let with = |base: &RuntimePath, facts: &BTreeMap<AtomKey, bool>| -> RuntimePath {
        let mut path = base.clone();
        for (k, b) in facts {
            if let Some(g) = ground_of(k) {
                path.insert(g, *b);
            }
        }
        path
    };
    let obs_key: Vec<(AtomKey, bool)> = by_key.iter().map(|(k, b)| (k.clone(), *b)).collect();
    let class_key: Vec<(AtomKey, bool)> = trace
        .classification
        .iter()
        .map(|(k, b)| (k.clone(), *b))
        .collect();
    let class_ok = !hypothesis
        || *cache
            .entry((obs_key.clone(), class_key.clone()))
            .or_insert_with(|| {
                matches!(
                    engine
                        .planning_nonempty(&with(&obs, &trace.classification), None, false)
                        .unwrap(),
                    PathStep::Forced { .. }
                )
            });
    if !class_ok {
        v.failures.push(format!(
            "classification trace has no interpretation without H: {:?}",
            trace
                .classification
                .iter()
                .map(|(k, b)| format!("{}={b}", label(k)))
                .collect::<Vec<_>>()
        ));
    }
    if trace.accepted && accepts {
        let outputs: BTreeSet<GroundAtom> = plan.outputs().keys().filter_map(ground_of).collect();
        let mut both = trace.classification.clone();
        both.extend(trace.processing.iter().map(|(k, b)| (k.clone(), *b)));
        let path = with(&obs, &both);
        if !matches!(
            engine
                .planning_nonempty(&path, Some(&outputs), hypothesis)
                .unwrap(),
            PathStep::Forced { .. }
        ) {
            v.failures
                .push("processing trace has no interpretation under H".into());
        }
        for o in &outputs {
            let PlanningConstant::Proven { value, .. } = engine
                .planning_constant(&obs, o, ConstantScope::Output, &options)
                .unwrap()
            else {
                v.failures.push(format!("{} not proved", label(&key(o))));
                continue;
            };
            if both.get(&key(o)).copied().or(by_key.get(&key(o)).copied()) != Some(value) {
                v.failures.push(format!(
                    "output {} differs from the checker",
                    label(&key(o))
                ));
            }
        }
    }
    (v, trace)
}
pub fn prepared(p: &LoadedProgram) -> Engine {
    let Preparation::Ready(engine) = Engine::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        QueryLimits::default(),
    )
    .unwrap() else {
        panic!("not prepared")
    };
    engine
}
/// Every complete observation of a tiny program (no input assumptions).
pub fn observations(engine: &Engine) -> Vec<BTreeMap<GroundAtom, bool>> {
    let inputs: Vec<GroundAtom> = engine.original_program().input_atoms().cloned().collect();
    assert!(inputs.len() <= 12, "too many inputs to enumerate");
    (0..(1u32 << inputs.len()))
        .map(|bits| {
            inputs
                .iter()
                .enumerate()
                .map(|(i, a)| (a.clone(), bits & (1 << i) != 0))
                .collect()
        })
        .collect()
}
