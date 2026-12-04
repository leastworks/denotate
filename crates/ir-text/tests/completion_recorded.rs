//! Completion plans record the facts leading to a requested output: every
//! derived fact of the output's cone that a path settles has a node there,
//! also when its value is constant, and runs after the facts its rules read on
//! that path. A code generator picks the facts it attaches code to by ground
//! identity. An independent executor runs every legal order of each region's
//! ready nodes, calls a synchronous callback at each chosen fact whose value is
//! true, and checks the workspace each call sees.
use denotate_check::{AtomKey, GroundAtom, Limits, completion_query::*};
use denotate_ir_text::*;
use denotate_plan::{
    Expression, Node, Operation, Options, Output, Term,
    completion::{Accepted, AcceptedNext, Build, Next, Plan, Planner, Region, Terminal},
};
use std::collections::{BTreeMap, BTreeSet};

fn loaded(text: &str) -> LoadedProgram {
    let s = SourceFile::new("file:///completion-recorded.den", 1, text);
    load(
        &ProgramMembership::single("recorded", [s.uri.clone()]),
        &[s],
    )
    .unwrap()
}
fn ground(p: &LoadedProgram, relation: &str, args: &[&str]) -> GroundAtom {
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
fn key(p: &LoadedProgram, relation: &str, args: &[&str]) -> AtomKey {
    AtomKey::from_atom(&p.keys, &ground(p, relation, args)).unwrap()
}
fn build(p: &LoadedProgram, outputs: &[GroundAtom]) -> Build {
    build_with(p, outputs, &Options::default())
}
fn build_with(p: &LoadedProgram, outputs: &[GroundAtom], options: &Options) -> Build {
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
fn ready(b: Build) -> Plan {
    match b {
        Build::Ready(p) => p,
        other => panic!("{other:?}"),
    }
}
/// The completion checker's verdict on the whole verification.
fn verdict(p: &LoadedProgram) -> String {
    let Preparation::Ready(e) = Engine::prepare(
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
    let r = e.check(&p.keys, &CheckOptions::default()).unwrap();
    presentation::present_completion(p, &r).unwrap().status["state"]
        .as_str()
        .unwrap()
        .to_owned()
}
/// The node of `a` in a node map, if any.
fn node<'a>(nodes: &'a BTreeMap<AtomKey, Node>, a: &AtomKey) -> &'a Node {
    nodes.get(a).unwrap_or_else(|| panic!("no node for {a:?}"))
}
/// Whether `later` runs after `earlier` in one region (transitively). A wait
/// on a fact a join supplies waits for the whole join.
fn after(nodes: &BTreeMap<AtomKey, Node>, later: &AtomKey, earlier: &AtomKey) -> bool {
    let providers: BTreeMap<AtomKey, &Node> = nodes
        .values()
        .flat_map(|n| n.outputs().into_iter().map(move |k| (k, n)))
        .collect();
    let mut pending = vec![later.clone()];
    let mut seen = BTreeSet::new();
    while let Some(k) = pending.pop() {
        if !seen.insert(k.clone()) {
            continue;
        }
        if let Some(n) = providers.get(&k) {
            for i in &n.inputs {
                if i == earlier
                    || providers
                        .get(i)
                        .is_some_and(|p| p.outputs().contains(earlier))
                {
                    return true;
                }
                pending.push(i.clone());
            }
        }
    }
    false
}
/// The join supplying `fact` in a node map: its input, the facts it
/// supplies, and both arms' nodes.
fn join_of<'a>(
    nodes: &'a BTreeMap<AtomKey, Node>,
    fact: &AtomKey,
) -> (
    &'a AtomKey,
    &'a BTreeSet<AtomKey>,
    &'a BTreeMap<AtomKey, Node>,
    &'a BTreeMap<AtomKey, Node>,
) {
    for n in nodes.values() {
        if let Operation::Split {
            on,
            outputs,
            when_true: Some(t),
            when_false: Some(f),
        } = &n.operation
        {
            if outputs.contains(fact) {
                return (on, outputs, &t.nodes, &f.nodes);
            }
        }
    }
    panic!("no join supplies {fact:?}: {nodes:?}")
}
fn accepted(plan: &Plan) -> &Accepted {
    let Next::Leaf {
        accepted: Some(a), ..
    } = &plan.root().next
    else {
        panic!("{:?}", plan.root())
    };
    a
}

// The independent executor. A value a callback supplies is unknown until
// then: a false conjunct or a true disjunct decides a formula over it, and
// anything else needing it fails the run. No predicted callback value enters
// the evaluation.
fn evaluate(expr: &Expression, values: &BTreeMap<AtomKey, bool>) -> Option<bool> {
    let mut parts: Vec<Option<bool>> = Vec::new();
    for term in &expr.nodes {
        let group = |operands: &[usize], decisive: bool| {
            if operands.iter().any(|&i| parts[i] == Some(decisive)) {
                Some(decisive)
            } else if operands.iter().all(|&i| parts[i].is_some()) {
                Some(!decisive)
            } else {
                None
            }
        };
        parts.push(match term {
            Term::Constant(v) => Some(*v),
            Term::Read(k) => values.get(k).copied(),
            Term::Not(i) => parts[*i].map(|b| !b),
            Term::And(xs) => group(xs, false),
            Term::Or(xs) => group(xs, true),
            Term::If {
                atom,
                when_true,
                when_false,
            } => values
                .get(atom)
                .and_then(|v| parts[if *v { *when_true } else { *when_false }]),
        });
    }
    parts[expr.root]
}
/// What the generated code does in one test world.
trait Runtime: Clone {
    /// The facts code attaches to (the generator's choice).
    fn attached(&self) -> &BTreeSet<AtomKey>;
    /// The values the attached code supplies: never present at entry.
    fn supplied(&self) -> &BTreeSet<AtomKey>;
    /// The fact is true here: run its code once, returning what it supplies.
    fn call(&mut self, fact: &AtomKey) -> Vec<(AtomKey, bool)>;
}
struct Run<R> {
    accepted: bool,
    runtime: R,
    /// Attached facts in the order they resolved, with their values.
    resolved: Vec<(AtomKey, bool)>,
}
fn ready_node<R: Runtime>(n: &Node, values: &BTreeMap<AtomKey, bool>, rt: &R) -> bool {
    n.inputs
        .iter()
        .all(|k| values.contains_key(k) || rt.supplied().contains(k))
}
fn compute<R: Runtime>(
    n: &Node,
    values: &mut BTreeMap<AtomKey, bool>,
    rt: &mut R,
    resolved: &mut Vec<(AtomKey, bool)>,
) {
    let Operation::Compute { output, expression } = &n.operation else {
        panic!("{n:?}")
    };
    let v = evaluate(expression, values)
        .unwrap_or_else(|| panic!("{output:?} needed a value no code supplied yet"));
    values.insert(output.clone(), v);
    if rt.attached().contains(output) {
        assert!(!resolved.iter().any(|(s, _)| s == output));
        resolved.push((output.clone(), v));
        if v {
            for (k, b) in rt.call(output) {
                assert!(rt.supplied().contains(&k));
                values.insert(k, b);
            }
        }
    }
}
/// Every run on `entry`: classification in one order, then each accepted
/// region in every order of its ready nodes.
fn runs<R: Runtime>(plan: &Plan, entry: BTreeMap<AtomKey, bool>, rt: R) -> Vec<Run<R>> {
    let (mut values, mut rt, mut resolved) = (entry, rt, vec![]);
    let mut region: &Region = plan.root();
    let a = loop {
        let mut todo: Vec<&Node> = region.nodes.values().collect();
        while !todo.is_empty() {
            let i = todo
                .iter()
                .position(|n| ready_node(n, &values, &rt))
                .expect("a ready classification node");
            compute(todo.remove(i), &mut values, &mut rt, &mut resolved);
        }
        match &region.next {
            Next::Split {
                on,
                then,
                otherwise,
            } => region = if values[on] { then } else { otherwise },
            Next::Leaf {
                checks,
                terminal,
                accepted,
            } => {
                let pass = checks
                    .iter()
                    .all(|c| evaluate(&c.definition, &values) == Some(c.value))
                    && match terminal {
                        Terminal::Accept => true,
                        Terminal::Reject => false,
                        Terminal::Test(h) => values[h],
                    };
                if !pass {
                    return vec![Run {
                        accepted: false,
                        runtime: rt,
                        resolved,
                    }];
                }
                break accepted.as_deref().unwrap();
            }
        }
    };
    let mut out = vec![];
    orders(a, values, rt, resolved, &mut out);
    out
}
fn orders<R: Runtime>(
    a: &Accepted,
    values: BTreeMap<AtomKey, bool>,
    rt: R,
    resolved: Vec<(AtomKey, bool)>,
    out: &mut Vec<Run<R>>,
) {
    let nodes: Vec<&Node> = a.nodes.values().collect();
    for (values, rt, resolved) in states(&nodes, (values, rt, resolved)) {
        match &a.next {
            AcceptedNext::Return => out.push(Run {
                accepted: true,
                runtime: rt,
                resolved,
            }),
            AcceptedNext::Unreachable => panic!("an accepted message reached an unreachable arm"),
            AcceptedNext::Split {
                on,
                then,
                otherwise,
            } => {
                let arm = if values[on] { then } else { otherwise };
                orders(arm, values, rt, resolved, out);
            }
        }
    }
}
type St<R> = (BTreeMap<AtomKey, bool>, R, Vec<(AtomKey, bool)>);
/// Every state after running `nodes` in every order of ready nodes. A join
/// runs the arm its input selects (every order of the arm's nodes), then
/// passes on the facts it supplies; the arm's other values stay private.
/// What attached code supplied in the arm is the runtime's, not the arm's.
fn states<R: Runtime>(nodes: &[&Node], st: St<R>) -> Vec<St<R>> {
    if nodes.is_empty() {
        return vec![st];
    }
    let mut out = vec![];
    for (i, n) in nodes.iter().enumerate() {
        if !ready_node(n, &st.0, &st.1) {
            continue;
        }
        let rest: Vec<&Node> = nodes
            .iter()
            .enumerate()
            .filter(|(j, _)| *j != i)
            .map(|(_, n)| *n)
            .collect();
        for next in step(n, st.clone()) {
            out.extend(states(&rest, next));
        }
    }
    assert!(!out.is_empty(), "no ready node");
    out
}
fn step<R: Runtime>(n: &Node, (mut values, mut rt, mut resolved): St<R>) -> Vec<St<R>> {
    let Operation::Split {
        on,
        outputs,
        when_true,
        when_false,
    } = &n.operation
    else {
        compute(n, &mut values, &mut rt, &mut resolved);
        return vec![(values, rt, resolved)];
    };
    let arm = if values[on] { when_true } else { when_false };
    let arm = arm.as_ref().expect("a message reached an infeasible arm");
    let nodes: Vec<&Node> = arm.nodes.values().collect();
    states(&nodes, (values.clone(), rt, resolved))
        .into_iter()
        .map(|(local, rt, resolved)| {
            let mut values = values.clone();
            for k in outputs.iter().chain(rt.supplied()) {
                if let Some(v) = local.get(k) {
                    values.insert(k.clone(), *v);
                }
            }
            assert!(outputs.iter().all(|k| values.contains_key(k)));
            (values, rt, resolved)
        })
        .collect()
}
#[test]
fn a_requested_output_records_the_facts_leading_to_it() {
    let p = loaded(
        "relation enabled(); enabled();
        relation result(); result() :- enabled();
        input x(); relation mid(); mid() :- x();
        relation later(); later() :- mid();
        verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let k = |s: &str| key(&p, s, &[]);
    // Both named facts have a node, constant here, and the reader runs after
    // the fact it reads.
    let plan = ready(build(&p, &[ground(&p, "result", &[])]));
    let nodes = &accepted(&plan).nodes;
    assert_eq!(
        nodes.keys().cloned().collect::<Vec<_>>(),
        [k("enabled"), k("result")]
    );
    for n in nodes.values() {
        let Operation::Compute { expression, .. } = &n.operation else {
            panic!()
        };
        assert_eq!(expression.nodes, [Term::Constant(true)]);
    }
    assert_eq!(nodes[&k("result")].inputs, BTreeSet::from([k("enabled")]));
    assert!(nodes[&k("enabled")].inputs.is_empty());
    // An intermediate whose truth depends on a free input.
    let plan = ready(build(&p, &[ground(&p, "later", &[])]));
    let nodes = &accepted(&plan).nodes;
    assert_eq!(nodes[&k("mid")].inputs, BTreeSet::from([k("x")]));
    assert_eq!(nodes[&k("later")].inputs, BTreeSet::from([k("mid")]));
    // An input requested by itself needs no computation.
    let plan = ready(build(&p, &[ground(&p, "x", &[])]));
    assert!(plan.nodes().is_empty());
    assert_eq!(plan.to_json()["version"], 7);
}

#[test]
fn a_returned_input_keeps_its_value_when_another_output_is_false() {
    let p = loaded(
        "input p(); input q(); relation s(); s() :- p();
         relation r(); r() :- s(), q();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let input = key(&p, "q", &[]);
    let result = key(&p, "r", &[]);
    let plan = ready(build(&p, &[ground(&p, "q", &[]), ground(&p, "r", &[])]));
    assert!(plan.inputs().contains(&input));
    for value in [false, true] {
        let entry = BTreeMap::from([(key(&p, "p", &[]), false), (input.clone(), value)]);
        let run = plan
            .execute_permitted(&entry, denotate_plan::Order::Semantic, usize::MAX)
            .unwrap();
        assert_eq!(
            run.outcome,
            denotate_plan::completion::Outcome::Accepted {
                outputs: BTreeMap::from([(input.clone(), value), (result.clone(), false)])
            }
        );
    }
}

/// Both A and B run on accepted messages. On the forward route B inspects A's
/// write; on the other, A inspects B's. `extend` tests only the blue member A
/// writes and can add green to the same set. `inspect` reads the whole set.
const ROUTES: &str = "
    input admissible();
    input forward();
    relation force_both_waits();
    input a_blue();
    input b_red();
    input extra_green();
    relation accepted();
    accepted() :- admissible();
    relation a_needs_b();
    a_needs_b() :- !forward();
    a_needs_b() :- force_both_waits();
    relation b_needs_a();
    b_needs_a() :- forward();
    b_needs_a() :- force_both_waits();
    relation a(); relation b();
    relation passed_a(); passed_a() :- a(); passed_a() :- !a();
    relation passed_b(); passed_b() :- b(); passed_b() :- !b();
    a() :- !a_needs_b();
    a() :- a_needs_b(), passed_b();
    b() :- !b_needs_a();
    b() :- b_needs_a(), passed_a();
    relation blue(); blue() :- a(), a_blue();
    relation red(); red() :- b(), b_red();
    relation extend(); extend() :- blue();
    relation green(); green() :- extend(), extra_green();
    relation passed_extend(); passed_extend() :- extend(); passed_extend() :- !extend();
    relation inspect(); inspect() :- passed_a(), passed_b(), passed_extend();
    verification v {
        semantics: completion;
        hypothesis: accepted;
        decisions: [a, b, extend, inspect, blue, red, green];
        assumptions: [];
        obligations: [];
    }";
#[derive(Clone, Copy, Debug)]
struct RouteWorld {
    accepted: bool,
    forward: bool,
    blue: bool,
    red: bool,
    green: bool,
}
fn route_worlds() -> impl Iterator<Item = RouteWorld> {
    (0..32).map(|n| RouteWorld {
        accepted: n & 1 != 0,
        forward: n & 2 != 0,
        blue: n & 4 != 0,
        red: n & 8 != 0,
        green: n & 16 != 0,
    })
}
/// Code attached at a, b, extend and inspect; each call asserts what it
/// physically reads.
#[derive(Clone)]
struct Routes {
    world: RouteWorld,
    names: BTreeMap<AtomKey, &'static str>,
    attached: BTreeSet<AtomKey>,
    supplies: BTreeMap<&'static str, AtomKey>,
    supplied: BTreeSet<AtomKey>,
    calls: Vec<&'static str>,
    workspace: [bool; 3],
}
impl Runtime for Routes {
    fn attached(&self) -> &BTreeSet<AtomKey> {
        &self.attached
    }
    fn supplied(&self) -> &BTreeSet<AtomKey> {
        &self.supplied
    }
    fn call(&mut self, fact: &AtomKey) -> Vec<(AtomKey, bool)> {
        let name = self.names[fact];
        let w = self.world;
        let has = |s| self.calls.contains(&s);
        let value = match name {
            "a" => {
                if !w.forward {
                    assert!(has("b"), "A reads B's write on the reverse route");
                    assert_eq!(self.workspace[1], w.red);
                }
                self.workspace[0] = w.blue;
                w.blue
            }
            "b" => {
                if w.forward {
                    assert!(has("a"), "B reads A's write on the forward route");
                    assert_eq!(self.workspace[0], w.blue);
                }
                self.workspace[1] = w.red;
                w.red
            }
            "extend" => {
                assert!(has("a") && self.workspace[0]);
                self.workspace[2] = w.green;
                w.green
            }
            "inspect" => {
                assert!(has("a") && has("b"));
                assert_eq!(has("extend"), w.blue);
                assert_eq!(self.workspace, [w.blue, w.red, w.blue && w.green]);
                true
            }
            _ => unreachable!(),
        };
        self.calls.push(name);
        self.supplies
            .get(name)
            .map(|k| (k.clone(), value))
            .into_iter()
            .collect()
    }
}
fn routes(p: &LoadedProgram, world: RouteWorld) -> Routes {
    let supplies: BTreeMap<_, _> = [("a", "a_blue"), ("b", "b_red"), ("extend", "extra_green")]
        .map(|(s, i)| (s, key(p, i, &[])))
        .into_iter()
        .collect();
    Routes {
        world,
        names: ["a", "b", "extend", "inspect"]
            .map(|s| (key(p, s, &[]), s))
            .into_iter()
            .collect(),
        attached: ["a", "b", "extend", "inspect"]
            .map(|s| key(p, s, &[]))
            .into_iter()
            .collect(),
        supplied: supplies.values().cloned().collect(),
        supplies,
        calls: vec![],
        workspace: [false; 3],
    }
}

#[test]
fn opposite_orders_join_on_the_entry_route_from_the_downstream_output() {
    let p = loaded(ROUTES);
    let plan = ready(build(&p, &[ground(&p, "inspect", &[])]));
    let k = |s: &str| key(&p, s, &[]);
    // One shared order would need A before B and B before A: a join on the
    // route settles them, each arm in one direction, and the rest of the
    // path continues once after it.
    let a = accepted(&plan);
    assert!(matches!(a.next, AcceptedNext::Return), "{plan:?}");
    let (on, supplied, then, otherwise) = join_of(&a.nodes, &k("a"));
    assert_eq!(on, &k("forward"));
    for s in ["a", "b", "passed_a", "passed_b"] {
        assert!(supplied.contains(&k(s)), "{s}");
    }
    assert!(after(then, &k("b"), &k("a")));
    assert!(!after(then, &k("a"), &k("b")));
    assert!(after(otherwise, &k("a"), &k("b")));
    assert!(!after(otherwise, &k("b"), &k("a")));
    for arm in [then, otherwise] {
        // A and B are constant true on every accepted message; their nodes
        // still resolve them, in the arm's order.
        for s in ["a", "b"] {
            let Operation::Compute { expression, .. } = &node(arm, &k(s)).operation else {
                panic!()
            };
            assert_eq!(expression.nodes, [Term::Constant(true)]);
        }
    }
    // The membership guard waits for the writer of its member, and the
    // reader for every contributor.
    assert!(after(&a.nodes, &k("extend"), &k("a")));
    for s in ["a", "b", "extend"] {
        assert!(after(&a.nodes, &k("inspect"), &k(s)), "{s}");
    }
    let (mut accepted_runs, mut rejected, mut extend_before_b) = (0, 0, 0);
    for w in route_worlds() {
        let entry = BTreeMap::from([(k("admissible"), w.accepted), (k("forward"), w.forward)]);
        for run in runs(&plan, entry, routes(&p, w)) {
            assert_eq!(run.accepted, w.accepted);
            if !run.accepted {
                assert!(run.runtime.calls.is_empty() && run.resolved.is_empty());
                rejected += 1;
                continue;
            }
            accepted_runs += 1;
            for (s, yes) in [
                ("a", true),
                ("b", true),
                ("extend", w.blue),
                ("inspect", true),
            ] {
                let n = run.runtime.calls.iter().filter(|c| **c == s).count();
                assert_eq!(n, usize::from(yes), "{s} in {w:?}");
            }
            assert_eq!(run.resolved.len(), 4);
            let at = |s: &str| run.resolved.iter().position(|(x, _)| *x == k(s)).unwrap();
            if w.forward && at("extend") < at("b") {
                extend_before_b += 1;
            }
        }
    }
    assert_eq!(rejected, 16);
    // A join runs its arm whole: on the forward route `extend` no longer
    // runs before B, which it does not read (a freedom the fork had).
    assert_eq!(extend_before_b, 0);
    eprintln!("route plan: {accepted_runs} accepted schedules, {rejected} rejections");
}

const XOR_ROUTE: &str = "input x(); input y(); relation forward();
    forward() :- x(), !y(); forward() :- !x(), y();";

#[test]
fn a_route_computed_from_two_entry_inputs_preserves_both_orders() {
    let p = loaded(&ROUTES.replace("input forward();", XOR_ROUTE));
    let plan = ready(build(&p, &[ground(&p, "inspect", &[])]));
    // Neither bit alone decides the route: the plan joins on one, and each
    // arm joins again on the other.
    let a = key(&p, "a", &[]);
    let (on, _, then, otherwise) = join_of(&accepted(&plan).nodes, &a);
    assert_eq!(on, &key(&p, "x", &[]));
    for arm in [then, otherwise] {
        assert_eq!(join_of(arm, &a).0, &key(&p, "y", &[]));
    }
    route_bits_run(&p, &plan);
    // One candidate per cycle search still finds both joins.
    let options = Options {
        max_split_candidates: 1,
        ..Options::default()
    };
    route_bits_run(
        &p,
        &ready(build_with(&p, &[ground(&p, "inspect", &[])], &options)),
    );
    // Without room for the nested join the waits stay, and the path is
    // unresolved: no plan lets A and B run in either order.
    let options = Options {
        max_split_depth: 1,
        ..Options::default()
    };
    let b = build_with(&p, &[ground(&p, "inspect", &[])], &options);
    assert!(matches!(b, Build::Problem(_)), "{b:?}");
}
/// Every legal order of the plan on every route the two bits select.
fn route_bits_run(p: &LoadedProgram, plan: &Plan) {
    for x in [false, true] {
        for y in [false, true] {
            let world = RouteWorld {
                accepted: true,
                forward: x != y,
                blue: true,
                red: true,
                green: true,
            };
            let entry = BTreeMap::from([
                (key(p, "admissible", &[]), true),
                (key(p, "x", &[]), x),
                (key(p, "y", &[]), y),
            ]);
            // The route runtime checks A/B order at each call. Every order
            // the exported dependencies allow must respect this message's route.
            let executions = runs(plan, entry, routes(p, world));
            assert!(!executions.is_empty());
            for run in executions {
                assert!(run.accepted);
                // The shared continuation after the nested joins runs once.
                for s in ["a", "b", "extend", "inspect"] {
                    let n = run.runtime.calls.iter().filter(|c| **c == s).count();
                    assert_eq!(n, 1, "{s}");
                }
            }
        }
    }
}

#[test]
fn waits_no_input_decides_are_settled_together() {
    // Both waits apply on every message: the checker proves a unique meaning,
    // and the facts in the cycle are settled together, unordered within, with
    // every reader after all of them.
    let p = loaded(&format!("{ROUTES}\nforce_both_waits();"));
    assert_eq!(verdict(&p), "proved");
    let plan = ready(build(&p, &[ground(&p, "inspect", &[])]));
    let k = |s: &str| key(&p, s, &[]);
    let a = accepted(&plan);
    assert!(matches!(a.next, AcceptedNext::Return));
    assert!(!after(&a.nodes, &k("a"), &k("b")) && !after(&a.nodes, &k("b"), &k("a")));
    for s in ["a", "b", "passed_a", "passed_b"] {
        assert!(after(&a.nodes, &k("inspect"), &k(s)), "{s}");
        assert!(after(&a.nodes, &k("extend"), &k(s)), "{s}");
    }
    // Only where another message bit says so: the other arm keeps its order.
    let p = loaded(&ROUTES.replace("relation force_both_waits();", "input force_both_waits();"));
    let plan = ready(build(&p, &[ground(&p, "inspect", &[])]));
    let k = |s: &str| key(&p, s, &[]);
    let (on, _, then, otherwise) = join_of(&accepted(&plan).nodes, &k("a"));
    assert_eq!(on, &k("force_both_waits"));
    assert!(!after(then, &k("a"), &k("b")) && !after(then, &k("b"), &k("a")));
    assert_eq!(join_of(otherwise, &k("a")).0, &k("forward"));
}

/// One set-valued element `x` with one possible member, blue. On the message
/// path the message supplies it; on the derived path `lookup` and `append`
/// may each emit blue or return without writing. `inspect` reads the whole
/// element once both writers resolved. The library's readiness vocabulary is
/// ordinary rules; the planner knows none of these names.
const READINESS: &str = "
    sort Step;
    const lookup, append, inspect: Step;
    sort Element;
    const x: Element;
    input message_flow();
    input message_blue();
    input enable_lookup();
    input enable_append();
    input lookup_blue();
    input append_blue();
    input inspected();
    relation ready(step: Step);
    ready(lookup) :- !message_flow(), enable_lookup();
    ready(append) :- !message_flow(), enable_append();
    relation writer_resolved(step: Step);
    writer_resolved(lookup) :- ready(lookup);
    writer_resolved(lookup) :- !ready(lookup);
    writer_resolved(append) :- ready(append);
    writer_resolved(append) :- !ready(append);
    relation element_settled(element: Element);
    element_settled(x) :- message_flow();
    element_settled(x) :- !message_flow(), writer_resolved(lookup), writer_resolved(append);
    ready(inspect) :- element_settled(x);
    relation x_blue();
    x_blue() :- message_flow(), message_blue();
    x_blue() :- ready(lookup), lookup_blue();
    x_blue() :- ready(append), append_blue();
    relation receipt();
    receipt() :- ready(inspect), inspected();
    // ORDER
    verification v {
        semantics: completion;
        decisions: [];
        assumptions: [];
        obligations: [];
    }";
/// A second, explicit description of the order. Never needed.
const LIBRARY_ORDER: &str = "
    relation reads_whole(step: Step, element: Element);
    reads_whole(inspect, x);
    relation may_write(step: Step, element: Element);
    may_write(lookup, x);
    may_write(append, x);
    relation after_step(reader: Step, writer: Step);
    after_step(R, W) :- reads_whole(R, E), may_write(W, E);";

#[derive(Clone)]
struct Element {
    bits: [bool; 6],
    names: BTreeMap<AtomKey, &'static str>,
    attached: BTreeSet<AtomKey>,
    supplies: BTreeMap<&'static str, AtomKey>,
    supplied: BTreeSet<AtomKey>,
    duplicate_only: bool,
    calls: Vec<&'static str>,
    workspace: bool,
}
impl Element {
    fn applies(&self) -> (bool, bool) {
        let [message, _, left, right, lb, _] = self.bits;
        let lookup = !message && left;
        (
            lookup,
            !message && right && (!self.duplicate_only || (lookup && lb)),
        )
    }
}
impl Runtime for Element {
    fn attached(&self) -> &BTreeSet<AtomKey> {
        &self.attached
    }
    fn supplied(&self) -> &BTreeSet<AtomKey> {
        &self.supplied
    }
    fn call(&mut self, fact: &AtomKey) -> Vec<(AtomKey, bool)> {
        let name = self.names[fact];
        let [message, msg_blue, _, _, lb, rb] = self.bits;
        let (lookup, append) = self.applies();
        let value = match name {
            "lookup" => {
                self.workspace |= lb;
                lb
            }
            "append" => {
                self.workspace |= rb;
                rb
            }
            "inspect" => {
                // Never early: every applicable writer has returned.
                assert!(!lookup || self.calls.contains(&"lookup"));
                assert!(!append || self.calls.contains(&"append"));
                // Never stale: the snapshot is the final element.
                let expected = (message && msg_blue) || (lookup && lb) || (append && rb);
                assert_eq!(self.workspace, expected);
                self.workspace
            }
            _ => unreachable!(),
        };
        self.calls.push(name);
        self.supplies
            .get(name)
            .map(|k| (k.clone(), value))
            .into_iter()
            .collect()
    }
}
/// Requests only the reader's readiness, `ready(inspect)`: the writers'
/// readiness facts are found in the plan by their ground identity.
fn element_control(
    source: &str,
    ready_relation: &str,
    duplicate_only: bool,
    fixed_lookup: bool,
) -> usize {
    let p = loaded(source);
    let names = ["lookup", "append", "inspect"];
    let plan = ready(build(&p, &[ground(&p, ready_relation, &["inspect"])]));
    let fact = |s: &str| key(&p, ready_relation, &[s]);
    let a = accepted(&plan);
    for s in names {
        // Each readiness fact has its own node, citing its source rules.
        assert!(!node(&a.nodes, &fact(s)).sources.is_empty(), "{s}");
    }
    assert!(after(&a.nodes, &fact("inspect"), &fact("lookup")));
    assert!(after(&a.nodes, &fact("inspect"), &fact("append")));
    let supplies: BTreeMap<_, _> = [
        ("lookup", "lookup_blue"),
        ("append", "append_blue"),
        ("inspect", "inspected"),
    ]
    .into_iter()
    .filter(|(_, i)| p.corpus.relations().any(|r| r.name == *i))
    .map(|(s, i)| (s, key(&p, i, &[])))
    .collect();
    let mut count = 0;
    for bits in 0..64u32 {
        let b: [bool; 6] = [1, 2, 4, 8, 16, 32].map(|m| bits & m != 0);
        if fixed_lookup && (b[0] || !b[2]) {
            continue;
        }
        let rt = Element {
            bits: b,
            names: names.iter().map(|s| (fact(s), *s)).collect(),
            attached: names.iter().map(|s| fact(s)).collect(),
            supplied: supplies.values().cloned().collect(),
            supplies: supplies.clone(),
            duplicate_only,
            calls: vec![],
            workspace: b[0] && b[1],
        };
        let (lookup, append) = rt.applies();
        let entry: BTreeMap<_, _> = [
            ("message_flow", b[0]),
            ("message_blue", b[1]),
            ("enable_lookup", b[2]),
            ("enable_append", b[3]),
        ]
        .into_iter()
        .map(|(n, v)| (key(&p, n, &[]), v))
        .filter(|(k, _)| plan.inputs().contains(k))
        .collect();
        for run in runs(&plan, entry, rt) {
            assert!(run.accepted);
            for (s, yes) in names.iter().zip([lookup, append, true]) {
                let n = run.runtime.calls.iter().filter(|c| *c == s).count();
                assert_eq!(n, usize::from(yes), "{s}");
            }
            count += 1;
        }
    }
    count
}

#[test]
fn a_whole_element_reader_follows_every_applicable_writer() {
    let base = READINESS.replace("// ORDER", "");
    let independent = element_control(&base, "ready", false, false);
    // A writer whose code runs only after another emitted blue.
    let duplicate = base
        .replace(
            "ready(append) :- !message_flow(), enable_append();",
            "ready(append) :- !message_flow(), enable_append(), ready(lookup), lookup_blue();",
        )
        .replace("x_blue() :- ready(append), append_blue();", "");
    let duplicate_runs = element_control(&duplicate, "ready", true, false);
    // The same program with the library vocabulary renamed.
    let renamed = duplicate
        .replace("ready", "gate")
        .replace("element_settled", "settled_here")
        .replace("writer_resolved", "passed");
    assert_eq!(
        element_control(&renamed, "gate", true, false),
        duplicate_runs
    );
    // A second, explicit description of the order changes nothing.
    let explicit = READINESS.replace("// ORDER", LIBRARY_ORDER);
    assert_eq!(
        element_control(&explicit, "ready", false, false),
        independent
    );
    eprintln!(
        "element plans: {independent} independent-writer runs, {duplicate_runs} duplicate-member runs"
    );
}

#[test]
fn a_fixed_lookup_still_runs_before_the_whole_reader() {
    // The derived flow and the lookup are fixed by source facts: every value
    // on the way folds, yet the reader runs after both writers, with no
    // explicit ordering relation in the source.
    let fixed = READINESS
        .replace("// ORDER", "")
        .replace("input message_flow();", "relation message_flow();")
        .replace(
            "input enable_lookup();",
            "relation enable_lookup(); enable_lookup();",
        );
    let p = loaded(&fixed);
    let fact = |s: &str| key(&p, "ready", &[s]);
    let plan = ready(build(&p, &[ground(&p, "ready", &["inspect"])]));
    let a = accepted(&plan);
    let Operation::Compute { expression, .. } = &node(&a.nodes, &fact("lookup")).operation else {
        panic!()
    };
    assert_eq!(expression.nodes, [Term::Constant(true)]);
    assert!(after(&a.nodes, &fact("inspect"), &fact("lookup")));
    assert!(after(
        &a.nodes,
        &key(&p, "element_settled", &["x"]),
        &key(&p, "writer_resolved", &["lookup"])
    ));
    element_control(&fixed, "ready", false, true);
}

#[test]
fn a_ground_order_needs_no_acyclic_relation_graph() {
    // `step` reads itself at the relation level; its ground instances form a
    // chain, which is an order, not a loop.
    let p = loaded(
        "sort S; const first, second, third: S;
        input go(); input raw();
        relation step(s: S);
        step(first) :- go();
        step(second) :- step(first), raw();
        step(third) :- step(second);
        step(third) :- !step(second);
        verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(build(&p, &[ground(&p, "step", &["third"])]));
    let nodes = &accepted(&plan).nodes;
    let s = |c: &str| key(&p, "step", &[c]);
    assert!(nodes[&s("second")].inputs.contains(&s("first")));
    // `third` is constant true, and still runs after `second`.
    assert!(nodes[&s("third")].inputs.contains(&s("second")));
    assert!(
        !nodes[&s("first")]
            .inputs
            .iter()
            .any(|k| nodes.contains_key(k))
    );
}

/// `n` independent guarded pairs `x_i :- c_i, !y_i; y_i :- !c_i, !x_i;`:
/// each orders its two facts by its own input, so each is one join, and
/// `both` reads facts two different joins supply.
fn pairs(n: usize) -> String {
    let mut src = String::new();
    for i in 1..=n {
        src += &format!(
            "input c{i}(); relation x{i}(); relation y{i}();
             x{i}() :- c{i}(), !y{i}(); y{i}() :- !c{i}(), !x{i}();\n"
        );
    }
    src + "relation both(); both() :- x1(), !y2();
        verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }"
}
/// Code attached to every named fact; it supplies nothing.
#[derive(Clone)]
struct Attached(BTreeSet<AtomKey>, BTreeSet<AtomKey>);
impl Runtime for Attached {
    fn attached(&self) -> &BTreeSet<AtomKey> {
        &self.0
    }
    fn supplied(&self) -> &BTreeSet<AtomKey> {
        &self.1
    }
    fn call(&mut self, _: &AtomKey) -> Vec<(AtomKey, bool)> {
        vec![]
    }
}

#[test]
fn a_fact_computed_in_only_one_arm_runs_once_when_another_output_reads_it() {
    let p = loaded(
        "input active(); input selected();
         relation helper();
         helper() :- active(), selected();
         helper() :- !active(), helper();
         relation first(); relation second();
         first() :- active(), helper(), !second();
         second() :- !active(), !first();
         relation observed(); observed() :- active(), helper();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(build(
        &p,
        &[ground(&p, "first", &[]), ground(&p, "observed", &[])],
    ));
    let helper = key(&p, "helper", &[]);
    let observed = key(&p, "observed", &[]);
    for active in [true, false] {
        for selected in [true, false] {
            let entry = BTreeMap::from([
                (key(&p, "active", &[]), active),
                (key(&p, "selected", &[]), selected),
            ]);
            let rt = Attached(
                BTreeSet::from([helper.clone(), observed.clone()]),
                BTreeSet::new(),
            );
            for run in runs(&plan, entry, rt) {
                assert!(run.accepted);
                if active {
                    assert_eq!(
                        run.resolved,
                        [(helper.clone(), selected), (observed.clone(), selected)]
                    );
                } else {
                    assert_eq!(run.resolved, [(observed.clone(), false)]);
                }
            }
        }
    }
}

#[test]
fn independent_guarded_pairs_join_once_each() {
    for n in [2, 4, 6, 8, 16] {
        let p = loaded(&pairs(n));
        let mut outputs: Vec<_> = (1..=n).map(|i| ground(&p, &format!("x{i}"), &[])).collect();
        outputs.push(ground(&p, "both", &[]));
        let plan = ready(build(&p, &outputs));
        // One join per pair, no fork: two facts in each arm, and `both`
        // once after them.
        assert_eq!((plan.splits(), plan.joins()), (0, n), "{n}");
        assert_eq!(plan.nodes().len(), 4 * n + 1, "{n}");
        let a = accepted(&plan);
        assert!(matches!(a.next, AcceptedNext::Return));
        let k = |s: String| key(&p, &s, &[]);
        for i in 1..=n {
            let (on, supplied, then, otherwise) = join_of(&a.nodes, &k(format!("x{i}")));
            assert_eq!(on, &k(format!("c{i}")));
            assert_eq!(
                supplied,
                &BTreeSet::from([k(format!("x{i}")), k(format!("y{i}"))])
            );
            let (x, y) = (k(format!("x{i}")), k(format!("y{i}")));
            assert!(after(then, &x, &y) && !after(then, &y, &x));
            assert!(after(otherwise, &y, &x) && !after(otherwise, &x, &y));
        }
        for s in ["x1", "y2"] {
            assert!(after(&a.nodes, &k("both".into()), &k(s.into())), "{s}");
        }
        if n != 4 {
            continue;
        }
        // Every order the plan allows, on every message.
        let names: BTreeSet<AtomKey> = (1..=n)
            .flat_map(|i| [k(format!("x{i}")), k(format!("y{i}"))])
            .chain([k("both".into())])
            .collect();
        let mut schedules = 0;
        for bits in 0..(1 << n) {
            let c = |i: usize| bits & (1 << (i - 1)) != 0;
            let entry = (1..=n).map(|i| (k(format!("c{i}")), c(i))).collect();
            for run in runs(&plan, entry, Attached(names.clone(), BTreeSet::new())) {
                schedules += 1;
                assert!(run.accepted);
                let at = |s: String| run.resolved.iter().position(|(x, _)| *x == k(s.clone()));
                let value = |s: String| {
                    run.resolved
                        .iter()
                        .find(|(x, _)| *x == k(s.clone()))
                        .unwrap()
                        .1
                };
                for i in 1..=n {
                    // Each arm's value and order reach the continuation.
                    assert_eq!(
                        (value(format!("x{i}")), value(format!("y{i}"))),
                        (c(i), !c(i))
                    );
                    let (x, y) = (at(format!("x{i}")), at(format!("y{i}")));
                    assert_eq!(x > y, c(i), "pair {i} at {bits:b}");
                }
                assert_eq!(value("both".into()), c(1) && c(2));
                assert_eq!(run.resolved.len(), 2 * n + 1, "every fact once");
            }
            // The shared runtime runs the shared continuation once.
            let run = plan
                .execute_permitted(
                    &(1..=n).map(|i| (k(format!("c{i}")), c(i))).collect(),
                    denotate_plan::Order::Semantic,
                    usize::MAX,
                )
                .unwrap();
            let both = run.trace.iter().filter(|t| **t == k("both".into())).count();
            assert_eq!(both, 1);
        }
        eprintln!("4 pairs: {schedules} schedules");
    }
}
