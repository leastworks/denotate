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
    /// A declared task's call node is active: run it, returning its results.
    fn task(&mut self, task: &denotate_ir::QualifiedKey) -> Vec<(AtomKey, bool)> {
        panic!("no task {task:?} in this runtime")
    }
    /// A declared task's call node was skipped: its results stay absent.
    fn skipped(&mut self, _results: &BTreeSet<AtomKey>) {}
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
    if let Operation::Call { call, inactive } = &n.operation {
        // Runs where its guard holds; its results exist only once it ran.
        let active = !*inactive && call.when.as_ref().is_none_or(|w| values[w]);
        if active {
            for (k, b) in rt.task(&call.task) {
                values.insert(k, b);
            }
        } else {
            rt.skipped(&call.results);
        }
        resolved.push((n.id.clone(), active));
        return;
    }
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
/// Every run on `entry`: every order of each region's ready nodes, in
/// classification and in the accepted regions. A check, split or terminal
/// needing a value no code supplied yet fails the run.
fn runs<R: Runtime>(plan: &Plan, entry: BTreeMap<AtomKey, bool>, rt: R) -> Vec<Run<R>> {
    let mut out = vec![];
    classify(plan.root(), (entry, rt, vec![]), &mut out);
    out
}
fn classify<R: Runtime>(region: &Region, st: St<R>, out: &mut Vec<Run<R>>) {
    let nodes: Vec<&Node> = region.nodes.values().collect();
    for (values, rt, resolved) in states(&nodes, st) {
        let read = |k: &AtomKey| {
            *values
                .get(k)
                .unwrap_or_else(|| panic!("{k:?} read before any code supplied it"))
        };
        match &region.next {
            Next::Split {
                on,
                then,
                otherwise,
            } => {
                let arm = if read(on) { then } else { otherwise };
                classify(arm, (values, rt, resolved), out);
            }
            Next::Leaf {
                checks,
                terminal,
                accepted,
            } => {
                let pass = checks.iter().all(|c| {
                    evaluate(&c.definition, &values)
                        .unwrap_or_else(|| panic!("check {:?} needed an unsupplied value", c.atom))
                        == c.value
                }) && match terminal {
                    Terminal::Accept => true,
                    Terminal::Reject => false,
                    Terminal::Test(h) => read(h),
                };
                if pass {
                    orders(accepted.as_deref().unwrap(), values, rt, resolved, out);
                } else {
                    out.push(Run {
                        accepted: false,
                        runtime: rt,
                        resolved,
                    });
                }
            }
        }
    }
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

/// Code attached at `applies` supplies `r1`, which H reads: acceptance
/// depends on a value only a call produces.
const ACCEPTANCE: &str = "
    input x(); input g(); input r1();
    relation applies(); applies() :- g();
    relation h(); h() :- x(), applies(), r1();
    verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }";
/// The call at `applies`, answering `r1`.
#[derive(Clone)]
struct Answer {
    attached: BTreeSet<AtomKey>,
    supplied: BTreeSet<AtomKey>,
    r1: AtomKey,
    answer: bool,
    calls: usize,
}
impl Runtime for Answer {
    fn attached(&self) -> &BTreeSet<AtomKey> {
        &self.attached
    }
    fn supplied(&self) -> &BTreeSet<AtomKey> {
        &self.supplied
    }
    fn call(&mut self, _: &AtomKey) -> Vec<(AtomKey, bool)> {
        self.calls += 1;
        vec![(self.r1.clone(), self.answer)]
    }
}

#[test]
fn a_call_result_decides_acceptance_after_its_call() {
    let p = loaded(ACCEPTANCE);
    let plan = ready(build(&p, &[ground(&p, "h", &[])]));
    let k = |s: &str| key(&p, s, &[]);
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
    let mut seen = BTreeSet::new();
    for bits in 0..8 {
        let [x, g, answer] = [0, 1, 2].map(|i| bits & (1 << i) != 0);
        // The checker sees the callback's answer as a free input.
        let observed: RuntimePath = [("x", x), ("g", g), ("r1", answer)]
            .into_iter()
            .map(|(n, v)| (ground(&p, n, &[]), v))
            .collect();
        let accepts = engine
            .planning_context(&observed, &CheckOptions::default())
            .unwrap()
            .outcome
            == PathOutcome::Accept;
        assert_eq!(accepts, x && g && answer);
        // The entry message never carries the callback's answer.
        let entry = BTreeMap::from([(k("x"), x), (k("g"), g)]);
        let rt = Answer {
            attached: BTreeSet::from([k("applies")]),
            supplied: BTreeSet::from([k("r1")]),
            r1: k("r1"),
            answer,
            calls: 0,
        };
        for run in runs(&plan, entry, rt) {
            assert_eq!(run.accepted, accepts, "x={x} g={g} r1={answer}");
            // The call runs where its guard holds, also on a message that
            // then rejects; x false rejects without needing its answer.
            assert_eq!(run.runtime.calls, usize::from(g));
            seen.insert((x, g, answer, run.accepted));
        }
    }
    // The same entry message accepts or rejects by the callback's answer.
    assert!(seen.contains(&(true, true, true, true)) && seen.contains(&(true, true, false, false)));
}

/// A lookup whose answer decides acceptance; code attached at
/// `lookup_ready` supplies `lookup_answer`. `READY` is how the guard holds.
fn lookup(ready: &str) -> String {
    format!(
        "input eligible(); input lookup_answer(); input enabled(); input r();
         relation base(); base();
         relation lookup_ready(); {ready}
         relation accepted(); accepted() :- eligible(), lookup_ready(), lookup_answer();
         relation receipt(); receipt() :- r();
         verification v {{ semantics: completion; hypothesis: accepted; decisions: []; assumptions: []; obligations: []; }}"
    )
}
/// Every legal order on every message, against the checker: the answer is
/// read only after the call at `lookup_ready`, which runs exactly where
/// `lookup_ready` actually holds (`holds(enabled)`, its unique value on the
/// message; never where only a provisional value would let it through).
fn lookup_runs(
    text: &str,
    request: &str,
    holds: impl Fn(bool) -> bool,
) -> BTreeSet<(bool, bool, bool, usize)> {
    let p = loaded(text);
    let plan = ready(build(&p, &[ground(&p, request, &[])]));
    let k = |s: &str| key(&p, s, &[]);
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
    let mut seen = BTreeSet::new();
    for bits in 0..16 {
        let [eligible, answer, enabled, r] = [0, 1, 2, 3].map(|i| bits & (1 << i) != 0);
        let observed: RuntimePath = [
            ("eligible", eligible),
            ("lookup_answer", answer),
            ("enabled", enabled),
            ("r", r),
        ]
        .into_iter()
        .map(|(n, v)| (ground(&p, n, &[]), v))
        .collect();
        let context = engine
            .planning_context(&observed, &CheckOptions::default())
            .unwrap()
            .outcome;
        let accepts = context == PathOutcome::Accept;
        let ready_here = holds(enabled);
        let entry: BTreeMap<AtomKey, bool> =
            [("eligible", eligible), ("enabled", enabled), ("r", r)]
                .into_iter()
                .map(|(n, v)| (k(n), v))
                .filter(|(k, _)| plan.inputs().contains(k))
                .collect();
        let rt = Answer {
            attached: BTreeSet::from([k("lookup_ready")]),
            supplied: BTreeSet::from([k("lookup_answer")]),
            r1: k("lookup_answer"),
            answer,
            calls: 0,
        };
        let at = format!("eligible={eligible} answer={answer} enabled={enabled} r={r}");
        for run in runs(&plan, entry, rt) {
            assert_eq!(run.accepted, accepts, "{at}");
            assert_eq!(run.runtime.calls, usize::from(ready_here), "{at}");
            seen.insert((enabled, answer, run.accepted, run.runtime.calls));
        }
    }
    seen
}

#[test]
fn a_literal_guard_orders_the_answer_it_supplies_before_acceptance() {
    for guard in ["lookup_ready();", "lookup_ready() :- base();"] {
        for request in ["accepted", "receipt"] {
            let text = lookup(guard);
            let p = loaded(&text);
            let plan = ready(build(&p, &[ground(&p, request, &[])]));
            let k = |s: &str| key(&p, s, &[]);
            // Recorded before acceptance even for an unrelated request, and
            // the decision waits for it.
            let nodes = &plan.root().nodes;
            assert!(
                nodes.contains_key(&k("lookup_ready")),
                "{guard} {request}: {plan:?}"
            );
            assert!(
                after(nodes, &k("accepted"), &k("lookup_ready")),
                "{guard} {request}"
            );
            let seen = lookup_runs(&text, request, |_| true);
            // The same message accepts or rejects by the answer.
            assert!(
                seen.iter().any(|s| s.2) && seen.iter().any(|s| !s.2),
                "{seen:?}"
            );
        }
    }
}

#[test]
fn a_provisional_guard_never_calls_on_a_message_it_does_not_hold_on() {
    // `lookup_ready` equals `enabled` on every message, though only H makes
    // it a constant: a disabled message rejects without the call or its
    // answer; on an enabled one the answer decides.
    let text = lookup(
        "lookup_ready() :- enabled(), lookup_ready(); lookup_ready() :- enabled(), !lookup_ready();",
    );
    let seen = lookup_runs(&text, "accepted", |enabled| enabled);
    assert!(
        seen.iter()
            .all(|&(enabled, _, _, calls)| calls == usize::from(enabled)),
        "{seen:?}"
    );
    assert!(seen.contains(&(true, true, true, 1)) && seen.contains(&(true, false, false, 1)));
    assert!(seen.contains(&(false, true, false, 0)));
}

/// k4: Funding's term reads `f`, which only Funding's own block gives
/// (self-support); Auth is the other schema. A review task is guarded by
/// Funding; its result feeds a processing output.
const FUNDING: &str = "
    input mti_200(); input f_carried(); input f_ten(); input review_result();
    relation f_given(); relation f_readable(); relation f_is_ten();
    f_readable() :- f_carried(), f_given();
    f_is_ten() :- f_readable(), f_ten();
    relation funding(); funding() :- mti_200(), f_is_ten();
    relation auth(); auth() :- !mti_200();
    f_given() :- funding();
    relation leaf(); leaf() :- funding(); leaf() :- auth();
    relation review_applies(); review_applies() :- funding();
    relation outcome(); outcome() :- review_applies(), review_result();
    verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }";
/// Watches facts and calls only at `guard`, supplying `answer` for `result`.
#[derive(Clone)]
struct Tracer {
    watched: BTreeSet<AtomKey>,
    supplied: BTreeSet<AtomKey>,
    guard: AtomKey,
    result: AtomKey,
    answer: bool,
    calls: usize,
}
impl Runtime for Tracer {
    fn attached(&self) -> &BTreeSet<AtomKey> {
        &self.watched
    }
    fn supplied(&self) -> &BTreeSet<AtomKey> {
        &self.supplied
    }
    fn call(&mut self, fact: &AtomKey) -> Vec<(AtomKey, bool)> {
        if *fact != self.guard {
            return vec![];
        }
        self.calls += 1;
        vec![(self.result.clone(), self.answer)]
    }
    fn task(&mut self, _: &denotate_ir::QualifiedKey) -> Vec<(AtomKey, bool)> {
        self.calls += 1;
        vec![(self.result.clone(), self.answer)]
    }
    fn skipped(&mut self, results: &BTreeSet<AtomKey>) {
        self.supplied.extend(results.iter().cloned());
    }
}
fn name(k: &AtomKey) -> String {
    denotate_plan::atom_json(k)["relation"]["named"]["name"]
        .as_str()
        .unwrap()
        .to_owned()
}
fn shown(e: &Expression) -> String {
    let reads: Vec<String> = e
        .nodes
        .iter()
        .filter_map(|t| match t {
            Term::Read(k) | Term::If { atom: k, .. } => Some(name(k)),
            _ => None,
        })
        .collect();
    match (&e.nodes[..], reads.is_empty()) {
        ([Term::Constant(v)], _) => format!("constant {v}"),
        _ => format!("reads {reads:?}"),
    }
}
/// The plan on one message's path: the checks (constants assumed under H
/// with their definitions) and how the call site is computed, by region.
fn path_summary(plan: &Plan, entry: &BTreeMap<AtomKey, bool>, guard: &AtomKey) -> String {
    let mut out = vec![];
    let mut region = plan.root();
    let mut taken = vec![];
    fn site(nodes: &BTreeMap<AtomKey, Node>, guard: &AtomKey, label: &str, out: &mut Vec<String>) {
        for n in nodes.values() {
            match &n.operation {
                Operation::Compute { expression, .. } if n.id == *guard => out.push(format!(
                    "call site {} in {label}: {}",
                    name(guard),
                    shown(expression)
                )),
                Operation::Call { call, .. } => out.push(format!(
                    "call node {} in {label}, after {:?}",
                    call.task.name,
                    n.inputs.iter().map(name).collect::<Vec<_>>()
                )),
                Operation::Split {
                    on,
                    when_true,
                    when_false,
                    ..
                } => {
                    for (v, arm) in [(true, when_true), (false, when_false)] {
                        if let Some(arm) = arm {
                            site(
                                &arm.nodes,
                                guard,
                                &format!("{label}, join arm {}={v}", name(on)),
                                out,
                            );
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let accepted = loop {
        site(&region.nodes, guard, "classification", &mut out);
        match &region.next {
            Next::Split {
                on,
                then,
                otherwise,
            } => {
                let Some(&v) = entry.get(on) else {
                    out.push(format!("splits on {}, not an entry value", name(on)));
                    return format!("path {taken:?}; {}", out.join("; "));
                };
                taken.push(format!("{}={v}", name(on)));
                region = if v { then } else { otherwise };
            }
            Next::Leaf {
                checks, accepted, ..
            } => {
                for c in checks {
                    out.push(format!(
                        "assumed {} = {} (check: definition {})",
                        name(&c.atom),
                        c.value,
                        shown(&c.definition)
                    ));
                }
                break accepted.as_deref();
            }
        }
    };
    if let Some(a) = accepted {
        site(&a.nodes, guard, "accepted region", &mut out);
    }
    format!("path {taken:?}; {}", out.join("; "))
}
fn trace(
    text: &str,
    request: &str,
    guard: &str,
    result: &str,
    cases: &[(&str, &[(&str, bool)], bool)],
) {
    let p = loaded(text);
    let plan = ready(build(&p, &[ground(&p, request, &[])]));
    let k = |s: &str| key(&p, s, &[]);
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
    for (label, message, answer) in cases {
        let observed: RuntimePath = message
            .iter()
            .chain([(result, *answer)].iter())
            .map(|(n, v)| (ground(&p, n, &[]), *v))
            .collect();
        let checker = engine
            .planning_context(&observed, &CheckOptions::default())
            .unwrap()
            .outcome;
        let entry: BTreeMap<AtomKey, bool> = message.iter().map(|(n, v)| (k(n), *v)).collect();
        let watched: BTreeSet<AtomKey> = plan
            .nodes()
            .iter()
            .map(|n| n.id.clone())
            .chain([k(guard)])
            .collect();
        let rt = Tracer {
            watched,
            supplied: BTreeSet::from([k(result)]),
            guard: k(guard),
            result: k(result),
            answer: *answer,
            calls: 0,
        };
        let runs = runs(&plan, entry.clone(), rt);
        let calls: BTreeSet<usize> = runs.iter().map(|r| r.runtime.calls).collect();
        let accepted: BTreeSet<bool> = runs.iter().map(|r| r.accepted).collect();
        let first = &runs[0];
        let order: Vec<String> = first
            .resolved
            .iter()
            .map(|(f, v)| format!("{}={v}", name(f)))
            .collect();
        eprintln!(
            "TRACE {label}: {}\n      resolved (first schedule) {order:?}\n      calls {calls:?} over {} schedules; accepted {accepted:?}; checker {checker:?}",
            path_summary(&plan, &entry, &k(guard)),
            runs.len()
        );
    }
}

/// Review probe: prints one trace per case (what the plan assumes, how the
/// call site is computed, the calls over every schedule, the checker).
/// `cargo test -p denotate-ir-text --test completion_recorded
/// funding_and_lookup_traces -- --ignored --nocapture`
#[test]
#[ignore = "prints traces for review; asserts nothing"]
fn funding_and_lookup_traces() {
    let m = |c: bool, f10: bool| -> Vec<(&'static str, bool)> {
        vec![("mti_200", true), ("f_carried", c), ("f_ten", f10)]
    };
    let (a, b) = (m(true, true), m(true, false));
    trace(
        FUNDING,
        "outcome",
        "review_applies",
        "review_result",
        &[
            ("k4 200/10, review answers true", &a, true),
            ("k4 200/10, review answers false", &a, false),
            ("k4 200/7", &b, true),
            (
                "k4 mti 100",
                &[("mti_200", false), ("f_carried", true), ("f_ten", false)],
                true,
            ),
        ],
    );
    // The harder case: Funding classifies only with a positive review, read
    // together with the guard whose call supplies it.
    let needed = FUNDING.replace(
        "leaf() :- funding();",
        "leaf() :- funding(), review_applies(), review_result();",
    );
    assert_ne!(needed, FUNDING);
    trace(
        &needed,
        "outcome",
        "review_applies",
        "review_result",
        &[
            ("k4b 200/10, review answers true", &a, true),
            ("k4b 200/10, review answers false", &a, false),
            ("k4b 200/7", &b, true),
        ],
    );
    let lookup_text = lookup(
        "lookup_ready() :- enabled(), lookup_ready(); lookup_ready() :- enabled(), !lookup_ready();",
    );
    let msg = |enabled: bool| -> Vec<(&'static str, bool)> {
        vec![("eligible", true), ("enabled", enabled), ("r", false)]
    };
    let (on, off) = (msg(true), msg(false));
    trace(
        &lookup_text,
        "accepted",
        "lookup_ready",
        "lookup_answer",
        &[
            ("lookup enabled, answer true", &on, true),
            ("lookup enabled, answer false", &on, false),
            ("lookup disabled", &off, true),
            (
                "lookup enabled, not eligible",
                &[("eligible", false), ("enabled", true), ("r", false)],
                true,
            ),
        ],
    );
}

/// One scoped-H control: the program, the guard where code calls the task,
/// the task's result, the relations the selected scope lists, and per message
/// the calls expected (where the guard really holds) and the answer.
struct Scoped {
    name: &'static str,
    text: String,
    request: &'static str,
    guard: &'static str,
    result: &'static str,
    listed: &'static [&'static str],
    /// (label, inputs, callback answer, call expected)
    cases: Vec<(&'static str, Vec<(&'static str, bool)>, bool, bool)>,
}
/// Every legal schedule of one case: the set of call counts and of verdicts,
/// or the panic of an early read.
fn scoped_case(
    p: &LoadedProgram,
    plan: &Plan,
    c: &Scoped,
    inputs: &[(&'static str, bool)],
    answer: bool,
) -> std::result::Result<(BTreeSet<usize>, BTreeSet<bool>, usize), String> {
    let k = |s: &str| key(p, s, &[]);
    let entry: BTreeMap<AtomKey, bool> = inputs.iter().map(|(n, v)| (k(n), *v)).collect();
    let rt = Tracer {
        watched: plan.nodes().iter().map(|n| n.id.clone()).collect(),
        // A declared result is ready once its call ran, or absent once the
        // call was skipped.
        supplied: BTreeSet::new(),
        // The call is the declared task's node, not code attached to a fact.
        guard: k(c.result),
        result: k(c.result),
        answer,
        calls: 0,
    };
    let run = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| runs(plan, entry, rt)))
        .map_err(|e| {
            e.downcast_ref::<String>()
                .cloned()
                .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_default()
        })?;
    Ok((
        run.iter().map(|r| r.runtime.calls).collect(),
        run.iter().map(|r| r.accepted).collect(),
        run.len(),
    ))
}
fn scoped_controls() -> Vec<Scoped> {
    let k4b_direct = FUNDING.replace(
        "leaf() :- funding();",
        "leaf() :- funding(), review_applies(), review_result();",
    );
    let k4b_indirect = k4b_direct.replace(
        "review_applies() :- funding();",
        "review_applies() :- f_readable();",
    );
    // A third schema on mti 200 that does not admit f, disjoint from
    // Funding (the DSL rejects overlapping siblings).
    let third = k4b_direct
        .replace(
            "relation leaf();",
            "input g(); relation third(); third() :- mti_200(), g(); relation leaf(); leaf() :- third();",
        )
        .replace("funding() :- mti_200(), f_is_ten();", "funding() :- mti_200(), !g(), f_is_ten();");
    let m = |mti: bool, carried: bool, ten: bool| {
        vec![("mti_200", mti), ("f_carried", carried), ("f_ten", ten)]
    };
    let k4_cases = |post: bool| {
        vec![
            ("mti 100", m(false, true, true), true, false),
            ("200 unmatched", m(true, false, false), true, false),
            ("200/7", m(true, true, false), true, false),
            ("200/10 answer T", m(true, true, true), true, true),
            ("200/10 answer F", m(true, true, true), false, true),
        ]
        .into_iter()
        .map(move |(l, i, a, e)| (l, i, a, e && (post || true)))
        .collect::<Vec<_>>()
    };
    let mut third_cases = k4_cases(false);
    for (_, i, _, _) in &mut third_cases {
        i.push(("g", false));
    }
    third_cases.push((
        "200/10 third",
        vec![
            ("mti_200", true),
            ("f_carried", true),
            ("f_ten", true),
            ("g", true),
        ],
        true,
        false,
    ));
    third_cases.push((
        "200 third",
        vec![
            ("mti_200", true),
            ("f_carried", false),
            ("f_ten", false),
            ("g", true),
        ],
        true,
        false,
    ));
    let two = "
        input ten(); input review_result();
        relation first(); relation second();
        first() :- second(); second() :- first(), ten();
        relation review_applies(); review_applies() :- first();
        relation leaf(); leaf() :- first(), review_applies(), review_result();
        verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }";
    let negation = "
        input x(); input y(); input z(); input review_result();
        relation p(); p() :- p(), x(); p() :- z();
        relation review_applies(); review_applies() :- !p(), y();
        relation leaf(); leaf() :- !p(), review_applies(), review_result();
        verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }";
    let mut negation_cases = vec![];
    for bits in 0..16 {
        let [x, y, z, a] = [0, 1, 2, 3].map(|i| bits & (1 << i) != 0);
        negation_cases.push(("x y z", vec![("x", x), ("y", y), ("z", z)], a, !z && y));
    }
    let lookup_text = lookup(
        "lookup_ready() :- enabled(), lookup_ready(); lookup_ready() :- enabled(), !lookup_ready();",
    );
    let mut lookup_cases = vec![];
    for (l, eligible, enabled) in [
        ("enabled", true, true),
        ("disabled", true, false),
        ("enabled, not eligible", false, true),
    ] {
        for a in [true, false] {
            lookup_cases.push((
                l,
                vec![("eligible", eligible), ("enabled", enabled), ("r", false)],
                a,
                // Before acceptance only where the decision needs the answer.
                enabled && eligible,
            ));
        }
    }
    vec![
        Scoped {
            name: "k4 (review after acceptance)",
            text: FUNDING.to_owned(),
            request: "outcome",
            guard: "review_applies",
            result: "review_result",
            listed: &["f_given"],
            cases: k4_cases(true),
        },
        Scoped {
            name: "k4b direct",
            text: k4b_direct,
            request: "outcome",
            guard: "review_applies",
            result: "review_result",
            listed: &["f_given"],
            cases: k4_cases(false),
        },
        Scoped {
            name: "k4b indirect",
            text: k4b_indirect,
            request: "outcome",
            guard: "review_applies",
            result: "review_result",
            listed: &["f_given"],
            cases: k4_cases(false),
        },
        Scoped {
            name: "third 200 schema",
            text: third,
            request: "outcome",
            guard: "review_applies",
            result: "review_result",
            listed: &["f_given"],
            cases: third_cases,
        },
        Scoped {
            name: "two admissions",
            text: two.to_owned(),
            request: "leaf",
            guard: "review_applies",
            result: "review_result",
            listed: &["first", "second"],
            cases: [false, true]
                .into_iter()
                .flat_map(|ten| [true, false].map(move |a| ("ten", vec![("ten", ten)], a, ten)))
                .collect(),
        },
        Scoped {
            name: "provisional false under negation",
            text: negation.to_owned(),
            request: "leaf",
            guard: "review_applies",
            result: "review_result",
            listed: &["p"],
            cases: negation_cases,
        },
        Scoped {
            name: "admission excluded by a downstream equation",
            text: "
                input eligible(); input review_result();
                relation admission(); admission() :- admission();
                relation review_applies(); review_applies() :- admission();
                relation conflict(); conflict() :- admission(), !eligible(), !conflict();
                relation leaf(); leaf() :- admission(), review_applies(), review_result(), !conflict();
                verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }
            ".to_owned(),
            request: "leaf",
            guard: "review_applies",
            result: "review_result",
            listed: &["admission"],
            // With eligible=false, admission=true would require conflict = !conflict.
            // The only reading has admission=false for either callback answer.
            cases: [false, true]
                .into_iter()
                .flat_map(|eligible| {
                    [false, true].map(move |answer| {
                        ("eligibility", vec![("eligible", eligible)], answer, eligible)
                    })
                })
                .collect(),
        },
        Scoped {
            name: "lookup",
            text: lookup_text,
            request: "accepted",
            guard: "lookup_ready",
            result: "lookup_answer",
            listed: &[],
            cases: lookup_cases,
        },
    ]
}

#[test]
fn a_scoped_hypothesis_explores_and_never_concludes() {
    let mut failures = vec![];
    for c in scoped_controls() {
        let p = loaded(&c.text);
        let k = |s: &str| key(&p, s, &[]);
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
        let listed: BTreeSet<_> = c.listed.iter().map(|r| k(r).relation).collect();
        for (scope_name, scope) in [
            ("omitted", None),
            ("empty", Some(BTreeSet::new())),
            ("selected", Some(listed.clone())),
        ] {
            let options = Options {
                hypothesis_settles: scope,
                ..Options::default()
            };
            // The task's answer is its declared result: never read or split
            // on before its call.
            let review = denotate_plan::Task {
                key: denotate_ir::QualifiedKey::new("", "task"),
                when: Some(ground(&p, c.guard, &[])),
                arguments: vec![],
                results: vec![ground(&p, c.result, &[])],
                sources: BTreeSet::new(),
            };
            let built = Planner::prepare(
                &p.corpus,
                &p.domains,
                &p.keys,
                p.corpus.verifications().next().unwrap().id,
                &Limits::default(),
                Default::default(),
            )
            .unwrap()
            .build_with_tasks(
                &[Output {
                    atom: ground(&p, c.request, &[]),
                    priority: 0,
                }],
                &[review],
                &options,
            )
            .unwrap();
            let Build::Ready(plan) = built else {
                eprintln!(
                    "SCOPED {} [{scope_name}]: no plan: {:.3000}",
                    c.name,
                    format!("{built:?}")
                );
                if scope_name == "selected" {
                    failures.push(format!("{} [selected]: no plan", c.name));
                }
                continue;
            };
            let assumed: Vec<String> = plan
                .assumed_before_acceptance()
                .iter()
                .filter(|(_, a)| !a.is_empty())
                .map(|(path, a)| {
                    format!(
                        "{:?} -> {:?}",
                        path.iter()
                            .map(|(k, v)| format!("{}={v}", name(k)))
                            .collect::<Vec<_>>(),
                        a.iter()
                            .map(|(k, v)| format!("{}={v}", name(k)))
                            .collect::<Vec<_>>()
                    )
                })
                .collect();
            eprintln!(
                "SCOPED {} [{scope_name}]: {} nodes, {} splits; assumed {assumed:?}",
                c.name,
                plan.nodes().len(),
                plan.splits()
            );
            for (label, inputs, answer, expected) in &c.cases {
                let observed: RuntimePath = inputs
                    .iter()
                    .chain([(c.result, *answer)].iter())
                    .map(|(n, v)| (ground(&p, n, &[]), *v))
                    .collect();
                let accepts = engine
                    .planning_context(&observed, &CheckOptions::default())
                    .unwrap()
                    .outcome
                    == PathOutcome::Accept;
                let entry: BTreeMap<_, _> = inputs.iter().map(|(n, v)| (k(n), *v)).collect();
                let line = match scoped_case(&p, &plan, &c, inputs, *answer) {
                    Ok((calls, verdicts, schedules)) => {
                        let ok = calls == BTreeSet::from([usize::from(*expected)])
                            && verdicts == BTreeSet::from([accepts]);
                        if !ok && scope_name == "selected" {
                            failures.push(format!("{} {label} {inputs:?} answer {answer}: calls {calls:?} verdicts {verdicts:?}, expected call {expected} accept {accepts}", c.name));
                        }
                        format!(
                            "calls {calls:?} (expected {}), accepted {verdicts:?} (checker {accepts}), {schedules} schedules{}",
                            usize::from(*expected),
                            if ok { "" } else { "  <-- WRONG" }
                        )
                    }
                    Err(e) => {
                        if scope_name == "selected" {
                            failures.push(format!("{} {label}: {e}", c.name));
                        }
                        format!("early read: {e}")
                    }
                };
                eprintln!(
                    "    {label} {:?} answer {answer}: {line}\n      {}",
                    inputs
                        .iter()
                        .map(|(n, v)| format!("{n}={v}"))
                        .collect::<Vec<_>>(),
                    path_summary(&plan, &entry, &k(c.guard))
                );
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

/// Independent enumeration for the joint-compatibility query: every input
/// assignment extending `pins`, and for each, whether some assignment of the
/// derived atoms satisfies every completion equation and `literals`.
/// Returns the input assignments with no such interpretation.
fn uncovered(
    engine: &Engine,
    pins: &[(GroundAtom, bool)],
    literals: &[(GroundAtom, bool)],
) -> Vec<BTreeMap<GroundAtom, bool>> {
    let g = engine.original_program();
    let inputs: Vec<GroundAtom> = g.input_atoms().cloned().collect();
    let derived: Vec<GroundAtom> = g.atoms().filter(|a| !inputs.contains(a)).cloned().collect();
    let rules: Vec<_> = g.rules().collect();
    let mut out = vec![];
    for bits in 0..(1u32 << inputs.len()) {
        let world: BTreeMap<GroundAtom, bool> = inputs
            .iter()
            .enumerate()
            .map(|(i, a)| (a.clone(), bits & (1 << i) != 0))
            .collect();
        if pins.iter().any(|(a, v)| world[a] != *v) {
            continue;
        }
        let covered = (0..(1u32 << derived.len())).any(|d| {
            let mut v = world.clone();
            for (i, a) in derived.iter().enumerate() {
                v.insert(a.clone(), d & (1 << i) != 0);
            }
            let holds = |x: &GroundAtom| v[x];
            derived.iter().all(|a| {
                let body = rules.iter().filter(|r| r.head.atom == *a).any(|r| {
                    r.body.iter().all(|l| {
                        holds(&l.term.atom)
                            == matches!(l.polarity, denotate_check::Polarity::Positive)
                    })
                });
                body == holds(a)
            }) && literals.iter().all(|(a, b)| v[a] == *b)
        });
        if !covered {
            out.push(world);
        }
    }
    out
}

#[test]
fn joint_compatibility_agrees_with_enumeration() {
    let program = |body: &str| {
        format!(
            "{body} verification v {{ semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }}"
        )
    };
    let cases: Vec<(&str, String, Vec<(&str, bool)>, Vec<(&str, bool)>)> = vec![
        // An empty conjunction is ordinary classification totality.
        (
            "odd loop, empty",
            program("input bad(); relation x(); x() :- !x(), bad(); relation h(); h() :- x();"),
            vec![],
            vec![],
        ),
        // An acyclic definition queried against a value it can contradict.
        (
            "acyclic admission true",
            program(
                "input eligible(); relation admission(); admission() :- eligible(); relation h(); h() :- admission();",
            ),
            vec![],
            vec![("admission", true)],
        ),
        (
            "acyclic admission false",
            program(
                "input eligible(); relation admission(); admission() :- eligible(); relation h(); h() :- admission();",
            ),
            vec![],
            vec![("admission", false)],
        ),
        (
            "acyclic admission true, eligible pinned",
            program(
                "input eligible(); relation admission(); admission() :- eligible(); relation h(); h() :- admission();",
            ),
            vec![("eligible", true)],
            vec![("admission", true)],
        ),
    ];
    let two = program(
        "input eligible(); relation a1(); a1() :- a1(); relation a2(); a2() :- a2();
         relation c(); c() :- a1(), a2(), !eligible(), !c();
         relation h(); h() :- a1(), a2(), !c();",
    );
    let negative = program(
        "input x(); input z(); relation p(); p() :- p(), x(); p() :- z(); relation h(); h() :- !p();",
    );
    let mut cases = cases;
    // H itself can be an input. Without H both of its values are permitted,
    // and the classification equations need no producer to support either.
    for value in [false, true] {
        cases.push((
            "free input literal",
            program("input h();"),
            vec![],
            vec![("h", value)],
        ));
    }
    // Each admission alone is possible; together they exclude eligible=false.
    cases.push((
        "first admission alone",
        two.clone(),
        vec![],
        vec![("a1", true)],
    ));
    cases.push((
        "second admission alone",
        two.clone(),
        vec![],
        vec![("a2", true)],
    ));
    cases.push((
        "both admissions",
        two.clone(),
        vec![],
        vec![("a1", true), ("a2", true)],
    ));
    cases.push((
        "negative literal",
        negative.clone(),
        vec![],
        vec![("p", false)],
    ));
    cases.push((
        "negative literal, z pinned false",
        negative.clone(),
        vec![("z", false)],
        vec![("p", false)],
    ));
    let mut seen = BTreeSet::new();
    for (label, text, pins, literals) in &cases {
        let p = loaded(text);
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
        let pins: Vec<(GroundAtom, bool)> =
            pins.iter().map(|(n, v)| (ground(&p, n, &[]), *v)).collect();
        let literals: Vec<(GroundAtom, bool)> = literals
            .iter()
            .map(|(n, v)| (ground(&p, n, &[]), *v))
            .collect();
        let expected = uncovered(&engine, &pins, &literals);
        let path: RuntimePath = pins.iter().cloned().collect();
        let answer = engine
            .planning_classification_compatible(&path, &literals, &CheckOptions::default())
            .unwrap();
        match answer {
            Search::None => assert!(
                expected.is_empty(),
                "{label}: proved, but {expected:?} have none"
            ),
            Search::Exists(world) => {
                assert!(
                    !expected.is_empty(),
                    "{label}: a world, but every message is covered"
                );
                // The world is an actual uncovered message.
                let inputs: BTreeMap<GroundAtom, bool> = engine
                    .original_program()
                    .input_atoms()
                    .map(|a| (a.clone(), world.present.contains(a)))
                    .collect();
                assert!(expected.contains(&inputs), "{label}: {inputs:?} is covered");
            }
            other => panic!("{label}: {other:?}"),
        }
        if literals.is_empty() {
            // Agrees with ordinary classification totality.
            let total = engine
                .planning_classification_total(&path, &CheckOptions::default())
                .unwrap();
            assert_eq!(
                matches!(total, Search::None),
                expected.is_empty(),
                "{label}"
            );
        }
        seen.insert((*label, expected.is_empty()));
    }
    // Both outcomes occur, and both admissions together fail where each alone holds.
    assert!(
        seen.contains(&("first admission alone", true))
            && seen.contains(&("both admissions", false))
    );
    assert!(
        seen.contains(&("negative literal", false))
            && seen.contains(&("negative literal, z pinned false", true))
    );
    // A cutoff gives no certificate.
    let p = loaded(&two);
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
    let literals = vec![(ground(&p, "a1", &[]), true), (ground(&p, "a2", &[]), true)];
    let cut = engine
        .planning_classification_compatible(
            &RuntimePath::new(),
            &literals,
            &CheckOptions {
                max_worlds: 0,
                ..CheckOptions::default()
            },
        )
        .unwrap();
    assert!(matches!(cut, Search::Inconclusive(_)), "{cut:?}");
}

#[test]
fn compatibility_distinguishes_out_of_scope_from_known_false() {
    let p = loaded(
        "relation outside(); outside(); relation h();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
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
    for value in [false, true] {
        let result = engine.planning_classification_compatible(
            &RuntimePath::new(),
            &[(ground(&p, "outside", &[]), value)],
            &CheckOptions::default(),
        );
        assert!(
            matches!(result, Err(denotate_check::CheckError::InvalidRequest(_))),
            "{result:?}"
        );
    }
    // The hypothesis itself belongs to the cone even when it has no producers.
    for value in [false, true] {
        let answer = engine
            .planning_classification_compatible(
                &RuntimePath::new(),
                &[(ground(&p, "h", &[]), value)],
                &CheckOptions::default(),
            )
            .unwrap();
        assert!(
            matches!(
                (value, &answer),
                (false, Search::None) | (true, Search::Exists(_))
            ),
            "{answer:?}"
        );
    }
}

#[test]
fn a_compatibility_counterexample_respects_the_split_depth() {
    let p = loaded(
        "input eligible(); relation admission(); admission() :- admission();
         relation conflict(); conflict() :- admission(), !eligible(), !conflict();
         relation h(); h() :- admission(), !conflict();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let mut options = Options {
        max_split_depth: 0,
        hypothesis_settles: Some(BTreeSet::from([key(&p, "admission", &[]).relation])),
        ..Options::default()
    };
    let output = [ground(&p, "h", &[])];
    let capped = build_with(&p, &output, &options);
    let Build::Problem(problem) = capped else {
        panic!("a split is required: {capped:?}");
    };
    assert!(
        matches!(
            *problem,
            denotate_plan::completion::Problem::Unresolved { .. }
        ),
        "{problem:?}"
    );
    options.max_split_depth = 1;
    let allowed = ready(build_with(&p, &output, &options));
    assert!(
        matches!(&allowed.root().next, Next::Split { on, .. } if *on == key(&p, "eligible", &[]))
    );
    options.meaning.max_worlds = 0;
    assert!(matches!(
        build_with(&p, &output, &options),
        Build::Problem(_)
    ));
}
