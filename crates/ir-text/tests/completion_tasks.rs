//! Completion plans that call tasks: results are inputs of the relational model
//! but the executable plan reads them only after their call publishes them.
use denotate_check::{AtomKey, GroundAtom, Limits};
use denotate_ir::QualifiedKey;
use denotate_ir_text::*;
use denotate_plan::{
    Invocation, Options, Order, Output, Task,
    completion::{Build, Outcome, Plan, Planner, Problem},
};
use std::collections::{BTreeMap, BTreeSet};

fn loaded(text: &str) -> LoadedProgram {
    let s = SourceFile::new("file:///completion-tasks.den", 1, text);
    load(&ProgramMembership::single("tasks", [s.uri.clone()]), &[s]).unwrap()
}
fn atom(p: &LoadedProgram, name: &str) -> GroundAtom {
    GroundAtom::new(
        p.corpus.relations().find(|r| r.name == name).unwrap().id,
        [],
    )
}
fn key(p: &LoadedProgram, name: &str) -> AtomKey {
    AtomKey::from_atom(&p.keys, &atom(p, name)).unwrap()
}
fn task(p: &LoadedProgram, name: &str, when: &str, arguments: &[&str], results: &[&str]) -> Task {
    Task {
        key: QualifiedKey::new("", name),
        when: Some(atom(p, when)),
        arguments: arguments.iter().map(|a| atom(p, a)).collect(),
        results: results.iter().map(|a| atom(p, a)).collect(),
        sources: BTreeSet::new(),
    }
}
fn build(p: &LoadedProgram, outputs: &[&str], tasks: &[Task]) -> Build {
    Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build_with_tasks(
        &outputs
            .iter()
            .map(|n| Output {
                atom: atom(p, n),
                priority: 0,
            })
            .collect::<Vec<_>>(),
        tasks,
        &Options::default(),
    )
    .unwrap()
}
fn ready(b: Build) -> Plan {
    match b {
        Build::Ready(p) => p,
        other => panic!("{other:?}"),
    }
}
/// Brute force over a nullary program and one full observation (entry inputs
/// and task results alike): whether a classification interpretation with H
/// exists (always, without H), and each output's values over interpretations
/// of its cone and C(H) with H.
fn semantic(
    p: &LoadedProgram,
    observation: &BTreeMap<String, bool>,
    outputs: &[&str],
    hypothesis: Option<&str>,
) -> (bool, BTreeMap<String, BTreeSet<bool>>) {
    let id = |n: &str| p.corpus.relations().find(|r| r.name == n).unwrap().id;
    let closure = |roots: &[&str]| {
        let mut scope: BTreeSet<_> = roots.iter().map(|n| id(n)).collect();
        loop {
            let mut next = scope.clone();
            for r in p
                .corpus
                .rules()
                .filter(|r| scope.contains(&r.head.relation()))
            {
                next.extend(r.body.iter().map(|l| l.atom().relation()));
            }
            if next == scope {
                return scope;
            }
            scope = next;
        }
    };
    let class = closure(&hypothesis.into_iter().collect::<Vec<_>>());
    let mut cones = class.clone();
    for o in outputs {
        cones.extend(closure(&[o]));
    }
    // Only the derived atoms of the scopes vary.
    let derived: Vec<denotate_ir::RelationId> = cones
        .iter()
        .copied()
        .filter(|r| !observation.keys().any(|n| id(n) == *r))
        .collect();
    let mut accepts = false;
    let mut values_of: BTreeMap<String, BTreeSet<bool>> = outputs
        .iter()
        .map(|o| (o.to_string(), BTreeSet::new()))
        .collect();
    for d in 0..1usize << derived.len() {
        let mut values: BTreeMap<_, bool> = observation.iter().map(|(n, v)| (id(n), *v)).collect();
        for (i, r) in derived.iter().enumerate() {
            values.insert(*r, d & (1 << i) != 0);
        }
        if hypothesis.is_some_and(|h| !values[&id(h)]) {
            continue;
        }
        let holds = |r: denotate_ir::RelationId| {
            values[&r]
                == p.corpus
                    .rules()
                    .filter(|x| x.head.relation() == r)
                    .any(|x| {
                        x.body.iter().all(|l| {
                            values[&l.atom().relation()]
                                == matches!(l, denotate_ir::Literal::Positive(_))
                        })
                    })
        };
        let derived_in = |scope: &BTreeSet<denotate_ir::RelationId>| {
            scope
                .iter()
                .filter(|r| derived.contains(r))
                .all(|r| holds(*r))
        };
        if !derived_in(&class) {
            continue;
        }
        accepts = true;
        for o in outputs {
            let mut scope = closure(&[o]);
            scope.extend(class.iter().copied());
            if derived_in(&scope) {
                values_of.get_mut(*o).unwrap().insert(values[&id(o)]);
            }
        }
    }
    (accepts, values_of)
}
/// A tiny executable control: the names of its entry inputs, task results and
/// outputs, its hypothesis, and W on full observations.
struct Control<'a> {
    p: &'a LoadedProgram,
    entry: &'a [&'a str],
    results: &'a [&'a str],
    outputs: &'a [&'a str],
    hypothesis: Option<&'a str>,
    permitted: &'a dyn Fn(&BTreeMap<String, bool>) -> bool,
}
type Callback<'a> = &'a dyn Fn(&Invocation) -> std::result::Result<BTreeMap<AtomKey, bool>, String>;
struct Run {
    world: BTreeMap<String, bool>,
    order: Order,
    execution: denotate_plan::completion::Execution,
}
impl Run {
    fn invoked(&self, task: &str) -> bool {
        self.execution
            .tasks
            .iter()
            .any(|e| e.invoked && e.task.name.as_ref() == task)
    }
    /// The trace position of a node (a call is keyed by its smallest result).
    fn at(&self, p: &LoadedProgram, id: &str) -> Option<usize> {
        self.execution.trace.iter().position(|k| *k == key(p, id))
    }
}
/// Run the plan on every entry input in both ready-node orders and check, for
/// each run: at most one event per task; an invoked call publishes all its
/// results and a skipped one writes nothing; every node runs after its inputs
/// settle (published, or absent after a skipped writer); and every permitted
/// completion of the entry inputs and returned results gives the runtime
/// classification and outputs, with at least one completion.
fn agree(c: &Control, plan: &Plan, callback: Callback) -> Vec<Run> {
    let p = c.p;
    let mut runs = vec![];
    for bits in 0..1usize << c.entry.len() {
        let world: BTreeMap<String, bool> = c
            .entry
            .iter()
            .enumerate()
            .map(|(i, n)| (n.to_string(), bits & (1 << i) != 0))
            .collect();
        let entry: BTreeMap<AtomKey, bool> = world.iter().map(|(n, v)| (key(p, n), *v)).collect();
        for order in [Order::Semantic, Order::ReverseSemantic] {
            let run = plan
                .execute_with_tasks(&entry, order, 100_000, &mut |i| callback(i))
                .unwrap_or_else(|e| panic!("{world:?} {order:?}: {e:?}\n{}", outline(plan)));
            let at = format!("{world:?} {order:?}: {run:?}\n{}", outline(plan));
            let called: BTreeSet<&str> = run.tasks.iter().map(|e| e.task.name.as_ref()).collect();
            assert_eq!(called.len(), run.tasks.len(), "{at}");
            assert_settled_before_use(plan, &run, &entry, &at);
            let accepted = matches!(run.outcome, Outcome::Accepted { .. });
            let returned: BTreeMap<String, bool> = run
                .tasks
                .iter()
                .flat_map(|e| e.results.iter())
                .map(|(k, v)| {
                    let name = c.results.iter().find(|n| key(p, n) == *k).unwrap();
                    (name.to_string(), *v)
                })
                .collect();
            let free: Vec<&str> = c
                .results
                .iter()
                .copied()
                .filter(|n| !returned.contains_key(*n))
                .collect();
            let mut permitted = 0;
            for f in 0..1usize << free.len() {
                let mut observation = world.clone();
                observation.extend(returned.clone());
                for (i, n) in free.iter().enumerate() {
                    observation.insert(n.to_string(), f & (1 << i) != 0);
                }
                if !(c.permitted)(&observation) {
                    continue;
                }
                permitted += 1;
                let (accepts, values) = semantic(p, &observation, c.outputs, c.hypothesis);
                assert_eq!(accepts, accepted, "{at} at {observation:?}");
                if let Outcome::Accepted { outputs } = &run.outcome {
                    for o in c.outputs {
                        assert_eq!(
                            values[*o],
                            BTreeSet::from([outputs[&key(p, o)]]),
                            "{at} at {observation:?}: {o}"
                        );
                    }
                }
            }
            assert!(permitted > 0, "{at}: no permitted completion");
            runs.push(Run {
                world: world.clone(),
                order,
                execution: run,
            });
        }
    }
    runs
}
/// The plan's regions and nodes, one line each, for assertions and failure
/// messages: `x = <expr>`, `call t(args) if g`, `split x`, terminals.
fn outline(plan: &Plan) -> String {
    use denotate_plan::completion::{AcceptedNext, Next, Terminal};
    use denotate_plan::{Node, Operation, Term};
    fn name(k: &AtomKey) -> String {
        match &k.relation {
            denotate_ir::RelationKey::Named(q) => q.name.to_string(),
            other => format!("{other:?}"),
        }
    }
    fn term(e: &denotate_plan::Expression, n: usize) -> String {
        match &e.nodes[n] {
            Term::Constant(v) => v.to_string(),
            Term::Read(k) => name(k),
            Term::Not(c) => format!("!{}", term(e, *c)),
            Term::And(xs) if xs.len() == 1 => term(e, xs[0]),
            Term::Or(xs) if xs.len() == 1 => term(e, xs[0]),
            Term::And(xs) | Term::Or(xs) if xs.is_empty() => {
                matches!(e.nodes[n], Term::And(_)).to_string()
            }
            Term::And(xs) => format!(
                "({})",
                xs.iter()
                    .map(|c| term(e, *c))
                    .collect::<Vec<_>>()
                    .join(" & ")
            ),
            Term::Or(xs) => format!(
                "({})",
                xs.iter()
                    .map(|c| term(e, *c))
                    .collect::<Vec<_>>()
                    .join(" | ")
            ),
            Term::If {
                atom,
                when_true,
                when_false,
            } => format!(
                "if {} {{{}}} else {{{}}}",
                name(atom),
                term(e, *when_true),
                term(e, *when_false)
            ),
        }
    }
    fn nodes<'a>(ns: impl Iterator<Item = &'a Node>, depth: usize, out: &mut String) {
        for n in ns {
            let line = match &n.operation {
                Operation::Call { call, .. } => format!(
                    "call {}({}){}",
                    call.task.name,
                    call.arguments
                        .iter()
                        .map(name)
                        .collect::<Vec<_>>()
                        .join(", "),
                    call.when
                        .as_ref()
                        .map(|w| format!(" if {}", name(w)))
                        .unwrap_or_default()
                ),
                Operation::Compute { output, expression } => {
                    format!("{} = {}", name(output), term(expression, expression.root))
                }
                other => format!("{other:?}"),
            };
            out.push_str(&format!("{}{line}\n", "  ".repeat(depth)));
        }
    }
    fn accepted(a: &denotate_plan::completion::Accepted, depth: usize, out: &mut String) {
        nodes(a.nodes.values(), depth, out);
        let pad = "  ".repeat(depth);
        match &a.next {
            AcceptedNext::Return => out.push_str(&format!("{pad}return\n")),
            AcceptedNext::Unreachable => out.push_str(&format!("{pad}unreachable\n")),
            AcceptedNext::Split {
                on,
                then,
                otherwise,
            } => {
                out.push_str(&format!("{pad}split {} true:\n", name(on)));
                accepted(then, depth + 1, out);
                out.push_str(&format!("{pad}split {} false:\n", name(on)));
                accepted(otherwise, depth + 1, out);
            }
        }
    }
    fn region(r: &denotate_plan::completion::Region, depth: usize, out: &mut String) {
        nodes(r.nodes.values(), depth, out);
        let pad = "  ".repeat(depth);
        match &r.next {
            Next::Split {
                on,
                then,
                otherwise,
            } => {
                out.push_str(&format!("{pad}split {} true:\n", name(on)));
                region(then, depth + 1, out);
                out.push_str(&format!("{pad}split {} false:\n", name(on)));
                region(otherwise, depth + 1, out);
            }
            Next::Leaf {
                checks,
                terminal,
                accepted: a,
            } => {
                for c in checks {
                    out.push_str(&format!(
                        "{pad}check {} == {} by {}\n",
                        name(&c.atom),
                        c.value,
                        term(&c.definition, c.definition.root)
                    ));
                }
                let t = match terminal {
                    Terminal::Accept => "accept".to_string(),
                    Terminal::Reject => "reject".to_string(),
                    Terminal::Test(h) => format!("accept if {}", name(h)),
                };
                out.push_str(&format!("{pad}{t}\n"));
                if let Some(a) = a {
                    accepted(a, depth + 1, out);
                }
            }
        }
    }
    let mut out = String::new();
    region(plan.root(), 0, &mut out);
    out
}
/// Every node in the trace runs after its inputs settle: entry inputs, values
/// published earlier, or results of a call already resolved as skipped. A
/// call publishes all its results at once; a skipped call publishes none.
fn assert_settled_before_use(
    plan: &Plan,
    run: &denotate_plan::completion::Execution,
    entry: &BTreeMap<AtomKey, bool>,
    at: &str,
) {
    // An atom may be computed in several regions; its node on this run is one
    // of them.
    let mut nodes: BTreeMap<&AtomKey, Vec<&denotate_plan::Node>> = BTreeMap::new();
    for n in plan.nodes() {
        nodes.entry(&n.id).or_default().push(n);
    }
    let mut events = run.tasks.iter();
    let mut published: BTreeSet<AtomKey> = entry.keys().cloned().collect();
    let mut absent: BTreeSet<AtomKey> = BTreeSet::new();
    for id in &run.trace {
        let variants = &nodes[id];
        assert!(
            variants.iter().any(|n| n
                .inputs
                .iter()
                .all(|k| published.contains(k) || absent.contains(k))),
            "{id:?} ran before its inputs settled: {at}"
        );
        if let denotate_plan::Operation::Call { call, .. } = &variants[0].operation {
            let event = events.next().expect("a call node has an event");
            assert_eq!(event.task, call.task, "{at}");
            if event.invoked {
                assert_eq!(
                    event.results.keys().cloned().collect::<BTreeSet<_>>(),
                    call.results,
                    "{at}"
                );
                published.extend(call.results.iter().cloned());
            } else {
                assert!(event.results.is_empty(), "a skipped call wrote: {at}");
                absent.extend(call.results.iter().cloned());
            }
        } else {
            published.extend(variants[0].outputs());
        }
    }
}

/// The parent task `lookup` runs when the message's kind selects it, on the
/// message-sourced argument `code`; the child guard `recognized` reads its
/// result, and H reads the child. `enrich` runs only in processing, on the
/// parent's second result. `fallback` (when the kind is off) is skipped on every
/// accepted path, but W requires its raw result to hold: publishing false for
/// the skip would leave no permitted completion. `annotate`'s optional argument
/// `note` is written only by `fallback`: pending until fallback's guard
/// settles, then absent.
const CONTROL: &str = "\
    input kind();input code();\
    input looked_up();input looked_up_alt();input enrich_out();input fallback_out();input annotate_out();\
    relation parent_on();parent_on():-kind();\
    relation recognized();recognized():-parent_on(),looked_up();\
    relation h();h():-recognized();\
    relation enrich_on();enrich_on():-parent_on();\
    relation score();score():-enrich_on(),enrich_out();\
    relation fallback_on();fallback_on():-!kind();\
    relation note();note():-fallback_on(),fallback_out();\
    relation annotate_on();annotate_on():-parent_on();\
    relation tagged();tagged():-annotate_on(),annotate_out();\
    assumption need:at_least_one(fallback_out,group_by:());\
    verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[need];obligations:[];}";
const ENTRY: [&str; 2] = ["kind", "code"];
const RESULTS: [&str; 5] = [
    "looked_up",
    "looked_up_alt",
    "enrich_out",
    "fallback_out",
    "annotate_out",
];
const OUTPUTS: [&str; 2] = ["score", "tagged"];
fn control_tasks(p: &LoadedProgram) -> Vec<Task> {
    vec![
        task(
            p,
            "lookup",
            "parent_on",
            &["code"],
            &["looked_up", "looked_up_alt"],
        ),
        task(
            p,
            "enrich",
            "enrich_on",
            &["looked_up_alt"],
            &["enrich_out"],
        ),
        task(p, "fallback", "fallback_on", &[], &["fallback_out"]),
        task(p, "annotate", "annotate_on", &["note"], &["annotate_out"]),
    ]
}
/// Opaque deterministic callbacks: each result a function of the arguments.
fn callback(
    p: &LoadedProgram,
    i: &Invocation,
) -> std::result::Result<BTreeMap<AtomKey, bool>, String> {
    let arg = |n: usize| i.arguments.get(n).map(|(_, v)| *v);
    let set = |pairs: &[(&str, bool)]| Ok(pairs.iter().map(|(n, v)| (key(p, n), *v)).collect());
    match i.task.name.as_ref() {
        "lookup" => set(&[
            ("looked_up", arg(0).unwrap()),
            ("looked_up_alt", !arg(0).unwrap()),
        ]),
        "enrich" => set(&[("enrich_out", !arg(0).unwrap())]),
        "fallback" => set(&[("fallback_out", true)]),
        "annotate" => set(&[("annotate_out", !arg(0).unwrap())]),
        other => Err(format!("unknown task {other}")),
    }
}

/// Each task's call in the control plan, with its runtime guard.
fn calls(plan: &Plan) -> Vec<(String, Option<AtomKey>)> {
    plan.nodes()
        .iter()
        .filter_map(|n| match &n.operation {
            denotate_plan::Operation::Call { call, inactive } => {
                assert!(!inactive);
                Some((call.task.name.to_string(), call.when.clone()))
            }
            _ => None,
        })
        .collect()
}

#[test]
fn a_parent_task_result_drives_a_child_guard_and_agrees_with_the_equations() {
    let p = loaded(CONTROL);
    let tasks = control_tasks(&p);
    let plan = ready(build(&p, &OUTPUTS, &tasks));
    let produced: BTreeSet<AtomKey> = RESULTS.iter().map(|n| key(&p, n)).collect();
    assert_eq!(plan.produced_inputs(), &produced);
    assert!(plan.inputs().is_disjoint(&produced));
    // One shared order: every call once, under its own guard, and no split.
    let shape = outline(&plan);
    assert_eq!(plan.splits(), 0, "{shape}");
    let mut sites = calls(&plan);
    sites.sort();
    assert_eq!(
        sites,
        [
            ("annotate", "annotate_on"),
            ("enrich", "enrich_on"),
            ("fallback", "fallback_on"),
            ("lookup", "parent_on"),
        ]
        .map(|(t, g)| (t.to_string(), Some(key(&p, g))))
        .to_vec(),
        "{shape}"
    );
    let control = Control {
        p: &p,
        entry: &ENTRY,
        results: &RESULTS,
        outputs: &OUTPUTS,
        hypothesis: Some("h"),
        // W: `need` requires fallback_out.
        permitted: &|o| o["fallback_out"],
    };
    let runs = agree(&control, &plan, &|i| callback(&p, i));
    let mut consumed = false;
    for run in &runs {
        let at = format!(
            "{:?} {:?}: {:?}\n{shape}",
            run.world, run.order, run.execution
        );
        let accepted = matches!(run.execution.outcome, Outcome::Accepted { .. });
        // The parent runs exactly when its guard holds; processing calls never
        // follow a rejection; the writer W constrains is never invoked.
        assert_eq!(run.invoked("lookup"), run.world["kind"], "{at}");
        assert!(accepted || !run.invoked("enrich"), "{at}");
        assert!(!run.invoked("fallback"), "{at}");
        assert_eq!(run.invoked("annotate"), accepted, "{at}");
        // The child guard ran after the call it reads, whichever way it went.
        let call = run.at(&p, "looked_up").expect("lookup resolved");
        let guard = run.at(&p, "recognized").expect("the child guard ran");
        assert!(guard > call, "{at}");
        consumed |= run.invoked("lookup");
        // The optional argument waits for its only writer, then reads absent.
        if accepted {
            let skipped = run.at(&p, "fallback_out").expect("fallback resolved");
            assert!(run.at(&p, "note").unwrap() > skipped, "{at}");
            let annotate = run
                .execution
                .tasks
                .iter()
                .find(|e| e.task.name.as_ref() == "annotate");
            assert!(annotate.is_some_and(|e| e.invoked), "{at}");
        }
    }
    assert!(
        consumed,
        "no run read the parent's result in the child guard"
    );
}

#[test]
fn a_task_result_is_never_an_entry_input() {
    let p = loaded(CONTROL);
    let plan = ready(build(&p, &OUTPUTS, &control_tasks(&p)));
    let mut entry: BTreeMap<AtomKey, bool> = ENTRY.iter().map(|n| (key(&p, n), true)).collect();
    assert_eq!(
        plan.execute_permitted(&entry, Order::Semantic, 100_000)
            .unwrap_err(),
        denotate_plan::ExecutionError::TaskCallbackRequired
    );
    entry.insert(key(&p, "looked_up"), true);
    assert_eq!(
        plan.execute_with_tasks(&entry, Order::Semantic, 100_000, &mut |i| callback(&p, i))
            .unwrap_err(),
        denotate_plan::ExecutionError::ProducedInputAtEntry(key(&p, "looked_up"))
    );
}

#[test]
fn the_export_lists_task_results_apart_from_entry_inputs_and_keeps_calls() {
    let p = loaded(CONTROL);
    let plan = ready(build(&p, &OUTPUTS, &control_tasks(&p)));
    let json = plan.to_json();
    let names = |v: &serde_json::Value| -> BTreeSet<String> {
        v.as_array()
            .unwrap()
            .iter()
            .map(|a| a["relation"]["named"]["name"].as_str().unwrap().to_string())
            .collect()
    };
    assert_eq!(
        names(&json["inputs"]),
        BTreeSet::from(ENTRY.map(String::from))
    );
    assert_eq!(
        names(&json["producedInputs"]),
        BTreeSet::from(RESULTS.map(String::from))
    );
    // Calls export with their runtime guards; a skipped call writes nothing.
    fn exported(v: &serde_json::Value, out: &mut BTreeMap<String, String>) {
        match v {
            serde_json::Value::Object(o) => {
                if o.get("kind").and_then(|k| k.as_str()) == Some("call") {
                    assert_eq!(o["inactiveResults"], "unset");
                    out.insert(
                        o["task"]["name"].as_str().unwrap().to_string(),
                        o["when"]["relation"]["named"]["name"]
                            .as_str()
                            .unwrap()
                            .to_string(),
                    );
                }
                o.values().for_each(|v| exported(v, out));
            }
            serde_json::Value::Array(xs) => xs.iter().for_each(|v| exported(v, out)),
            _ => {}
        }
    }
    let mut guards = BTreeMap::new();
    exported(&json, &mut guards);
    assert_eq!(
        guards,
        BTreeMap::from(
            [
                ("annotate", "annotate_on"),
                ("enrich", "enrich_on"),
                ("fallback", "fallback_on"),
                ("lookup", "parent_on"),
            ]
            .map(|(t, g)| (t.to_string(), g.to_string()))
        )
    );
}

#[test]
fn a_task_guarded_by_its_own_pending_result_is_unresolved() {
    // g needs r, and r needs the call g guards: no path decides g first.
    let p = loaded(
        "input x();input r();relation g();g():-x(),!r();relation h();h():-r();\
         verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let tasks = [task(&p, "own", "g", &[], &["r"])];
    let result = build(&p, &["h"], &tasks);
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let problems = match problem.as_ref() {
        Problem::Paths { problems, .. } => problems.iter().collect(),
        other => vec![other],
    };
    assert!(!problems.is_empty());
    for problem in problems {
        let Problem::Unresolved { atoms, .. } = problem else {
            panic!("{problem:?}")
        };
        assert!(atoms.contains(&key(&p, "r")), "{atoms:?}");
    }
}

#[test]
fn a_bounded_entry_input_used_only_by_a_task_reaches_the_callback() {
    let p = loaded(
        "relation eligible();eligible();input arg() within eligible;input result();\
         relation always();always();relation out();out():-result();\
         verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let plan = ready(build(
        &p,
        &["out"],
        &[task(&p, "echo", "always", &["arg"], &["result"])],
    ));
    assert!(plan.inputs().contains(&key(&p, "arg")));
    for value in [false, true] {
        let entry = BTreeMap::from([(key(&p, "arg"), value)]);
        let run = plan
            .execute_with_tasks(&entry, Order::Semantic, 1000, &mut |call| {
                assert_eq!(call.arguments, vec![(key(&p, "arg"), value)]);
                Ok(BTreeMap::from([(key(&p, "result"), value)]))
            })
            .unwrap();
        assert_eq!(
            run.outcome,
            Outcome::Accepted {
                outputs: BTreeMap::from([(key(&p, "out"), value)])
            }
        );
    }
}

#[test]
fn every_result_must_belong_to_the_eligible_input_universe() {
    let p = loaded(
        "relation eligible();input unavailable() within eligible;input allowed();\
         relation always();always();relation out();out():-allowed();\
         verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let planner = Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        Default::default(),
    )
    .unwrap();
    let result = planner.build_with_tasks(
        &[Output {
            atom: atom(&p, "out"),
            priority: 0,
        }],
        &[task(&p, "pair", "always", &[], &["allowed", "unavailable"])],
        &Options::default(),
    );
    assert!(
        matches!(
            result,
            Err(denotate_check::CheckError::InvalidRequest(
                "task result is outside the eligible input universe"
            ))
        ),
        "{result:?}"
    );
}

#[test]
fn a_group_can_decide_a_predicate_without_publishing_its_skipped_result() {
    let p = loaded(
        "sort S;const entry,produced:S;input choice(x:S);input reply();\
         assumption one:exactly_one(choice,group_by:());\
         relation gate();gate():-choice(entry);relation never();\
         relation h();h():-!gate();h():-gate(),reply();\
         relation implied();implied():-choice(produced);\
         relation written();written():-never(),choice(produced);\
         verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[one];obligations:[];}",
    );
    let choice = |name: &str| {
        GroundAtom::new(
            p.corpus
                .relations()
                .find(|r| r.name == "choice")
                .unwrap()
                .id,
            [p.corpus.constants().find(|c| c.name == name).unwrap().id],
        )
    };
    let entry_key = AtomKey::from_atom(&p.keys, &choice("entry")).unwrap();
    let produced_key = AtomKey::from_atom(&p.keys, &choice("produced")).unwrap();
    let skipped = Task {
        results: vec![choice("produced")],
        ..task(&p, "skipped", "never", &[], &[])
    };
    let plan = ready(build(
        &p,
        &["implied", "written"],
        &[skipped, task(&p, "lookup", "gate", &[], &["reply"])],
    ));
    for entry in [false, true] {
        for order in [Order::Semantic, Order::ReverseSemantic] {
            let run = plan
                .execute_with_tasks(
                    &BTreeMap::from([(entry_key.clone(), entry)]),
                    order,
                    1000,
                    &mut |call| {
                        assert_eq!(call.task.name.as_ref(), "lookup");
                        Ok(BTreeMap::from([(key(&p, "reply"), true)]))
                    },
                )
                .unwrap();
            assert_eq!(
                run.tasks.iter().filter(|e| e.invoked).count(),
                usize::from(entry)
            );
            assert!(
                run.tasks
                    .iter()
                    .all(|e| !e.results.contains_key(&produced_key))
            );
            assert_eq!(
                run.outcome,
                Outcome::Accepted {
                    outputs: BTreeMap::from([
                        (key(&p, "implied"), !entry),
                        (key(&p, "written"), false),
                    ])
                }
            );
        }
    }
}

#[test]
fn a_classification_callback_sees_its_actual_argument_even_on_rejecting_inputs() {
    // The recursive helper equals raw in every interpretation. Assuming H
    // forces it true, but a call on a rejecting message can still observe false.
    let p = loaded(
        "input raw();input enabled();input result();relation helper();helper():-raw();helper():-helper(),raw(),!enabled();\
         relation arg();arg():-helper();\
         relation on();on():-enabled();relation used();used():-on(),result();\
         relation h();h():-arg(),used();\
         verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let plan = ready(build(
        &p,
        &["h"],
        &[task(&p, "echo", "on", &["arg"], &["result"])],
    ));
    for raw in [false, true] {
        for enabled in [false, true] {
            let entry = BTreeMap::from([(key(&p, "raw"), raw), (key(&p, "enabled"), enabled)]);
            for order in [Order::Semantic, Order::ReverseSemantic] {
                let run = plan
                    .execute_with_tasks(&entry, order, 1000, &mut |call| {
                        assert!(enabled);
                        assert_eq!(call.arguments, vec![(key(&p, "arg"), raw)]);
                        Ok(BTreeMap::from([(key(&p, "result"), raw)]))
                    })
                    .unwrap();
                assert_eq!(
                    matches!(run.outcome, Outcome::Accepted { .. }),
                    enabled && raw
                );
            }
        }
    }
}

/// Independent guarded writers `ta`, `tb` (and `tc`), each on a message
/// argument, then an unconditional consumer `merge` with an optional port per
/// writer: the writer's guard (presence) and its gated value.
const SHARED: &str = "\
    input a();input b();input c();input xa();input xb();input xc();\
    input ra();input rb();input rc();input merged();\
    relation on_a();on_a():-a();relation on_b();on_b():-b();relation on_c();on_c():-c();\
    relation seen_a();seen_a():-on_a(),ra();relation seen_b();seen_b():-on_b(),rb();\
    relation seen_c();seen_c():-on_c(),rc();\
    relation out();out():-merged();relation both();both():-seen_a(),seen_b();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
fn shared_tasks(p: &LoadedProgram, writers: &[&str]) -> Vec<Task> {
    let mut tasks = vec![];
    let mut ports = vec![];
    for w in writers {
        tasks.push(task(
            p,
            &format!("t{w}"),
            &format!("on_{w}"),
            &[&format!("x{w}")],
            &[&format!("r{w}")],
        ));
        ports.push(format!("on_{w}"));
        ports.push(format!("seen_{w}"));
    }
    let ports: Vec<&str> = ports.iter().map(String::as_str).collect();
    tasks.push(Task {
        when: None,
        ..task(p, "merge", "on_a", &ports, &["merged"])
    });
    tasks
}
/// Writers return their argument; `merge` checks each optional port (absent
/// is guard false and value false, a present false is guard true and value
/// false) and returns whether every present value is false.
fn shared_callback(
    p: &LoadedProgram,
    world: Option<&BTreeMap<String, bool>>,
    i: &Invocation,
) -> std::result::Result<BTreeMap<AtomKey, bool>, String> {
    let name = i.task.name.to_string();
    if name == "merge" {
        let mut merged = true;
        for pair in i.arguments.chunks(2) {
            let (present, value) = (pair[0].1, pair[1].1);
            assert!(present || !value, "an absent port has no value");
            merged &= !value;
        }
        return Ok(BTreeMap::from([(key(p, "merged"), merged)]));
    }
    let w = &name[1..];
    let argument = i.arguments[0].1;
    if let Some(world) = world {
        assert!(world[w], "{name} ran with its guard false");
        assert_eq!(argument, world[&format!("x{w}")]);
    }
    Ok(BTreeMap::from([(key(p, &format!("r{w}")), argument)]))
}

#[test]
fn independent_guarded_calls_share_one_continuation() {
    let p = loaded(SHARED);
    let mut sizes = vec![];
    for writers in [&["a", "b"][..], &["a", "b", "c"]] {
        let plan = ready(build(&p, &["out", "both"], &shared_tasks(&p, writers)));
        let shape = outline(&plan);
        assert_eq!(plan.splits(), 0, "{shape}");
        let sites = calls(&plan);
        assert_eq!(sites.len(), writers.len() + 1, "{shape}");
        assert_eq!(
            sites.iter().filter(|(t, _)| t == "merge").count(),
            1,
            "{shape}"
        );
        for w in writers {
            assert!(
                sites.contains(&(format!("t{w}"), Some(key(&p, &format!("on_{w}"))))),
                "{shape}"
            );
        }
        sizes.push(plan.nodes().len());
        // Without H the plan's entry inputs are the program's, including the
        // unused writer's.
        let entry: Vec<String> = plan
            .inputs()
            .iter()
            .map(|k| match &k.relation {
                denotate_ir::RelationKey::Named(q) => q.name.to_string(),
                other => panic!("{other:?}"),
            })
            .collect();
        let entry: Vec<&str> = entry.iter().map(String::as_str).collect();
        let results: Vec<String> = writers
            .iter()
            .map(|w| format!("r{w}"))
            .chain(["merged".to_string()])
            .collect();
        let results: Vec<&str> = results.iter().map(String::as_str).collect();
        let control = Control {
            p: &p,
            entry: &entry,
            results: &results,
            outputs: &["out", "both"],
            hypothesis: None,
            permitted: &|_| true,
        };
        let runs = agree(&control, &plan, &|i| shared_callback(&p, None, i));
        for run in &runs {
            let at = format!(
                "{:?} {:?}: {:?}\n{shape}",
                run.world, run.order, run.execution
            );
            // Writers run exactly when their guards hold; the consumer after
            // every writer resolved, invoked or skipped.
            let merge = run.at(&p, "merged").expect("merge ran");
            for w in writers {
                assert_eq!(run.invoked(&format!("t{w}")), run.world[*w], "{at}");
                assert!(run.at(&p, &format!("r{w}")).unwrap() < merge, "{at}");
            }
            assert!(run.invoked("merge"), "{at}");
            // A present false port (guard true, argument false) and a missing
            // one both reach merge with the right presence.
            let world = run.world.clone();
            let entry: BTreeMap<AtomKey, bool> =
                world.iter().map(|(n, v)| (key(&p, n), *v)).collect();
            plan.execute_with_tasks(&entry, run.order, 100_000, &mut |i| {
                if i.task.name.as_ref() == "merge" {
                    for (n, w) in writers.iter().enumerate() {
                        assert_eq!(i.arguments[2 * n].1, world[*w]);
                        assert_eq!(
                            i.arguments[2 * n + 1].1,
                            world[*w] && world[&format!("x{w}")]
                        );
                    }
                }
                shared_callback(&p, Some(&world), i)
            })
            .unwrap();
        }
    }
    // The third writer adds its guard, its call and its gated view; nothing of
    // the continuation is duplicated.
    assert_eq!(sizes[1], sizes[0] + 3, "{sizes:?}");
}

/// `fa` needs `fb`'s result when the kind is off, and `fb` needs `fa`'s when
/// it is on: no single order serves both, so the plan splits on the kind and
/// each arm calls in its own order.
const CROSS: &str = "\
    input kind();input fa_out();input fb_out();\
    relation fa_arg();fa_arg():-kind();fa_arg():-!kind(),fb_out();\
    relation fb_arg();fb_arg():-!kind();fb_arg():-kind(),fa_out();\
    relation oa();oa():-fa_out();relation ob();ob():-fb_out();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";

#[test]
fn calls_that_need_different_orders_on_two_arms_keep_a_path_split() {
    let p = loaded(CROSS);
    let unguarded = |name: &str, argument: &str, result: &str| Task {
        when: None,
        ..task(&p, name, "kind", &[argument], &[result])
    };
    let plan = ready(build(
        &p,
        &["oa", "ob"],
        &[
            unguarded("fa", "fa_arg", "fa_out"),
            unguarded("fb", "fb_arg", "fb_out"),
        ],
    ));
    let shape = outline(&plan);
    assert_eq!(plan.splits(), 1, "{shape}");
    let control = Control {
        p: &p,
        entry: &["kind"],
        results: &["fa_out", "fb_out"],
        outputs: &["oa", "ob"],
        hypothesis: None,
        permitted: &|_| true,
    };
    let runs = agree(&control, &plan, &|i| {
        let out = if i.task.name.as_ref() == "fa" {
            "fa_out"
        } else {
            "fb_out"
        };
        Ok(BTreeMap::from([(key(&p, out), !i.arguments[0].1)]))
    });
    for run in &runs {
        let order: Vec<&str> = run
            .execution
            .tasks
            .iter()
            .map(|e| e.task.name.as_ref())
            .collect();
        let expected = if run.world["kind"] {
            ["fa", "fb"]
        } else {
            ["fb", "fa"]
        };
        assert_eq!(order, expected, "{shape}");
    }
}

/// The verification named `name`.
fn verification(p: &LoadedProgram, name: &str) -> denotate_ir::VerificationId {
    p.corpus
        .verifications()
        .find(|v| v.name == name)
        .unwrap()
        .id
}
/// The missing-port tuples the obligation `supplied` reports under the named
/// verification, each with its witness's input values; the check completes.
fn missing_ports(p: &LoadedProgram, name: &str) -> Vec<(String, BTreeMap<String, bool>)> {
    use denotate_check::completion_query::{CheckOptions, Engine, Preparation, QueryLimits};
    let Preparation::Ready(engine) = Engine::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        verification(p, name),
        &Limits::default(),
        QueryLimits::default(),
    )
    .unwrap() else {
        panic!("{name} is not ready")
    };
    let report = engine.check(&p.keys, &CheckOptions::default()).unwrap();
    let (_, result) = report.obligations.iter().next().expect("one obligation");
    assert!(result.complete(), "{name}: {result:?}");
    let inputs: BTreeSet<_> = p
        .corpus
        .relations()
        .filter(|r| r.role == denotate_ir::RelationRole::Input)
        .map(|r| r.id)
        .collect();
    result
        .parts
        .iter()
        .filter(|part| part.failed)
        .map(|part| {
            let port = p
                .corpus
                .constant(part.tuples[0].arguments[0])
                .unwrap()
                .name
                .clone();
            let world = part
                .example
                .as_ref()
                .expect("a witness")
                .interpretation()
                .filter(|(a, _)| inputs.contains(&a.relation))
                .map(|(a, v)| (p.corpus.relation(a.relation).unwrap().name.clone(), v))
                .collect();
            (port, world)
        })
        .collect()
}
/// A mandatory port supplied by the message: `lookup` reads `code` and runs
/// before acceptance; the message carries the field when `has_code`. H needs
/// the field, so every accepted message supplies it: an accepted-only check
/// misses the call on a message that then rejects. `sent` (a kind is sent with
/// its code) closes the gap; a message without the kind skips the call and
/// needs no code.
const MESSAGE_PORT: &str = "\
    sort Port;const lookup_code:Port;\
    input kind();input has_code();input code();input found();\
    relation lookup_on();lookup_on():-kind();\
    relation recognized();recognized():-lookup_on(),found();\
    relation h();h():-has_code(),recognized();\
    relation missing(p:Port);missing(lookup_code):-lookup_on(),!has_code();\
    obligation supplied:empty(missing);\
    relation unsent();unsent():-kind(),!has_code();\
    assumption sent:empty(unsent);\
    verification processing{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[supplied];}\
    verification invocation{semantics:completion;decisions:[];assumptions:[];obligations:[supplied];}\
    verification contract{semantics:completion;decisions:[];assumptions:[sent];obligations:[supplied];}";

#[test]
fn a_mandatory_message_port_is_checked_on_every_invocation_not_only_accepted_ones() {
    let p = loaded(MESSAGE_PORT);
    // Accepted messages always carry the code.
    assert_eq!(missing_ports(&p, "processing"), vec![]);
    // The call before classification also runs on a message that rejects.
    let missing = missing_ports(&p, "invocation");
    assert_eq!(missing.len(), 1, "{missing:?}");
    let (port, world) = &missing[0];
    assert_eq!(port, "lookup_code");
    assert!(world["kind"] && !world["has_code"], "{world:?}");
    // With the contract, no reachable call lacks its source; a skipped call
    // without one is no violation.
    assert_eq!(missing_ports(&p, "contract"), vec![]);
    // A present false value reaches the callback as false.
    let plan = ready(build(
        &p,
        &["h"],
        &[task(&p, "lookup", "lookup_on", &["code"], &["found"])],
    ));
    let entry = BTreeMap::from([
        (key(&p, "kind"), true),
        (key(&p, "has_code"), true),
        (key(&p, "code"), false),
    ]);
    let run = plan
        .execute_with_tasks(&entry, Order::Semantic, 1000, &mut |i| {
            assert_eq!(i.arguments, vec![(key(&p, "code"), false)]);
            Ok(BTreeMap::from([(key(&p, "found"), true)]))
        })
        .unwrap();
    assert!(matches!(run.outcome, Outcome::Accepted { .. }));
}

/// A mandatory port supplied by an earlier task: `check` reads `lookup`'s
/// result `found`, which exists only when `lookup` ran. `check` runs before
/// acceptance (its result can reject). `annotate` has an optional message
/// port: its presence `has_note` and value `note`.
fn task_port(check_on: &str) -> String {
    format!(
        "sort Port;const check_found:Port;\
         input kind();input other();input code();input has_note();input note();\
         input found();input refused();input annotated();\
         relation lookup_on();lookup_on():-kind();\
         relation check_on();check_on():-{check_on};\
         relation blocked();blocked():-check_on(),refused();\
         relation h();h():-!blocked();\
         relation annotate_on();annotate_on():-other();\
         relation tagged();tagged():-annotate_on(),annotated();\
         relation missing(p:Port);missing(check_found):-check_on(),!lookup_on();\
         obligation supplied:empty(missing);\
         verification plan{{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}}\
         verification ports{{semantics:completion;decisions:[];assumptions:[];obligations:[supplied];}}"
    )
}
fn task_port_tasks(p: &LoadedProgram) -> Vec<Task> {
    vec![
        task(p, "lookup", "lookup_on", &["code"], &["found"]),
        task(p, "check", "check_on", &["found"], &["refused"]),
        task(
            p,
            "annotate",
            "annotate_on",
            &["has_note", "note"],
            &["annotated"],
        ),
    ]
}
fn task_port_callback(
    p: &LoadedProgram,
    i: &Invocation,
) -> std::result::Result<BTreeMap<AtomKey, bool>, String> {
    let arg = |n: usize| i.arguments[n].1;
    let (result, value) = match i.task.name.as_ref() {
        "lookup" => ("found", arg(0)),
        "check" => ("refused", !arg(0)),
        // A missing optional port and a present false value differ.
        "annotate" => ("annotated", arg(0) && !arg(1)),
        other => return Err(format!("unknown task {other}")),
    };
    Ok(BTreeMap::from([(key(p, result), value)]))
}

#[test]
fn a_mandatory_task_port_needs_its_writer_wherever_the_reader_runs() {
    // Supplied: `check` runs only after `lookup`.
    let p = loaded(&task_port("lookup_on(),other()"));
    assert_eq!(missing_ports(&p, "ports"), vec![]);
    let plan = ready(build(&p, &["tagged"], &task_port_tasks(&p)));
    let control = Control {
        p: &p,
        entry: &["kind", "other", "code", "has_note", "note"],
        results: &["found", "refused", "annotated"],
        outputs: &["tagged"],
        hypothesis: Some("h"),
        permitted: &|_| true,
    };
    let runs = agree(&control, &plan, &|i| task_port_callback(&p, i));
    let mut seen = BTreeSet::new();
    for run in &runs {
        if run.invoked("annotate") {
            seen.insert((run.world["has_note"], run.world["note"]));
        }
        // A rejected message never reaches the processing call.
        if !matches!(run.execution.outcome, Outcome::Accepted { .. }) {
            assert!(!run.invoked("annotate"));
        }
    }
    assert!(seen.contains(&(false, false)) && seen.contains(&(true, false)));

    // Unsupplied: `check` can run without `lookup`; the obligation names the
    // port. The planner decides `check`'s guard before needing its argument,
    // finds the path where `check` applies and `lookup` is skipped, and reports
    // it: the argument has no value there.
    let p = loaded(&task_port("other()"));
    let missing = missing_ports(&p, "ports");
    assert_eq!(missing.len(), 1, "{missing:?}");
    assert_eq!(missing[0].0, "check_found");
    assert!(
        missing[0].1["other"] && !missing[0].1["kind"],
        "{missing:?}"
    );
    let result = build(&p, &["tagged"], &task_port_tasks(&p));
    assert_unresolved(&result, &key(&p, "found"));
    let Build::Problem(problem) = &result else {
        unreachable!()
    };
    let problems = match problem.as_ref() {
        Problem::Paths { problems, .. } => problems.iter().collect(),
        other => vec![other],
    };
    for problem in problems {
        let Problem::Unresolved { path, .. } = problem else {
            panic!("{problem:?}")
        };
        assert!(path.contains(&(key(&p, "kind"), false)), "{problem:?}");
    }
}

/// Every path of a problem build is `Unresolved` and names `atom`.
fn assert_unresolved(result: &Build, atom: &AtomKey) {
    let Build::Problem(problem) = result else {
        panic!("{result:?}")
    };
    let problems = match problem.as_ref() {
        Problem::Paths { problems, .. } => problems.iter().collect(),
        other => vec![other],
    };
    assert!(!problems.is_empty());
    for problem in problems {
        let Problem::Unresolved { atoms, .. } = problem else {
            panic!("{problem:?}")
        };
        assert!(atoms.contains(atom), "{atom:?} not in {atoms:?}");
    }
}

#[test]
fn a_group_sibling_owned_by_a_task_outside_the_cone_is_never_split_on() {
    // Both bits are task results and both tasks always skip; `implied` reads
    // only bit(a). The sibling's task is outside the output's cone, but its
    // result is still no entry input: nothing can decide bit(a).
    let p = loaded(
        "sort S;const a,b:S;input bit(x:S);assumption one:exactly_one(bit,group_by:());\
         relation never();relation implied();implied():-bit(a);\
         verification v{semantics:completion;decisions:[];assumptions:[one];obligations:[];}",
    );
    let bit = |name: &str| {
        GroundAtom::new(
            p.corpus.relations().find(|r| r.name == "bit").unwrap().id,
            [p.corpus.constants().find(|c| c.name == name).unwrap().id],
        )
    };
    let skipped = |name: &str, result: &str| Task {
        results: vec![bit(result)],
        ..task(&p, name, "never", &[], &[])
    };
    let result = build(&p, &["implied"], &[skipped("ta", "a"), skipped("tb", "b")]);
    assert_unresolved(&result, &key(&p, "implied"));
}

#[test]
fn a_returned_result_needs_a_value_on_every_accepted_path() {
    let text = |assume: &str| {
        format!(
            "input x();input r();relation on();on():-x();\
             relation present();present():-on();relation value();value():-on(),r();\
             assumption sent:at_least_one(x,group_by:());\
             verification v{{semantics:completion;decisions:[];assumptions:[{assume}];obligations:[];}}"
        )
    };
    // The raw result is unset where the guard is false.
    let p = loaded(&text(""));
    let tasks = [task(&p, "t", "on", &[], &["r"])];
    assert_unresolved(&build(&p, &["r"], &tasks), &key(&p, "r"));
    // Presence and a gated value are returned on every path, a present false
    // included.
    let plan = ready(build(&p, &["present", "value"], &tasks));
    for (x, r) in [(false, false), (true, false), (true, true)] {
        let run = plan
            .execute_with_tasks(
                &BTreeMap::from([(key(&p, "x"), x)]),
                Order::Semantic,
                1000,
                &mut |_| Ok(BTreeMap::from([(key(&p, "r"), r)])),
            )
            .unwrap();
        assert_eq!(
            run.outcome,
            Outcome::Accepted {
                outputs: BTreeMap::from([(key(&p, "present"), x), (key(&p, "value"), x && r)])
            }
        );
    }
    // Where W makes the guard hold on every message, the raw result returns.
    let p = loaded(&text("sent"));
    let plan = ready(build(&p, &["r"], &[task(&p, "t", "on", &[], &["r"])]));
    for r in [false, true] {
        let run = plan
            .execute_with_tasks(
                &BTreeMap::from([(key(&p, "x"), true)]),
                Order::Semantic,
                1000,
                &mut |_| Ok(BTreeMap::from([(key(&p, "r"), r)])),
            )
            .unwrap();
        assert_eq!(
            run.outcome,
            Outcome::Accepted {
                outputs: BTreeMap::from([(key(&p, "r"), r)])
            }
        );
    }
}

#[test]
fn independently_guarded_alternatives_of_one_reader_grow_linearly() {
    // any() :- g_i(), r_i(); per task t_i guarded by the entry bit g_i.
    let program = |n: usize| {
        let mut text = String::from("relation any();");
        for i in 0..n {
            let body = if i % 2 == 0 {
                format!("g{i}(),r{i}()")
            } else {
                format!("r{i}(),g{i}()")
            };
            text += &format!("input g{i}();input r{i}();any():-{body};");
        }
        text + "verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}"
    };
    let mut terms = vec![];
    for n in [2, 4, 6, 8, 10] {
        let p = loaded(&program(n));
        let tasks: Vec<Task> = (0..n)
            .map(|i| {
                task(
                    &p,
                    &format!("t{i}"),
                    &format!("g{i}"),
                    &[],
                    &[&format!("r{i}")],
                )
            })
            .collect();
        let plan = ready(build(&p, &["any"], &tasks));
        assert_eq!(plan.splits(), 0, "{}", outline(&plan));
        let any = plan
            .nodes()
            .into_iter()
            .find_map(|n| match &n.operation {
                denotate_plan::Operation::Compute { output, expression }
                    if *output == key(&p, "any") =>
                {
                    Some(expression.nodes.len())
                }
                _ => None,
            })
            .unwrap();
        terms.push((n, any));
        if n == 4 {
            let entry: Vec<String> = (0..n).map(|i| format!("g{i}")).collect();
            let entry: Vec<&str> = entry.iter().map(String::as_str).collect();
            let results: Vec<String> = (0..n).map(|i| format!("r{i}")).collect();
            let results: Vec<&str> = results.iter().map(String::as_str).collect();
            let control = Control {
                p: &p,
                entry: &entry,
                results: &results,
                outputs: &["any"],
                hypothesis: None,
                permitted: &|_| true,
            };
            agree(&control, &plan, &|i| {
                Ok(i.results.iter().map(|r| (r.clone(), true)).collect())
            });
        }
    }
    // A bounded number of terms per guarded alternative.
    for &(n, t) in &terms {
        assert!(t <= 5 * n + 1, "{terms:?}");
    }
}

#[test]
fn a_split_where_a_scheduled_call_skips_cannot_read_its_raw_result() {
    // With enabled false, the two permitted values of raw give different
    // answers for visible. A skipped call cannot distinguish them.
    let p = loaded(
        "input enabled();input raw();relation visible();visible():-raw();visible():-enabled();\
         verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let b = build(
        &p,
        &["visible"],
        &[task(&p, "lookup", "enabled", &[], &["raw"])],
    );
    assert_unresolved(&b, &key(&p, "visible"));
}

#[test]
fn a_callback_result_can_guard_a_later_call_only_where_it_was_published() {
    // `lookup` applies where `authorize` ran and granted permission: its guard
    // reads the result only where it was published. A guard that is the raw
    // result itself has no value where `authorize` is skipped, so whether
    // `lookup` applies there cannot be decided: every applicable task must
    // run, and that path is unresolved.
    let p = loaded(
        "input enabled();input authorized();input answer();input permission();input result();\
         relation lookup_on();lookup_on():-enabled(),permission();\
         relation visible();visible():-enabled(),permission(),result();\
         verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let raw = build(
        &p,
        &["visible"],
        &[
            task(&p, "authorize", "enabled", &["authorized"], &["permission"]),
            task(&p, "lookup", "permission", &["answer"], &["result"]),
        ],
    );
    assert_unresolved(&raw, &key(&p, "result"));
    let plan = ready(build(
        &p,
        &["visible"],
        &[
            task(&p, "authorize", "enabled", &["authorized"], &["permission"]),
            task(&p, "lookup", "lookup_on", &["answer"], &["result"]),
        ],
    ));
    let c = Control {
        p: &p,
        entry: &["enabled", "authorized", "answer"],
        results: &["permission", "result"],
        outputs: &["visible"],
        hypothesis: None,
        permitted: &|_| true,
    };
    let runs = agree(&c, &plan, &|i| {
        let name = match i.task.name.as_ref() {
            "authorize" => "permission",
            "lookup" => "result",
            other => panic!("unknown task {other}"),
        };
        Ok(BTreeMap::from([(key(&p, name), i.arguments[0].1)]))
    });
    for run in runs {
        assert_eq!(run.invoked("authorize"), run.world["enabled"]);
        assert_eq!(
            run.invoked("lookup"),
            run.world["enabled"] && run.world["authorized"]
        );
    }
}

/// Two always-active tasks, each with a mandatory port the other writes.
const MUTUAL: &str = "\
    sort Port;const fa_in,fb_in:Port;\
    input oa();input ob();relation always();always();\
    relation fa_on();fa_on():-always();relation fb_on();fb_on():-always();\
    relation missing(p:Port);missing(fa_in):-fa_on(),!fb_on();missing(fb_in):-fb_on(),!fa_on();\
    obligation supplied:empty(missing);\
    verification ports{semantics:completion;decisions:[];assumptions:[];obligations:[supplied];}";

#[test]
fn source_coverage_is_the_obligation_and_call_order_is_the_planner() {
    // The library obligation establishes that a writer applies wherever a
    // reader runs: here it holds.
    let p = loaded(MUTUAL);
    assert_eq!(missing_ports(&p, "ports"), vec![]);
    // The planner establishes that the value exists before the call: neither
    // task can run first.
    let result = build(
        &p,
        &["oa", "ob"],
        &[
            task(&p, "fa", "fa_on", &["ob"], &["oa"]),
            task(&p, "fb", "fb_on", &["oa"], &["ob"]),
        ],
    );
    assert_unresolved(&result, &key(&p, "oa"));
}

#[test]
fn a_call_never_reads_an_argument_whose_writer_the_path_decided_skipped() {
    // `p` runs under its runtime guard `kind` at the root, since `c` needs its
    // result. The crossed calls make the plan split on `kind`; on the arm where
    // `kind` is false, `c` can apply once `fa` ran, but its source `r` is
    // absent: no value exists for the argument.
    let p = loaded(&format!(
        "{}input y();input r();input out();\
         relation c_on();c_on():-!kind(),y(),fa_out();relation seen();seen():-c_on(),out();",
        CROSS
    ));
    let unguarded = |name: &str, argument: &str, result: &str| Task {
        when: None,
        ..task(&p, name, "kind", &[argument], &[result])
    };
    let result = build(
        &p,
        &["oa", "ob", "seen"],
        &[
            unguarded("fa", "fa_arg", "fa_out"),
            unguarded("fb", "fb_arg", "fb_out"),
            task(&p, "p", "kind", &[], &["r"]),
            task(&p, "c", "c_on", &["r"], &["out"]),
        ],
    );
    assert_unresolved(&result, &key(&p, "seen"));
}

/// One repeated field `d` (values v0 and v1) and three writers, each with its
/// own results: the alternative whole writers `wa` (when `a`) and `wb` (when
/// `b` and not `a`), each writing a set, and the partial writer `wp` (when
/// `p`), which adds values. The workspace write is derived per writer.
const DESTINATION: &str = "\
    input a();input b();input p();\
    input a_v0();input a_v1();input b_v0();input b_v1();input p_v0();input p_v1();\
    relation a_on();a_on():-a();relation b_on();b_on():-b(),!a();relation p_on();p_on():-p();\
    relation d_v0();d_v0():-a_on(),a_v0();d_v0():-b_on(),b_v0();d_v0():-p_on(),p_v0();\
    relation d_v1();d_v1():-a_on(),a_v1();d_v1():-b_on(),b_v1();d_v1():-p_on(),p_v1();\
    relation d_present();d_present():-d_v0();d_present():-d_v1();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
/// The field-keyed reference: one raw whole result set `r` for the field,
/// visible when any whole writer applies, and one raw partial result set `c`.
const DESTINATION_REFERENCE: &str = "\
    input a();input b();input p();input r_v0();input r_v1();input c_v0();input c_v1();\
    relation a_on();a_on():-a();relation b_on();b_on():-b(),!a();relation p_on();p_on():-p();\
    relation computes();computes():-a_on();computes():-b_on();\
    relation d_v0();d_v0():-computes(),r_v0();d_v0():-p_on(),c_v0();\
    relation d_v1();d_v1():-computes(),r_v1();d_v1():-p_on(),c_v1();\
    relation d_present();d_present():-d_v0();d_present():-d_v1();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";

#[test]
fn writers_sharing_a_destination_agree_with_the_field_keyed_reference() {
    let p = loaded(DESTINATION);
    let reference = loaded(DESTINATION_REFERENCE);
    let outputs = ["d_v0", "d_v1", "d_present"];
    let tasks = vec![
        task(&p, "wa", "a_on", &[], &["a_v0", "a_v1"]),
        task(&p, "wb", "b_on", &[], &["b_v0", "b_v1"]),
        task(&p, "wp", "p_on", &[], &["p_v0", "p_v1"]),
    ];
    let plan = ready(build(&p, &outputs, &tasks));
    let shape = outline(&plan);
    assert_eq!(plan.splits(), 0, "{shape}");
    assert_eq!(calls(&plan).len(), 3, "{shape}");
    let control = Control {
        p: &p,
        entry: &["a", "b", "p"],
        results: &["a_v0", "a_v1", "b_v0", "b_v1", "p_v0", "p_v1"],
        outputs: &outputs,
        hypothesis: None,
        permitted: &|_| true,
    };
    // Callback behaviors covering every set for each writer: none, {v0},
    // {v1} and both.
    let (none, v0, v1, both) = ((false, false), (true, false), (false, true), (true, true));
    let behaviors = [
        (v0, both, none),
        (both, v0, v1),
        (none, v1, v0),
        (v1, none, both),
        (none, both, v1),
        (both, both, none),
    ];
    let mut preserved = 0;
    for (wa, wb, wp) in behaviors {
        let returned = |name: &str| match name {
            "wa" => wa,
            "wb" => wb,
            _ => wp,
        };
        let runs = agree(&control, &plan, &|i| {
            let (v0, v1) = returned(i.task.name.as_ref());
            let mut out = BTreeMap::new();
            for (r, v) in i.results.iter().zip([v0, v1]) {
                out.insert(r.clone(), v);
            }
            Ok(out)
        });
        for run in runs {
            let at = format!("{:?} {wa:?} {wb:?} {wp:?}: {:?}", run.world, run.execution);
            // Alternative writers: never both.
            assert!(!(run.invoked("wa") && run.invoked("wb")), "{at}");
            // The reference sees what the active writers returned.
            let got = |t: &str, n: usize| run.invoked(t) && [returned(t).0, returned(t).1][n];
            let mut observation: BTreeMap<String, bool> = run.world.clone();
            for n in 0..2 {
                observation.insert(format!("r_v{n}"), got("wa", n) || got("wb", n));
                observation.insert(format!("c_v{n}"), got("wp", n));
            }
            let (_, values) = semantic(&reference, &observation, &outputs, None);
            let Outcome::Accepted { outputs: actual } = &run.execution.outcome else {
                panic!("{at}")
            };
            for o in outputs {
                assert_eq!(
                    values[o],
                    BTreeSet::from([actual[&key(&p, o)]]),
                    "{at}: {o}"
                );
            }
            // A skipped whole writer leaves the other writers' values.
            if !run.invoked("wa") && run.invoked("wb") && wb != (false, false) {
                preserved += 1;
                assert!(actual[&key(&p, "d_present")], "{at}");
            }
        }
    }
    assert!(preserved > 0);
}

#[test]
fn a_processing_call_guarded_by_an_h_decided_cycle_does_not_block_classification() {
    // `p` supports itself when `x` holds; H decides it. The task runs only
    // after acceptance, where H holds, so classification may still substitute
    // `p` under H.
    let p = loaded(
        "input x();input r();relation p();p():-p(),x();relation h();h():-p();\
         relation seen();seen():-p(),r();\
         verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let plan = ready(build(&p, &["seen"], &[task(&p, "t", "p", &[], &["r"])]));
    let control = Control {
        p: &p,
        entry: &["x"],
        results: &["r"],
        outputs: &["seen"],
        hypothesis: Some("h"),
        permitted: &|_| true,
    };
    let runs = agree(&control, &plan, &|_| {
        Ok(BTreeMap::from([(key(&p, "r"), true)]))
    });
    for run in runs {
        let accepted = matches!(run.execution.outcome, Outcome::Accepted { .. });
        assert_eq!(accepted, run.world["x"]);
        assert_eq!(run.invoked("t"), accepted);
    }
}

#[test]
fn a_classification_call_skipped_on_a_path_leaves_its_guard_cone_to_h() {
    // `s` supports itself; H decides it. The call's guard `g` reads `s`, so
    // classification keeps H-implied constants out of `s` while the call may
    // run. Where `x` is false, `g` cannot hold: the call is skipped on every
    // message of the path and `s` may be substituted under H. Where `x` holds,
    // `g` rests on `s` alone, which only H decides: a call there would be
    // speculative, so that path stays unresolved.
    let p = loaded(
        "input x();input r();relation s();s():-s();\
         relation g();g():-x(),s();\
         relation h();h():-s(),!x();h():-s(),x(),r();\
         verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    // The call also passes `s` as its argument: arguments count only where
    // the guard may hold.
    let result = build(&p, &["h"], &[task(&p, "t", "g", &["s"], &["r"])]);
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let problems = match problem.as_ref() {
        Problem::Paths { problems, .. } => problems.iter().collect(),
        other => vec![other],
    };
    let x = key(&p, "x");
    for problem in problems {
        let Problem::Unresolved { path, .. } = problem else {
            panic!("{problem:?}")
        };
        assert!(path.contains(&(x.clone(), true)), "{problem:?}");
    }
}

#[test]
fn a_guard_forced_in_every_interpretation_is_substituted_for_a_classification_call() {
    // `c` holds in the only interpretation (`c` false would make `e`, hence
    // `c`, true), with or without H, but no rule computes it in order. A
    // constant forced without H is the actual value on rejecting messages
    // too, so the call may test it. (H reads `c`, so both questions ask about
    // it.)
    let p = loaded(
        "input r();relation c();c():-d();c():-e();relation d();d():-c();\
         relation e();e():-!c();relation h();h():-c(),r();\
         verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let plan = ready(build(&p, &["h"], &[task(&p, "t", "c", &[], &["r"])]));
    for r in [false, true] {
        for order in [Order::Semantic, Order::ReverseSemantic] {
            let run = plan
                .execute_with_tasks(&BTreeMap::new(), order, 1000, &mut |_| {
                    Ok(BTreeMap::from([(key(&p, "r"), r)]))
                })
                .unwrap();
            assert_eq!(run.tasks.len(), 1);
            assert!(run.tasks[0].invoked);
            assert_eq!(matches!(run.outcome, Outcome::Accepted { .. }), r);
        }
    }
}

#[test]
fn a_read_behind_a_premise_that_requires_the_guard_shares_the_continuation() {
    // `via` holds only where the guard `on` does, so `seen` reads `r` only
    // where the call ran, though its rule does not name the guard.
    let p = loaded(
        "input a();input r();relation on();on():-a();relation via();via():-on();\
         relation seen();seen():-via(),r();\
         verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let plan = ready(build(&p, &["seen"], &[task(&p, "t", "on", &[], &["r"])]));
    assert_eq!(plan.splits(), 0, "{}", outline(&plan));
    let control = Control {
        p: &p,
        entry: &["a"],
        results: &["r"],
        outputs: &["seen"],
        hypothesis: None,
        permitted: &|_| true,
    };
    for value in [false, true] {
        agree(&control, &plan, &|_| {
            Ok(BTreeMap::from([(key(&p, "r"), value)]))
        });
    }
}

// The guard's equations give d = !x and g = x on every message. When x is
// false, a separate equation in the classification cone has no interpretation.
// Every existing classification interpretation therefore has g true, although
// the call's actual guard or argument on the rejecting message is false.
const PARTIAL_CLASSIFICATION: &str = "\
    input x();input r();relation g();relation d();\
    g():-!d();d():-!x();d():-g(),!x();\
    relation odd();odd():-!odd(),!x();relation h();h():-g(),r(),!odd();\
    verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";

#[test]
fn a_partial_classification_never_enables_a_false_task_guard() {
    let p = loaded(PARTIAL_CLASSIFICATION);
    let plan = ready(build(&p, &["h"], &[task(&p, "t", "g", &[], &["r"])]));
    for x in [false, true] {
        let entry = BTreeMap::from([(key(&p, "x"), x)]);
        for order in [Order::Semantic, Order::ReverseSemantic] {
            let mut calls = 0;
            let run = plan
                .execute_with_tasks(&entry, order, 1000, &mut |_| {
                    calls += 1;
                    Ok(BTreeMap::from([(key(&p, "r"), true)]))
                })
                .unwrap();
            assert_eq!(matches!(run.outcome, Outcome::Accepted { .. }), x);
            assert_eq!(calls, usize::from(x), "guard g equals input x");
        }
    }
}

#[test]
fn a_partial_classification_preserves_the_actual_task_argument() {
    let p = loaded(PARTIAL_CLASSIFICATION);
    let t = Task {
        when: None,
        ..task(&p, "t", "g", &["g"], &["r"])
    };
    let plan = ready(build(&p, &["h"], &[t]));
    for x in [false, true] {
        let entry = BTreeMap::from([(key(&p, "x"), x)]);
        for order in [Order::Semantic, Order::ReverseSemantic] {
            let run = plan
                .execute_with_tasks(&entry, order, 1000, &mut |invocation| {
                    assert_eq!(invocation.arguments, vec![(key(&p, "g"), x)]);
                    Ok(BTreeMap::from([(key(&p, "r"), true)]))
                })
                .unwrap();
            assert_eq!(matches!(run.outcome, Outcome::Accepted { .. }), x);
        }
    }
}
