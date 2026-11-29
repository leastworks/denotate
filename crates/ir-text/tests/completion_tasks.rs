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
/// exists, and each output's values over interpretations of its cone and C(H)
/// with H.
fn semantic(
    p: &LoadedProgram,
    observation: &BTreeMap<String, bool>,
    outputs: &[&str],
) -> (bool, BTreeMap<String, BTreeSet<bool>>) {
    let id = |n: &str| p.corpus.relations().find(|r| r.name == n).unwrap().id;
    let derived: Vec<String> = p
        .corpus
        .relations()
        .map(|r| r.name.clone())
        .filter(|n| !observation.contains_key(n))
        .collect();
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
    let class = closure(&["h"]);
    let mut accepts = false;
    let mut values_of: BTreeMap<String, BTreeSet<bool>> = outputs
        .iter()
        .map(|o| (o.to_string(), BTreeSet::new()))
        .collect();
    for d in 0..1usize << derived.len() {
        let mut values: BTreeMap<_, bool> = observation.iter().map(|(n, v)| (id(n), *v)).collect();
        for (i, n) in derived.iter().enumerate() {
            values.insert(id(n), d & (1 << i) != 0);
        }
        if !values[&id("h")] {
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
                .filter(|r| !observation.keys().any(|n| id(n) == **r))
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
/// Every node in the trace reads only entry inputs and values published earlier
/// in the trace (a call publishes all its results at once).
fn assert_trace_before_use(plan: &Plan, trace: &[AtomKey], entry: &BTreeMap<AtomKey, bool>) {
    let nodes: BTreeMap<&AtomKey, &denotate_plan::Node> =
        plan.nodes().into_iter().map(|n| (&n.id, n)).collect();
    let mut published: BTreeSet<AtomKey> = entry.keys().cloned().collect();
    for id in trace {
        let n = nodes[id];
        for k in &n.inputs {
            assert!(
                published.contains(k),
                "{id:?} read {k:?} before it was published"
            );
        }
        published.extend(n.outputs());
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

#[test]
fn a_parent_task_result_drives_a_child_guard_and_agrees_with_the_equations() {
    let p = loaded(CONTROL);
    let tasks = control_tasks(&p);
    let plan = ready(build(&p, &OUTPUTS, &tasks));
    let produced: BTreeSet<AtomKey> = RESULTS.iter().map(|n| key(&p, n)).collect();
    assert_eq!(plan.produced_inputs(), &produced);
    assert!(plan.inputs().is_disjoint(&produced));
    let mut consumed = false;
    for bits in 0..1usize << ENTRY.len() {
        let world: BTreeMap<String, bool> = ENTRY
            .iter()
            .enumerate()
            .map(|(i, n)| (n.to_string(), bits & (1 << i) != 0))
            .collect();
        let entry: BTreeMap<AtomKey, bool> = world.iter().map(|(n, v)| (key(&p, n), *v)).collect();
        for order in [Order::Semantic, Order::ReverseSemantic] {
            let run = plan
                .execute_with_tasks(&entry, order, 100_000, &mut |i| callback(&p, i))
                .unwrap();
            let at = format!("{world:?} {order:?}: {run:?}");
            // At most one call per task on a path; results only from calls.
            let called: Vec<&str> = run.tasks.iter().map(|e| e.task.name.as_ref()).collect();
            let unique: BTreeSet<&str> = called.iter().copied().collect();
            assert_eq!(unique.len(), called.len(), "{at}");
            assert!(run.tasks.iter().all(|e| e.invoked), "{at}");
            assert_trace_before_use(&plan, &run.trace, &entry);
            let accepted = matches!(run.outcome, Outcome::Accepted { .. });
            // The parent runs exactly when its guard holds; processing calls never
            // follow a rejection; the skipped writer never runs.
            assert_eq!(unique.contains("lookup"), world["kind"], "{at}");
            assert!(accepted || !unique.contains("enrich"), "{at}");
            assert!(!unique.contains("fallback"), "{at}");
            if accepted {
                assert!(unique.contains("annotate"), "{at}");
            }
            // The child guard consumed the callback result.
            if unique.contains("lookup") {
                let call = run
                    .trace
                    .iter()
                    .position(|k| *k == key(&p, "looked_up"))
                    .expect("the call node is keyed by its smallest result");
                let guard = run.trace.iter().position(|k| *k == key(&p, "recognized"));
                consumed |= guard.is_some_and(|g| g > call);
            }
            // Every permitted completion of the entry inputs and the returned
            // results gives the runtime classification and outputs; one exists.
            let returned: BTreeMap<String, bool> = run
                .tasks
                .iter()
                .flat_map(|e| e.results.iter())
                .map(|(k, v)| {
                    let name = RESULTS.iter().find(|n| key(&p, n) == *k).unwrap();
                    (name.to_string(), *v)
                })
                .collect();
            let free: Vec<&str> = RESULTS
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
                // W: `need` requires fallback_out.
                if !observation["fallback_out"] {
                    continue;
                }
                permitted += 1;
                let (accepts, values) = semantic(&p, &observation, &OUTPUTS);
                assert_eq!(accepts, accepted, "{at} at {observation:?}");
                if let Outcome::Accepted { outputs } = &run.outcome {
                    for o in OUTPUTS {
                        assert_eq!(
                            values[o],
                            BTreeSet::from([outputs[&key(&p, o)]]),
                            "{at} at {observation:?}: {o}"
                        );
                    }
                }
            }
            assert!(permitted > 0, "{at}: no permitted completion");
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
    let calls: BTreeSet<String> = plan
        .nodes()
        .iter()
        .filter_map(|n| match &n.operation {
            denotate_plan::Operation::Call { call, inactive } => {
                assert!(!inactive && call.when.is_none());
                Some(call.task.name.to_string())
            }
            _ => None,
        })
        .collect();
    // The skipped writer has no call anywhere in the plan.
    assert_eq!(
        calls,
        BTreeSet::from(["annotate", "enrich", "lookup"].map(String::from))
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
            assert_eq!(run.tasks.len(), usize::from(entry));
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
