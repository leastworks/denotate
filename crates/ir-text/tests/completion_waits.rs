//! Completion plans with lowerer-supplied waits: a task call that reads a
//! whole workspace element runs only after every task that can write it has
//! resolved on its path (returned, tested its guard false, or was skipped by
//! the path), whatever the values it reads.
use denotate_check::{AtomKey, GroundAtom, Limits};
use denotate_ir::QualifiedKey;
use denotate_ir_text::*;
use denotate_plan::{
    Invocation, Operation, Options, Order, Output, Task,
    completion::{Build, Outcome, Plan, Planner, Problem},
};
use std::collections::{BTreeMap, BTreeSet};

fn loaded(text: &str) -> LoadedProgram {
    let s = SourceFile::new("file:///completion-waits.den", 1, text);
    load(&ProgramMembership::single("waits", [s.uri.clone()]), &[s]).unwrap()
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
fn task(
    p: &LoadedProgram,
    name: &str,
    when: Option<&str>,
    args: &[&str],
    results: &[&str],
) -> Task {
    Task {
        key: QualifiedKey::new("", name),
        when: when.map(|w| atom(p, w)),
        arguments: args.iter().map(|a| atom(p, a)).collect(),
        results: results.iter().map(|a| atom(p, a)).collect(),
        sources: BTreeSet::new(),
    }
}
fn waits(pairs: &[(&str, &str)]) -> Vec<(QualifiedKey, QualifiedKey)> {
    pairs
        .iter()
        .map(|(r, w)| (QualifiedKey::new("", *r), QualifiedKey::new("", *w)))
        .collect()
}
fn build(
    p: &LoadedProgram,
    outputs: &[&str],
    tasks: &[Task],
    wait: &[(QualifiedKey, QualifiedKey)],
) -> std::result::Result<Build, denotate_check::CheckError> {
    Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build_with_tasks_and_waits(
        &outputs
            .iter()
            .map(|n| Output {
                atom: atom(p, n),
                priority: 0,
            })
            .collect::<Vec<_>>(),
        tasks,
        wait,
        &Options::default(),
    )
}
fn ready(b: std::result::Result<Build, denotate_check::CheckError>) -> Plan {
    match b.unwrap() {
        Build::Ready(p) => p,
        other => panic!("{other:?}"),
    }
}
const ORDERS: [Order; 3] = [
    Order::Semantic,
    Order::ReverseSemantic,
    Order::OutputPriority,
];
/// Run on `world` (missing entry inputs false); the callback log, in order.
fn run(
    p: &LoadedProgram,
    plan: &Plan,
    world: &[(&str, bool)],
    order: Order,
    answer: &dyn Fn(&Invocation) -> BTreeMap<AtomKey, bool>,
) -> (denotate_plan::completion::Execution, Vec<String>) {
    let world: BTreeMap<AtomKey, bool> = world.iter().map(|(n, v)| (key(p, n), *v)).collect();
    let entry: BTreeMap<AtomKey, bool> = plan
        .inputs()
        .iter()
        .map(|k| (k.clone(), world.get(k).copied().unwrap_or(false)))
        .collect();
    let mut log = vec![];
    let execution = plan
        .execute_with_tasks(&entry, order, 10_000, &mut |i| {
            log.push(i.task.name.to_string());
            Ok(answer(i))
        })
        .unwrap();
    (execution, log)
}
fn before(log: &[String], first: &str, then: &str) -> bool {
    let (Some(a), Some(b)) = (
        log.iter().position(|n| n == first),
        log.iter().position(|n| n == then),
    ) else {
        return false;
    };
    a < b
}

/// A whole writer of the element {A, B} and a subset writer that can add only
/// B, each under its own guard. The reader's own argument is A's membership:
/// a Boolean the subset writer cannot change.
const ELEMENT: &str = "\
    input run_whole();input run_partial();input run_reader();\
    input whole_a();input whole_b();input part_b();input observed();input also_seen();\
    relation has_a();has_a():-run_whole(),whole_a();\
    relation has_b();has_b():-run_whole(),whole_b();has_b():-run_partial(),part_b();\
    relation seen();seen():-run_reader(),observed();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
fn writers(p: &LoadedProgram) -> Vec<Task> {
    vec![
        task(p, "whole", Some("run_whole"), &[], &["whole_a", "whole_b"]),
        task(p, "partial", Some("run_partial"), &[], &["part_b"]),
    ]
}
/// Both writers supply B, so the final set is the same in either order.
fn element_answer(p: &LoadedProgram, i: &Invocation) -> BTreeMap<AtomKey, bool> {
    match i.task.name.as_ref() {
        "whole" => BTreeMap::from([(key(p, "whole_a"), true), (key(p, "whole_b"), true)]),
        "partial" => BTreeMap::from([(key(p, "part_b"), true)]),
        "reader" => BTreeMap::from([(key(p, "observed"), true)]),
        "second" => BTreeMap::from([(key(p, "also_seen"), true)]),
        other => panic!("{other}"),
    }
}

#[test]
fn a_whole_element_reader_follows_every_active_writer_even_on_a_settled_member() {
    let p = loaded(ELEMENT);
    let mut tasks = writers(&p);
    tasks.push(task(&p, "reader", None, &["has_a"], &["observed"]));
    // Only the reader's receipt is requested. Its argument uses the whole
    // writer; the subset writer is reached only through the wait.
    let waited = ready(build(
        &p,
        &["observed"],
        &tasks,
        &waits(&[("reader", "whole"), ("reader", "partial")]),
    ));
    let free = ready(build(&p, &["observed"], &tasks, &[]));
    let mut early = 0;
    for whole in [false, true] {
        for partial in [false, true] {
            let world = [("run_whole", whole), ("run_partial", partial)];
            for order in ORDERS {
                let check = |i: &Invocation| {
                    if i.task.name.as_ref() == "reader" {
                        assert_eq!(i.arguments, vec![(key(&p, "has_a"), whole)]);
                    }
                    element_answer(&p, i)
                };
                let (execution, log) = run(&p, &waited, &world, order, &check);
                let at = format!("{world:?} {order:?}: {log:?}");
                assert_eq!(
                    execution.outcome,
                    Outcome::Accepted {
                        outputs: BTreeMap::from([(key(&p, "observed"), true)])
                    },
                    "{at}"
                );
                // Each active writer exactly once, before the reader.
                assert_eq!(
                    log.iter().filter(|n| *n == "whole").count(),
                    usize::from(whole),
                    "{at}"
                );
                assert_eq!(
                    log.iter().filter(|n| *n == "partial").count(),
                    usize::from(partial),
                    "{at}"
                );
                assert_eq!(whole, before(&log, "whole", "reader"), "{at}");
                assert_eq!(partial, before(&log, "partial", "reader"), "{at}");
                // Without the wait, the subset writer, which can only add the
                // member B, is not a dependency of A's membership.
                let (_, log) = run(&p, &free, &world, order, &check);
                early += usize::from(partial && !log.iter().any(|n| n == "partial"));
            }
        }
    }
    assert!(early > 0, "the free plan never left the subset writer out");
}

#[test]
fn a_skipped_reader_demands_no_writer_and_two_readers_share_one() {
    let p = loaded(ELEMENT);
    let mut tasks = writers(&p);
    // The guarded reader takes no argument: the waits are its writers' only
    // demand. (An argument is computed before the guard is tested, so a
    // writer feeding one would run where the reader is skipped.)
    tasks.push(task(&p, "reader", Some("run_reader"), &[], &["observed"]));
    tasks.push(task(&p, "second", None, &["has_a"], &["also_seen"]));
    // A guarded reader alone demands the writers (its receipt is returned
    // through the guarded view `seen`).
    let guarded = ready(build(
        &p,
        &["seen"],
        &tasks,
        &waits(&[("reader", "whole"), ("reader", "partial")]),
    ));
    // Two readers wait for `whole`.
    let shared = ready(build(
        &p,
        &["seen", "also_seen"],
        &tasks,
        &waits(&[("reader", "whole"), ("second", "whole")]),
    ));
    for reader in [false, true] {
        for whole in [false, true] {
            for partial in [false, true] {
                let world = [
                    ("run_reader", reader),
                    ("run_whole", whole),
                    ("run_partial", partial),
                ];
                for order in ORDERS {
                    let (_, log) = run(&p, &guarded, &world, order, &|i| element_answer(&p, i));
                    let at = format!("{world:?} {order:?}: {log:?}");
                    // No writer callback for a reader that does not run.
                    assert_eq!(log.contains(&"whole".to_string()), reader && whole, "{at}");
                    assert_eq!(
                        log.contains(&"partial".to_string()),
                        reader && partial,
                        "{at}"
                    );
                    if reader {
                        assert_eq!(whole, before(&log, "whole", "reader"), "{at}");
                        assert_eq!(partial, before(&log, "partial", "reader"), "{at}");
                    }
                    let (_, log) = run(&p, &shared, &world, order, &|i| element_answer(&p, i));
                    let at = format!("{world:?} {order:?} shared: {log:?}");
                    assert_eq!(
                        log.iter().filter(|n| *n == "whole").count(),
                        usize::from(whole),
                        "{at}"
                    );
                    if whole {
                        assert!(before(&log, "whole", "second"), "{at}");
                        if reader {
                            assert!(before(&log, "whole", "reader"), "{at}");
                        }
                    }
                }
            }
        }
    }
    // An unreachable reader creates no demand: with only `second` requested
    // and no wait of its own, `reader`'s waits bring in nothing.
    let unreachable = ready(build(
        &p,
        &["also_seen"],
        &tasks,
        &waits(&[("reader", "whole"), ("reader", "partial")]),
    ));
    let names: BTreeSet<String> = unreachable
        .nodes()
        .iter()
        .filter_map(|n| match &n.operation {
            Operation::Call { call, .. } => Some(call.task.name.to_string()),
            _ => None,
        })
        .collect();
    // `whole` feeds `second`'s argument; `partial` would come only from the
    // unreachable reader's wait.
    assert_eq!(
        names,
        BTreeSet::from(["second".to_string(), "whole".to_string()])
    );
}

#[test]
fn a_wait_resolves_on_a_static_skip_a_runtime_skip_and_an_empty_return() {
    // `never` has no rules: `quiet` is skipped on every path and has no node.
    // H reads the reader's receipt: the reader runs before acceptance.
    for (h, hypothesis) in [
        ("", ""),
        ("relation h();h():-!observed();", "hypothesis:h;"),
    ] {
        let p = loaded(&format!(
            "input run_partial();input part_b();input quiet_b();input observed();relation never();\
             relation has_b();has_b():-run_partial(),part_b();has_b():-never(),quiet_b();{h}\
             verification v{{semantics:completion;{hypothesis}decisions:[];assumptions:[];obligations:[];}}"
        ));
        let tasks = [
            task(&p, "partial", Some("run_partial"), &[], &["part_b"]),
            task(&p, "quiet", Some("never"), &[], &["quiet_b"]),
            task(&p, "reader", None, &["has_b"], &["observed"]),
        ];
        let plan = ready(build(
            &p,
            &["observed"],
            &tasks,
            &waits(&[("reader", "partial"), ("reader", "quiet")]),
        ));
        let calls: Vec<String> = plan
            .nodes()
            .iter()
            .filter_map(|n| match &n.operation {
                Operation::Call { call, .. } => Some(call.task.name.to_string()),
                _ => None,
            })
            .collect();
        assert!(!calls.contains(&"quiet".to_string()), "{calls:?}");
        for partial in [false, true] {
            for contributes in [false, true] {
                for order in ORDERS {
                    let world = [("run_partial", partial)];
                    let (execution, log) =
                        run(&p, &plan, &world, order, &|i| match i.task.name.as_ref() {
                            "partial" => BTreeMap::from([(key(&p, "part_b"), contributes)]),
                            "reader" => {
                                assert_eq!(
                                    i.arguments,
                                    vec![(key(&p, "has_b"), partial && contributes)]
                                );
                                BTreeMap::from([(key(&p, "observed"), partial && contributes)])
                            }
                            other => panic!("{other}"),
                        });
                    let at = format!("{h} {world:?} {contributes} {order:?}: {log:?}");
                    assert_eq!(partial, before(&log, "partial", "reader"), "{at}");
                    let events: Vec<(String, bool)> = execution
                        .tasks
                        .iter()
                        .map(|e| (e.task.name.to_string(), e.invoked))
                        .collect();
                    // A runtime skip records the event before the reader.
                    assert_eq!(events[0], ("partial".to_string(), partial), "{at}");
                    assert_eq!(events.last().unwrap().0, "reader", "{at}");
                    let accepted = matches!(execution.outcome, Outcome::Accepted { .. });
                    assert_eq!(accepted, h.is_empty() || !(partial && contributes), "{at}");
                }
            }
        }
    }
}

#[test]
fn a_transitive_wait_runs_its_writers_before_the_rejection_decision() {
    let p = loaded("input arg(); input written(); input middle_done(); input answer();
        relation h(); h() :- answer();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let mut tasks = vec![
        task(&p, "writer", None, &["arg"], &["written"]),
        task(&p, "middle", None, &[], &["middle_done"]),
        task(&p, "reader", None, &[], &["answer"]),
    ];
    let edges = waits(&[("reader", "middle"), ("middle", "writer")]);
    for _ in 0..2 {
        let plan = ready(build(&p, &["h"], &tasks, &edges));
        for arg in [false, true] {
            for accepts in [false, true] {
                for order in ORDERS {
                    let (execution, log) = run(&p, &plan, &[("arg", arg)], order, &|call| {
                        let value = match call.task.name.as_ref() {
                            "writer" => {
                                assert_eq!(call.arguments, [(key(&p, "arg"), arg)]);
                                false
                            }
                            "middle" => false,
                            "reader" => accepts,
                            other => panic!("{other}"),
                        };
                        BTreeMap::from([(call.results.first().unwrap().clone(), value)])
                    });
                    assert_eq!(log, ["writer", "middle", "reader"]);
                    assert_eq!(
                        matches!(execution.outcome, Outcome::Accepted { .. }),
                        accepts
                    );
                }
            }
        }
        tasks.reverse();
    }
}

#[test]
fn exclusive_readers_may_wait_on_each_other_but_active_ones_may_not() {
    let p = loaded(
        "input g();input left_r();input right_r();\
         relation not_g();not_g():-!g();\
         relation left_seen();left_seen():-g(),left_r();\
         relation right_seen();right_seen():-not_g(),right_r();\
         verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let pair = |left: Option<&str>, right: Option<&str>| {
        vec![
            task(&p, "left", left, &[], &["left_r"]),
            task(&p, "right", right, &[], &["right_r"]),
        ]
    };
    let both = waits(&[("left", "right"), ("right", "left")]);
    // Exclusive guards: on each path one reader is skipped and resolves the
    // other's wait.
    let exclusive = ready(build(
        &p,
        &["left_seen", "right_seen"],
        &pair(Some("g"), Some("not_g")),
        &both,
    ));
    for g in [false, true] {
        for order in ORDERS {
            let (_, log) = run(&p, &exclusive, &[("g", g)], order, &|i| {
                let r = if i.task.name.as_ref() == "left" {
                    "left_r"
                } else {
                    "right_r"
                };
                BTreeMap::from([(key(&p, r), true)])
            });
            let expected = if g { "left" } else { "right" };
            assert_eq!(log, vec![expected.to_string()], "{g} {order:?}");
        }
    }
    // Both always active and each waiting for the other: unresolved.
    let result = build(&p, &["left_r", "right_r"], &pair(None, None), &both).unwrap();
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let problems = match problem.as_ref() {
        Problem::Paths { problems, .. } => problems.iter().collect(),
        other => vec![other],
    };
    assert!(
        problems
            .iter()
            .all(|p| matches!(p, Problem::Unresolved { .. })),
        "{problems:?}"
    );
}

#[test]
fn conflicting_writers_both_resolve_before_the_reader_in_either_order() {
    // The whole writer writes {A}, the subset writer adds B: in the legacy
    // runtime the order of the two writes can matter. The plan requires both
    // before the reader and imposes no winner or writer order.
    let p = loaded(ELEMENT);
    let mut tasks = writers(&p);
    tasks.push(task(&p, "reader", None, &["has_a", "has_b"], &["observed"]));
    let plan = ready(build(
        &p,
        &["observed"],
        &tasks,
        &waits(&[("reader", "whole"), ("reader", "partial")]),
    ));
    let mut orders = BTreeSet::new();
    for order in ORDERS {
        let (_, log) = run(
            &p,
            &plan,
            &[("run_whole", true), ("run_partial", true)],
            order,
            &|i| match i.task.name.as_ref() {
                "whole" => {
                    BTreeMap::from([(key(&p, "whole_a"), true), (key(&p, "whole_b"), false)])
                }
                "partial" => BTreeMap::from([(key(&p, "part_b"), true)]),
                _ => BTreeMap::from([(key(&p, "observed"), true)]),
            },
        );
        assert!(
            before(&log, "whole", "reader") && before(&log, "partial", "reader"),
            "{log:?}"
        );
        orders.insert(before(&log, "whole", "partial"));
    }
    assert_eq!(orders, BTreeSet::from([false, true]));
}

#[test]
fn waits_are_validated_deduplicated_and_exported_as_prerequisites() {
    let p = loaded(ELEMENT);
    let mut tasks = writers(&p);
    tasks.push(task(&p, "reader", None, &["has_a"], &["observed"]));
    for bad in [
        &[("reader", "nobody")][..],
        &[("nobody", "whole")],
        &[("reader", "reader")],
    ] {
        assert!(
            matches!(
                build(&p, &["observed"], &tasks, &waits(bad)),
                Err(denotate_check::CheckError::InvalidRequest(_))
            ),
            "{bad:?}"
        );
    }
    let once = ready(build(
        &p,
        &["observed"],
        &tasks,
        &waits(&[("reader", "whole")]),
    ));
    let twice = ready(build(
        &p,
        &["observed"],
        &tasks,
        &waits(&[("reader", "whole"), ("reader", "whole")]),
    ));
    assert_eq!(once.to_json().to_string(), twice.to_json().to_string());
    // No waits: the same plan as `build_with_tasks`.
    let none = ready(build(&p, &["observed"], &tasks, &[]));
    let plain = Planner::prepare(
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
            atom: atom(&p, "observed"),
            priority: 0,
        }],
        &tasks,
        &Options::default(),
    )
    .unwrap();
    let Build::Ready(plain) = plain else { panic!() };
    assert_eq!(none.to_json().to_string(), plain.to_json().to_string());
    // The reader's call node waits for the writer's representative result,
    // which is not one of its arguments.
    let reader = once
        .nodes()
        .into_iter()
        .find(|n| matches!(&n.operation, Operation::Call { call, .. } if call.task.name.as_ref() == "reader"))
        .unwrap();
    let Operation::Call { call, .. } = &reader.operation else {
        unreachable!()
    };
    assert!(reader.inputs.contains(&key(&p, "whole_a")));
    assert!(!call.arguments.contains(&key(&p, "whole_a")));
    let json = once.to_json();
    let nodes = json["plan"]["next"]["accepted"]["nodes"]
        .as_array()
        .unwrap();
    let exported = nodes
        .iter()
        .find(|n| n["operation"]["task"]["name"] == "reader")
        .unwrap();
    let writer_key = denotate_plan::atom_json(&key(&p, "whole_a"));
    assert!(exported["inputs"].as_array().unwrap().contains(&writer_key));
    assert!(
        !exported["operation"]["arguments"]
            .as_array()
            .unwrap()
            .contains(&writer_key)
    );
    // The edge holds when the writer's representative result is false, or
    // unset because the writer's guard was false.
    for (whole, a) in [(true, false), (false, false)] {
        for order in ORDERS {
            let (_, log) = run(&p, &once, &[("run_whole", whole)], order, &|i| match i
                .task
                .name
                .as_ref()
            {
                "whole" => BTreeMap::from([(key(&p, "whole_a"), a), (key(&p, "whole_b"), false)]),
                _ => BTreeMap::from([(key(&p, "observed"), true)]),
            });
            assert_eq!(whole, before(&log, "whole", "reader"), "{log:?}");
        }
    }
}
