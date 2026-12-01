//! Every applicable task runs: a declared task whose guard holds is called
//! once on an accepted message, whether or not anything reads its results.
//! Calls the accept/reject decision needs on a path run before acceptance (and
//! so on messages that then reject); every other call runs after acceptance.
use denotate_check::{AtomKey, GroundAtom, Limits};
use denotate_ir::QualifiedKey;
use denotate_ir_text::*;
use denotate_plan::{
    Invocation, Operation, Options, Order, Output, Task,
    completion::{Accepted, AcceptedNext, Build, Next, Outcome, Plan, Planner, Region},
};
use std::collections::{BTreeMap, BTreeSet};

fn loaded(text: &str) -> LoadedProgram {
    let s = SourceFile::new("file:///applicable.den", 1, text);
    load(
        &ProgramMembership::single("applicable", [s.uri.clone()]),
        &[s],
    )
    .unwrap()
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
fn task(p: &LoadedProgram, name: &str, when: &str, results: &[&str]) -> Task {
    Task {
        key: QualifiedKey::new("", name),
        when: Some(atom(p, when)),
        arguments: vec![],
        results: results.iter().map(|a| atom(p, a)).collect(),
        sources: BTreeSet::new(),
    }
}
/// The tasks with a call node in classification regions, and in accepted
/// regions.
fn placement(plan: &Plan) -> (BTreeSet<String>, BTreeSet<String>) {
    fn calls<'a>(nodes: impl Iterator<Item = &'a denotate_plan::Node>, out: &mut BTreeSet<String>) {
        for n in nodes {
            if let Operation::Call { call, .. } = &n.operation {
                out.insert(call.task.name.to_string());
            }
        }
    }
    fn accepted(a: &Accepted, out: &mut BTreeSet<String>) {
        calls(a.nodes.values(), out);
        if let AcceptedNext::Split {
            then, otherwise, ..
        } = &a.next
        {
            accepted(then, out);
            accepted(otherwise, out);
        }
    }
    fn region(r: &Region, early: &mut BTreeSet<String>, late: &mut BTreeSet<String>) {
        calls(r.nodes.values(), early);
        match &r.next {
            Next::Split {
                then, otherwise, ..
            } => {
                region(then, early, late);
                region(otherwise, early, late);
            }
            Next::Leaf { accepted: a, .. } => {
                if let Some(a) = a {
                    accepted(a, late);
                }
            }
        }
    }
    let (mut early, mut late) = (BTreeSet::new(), BTreeSet::new());
    region(plan.root(), &mut early, &mut late);
    (early, late)
}

/// H reads `t`'s first result where `x` holds; `t`'s second result is read by
/// nothing. `u` is read by nothing. `t` waits for the writer `w` (an
/// order-only predecessor). Where `x` is false the decision bypasses `t` and
/// rejects.
const PROGRAM: &str = "\
    input x();input g();input g2();input r1();input r2();input s();input w_out();\
    relation h();h():-x(),g(),r1();\
    verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";

#[test]
fn every_applicable_task_runs_where_the_decision_places_it() {
    let p = loaded(PROGRAM);
    let tasks = [
        task(&p, "t", "g", &["r1", "r2"]),
        task(&p, "u", "g", &["s"]),
        task(&p, "w", "g2", &["w_out"]),
    ];
    let plan = match Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build_with_tasks_and_waits(
        &[Output {
            atom: atom(&p, "h"),
            priority: 0,
        }],
        &tasks,
        &[(QualifiedKey::new("", "t"), QualifiedKey::new("", "w"))],
        &Options::default(),
    )
    .unwrap()
    {
        Build::Ready(plan) => plan,
        other => panic!("{other:?}"),
    };
    // The decision needs `t` (and its predecessor `w`); nothing needs `u`.
    let (early, late) = placement(&plan);
    assert!(early.contains("t") && early.contains("w"), "{early:?}");
    assert!(
        !early.contains("u") && late.contains("u"),
        "{early:?} {late:?}"
    );
    let mut seen = BTreeSet::new();
    for bits in 0..16 {
        let [x, g, g2, answer] = [0, 1, 2, 3].map(|i| bits & (1 << i) != 0);
        let entry: BTreeMap<AtomKey, bool> = [("x", x), ("g", g), ("g2", g2)]
            .into_iter()
            .map(|(n, v)| (key(&p, n), v))
            .filter(|(k, _)| plan.inputs().contains(k))
            .collect();
        for order in [
            Order::Semantic,
            Order::ReverseSemantic,
            Order::OutputPriority,
        ] {
            let mut log = vec![];
            let run = plan
                .execute_with_tasks(&entry, order, 10_000, &mut |i: &Invocation| {
                    log.push(i.task.name.to_string());
                    Ok(match i.task.name.as_ref() {
                        "t" => BTreeMap::from([(key(&p, "r1"), answer), (key(&p, "r2"), true)]),
                        "u" => BTreeMap::from([(key(&p, "s"), true)]),
                        _ => BTreeMap::from([(key(&p, "w_out"), true)]),
                    })
                })
                .unwrap();
            let at = format!("x={x} g={g} g2={g2} r1={answer} {order:?}: {log:?}");
            let accepted = matches!(run.outcome, Outcome::Accepted { .. });
            assert_eq!(accepted, x && g && answer, "{at}");
            let count = |t: &str| log.iter().filter(|n| *n == t).count();
            // Where the decision needs `t`: called, also when the message
            // then rejects; its predecessor first. Where the decision
            // bypasses it (x false), nothing runs before the rejection.
            assert_eq!(count("t"), usize::from(x && g), "{at}");
            assert_eq!(count("w"), usize::from(x && g && g2), "{at}");
            if count("w") == 1 {
                let position = |t: &str| log.iter().position(|n| n == t).unwrap();
                assert!(position("w") < position("t"), "{at}");
            }
            // Nothing reads `u`: it runs on accepted messages where it applies,
            // on no rejected one.
            assert_eq!(count("u"), usize::from(accepted && g), "{at}");
            seen.insert((accepted, x, g, count("t")));
        }
    }
    // A rejecting message that needed `t`, one that bypassed it, and accepted
    // messages all occurred.
    assert!(seen.contains(&(false, true, true, 1)) && seen.contains(&(false, false, true, 0)));
    assert!(seen.contains(&(true, true, true, 1)));
}

#[test]
fn an_applicable_task_without_hypothesis_runs_once_on_every_message() {
    // No H: every permitted message is accepted, so every applicable task
    // runs after acceptance, including one whose result nobody reads.
    let p = loaded(
        "input a();input b();input ra();input rb();relation out();out():-a(),ra();\
         verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let plan = match Planner::prepare(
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
            atom: atom(&p, "out"),
            priority: 0,
        }],
        &[
            task(&p, "read", "a", &["ra"]),
            task(&p, "unread", "b", &["rb"]),
        ],
        &Options::default(),
    )
    .unwrap()
    {
        Build::Ready(plan) => plan,
        other => panic!("{other:?}"),
    };
    for a in [false, true] {
        for b in [false, true] {
            let entry: BTreeMap<AtomKey, bool> = [("a", a), ("b", b)]
                .into_iter()
                .map(|(n, v)| (key(&p, n), v))
                .filter(|(k, _)| plan.inputs().contains(k))
                .collect();
            for order in [
                Order::Semantic,
                Order::ReverseSemantic,
                Order::OutputPriority,
            ] {
                let mut log = vec![];
                plan.execute_with_tasks(&entry, order, 10_000, &mut |i: &Invocation| {
                    log.push(i.task.name.to_string());
                    let r = if i.task.name.as_ref() == "read" {
                        "ra"
                    } else {
                        "rb"
                    };
                    Ok(BTreeMap::from([(key(&p, r), true)]))
                })
                .unwrap();
                let mut expected = vec![];
                if a {
                    expected.push("read".to_string());
                }
                if b {
                    expected.push("unread".to_string());
                }
                let mut log = log;
                log.sort();
                assert_eq!(log, expected, "a={a} b={b} {order:?}");
            }
        }
    }
}
