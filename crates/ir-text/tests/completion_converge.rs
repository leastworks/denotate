//! Plan 010 Batch 8 controls (asks 41 to 44): converging on the wait cycles
//! before a split. Each new behaviour is compared with its switch off, and
//! every permitted assignment replays in both execution orders.
mod layer_one;
use denotate_ir_text::LoadedProgram;
use denotate_plan::{
    Options,
    completion::{Build, Event, Problem, Step},
};
use layer_one::*;
use std::collections::BTreeSet;

fn built_with_events(p: &LoadedProgram, options: &Options) -> (Build, Vec<String>) {
    let (build, events) = denotate_plan::completion::Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &denotate_check::Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build_with_events(options)
    .unwrap();
    (build, events.into_iter().map(|e: Event| e.what).collect())
}

fn position(events: &[String], prefix: &str) -> Option<usize> {
    events.iter().position(|e| e.starts_with(prefix))
}

fn ready_plan(
    p: &LoadedProgram,
    build: Build,
    events: &[String],
) -> denotate_plan::completion::Plan {
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    let _ = p;
    plan
}

/// A frontier knot m/n cut by a split on s, and a self-loop z downstream
/// of it that can only be false (w2 holds wherever m does).
const DOWNSTREAM_CONSTANT: &str = "input y();
     relation s(); s() :- y(); relation m(); relation n();
     m() :- s(), !n(); n() :- !s(), !m();
     relation w2(); w2() :- m(); relation z(); z() :- !z(), m(), !w2();
     verification v { semantics: completion; assumptions: []; obligations: []; }";

#[test]
fn a_wait_cycle_constant_is_proved_before_a_split() {
    // Ask 41: z is in a wait cycle off the frontier. The converging pass
    // proves it at the root, before the split on s; without it z waits for
    // the arm where the split has cut the knot.
    let p = loaded(DOWNSTREAM_CONSTANT);
    let on = Options {
        converge_before_split: true,
        ..Options::default()
    };
    let (build, events) = built_with_events(&p, &on);
    let proved = position(&events, "cycle proofs at []: 1 components")
        .unwrap_or_else(|| panic!("{events:#?}"));
    assert!(events[proved].ends_with(", installed"), "{events:#?}");
    let split = position(&events, "split on s at []").unwrap_or_else(|| panic!("{events:#?}"));
    assert!(proved < split, "{events:#?}");
    let plan = ready_plan(&p, build, &events);
    assert_eq!(validate_all(&p, &plan), 2);
    let (build, events) = built_with_events(&p, &Options::default());
    assert!(position(&events, "cycle proofs").is_none(), "{events:#?}");
    let plan = ready_plan(&p, build, &events);
    assert_eq!(validate_all(&p, &plan), 2);
}

/// A designated d in a wait cycle downstream of the m/n knot; H needs d.
fn designated_downstream(rule: &str) -> String {
    format!(
        "input y(); input r();
         relation s(); s() :- y(); relation m(); relation n();
         m() :- s(), !n(); n() :- !s(), !m();
         relation d(); {rule}
         relation h(); h() :- d(), r();
         verification v {{ semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }}"
    )
}

#[test]
fn a_designated_wait_cycle_fact_is_chosen_under_h_before_a_split() {
    // Ask 42: d is not on the frontier (it reads the knot). Chosen over the
    // wait cycle, d = true is installed at the root; at the fallback, only
    // after the split on s.
    let p = loaded(&designated_downstream("d() :- d(); d() :- m(), !m();"));
    let settles = Some(BTreeSet::from([key(&p, "d", &[]).relation]));
    let on = Options {
        cycle_under_hypothesis: true,
        hypothesis_settles: settles.clone(),
        ..Options::default()
    };
    for validate_lowering in [false, true] {
        let (build, events) = built_with_events(
            &p,
            &Options {
                validate_lowering,
                ..on.clone()
            },
        );
        let chosen = position(&events, "check 1 at []").unwrap_or_else(|| panic!("{events:#?}"));
        assert!(
            position(&events, "split on ").is_none_or(|split| chosen < split),
            "{events:#?}"
        );
        let plan = ready_plan(&p, build, &events);
        assert_eq!(validate_all(&p, &plan), 4);
    }
    let (build, events) = built_with_events(
        &p,
        &Options {
            hypothesis_settles: settles,
            ..Options::default()
        },
    );
    let split = position(&events, "split on s at []").unwrap_or_else(|| panic!("{events:#?}"));
    let fallback = position(&events, "fallback under H").unwrap_or_else(|| panic!("{events:#?}"));
    assert!(split < fallback, "{events:#?}");
    let plan = ready_plan(&p, build, &events);
    assert_eq!(validate_all(&p, &plan), 4);
}

#[test]
fn an_early_choice_under_h_meets_check_2_validation_on_its_literal() {
    // d = d AND m can be true only where s is: chosen at the root, check 2
    // fails on an input with s false, and validation names d and that input.
    let p = loaded(&designated_downstream("d() :- d(), m();"));
    let d = key(&p, "d", &[]);
    let options = Options {
        cycle_under_hypothesis: true,
        validate_lowering: true,
        hypothesis_settles: Some(BTreeSet::from([d.relation.clone()])),
        ..Options::default()
    };
    let (build, events) = built_with_events(&p, &options);
    let Build::Problems(problems) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    let y = ground(&p, "y", &[]);
    assert!(
        problems.iter().any(|q| matches!(q,
            Problem::LoweringViolation { promise: "check 2", literals, observation, .. }
                if literals.iter().any(|(k, v)| *k == d && *v)
                    && observation.absent.contains(&y))),
        "{problems:#?}"
    );
}

/// f = a AND NOT o in a cycle with o and k; o needs NOT a (in `implied`).
fn implied_cycle(o: &str) -> String {
    format!(
        "input x(); input w(); input y();
         relation a(); a() :- x();
         relation f(); f() :- a(), !o();
         relation o(); {o}
         relation k(); k() :- f(), y();
         verification v {{ semantics: completion; assumptions: []; obligations: []; }}"
    )
}

#[test]
fn an_implied_premise_computes_a_cycle_fact_without_a_split() {
    // Ask 43: on every run a implies NOT o, so f = a, computed with its
    // implied premise recorded; k and o follow by rules. With o free of a,
    // the counterexample a, o refuses it and the planner splits.
    let p = loaded(&implied_cycle("o() :- !a(), w(); o() :- !a(), k();"));
    let on = Options {
        implied_premises: true,
        ..Options::default()
    };
    let f = key(&p, "f", &[]);
    let o = key(&p, "o", &[]);
    let (build, events) = built_with_events(&p, &on);
    assert!(
        events
            .iter()
            .any(|e| e.starts_with("implied premises at []: ") && e.contains(" 1 computed")),
        "{events:#?}"
    );
    let plan = ready_plan(&p, build, &events);
    assert_eq!(plan.splits(), 0);
    assert!(
        steps_of(plan.root()).iter().any(|s| matches!(s,
            Step::Compute { fact, implied, prerequisites, .. }
                if *fact == f
                    && implied.len() == 1
                    && implied[0].1 == vec![(o.clone(), false)]
                    && prerequisites.contains(&key(&p, "a", &[])))),
        "{plan:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 8);
    assert!(
        plan.to_json()["plan"]
            .to_string()
            .contains("\"implied\":[{")
    );
    // Grouped existence (ask 45) gives the same plan.
    let (build, events) = built_with_events(
        &p,
        &Options {
            grouped_existence: true,
            ..on.clone()
        },
    );
    let grouped = ready_plan(&p, build, &events);
    assert_eq!(grouped.root(), plan.root());
    // A counterexample on a reachable input refuses the formula.
    let free = loaded(&implied_cycle("o() :- w(); o() :- !a(), k();"));
    let (build, events) = built_with_events(&free, &on);
    assert!(
        !events
            .iter()
            .any(|e| e.starts_with("implied premises at []: ") && e.contains(" 1 computed")),
        "{events:#?}"
    );
    let plan = ready_plan(&free, build, &events);
    assert!(plan.splits() > 0);
    assert_eq!(validate_all(&free, &plan), 8);
    // Over the bound, the fact is skipped and reported.
    let (_, events) = built_with_events(
        &p,
        &Options {
            implied_max_open: 0,
            ..on
        },
    );
    assert!(
        events
            .iter()
            .any(|e| e.starts_with("implied premises at []: 0 asked")
                && e.contains("skipped over 0")),
        "{events:#?}"
    );
}

#[test]
fn ranking_probes_target_the_wait_cycle() {
    // Ask 44: with a wait cycle, B1's targets are its facts; without the
    // switch, the frontier's.
    let p = loaded(&designated_downstream("d() :- d(); d() :- m(), !m();"));
    let designated = Options {
        hypothesis_settles: Some(BTreeSet::from([key(&p, "d", &[]).relation])),
        ..Options::default()
    };
    let (build, events) = built_with_events(
        &p,
        &Options {
            cycle_probes: true,
            ..designated.clone()
        },
    );
    assert!(
        position(&events, "ranking probes at [] over")
            .is_some_and(|i| events[i].contains("heavy cycle facts")),
        "{events:#?}"
    );
    let plan = ready_plan(&p, build, &events);
    assert_eq!(validate_all(&p, &plan), 4);
    let (_, events) = built_with_events(&p, &designated);
    assert!(
        position(&events, "ranking probes at [] over")
            .is_some_and(|i| events[i].contains("heavy frontier facts")),
        "{events:#?}"
    );
}

#[test]
fn batched_frontier_forcing_installs_what_each_scope_forces() {
    // Ask 45: two frontier self-loops, each forced false in its own scope,
    // forced in one batch; the plan is the one scope-by-scope forcing gives.
    let p = loaded(
        "input x(); input y();
         relation u1(); u1() :- x(); u1() :- !x();
         relation u2(); u2() :- y(); u2() :- !y();
         relation z1(); z1() :- !z1(), !u1();
         relation z2(); z2() :- !z2(), !u2();
         relation r(); r() :- z1(), x(); r() :- z2(), y();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (build, events) = built_with_events(&p, &Options::default());
    let plain = ready_plan(&p, build, &events);
    let asked = |events: &[String]| {
        events
            .iter()
            .filter(|e| e.starts_with("proofs at ") || e.starts_with("cycle proofs"))
            .count()
    };
    let plain_asked = asked(&events);
    let (build, events) = built_with_events(
        &p,
        &Options {
            batch_frontier_forcing: true,
            ..Options::default()
        },
    );
    let batched = ready_plan(&p, build, &events);
    assert_eq!(batched.root(), plain.root());
    assert_eq!(validate_all(&p, &batched), 4);
    assert!(asked(&events) <= plain_asked, "{events:#?}");
}

#[test]
fn cheaper_questions_keep_the_answers_and_the_splits() {
    // Ask 45 against its reference: with asks 41 to 44 on, every fixture
    // takes the same splits and replays, with the cheaper questions off and
    // on.
    let splits = |events: &[String]| -> Vec<String> {
        events
            .iter()
            .filter(|e| e.starts_with("split on "))
            .map(|e| e.split(':').next().unwrap().to_string())
            .collect()
    };
    let fixtures: Vec<(String, Option<&str>)> = vec![
        (DOWNSTREAM_CONSTANT.to_string(), None),
        (
            designated_downstream("d() :- d(); d() :- m(), !m();"),
            Some("d"),
        ),
        (implied_cycle("o() :- !a(), w(); o() :- !a(), k();"), None),
        (implied_cycle("o() :- w(); o() :- !a(), k();"), None),
    ];
    for (source, designated) in fixtures {
        let p = loaded(&source);
        let mut reference = Options {
            converge_before_split: true,
            cycle_under_hypothesis: true,
            implied_premises: true,
            cycle_probes: true,
            ..Options::default()
        };
        if let Some(d) = designated {
            reference.hypothesis_settles = Some(BTreeSet::from([key(&p, d, &[]).relation]));
        }
        let cheaper = Options {
            grouped_existence: true,
            batch_frontier_forcing: true,
            reuse_cycle_and_probes: true,
            retained_witnesses: true,
            ..reference.clone()
        };
        let (build, before) = built_with_events(&p, &reference);
        let plain = ready_plan(&p, build, &before);
        let (build, after) = built_with_events(&p, &cheaper);
        let fast = ready_plan(&p, build, &after);
        assert_eq!(splits(&before), splits(&after), "{source}");
        assert_eq!(plain.splits(), fast.splits(), "{source}");
        assert_eq!(
            validate_all(&p, &plain),
            validate_all(&p, &fast),
            "{source}"
        );
        assert!(
            after.iter().any(|e| e.starts_with("cheaper questions: ")),
            "{after:#?}"
        );
    }
}

#[test]
fn an_implied_formula_preserves_the_event_before_a_decided_result_alternative() {
    // One alternative is ready but still needs fire before reading raw.
    // In the other, x implies !o, so f can be scheduled before k and o.
    let p = loaded(
        "input x(); input w(); input y(); input raw() result;
         relation fire() event; fire();
         relation f(); f() :- fire(), raw(); f() :- x(), !o();
         relation o(); o() :- !x(), w(); o() :- !x(), k();
         relation k(); k() :- f(), y();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let options = Options {
        implied_premises: true,
        ..Default::default()
    };
    let plan = ready(&p, &options);
    let f = key(&p, "f", &[]);
    assert!(
        plan.root().steps.iter().any(|step| matches!(
            step, Step::Compute { fact, implied, .. } if fact == &f && !implied.is_empty()
        )),
        "{}",
        outline(plan.root())
    );
    assert_eq!(validate_all(&p, &plan), 16);
    let inputs = ["x", "w", "y", "raw"]
        .map(|a| (key(&p, a, &[]), false))
        .into();
    let fire = key(&p, "fire", &[]);
    let raw = key(&p, "raw", &[]);
    for order in [
        denotate_plan::Order::Semantic,
        denotate_plan::Order::ReverseSemantic,
    ] {
        let run = plan.execute(&inputs, order, 1 << 20).unwrap();
        let producer = run.trace.iter().position(|a| a == &fire).unwrap();
        let read = run.reads.iter().find(|(_, a)| a == &raw).unwrap().0;
        assert!(
            producer < read,
            "read at {read}, producer at {producer}, {order:?}"
        );
    }
}

#[test]
fn a_paused_implication_pass_can_finish_at_the_split_limit() {
    let p = loaded(&implied_cycle("o() :- !a(), w(); o() :- !a(), k();"));
    for sweep_questions in [None, Some(1)] {
        let options = Options {
            implied_premises: true,
            sweep_questions,
            max_split_depth: 0,
            ..Default::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let plan = ready_plan(&p, build, &events);
        assert_eq!(validate_all(&p, &plan), 8);
    }
}

/// A chain of `depth` computed facts ending in f's operand (asks 43, 45).
fn deep_chain(depth: usize) -> String {
    let mut program = "input x(); input w(); input y(); relation p0(); p0() :- x();".to_owned();
    for n in 1..=depth {
        program.push_str(&format!("relation p{n}(); p{n}() :- p{}();", n - 1));
    }
    program.push_str(&format!(
        "relation f(); f() :- p{depth}(), !o();
         relation o(); o() :- !x(), w(); o() :- !x(), k();
         relation k(); k() :- f(), y();
         verification v {{ semantics: completion; assumptions: []; obligations: []; }}"
    ));
    program
}

#[test]
fn long_acyclic_chains_are_walked_without_recursion() {
    // The run and correspondence walks are iterative: a chain of thousands
    // of computed facts plans on a test thread's ordinary stack.
    for (depth, implied_premises, retained_witnesses) in [(1500, false, true), (4000, true, false)]
    {
        let p = loaded(&deep_chain(depth));
        let (build, events) = built_with_events(
            &p,
            &Options {
                implied_premises,
                retained_witnesses,
                ..Options::default()
            },
        );
        assert!(matches!(build, Build::Ready(_)), "{depth}: {events:#?}");
    }
}
