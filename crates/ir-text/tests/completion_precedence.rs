//! Precedence relations (plan 010): each declared ground fact has one value
//! on every permitted input, in every interpretation of its own dependency
//! cone. The checker certifies the whole vector in one question before the
//! planner may substitute it.
mod layer_one;
use denotate_check::{AtomKey, GroundAtom, completion_query::*};
use denotate_plan::{
    Options, Order, Term,
    completion::{Build, End, Plan, Planner, Problem, Step, Warning},
};
use layer_one::*;
use std::collections::BTreeSet;

fn constancy(p: &denotate_ir_text::LoadedProgram, facts: &[GroundAtom]) -> Constancy {
    prepared(p).plan_constancy(facts).unwrap()
}

#[test]
fn distinct_constants_are_certified_with_their_own_values() {
    let p = loaded(
        "input i(); relation t() precedence; t() :- i(); t() :- !i();
        relation f() precedence; f() :- i(), !i();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (t, f) = (ground(&p, "t", &[]), ground(&p, "f", &[]));
    let c = constancy(&p, &[t.clone(), f.clone()]);
    assert!(c.certified(), "{c:?}");
    assert_eq!(c.constant, vec![(t, true), (f, false)]);
}

#[test]
fn variation_by_input_or_between_models_of_one_input_is_witnessed() {
    let p = loaded(
        "input i(); relation by_input() precedence; by_input() :- i();
        relation by_model() precedence; by_model() :- by_model();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (by_input, by_model) = (ground(&p, "by_input", &[]), ground(&p, "by_model", &[]));
    let i = ground(&p, "i", &[]);
    let c = constancy(&p, &[by_input.clone(), by_model.clone()]);
    assert!(!c.certified());
    assert!(c.constant.is_empty(), "{c:?}");
    let varies: Vec<_> = c.varies.iter().map(|(a, ..)| a.clone()).collect();
    assert_eq!(varies, vec![by_input.clone(), by_model]);
    let (_, when_true, when_false) = &c.varies[0];
    assert!(when_true.present.contains(&i));
    assert!(when_false.absent.contains(&i));
}

#[test]
fn each_fact_is_judged_on_its_own_cone() {
    // q = i and not q has no interpretation where i holds. Judged together,
    // every model has i false and p would look constantly false.
    let p = loaded(
        "input i(); relation p() precedence; p() :- i();
        relation q() precedence; q() :- i(), !q();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (pf, q) = (ground(&p, "p", &[]), ground(&p, "q", &[]));
    for facts in [vec![pf.clone(), q.clone()], vec![q.clone(), pf.clone()]] {
        let c = constancy(&p, &facts);
        assert_eq!(
            c.varies.iter().map(|(a, ..)| a).collect::<Vec<_>>(),
            vec![&pf],
            "{c:?}"
        );
        assert_eq!(c.constant, vec![(q.clone(), false)]);
    }
}

#[test]
fn readiness_by_either_value_is_certified_by_its_rules_and_one_witness() {
    // q sits in a cycle over an input. decided holds either way, so pending
    // is false and ready true by rules alone: one solve witnesses them all.
    let p = loaded(
        "input i(); relation q(); q() :- i(), !r(); relation r(); r() :- !q();
        relation z(); relation b(); b() :- !z();
        relation decided() precedence; decided() :- b(), q(); decided() :- b(), !q();
        relation pending() precedence; pending() :- b(), !decided();
        relation ready() precedence; ready() :- b(), !pending();
        relation inputs_ready() precedence; inputs_ready() :- ready(), decided();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let names = ["decided", "pending", "ready", "inputs_ready"];
    let facts: Vec<GroundAtom> = names.iter().map(|n| ground(&p, n, &[])).collect();
    let c = constancy(&p, &facts);
    assert!(c.certified(), "{c:?}");
    assert_eq!(
        c.constant,
        facts
            .iter()
            .cloned()
            .zip([true, false, true, true])
            .collect::<Vec<_>>()
    );
    assert_eq!(c.solves, 1, "{c:?}");
}

#[test]
fn bodies_that_differ_in_more_than_one_literal_do_not_cover_each_other() {
    // w = (j and q) or not q varies: j false with q true gives false.
    let p = loaded(
        "input i(); input j(); relation q(); q() :- i(), !r(); relation r(); r() :- !q();
        relation w() precedence; w() :- j(), q(); w() :- !q();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let w = ground(&p, "w", &[]);
    let c = constancy(&p, &[w.clone()]);
    assert_eq!(
        c.varies.iter().map(|(a, ..)| a).collect::<Vec<_>>(),
        vec![&w],
        "{c:?}"
    );
}

#[test]
fn structural_constants_in_incompatible_cones_keep_their_own_witnesses() {
    // The left cone has a model only with i false; the right only with i true.
    let p = loaded(
        "input i(); relation x(); x() :- i(), !x(); relation y(); y() :- !i(), !y();
         relation left() precedence; left() :- x(); left() :- !x();
         relation right() precedence; right() :- y(); right() :- !y();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let facts = [ground(&p, "right", &[]), ground(&p, "left", &[])];
    let e = prepared(&p);
    let c = e.plan_constancy(&facts).unwrap();
    assert!(c.certified(), "{c:?}");
    assert_eq!(c.constant, facts.clone().map(|a| (a, true)));
    let limited = e.planning_probe(
        1,
        std::time::Instant::now() + std::time::Duration::from_secs(60),
    );
    let cut = limited.plan_constancy(&facts).unwrap();
    assert!(
        cut.cutoff.is_some() && cut.constant.is_empty() && cut.empty.is_empty(),
        "{cut:?}"
    );
    assert_eq!(cut.unresolved, facts);
}

#[test]
fn an_either_way_fact_over_an_empty_cone_is_still_empty() {
    // x = not x has no interpretation: p is true by its rules wherever an
    // interpretation exists, and there is none.
    let p = loaded(
        "relation x(); x() :- !x();
        relation p() precedence; p() :- x(); p() :- !x();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let pf = ground(&p, "p", &[]);
    let c = constancy(&p, &[pf.clone()]);
    assert!(!c.certified());
    assert_eq!(c.empty, vec![pf], "{c:?}");
    assert!(c.constant.is_empty(), "{c:?}");
}

#[test]
fn an_empty_model_family_supplies_no_constant() {
    let p = loaded(
        "input i(); relation e() precedence; e() :- i(), !e(); e() :- !i(), !e();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let e = ground(&p, "e", &[]);
    let c = constancy(&p, &[e.clone()]);
    assert!(!c.certified());
    assert_eq!(c.empty, vec![e]);
    assert!(c.constant.is_empty());
}

#[test]
fn a_counted_cutoff_leaves_the_facts_unresolved() {
    let p = loaded(
        "input i(); relation t() precedence; t() :- i(); t() :- !i();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let t = ground(&p, "t", &[]);
    let engine = prepared(&p).with_work_pool(1);
    let c = engine.plan_constancy(&[t.clone()]).unwrap();
    assert!(!c.certified());
    assert!(c.cutoff.is_some(), "{c:?}");
    assert_eq!(c.unresolved, vec![t]);
}

/// Two tasks: A reads x, which B writes from its result `rb`, and B reads y,
/// which A writes from `ra`. `applies` gives each task's guard over the
/// computed fact `g`; `results` declares the result inputs.
fn writers(applies: &str, results: &str) -> denotate_ir_text::LoadedProgram {
    loaded(&format!(
        "sort V; const v1, v2: V; input go(); {results}
        relation g(); g() :- go();
        relation applies_a() event; relation applies_b() event; {applies}
        relation x(); x() :- applies_b(), rb(v1);
        relation y(); y() :- applies_a(), ra(v1);
        relation ready_a() precedence; ready_a() :- x(); ready_a() :- !x();
        relation ready_b() precedence; ready_b() :- y(); ready_b() :- !y();
        verification v {{ semantics: completion; assumptions: []; obligations: []; }}"
    ))
}
const VARYING: &str =
    "input ra(v: V) at_most_one(group_by: ()); input rb(v: V) at_most_one(group_by: ());";
const RESULTS: &str = "input ra(v: V) at_most_one(group_by: ()) result;
    input rb(v: V) at_most_one(group_by: ()) result;";

fn build_with_warnings(
    p: &denotate_ir_text::LoadedProgram,
    options: &Options,
) -> (Build, Vec<Warning>) {
    let (build, _, warnings) = Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Default::default(),
        Default::default(),
    )
    .unwrap()
    .build_with_diagnostics(options)
    .unwrap();
    (build, warnings)
}

fn settled_true_by_proof(plan: &Plan) -> BTreeSet<AtomKey> {
    steps_of(plan.root())
        .into_iter()
        .filter_map(|step| match step {
            Step::Settle {
                fact, value: true, ..
            } => Some(fact.clone()),
            _ => None,
        })
        .collect()
}

#[test]
fn only_declared_events_are_refused_a_true_proof() {
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- !g(), ready_b();",
        VARYING,
    );
    let plan = ready(&p, &Options::default());
    assert_eq!(
        plan.events(),
        &BTreeSet::from([key(&p, "applies_a", &[]), key(&p, "applies_b", &[])])
    );
    assert_eq!(
        plan.precedence(),
        &BTreeSet::from([key(&p, "ready_a", &[]), key(&p, "ready_b", &[])])
    );
}

#[test]
fn exclusive_writers_are_sequenced_on_each_path() {
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- !g(), ready_b();",
        VARYING,
    );
    let plan = ready(&p, &Options::default());
    assert!(validate_all(&p, &plan) > 0);
    assert!(
        settled_true_by_proof(&plan).is_empty(),
        "{}",
        outline(plan.root())
    );
}

#[test]
fn overlapping_writers_cannot_be_sequenced() {
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- g(), ready_b();",
        VARYING,
    );
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            ..Default::default()
        };
        let Build::Problems(problems) = build(&p, &options) else {
            panic!("a plan over a cycle of waits")
        };
        let [Problem::CannotSequence { path, facts, .. }] = problems.as_slice() else {
            panic!("{problems:#?}")
        };
        assert_eq!(path, &vec![(key(&p, "g", &[]), true)]);
        for fact in ["ready_a", "ready_b", "applies_a", "applies_b", "x", "y"] {
            assert!(facts.contains(&key(&p, fact, &[])), "{fact}: {facts:?}");
        }
    }
}

#[test]
fn an_unrelated_read_on_the_other_arm_preserves_the_call_wait() {
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- g(), ready_b();
         relation audit(); audit() :- !g(), ra(v1);",
        VARYING,
    );
    for validate_lowering in [false, true] {
        let result = build(
            &p,
            &Options {
                validate_lowering,
                ..Default::default()
            },
        );
        assert!(
            matches!(result, Build::Problems(ref issues)
            if issues.iter().any(|issue| matches!(issue, Problem::CannotSequence { path, .. }
                if path == &[(key(&p, "g", &[]), true)]))),
            "the overlapping calls must still wait when g is true (validate_lowering={validate_lowering})"
        );
    }
}

#[test]
fn reading_an_entry_input_in_the_call_guard_preserves_its_result_wait() {
    // go is available at entry and g is its computed copy. Both result
    // reads are guarded, and neither result exists before its call, whether
    // or not the results are declared.
    let mut exported = vec![];
    for (results, validate_lowering) in [
        (VARYING, false),
        (VARYING, true),
        (RESULTS, false),
        (RESULTS, true),
    ] {
        let p = writers(
            "applies_a() :- go(), ready_a(); applies_b() :- g(), ready_b();",
            results,
        );
        let result = build(
            &p,
            &Options {
                validate_lowering,
                ..Default::default()
            },
        );
        match result {
            Build::Ready(plan) => exported.push((validate_lowering, outline(plan.root()))),
            Build::Problems(issues) => assert!(
                issues
                    .iter()
                    .any(|p| matches!(p, Problem::CannotSequence { .. }))
            ),
            other => panic!("unexpected build outcome: {other:?}"),
        }
    }
    assert!(
        exported.is_empty(),
        "overlapping calls were scheduled: {exported:?}"
    );
}

#[test]
fn exclusive_writers_with_no_split_candidates_do_not_demonstrate_a_wait_cycle() {
    // The additional cycle puts g on the frontier shortlist. The downstream
    // turn omits g because it was already considered on the frontier.
    for other in [
        "",
        "relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p();",
    ] {
        let p = writers(
            &format!("applies_a() :- g(), ready_a(); applies_b() :- !g(), ready_b(); {other}"),
            VARYING,
        );
        assert!(validate_all(&p, &ready(&p, &Options::default())) > 0);
        let result = build(
            &p,
            &Options {
                max_split_candidates: 0,
                ..Default::default()
            },
        );
        match result {
            Build::Ready(plan) => assert!(validate_all(&p, &plan) > 0),
            Build::Problems(issues) => assert!(
                !issues.is_empty()
                    && issues.iter().all(|issue| matches!(
                        issue,
                        Problem::Blocked { .. } | Problem::Undecided { .. }
                    )),
                "a successful split was excluded by the candidate limit"
            ),
            other => panic!("unexpected build outcome: {other:?}"),
        }
    }
}

#[test]
fn an_exclusive_wait_cycle_at_the_split_limit_is_inconclusive() {
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- !g(), ready_b();",
        VARYING,
    );
    let plan = ready(&p, &Options::default());
    assert!(validate_all(&p, &plan) > 0);
    let result = build(
        &p,
        &Options {
            max_split_depth: 0,
            ..Default::default()
        },
    );
    let Build::Problems(issues) = result else {
        panic!("expected the split limit")
    };
    assert!(
        !issues
            .iter()
            .any(|issue| matches!(issue, Problem::CannotSequence { .. })),
        "exclusive writers were reported as impossible to sequence at depth zero"
    );
    assert!(
        issues.iter().any(|issue| matches!(
            issue,
            Problem::Blocked {
                reason: denotate_plan::completion::Blocked::SplitDepth { .. },
                ..
            } | Problem::Undecided { .. }
        )),
        "expected an inconclusive split-depth result"
    );
}

#[test]
fn a_model_after_substitution_cannot_supply_an_ordinary_proof_witness() {
    let p = loaded(
        "input i(); relation a(); relation ready() precedence; relation x();
         a() :- ready(), i(); a() :- !a();
         ready() :- x(); ready() :- !x(); x() :- i(), !x();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let a = ground(&p, "a", &[]);
    let target = std::slice::from_ref(&a);
    let answer = prepared(&p)
        .plan_forced(
            &PlanPath::default(),
            target,
            &[],
            PlanHypothesis::Omitted,
            target,
        )
        .unwrap();
    assert!(matches!(answer, PathForced::Empty));
    let Build::Problems(issues) = build(
        &p,
        &Options {
            validate_lowering: true,
            ..Default::default()
        },
    ) else {
        panic!("the original program has no interpretation")
    };
    assert!(
        !issues.iter().any(
            |issue| matches!(issue, Problem::LoweringViolation { literals, .. }
        if literals.contains(&(key(&p, "a", &[]), true)))
        ),
        "{issues:?}"
    );
}

#[test]
fn a_statically_known_value_is_ready_before_its_writer_runs() {
    // B has one possible result: x is proved true where B applies, so A
    // runs with it before B does.
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- g(), ready_b();",
        "input ra(v: V) at_most_one(group_by: ()); input rb(v: V) exactly_one(group_by: ()); domain V = [v1];",
    );
    let plan = ready(&p, &Options::default());
    assert!(validate_all(&p, &plan) > 0);
    assert_eq!(
        settled_true_by_proof(&plan),
        BTreeSet::from([key(&p, "x", &[])])
    );
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    for w in permitted(&e) {
        let (_, run) = validate(&e, &program, &plan, &w).unwrap();
        let at = |fact: &str| run.trace.iter().position(|k| *k == key(&p, fact, &[]));
        if run.values[&key(&p, "g", &[])] {
            assert!(at("applies_a") < at("applies_b"), "{:?}", run.trace);
        }
    }
}

#[test]
fn an_event_reading_an_alias_of_a_wait_is_linted() {
    let p = loaded(
        "input go(); input raw() result;
        relation ready() precedence; ready() :- go(); ready() :- !go();
        relation not_ready(); not_ready() :- !ready();
        relation call() event; call() :- !not_ready();
        relation value(); value() :- call(), raw();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (build, warnings) = build_with_warnings(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:?}")
    };
    assert_eq!(plan.events(), &BTreeSet::from([key(&p, "call", &[])]));
    assert!(validate_all(&p, &plan) > 0);
    let [
        Warning::HiddenWait {
            event,
            rule,
            alias,
            definition,
        },
    ] = warnings.as_slice()
    else {
        panic!("{warnings:?}")
    };
    assert_eq!(
        (event, alias),
        (&key(&p, "call", &[]), &key(&p, "not_ready", &[]))
    );
    assert_ne!(rule, definition);
}

#[test]
fn proving_acceptance_cannot_settle_a_precedence_hypothesis() {
    // h is forced true, but computing either rule requires h first.
    let p = loaded(
        "relation h() precedence; h() :- h(); h() :- !h();
         verification v { semantics: completion; hypothesis: h; assumptions: []; obligations: []; }",
    );
    for validate_lowering in [false, true] {
        let result = build(
            &p,
            &Options {
                validate_lowering,
                ..Default::default()
            },
        );
        assert!(
            matches!(result, Build::Problems(ref problems)
            if matches!(problems.as_slice(), [Problem::CannotSequence { facts, .. }]
                if facts.contains(&key(&p, "h", &[])))),
            "{result:?}"
        );
    }
}

#[test]
fn an_uncertified_declaration_blocks_export_in_both_modes() {
    let cases = [
        ("relation ready() precedence; ready() :- go();", "varies"),
        (
            "relation ready() precedence; ready() :- go(), !ready(); ready() :- !go(), !ready();",
            "empty",
        ),
    ];
    for (declaration, expected) in cases {
        let p = loaded(&format!(
            "input go(); {declaration}
            verification v {{ semantics: completion; assumptions: []; obligations: []; }}"
        ));
        for validate_lowering in [false, true] {
            let options = Options {
                validate_lowering,
                ..Default::default()
            };
            let Build::Problems(problems) = build(&p, &options) else {
                panic!("exported over an uncertified declaration")
            };
            let [
                Problem::Precedence {
                    varies,
                    empty,
                    unresolved,
                    cutoff,
                },
            ] = problems.as_slice()
            else {
                panic!("{problems:#?}")
            };
            let ready = key(&p, "ready", &[]);
            match expected {
                "varies" => assert_eq!(varies[0].0, ready),
                _ => assert_eq!(empty, &vec![ready]),
            }
            assert!(unresolved.is_empty() && cutoff.is_none());
        }
    }
}

#[test]
fn a_cut_off_certificate_blocks_export_in_both_modes() {
    let p = loaded(
        "input go(); relation ready() precedence; ready() :- go(); ready() :- !go();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            question_work: Some(1),
            ..Default::default()
        };
        let Build::Problems(problems) = build(&p, &options) else {
            panic!("exported over a cut-off certificate")
        };
        let [
            Problem::Precedence {
                unresolved,
                cutoff: Some(_),
                ..
            },
        ] = problems.as_slice()
        else {
            panic!("{problems:#?}")
        };
        assert_eq!(unresolved, &vec![key(&p, "ready", &[])]);
    }
}

#[test]
fn a_wait_private_to_one_join_arm_must_be_computed_in_the_continuation() {
    let p = loaded(
        "input x(); input y(); input raw(); input other();
         relation g(); g() :- x(); relation extra(); extra() :- y();
         relation p(); relation q(); relation ready() precedence;
         ready() :- q(); ready() :- !q();
         p() :- g(), !q(), ready(); q() :- !g(), !p(), extra();
         relation data(); data() :- p(), raw();
         relation call() event; call() :- ready();
         relation later(); later() :- call(), other();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let wait = key(&p, "ready", &[]);
    let call = key(&p, "call", &[]);
    let computes = |steps: &[Step], target: &AtomKey| {
        steps
            .iter()
            .position(|s| matches!(s, Step::Compute { fact, .. } if fact == target))
    };
    for validate_lowering in [false, true] {
        // With joins of stuck cycles only, the wait is needed on the true
        // arm alone and computed again after the join.
        let plan = ready(
            &p,
            &Options {
                branch_complete_arms: false,
                validate_lowering,
                join_every_split: false,
                ..Default::default()
            },
        );
        let steps = &plan.root().steps;
        let (join, when_true, when_false, supplies) = steps
            .iter()
            .enumerate()
            .find_map(|(i, s)| match s {
                Step::Join {
                    on,
                    when_true: Some(t),
                    when_false: Some(f),
                    supplies,
                    ..
                } if *on == key(&p, "g", &[]) => Some((i, t, f, supplies)),
                _ => None,
            })
            .expect("a join on g");
        assert!(computes(when_true, &wait).is_some());
        assert!(computes(when_false, &wait).is_none());
        assert!(!supplies.contains(&wait));
        let after = &steps[join + 1..];
        assert!(computes(after, &wait).unwrap() < computes(after, &call).unwrap());
        assert_eq!(validate_all(&p, &plan), 16);
        // Joined at every split (C7), both arms establish the wait and the
        // call, so the join supplies them; each arm calls after its wait.
        let plan = ready(
            &p,
            &Options {
                branch_complete_arms: false,
                validate_lowering,
                ..Default::default()
            },
        );
        let steps = &plan.root().steps;
        let (when_true, when_false, supplies) = steps
            .iter()
            .find_map(|s| match s {
                Step::Join {
                    on,
                    when_true: Some(t),
                    when_false: Some(f),
                    supplies,
                    ..
                } if *on == key(&p, "g", &[]) => Some((t, f, supplies)),
                _ => None,
            })
            .expect("a join on g");
        for arm in [when_true, when_false] {
            assert!(
                computes(arm, &wait).unwrap() < computes(arm, &call).unwrap(),
                "{}",
                outline(plan.root())
            );
        }
        assert!(supplies.contains(&wait) && supplies.contains(&call));
        assert_eq!(validate_all(&p, &plan), 16);
    }
}

#[test]
fn a_negated_alias_of_a_wait_is_linted_and_the_explicit_wait_still_orders() {
    // blocked_a is false on every run, but only once ready_a is computed. A
    // proof of it skips A's wait for x: the lowering lint names the alias.
    // With the wait written on the event rule, the overlap stays a cycle.
    let p = writers(
        "relation blocked_a(); blocked_a() :- !ready_a();
        applies_a() :- g(), !blocked_a(); applies_b() :- g(), ready_b();",
        VARYING,
    );
    let (_, warnings) = build_with_warnings(&p, &Options::default());
    assert!(
        warnings
            .iter()
            .any(|w| matches!(w, Warning::HiddenWait { event, alias, .. }
            if *event == key(&p, "applies_a", &[]) && *alias == key(&p, "blocked_a", &[]))),
        "{warnings:?}"
    );
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- g(), ready_b();",
        VARYING,
    );
    let (build, warnings) = build_with_warnings(&p, &Options::default());
    assert!(
        !warnings
            .iter()
            .any(|w| matches!(w, Warning::HiddenWait { .. })),
        "{warnings:?}"
    );
    assert!(
        matches!(&build, Build::Problems(problems)
            if matches!(problems.as_slice(), [Problem::CannotSequence { .. }])),
        "{build:?}"
    );
}

#[test]
fn replay_rejects_a_true_proof_of_an_event() {
    use denotate_plan::{
        ExecutionError,
        completion::{Block, End},
    };
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- !g(), ready_b();",
        VARYING,
    );
    let plan = ready(&p, &Options::default());
    let target = key(&p, "applies_a", &[]);
    // The plan as if applies_a had been proved true instead of computed.
    fn forge(b: &mut Block, target: &AtomKey) {
        for step in &mut b.steps {
            if let Step::Compute {
                fact,
                prerequisites,
                definition,
                sources,
                ..
            } = step
            {
                if fact == target {
                    *step = Step::Settle {
                        fact: fact.clone(),
                        value: true,
                        hypothesis: false,
                        promised: true,
                        prerequisites: prerequisites.clone(),
                        definition: definition.clone(),
                        sources: sources.clone(),
                    };
                }
            }
            // A join's arms hold their own steps.
            if let Step::Join {
                when_true,
                when_false,
                ..
            } = step
            {
                for arm in [when_true, when_false].into_iter().flatten() {
                    let mut block = Block {
                        steps: std::mem::take(arm),
                        end: End::Complete,
                    };
                    forge(&mut block, target);
                    *arm = block.steps;
                }
            }
        }
        if let End::Branch {
            when_true,
            when_false,
            ..
        } = &mut b.end
        {
            for arm in [when_true, when_false].into_iter().flatten() {
                forge(arm, target);
            }
        }
    }
    let mut root = plan.root().clone();
    forge(&mut root, &target);
    let forged = plan.with_root(root);
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    let skipped = permitted(&e).into_iter().any(|w| {
        let inputs = forged
            .inputs()
            .iter()
            .map(|k| (k.clone(), w[&program.atoms[k]]))
            .collect();
        matches!(
            forged.execute(&inputs, Order::Semantic, 1 << 20),
            Err(ExecutionError::WaitSkipped(ref k)) if *k == target
        )
    });
    assert!(skipped, "{}", outline(forged.root()));
}

#[test]
fn facts_after_a_read_keep_their_proofs_with_or_without_result_declarations() {
    // c follows A's result and guards a read of the entry input go. Only
    // the declared events lose true proofs, whatever the inputs declare.
    let applies = "applies_a() :- g(), ready_a(); applies_b() :- !g(), ready_b();
        relation c(); c() :- y(); relation z(); z() :- c(), go();";
    for results in [RESULTS, VARYING] {
        let p = writers(applies, results);
        let plan = ready(&p, &Options::default());
        assert_eq!(
            plan.events(),
            &BTreeSet::from([key(&p, "applies_a", &[]), key(&p, "applies_b", &[])])
        );
        assert!(validate_all(&p, &plan) > 0);
    }
}

fn proved(plan: &Plan, target: &AtomKey) -> Vec<bool> {
    steps_of(plan.root())
        .into_iter()
        .filter_map(|step| match step {
            Step::Settle { fact, value, .. } if fact == target => Some(*value),
            _ => None,
        })
        .collect()
}

#[test]
fn an_event_without_precedence_is_computed_even_as_the_hypothesis() {
    // h is true on every run, so acceptance alone would prove it before the
    // knot on x and y is cut. As an event it waits for x.
    let p = loaded(
        "input i(); relation gi(); gi() :- i();
         relation x(); relation y(); x() :- gi(), !y(); y() :- !gi(), !x();
         relation h() event; h() :- x(); h() :- !x();
         verification v { semantics: completion; hypothesis: h; assumptions: []; obligations: []; }",
    );
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            ..Default::default()
        };
        let plan = ready(&p, &options);
        let h = key(&p, "h", &[]);
        assert!(proved(&plan, &h).is_empty(), "{}", outline(plan.root()));
        assert!(
            steps_of(plan.root())
                .iter()
                .any(|s| matches!(s, Step::Compute { fact, .. } if *fact == h))
        );
        assert_eq!(validate_all(&p, &plan), 2);
    }
}

#[test]
fn a_false_proof_may_eliminate_an_inactive_event() {
    // Under H, q must hold, so ev is false. q is an event too: only the
    // false proof of ev lets the plan compute q.
    let p = loaded(
        "input i(); relation ev() event; relation q() event; relation h();
         ev() :- i(), !q(); q() :- !ev(); h() :- q();
         verification v { semantics: completion; hypothesis: h; assumptions: []; obligations: []; }",
    );
    for validate_lowering in [false, true] {
        let plan = ready(
            &p,
            &Options {
                validate_lowering,
                hypothesis_settles: Some(BTreeSet::from([key(&p, "ev", &[]).relation])),
                ..Default::default()
            },
        );
        assert_eq!(
            proved(&plan, &key(&p, "ev", &[])),
            vec![false],
            "{}",
            outline(plan.root())
        );
        assert!(proved(&plan, &key(&p, "q", &[])).is_empty());
        assert_eq!(validate_all(&p, &plan), 2);
    }
}

#[test]
fn a_dead_alternative_does_not_hold_back_an_event() {
    // ev's first rule waits on wb, which waits on ev's own result. gb is
    // false on every run, so that rule is dead and ev follows wa alone.
    // With gb live, the same wait is a cycle.
    let program = |gb: &str| {
        loaded(&format!(
            "sort V; const v1: V; input a(); input b(); input r(v: V) at_most_one(group_by: ()) result;
             relation ok(); ok() :- a(); ok() :- b();
             relation gb(); {gb}
             relation wa() precedence; wa() :- a(); wa() :- !a();
             relation val(); val() :- ev(), r(v1);
             relation wb() precedence; wb() :- val(); wb() :- !val();
             relation ev() event; ev() :- gb(), wb(); ev() :- a(), wa();
             verification v {{ semantics: completion; assumptions: []; obligations: []; }}"
        ))
    };
    let p = program("gb() :- b(), !ok();");
    let plan = ready(&p, &Options::default());
    assert_eq!(validate_all(&p, &plan), 8);
    let e = prepared(&p);
    let program_rules = Program::new(&p, &e);
    for w in permitted(&e) {
        let (_, run) = validate(&e, &program_rules, &plan, &w).unwrap();
        let at = |fact: &str| run.trace.iter().position(|k| *k == key(&p, fact, &[]));
        if run.values[&key(&p, "ev", &[])] {
            assert!(at("ev") < at("wb"), "{:?}", run.trace);
        }
    }
    let p = program("gb() :- b();");
    assert!(
        matches!(build(&p, &Options::default()), Build::Problems(ref problems)
            if problems.iter().any(|q| matches!(q, Problem::CannotSequence { .. }))),
    );
}

/// One run of producer-aware replay.
#[derive(Debug)]
struct Access {
    order: Order,
    outcome: denotate_plan::completion::Outcome,
    /// The run consumed the result.
    read: bool,
    /// It did so before the producer was computed true.
    early: bool,
}

/// Producer-aware replay, as an embedding would run it, on every permitted
/// run in both orders: each consumption of `result` that the executor
/// reports must follow the computation of `producer` as true. A consumption
/// is placed before the fact its own step settles. Proofs and definition
/// checks consume nothing, and steps on arms the run did not take do not run.
fn replay_reads(
    p: &denotate_ir_text::LoadedProgram,
    plan: &Plan,
    producer: &str,
    result: &AtomKey,
) -> Vec<Access> {
    let producer = key(p, producer, &[]);
    let e = prepared(p);
    let program = Program::new(p, &e);
    let mut out = vec![];
    for w in permitted(&e) {
        let inputs = plan
            .inputs()
            .iter()
            .map(|k| (k.clone(), w[&program.atoms[k]]))
            .collect();
        for order in [Order::Semantic, Order::ReverseSemantic] {
            let run = plan.execute(&inputs, order, 1 << 20).unwrap();
            let fired = run
                .computed_true
                .iter()
                .copied()
                .find(|&i| run.trace[i] == producer);
            let reads: Vec<usize> = run
                .reads
                .iter()
                .filter(|(_, k)| k == result)
                .map(|(at, _)| *at)
                .collect();
            out.push(Access {
                order,
                outcome: run.outcome,
                read: !reads.is_empty(),
                early: reads.iter().any(|at| fired.is_none_or(|i| i >= *at)),
            });
        }
    }
    out
}

fn early_reads(
    p: &denotate_ir_text::LoadedProgram,
    plan: &Plan,
    producer: &str,
    result: &AtomKey,
) -> usize {
    replay_reads(p, plan, producer, result)
        .iter()
        .filter(|a| a.early)
        .count()
}

#[test]
fn a_false_guard_consumes_no_result() {
    // fire produces raw. Where go is false fire is false, and the run must
    // not touch raw, whichever order the rule lists its premises in.
    for body in ["fire(), raw()", "raw(), fire()"] {
        let p = loaded(&format!(
            "input go(); input raw() result;
             relation fire() event; fire() :- go();
             relation field(); field() :- {body};
             verification v {{ semantics: completion; assumptions: []; obligations: []; }}"
        ));
        let plan = ready(&p, &Options::default());
        assert_eq!(validate_all(&p, &plan), 4);
        let e = prepared(&p);
        let program = Program::new(&p, &e);
        let runs = replay_reads(&p, &plan, "fire", &key(&p, "raw", &[]));
        assert_eq!(runs.len(), 8);
        for (w, pair) in permitted(&e).iter().zip(runs.chunks(2)) {
            let go = w[&program.atoms[&key(&p, "go", &[])]];
            for run in pair {
                assert_eq!(run.read, go, "{body}: {run:?}");
                assert!(!run.early, "{body}: {run:?}");
            }
        }
    }
}

#[test]
fn a_private_event_still_precedes_its_read_on_a_rejecting_run() {
    use denotate_plan::completion::{Block, Outcome};
    let p = loaded(
        "input go(); input raw() result;
         relation g(); g() :- go();
         relation fire() event; fire() :- g();
         relation h(); h() :- fire(), raw();
         verification v { semantics: completion; hypothesis: h; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    let compute = |name| {
        let k = key(&p, name, &[]);
        plan.root()
            .steps
            .iter()
            .find(|s| matches!(s, Step::Compute { fact, .. } if fact == &k))
            .unwrap()
            .clone()
    };
    let g = key(&p, "g", &[]);
    let h = key(&p, "h", &[]);
    // Replay a join that supplies H and leaves its intermediate producer private.
    // Only the accepting continuation needs to settle that producer again.
    let arm = vec![compute("fire"), compute("h")];
    let root = Block {
        steps: vec![
            compute("g"),
            Step::Join {
                on: g.clone(),
                when_true: Some(arm.clone()),
                when_false: Some(arm),
                prerequisites: BTreeSet::from([g]),
                supplies: BTreeSet::from([h.clone()]),
            },
        ],
        end: End::Branch {
            on: h,
            when_true: Some(Box::new(Block {
                steps: vec![compute("fire")],
                end: End::Complete,
            })),
            when_false: Some(Box::new(Block {
                steps: vec![],
                end: End::Rejected,
            })),
        },
    };
    let joined = plan.with_root(root);
    assert_eq!(validate_all(&p, &joined), 4);
    let runs = replay_reads(&p, &joined, "fire", &key(&p, "raw", &[]));
    let rejected_reads: Vec<_> = runs
        .iter()
        .filter(|r| r.outcome == Outcome::Rejected && r.read)
        .collect();
    assert_eq!(rejected_reads.len(), 2);
    assert!(
        rejected_reads.iter().all(|r| !r.early),
        "{rejected_reads:?}"
    );
}

#[test]
fn a_producer_reading_its_own_result_reads_too_early() {
    // fire consumes raw in the step that first computes it: the read comes
    // before fire is published, on every run and in both orders.
    let p = loaded(
        "input raw() result;
         relation fire() event; fire() :- raw();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    let runs = replay_reads(&p, &plan, "fire", &key(&p, "raw", &[]));
    assert_eq!(runs.len(), 4);
    assert!(runs.iter().all(|r| r.read && r.early), "{runs:?}");
}

#[test]
fn a_rejecting_run_is_replayed_up_to_its_rejection() {
    // accepted is false where go is false; the plan proves the rejection
    // there. A guarded read is not consumed on those runs; an unguarded one
    // is, before fire could produce it. A read after !optional(), settled
    // only on the accepting arm, is on the arm rejecting runs do not take.
    let program = |body: &str| {
        loaded(&format!(
            "input go(); input raw() result;
             relation fire() event; fire() :- go();
             relation field(); field() :- {body};
             relation accepted(); accepted() :- go();
             relation optional(); optional() :- !go(), optional();
             verification v {{ semantics: completion; hypothesis: accepted;
                              decisions: []; assumptions: []; obligations: []; }}"
        ))
    };
    use denotate_plan::completion::Outcome;
    for (body, early_on_rejection) in [
        ("fire(), raw()", false),
        ("raw()", true),
        ("!optional(), raw()", false),
    ] {
        let p = program(body);
        let plan = ready(&p, &Options::default());
        if body.starts_with('!') {
            let End::Branch {
                when_true: Some(accepting),
                ..
            } = &plan.root().end
            else {
                panic!("{}", outline(plan.root()))
            };
            let field = key(&p, "field", &[]);
            let on = |steps: &[Step]| {
                steps
                    .iter()
                    .any(|s| matches!(s, Step::Compute { fact, .. } if *fact == field))
            };
            assert!(on(&accepting.steps) && !on(&plan.root().steps));
        }
        assert_eq!(validate_all(&p, &plan), 4);
        let runs = replay_reads(&p, &plan, "fire", &key(&p, "raw", &[]));
        let rejected: Vec<&Access> = runs
            .iter()
            .filter(|r| r.outcome == Outcome::Rejected)
            .collect();
        assert_eq!(rejected.len(), 4, "{runs:?}");
        for r in &rejected {
            assert_eq!(
                (r.read, r.early),
                (early_on_rejection, early_on_rejection),
                "{body}: {r:?}"
            );
        }
        for r in runs.iter().filter(|r| r.outcome == Outcome::Accepted) {
            assert!(r.read && (early_on_rejection || !r.early), "{body}: {r:?}");
        }
        assert!(
            runs.iter().any(
                |r| matches!(r.order, Order::ReverseSemantic) && r.outcome == Outcome::Rejected
            )
        );
    }
}

#[test]
fn an_omitted_event_is_linted_and_an_early_read_needs_its_producer() {
    // make produces r but is not declared an event; other is an unrelated
    // event. Nothing in the Boolean trace ties seen's read to make.
    let program = |results: &str| {
        loaded(&format!(
            "sort V; const v1: V; input go(); {results}
             relation make(); make() :- go();
             relation other() event; other() :- go();
             relation seen(); seen() :- go(), r(v1);
             verification v {{ semantics: completion; assumptions: []; obligations: []; }}"
        ))
    };
    let p = program("input r(v: V) at_most_one(group_by: ()) result;");
    let (build, warnings) = build_with_warnings(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:?}")
    };
    assert!(
        matches!(warnings.as_slice(), [Warning::UnguardedRead { input, .. }]
            if *input == key(&p, "r", &["v1"])),
        "{warnings:?}"
    );
    assert!(validate_all(&p, &plan) > 0);
    assert!(early_reads(&p, &plan, "make", &key(&p, "r", &["v1"])) > 0);
}

#[test]
fn a_negated_event_does_not_guard_a_result_read() {
    let p = loaded(
        "input go(); input raw() result; input other() result;
         relation fire() event; fire() :- go();
         relation field(); field() :- !fire(), raw();
         relation guarded(); guarded() :- fire(), other();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (build, warnings) = build_with_warnings(&p, &Options::default());
    assert!(matches!(build, Build::Ready(_)), "{build:?}");
    assert!(
        matches!(warnings.as_slice(), [Warning::UnguardedRead { input, .. }]
            if *input == key(&p, "raw", &[])),
        "{warnings:?}"
    );
}

#[test]
fn a_proved_field_value_is_no_early_read() {
    // B has one possible result: x is proved where B applies and A runs
    // with it before B does, without reading rb.
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- g(), ready_b();",
        "input ra(v: V) at_most_one(group_by: ()) result;
         input rb(v: V) exactly_one(group_by: ()) result; domain V = [v1];",
    );
    let plan = ready(&p, &Options::default());
    assert_eq!(
        settled_true_by_proof(&plan),
        BTreeSet::from([key(&p, "x", &[])])
    );
    assert_eq!(
        early_reads(&p, &plan, "applies_b", &key(&p, "rb", &["v1"])),
        0
    );
    assert_eq!(
        early_reads(&p, &plan, "applies_a", &key(&p, "ra", &["v1"])),
        0
    );
}

#[test]
fn a_choice_after_a_wait_cuts_a_self_admission_knot() {
    // readable guards a later read and follows the wait w. Under H it must
    // hold; with events declared it stays eligible for proof. With covered
    // rules left out under H (ask 39b), blocked :- !readable is covered (no
    // H-model has readable false), so readable follows w with no choice.
    let p = loaded(
        "input i(); input r() result;
         relation w() precedence; w() :- i(); w() :- !i();
         relation readable(); relation blocked();
         readable() :- w(), !blocked(); blocked() :- !readable();
         relation ev() event; ev() :- readable(), w();
         relation val(); val() :- ev(), r();
         relation h(); h() :- readable();
         verification v { semantics: completion; hypothesis: h; assumptions: []; obligations: []; }",
    );
    for (validate_lowering, covered_under_hypothesis) in
        [(false, false), (true, false), (false, true), (true, true)]
    {
        let (build, warnings) = build_with_warnings(
            &p,
            &Options {
                validate_lowering,
                hypothesis_settles: Some(BTreeSet::from([key(&p, "readable", &[]).relation])),
                covered_under_hypothesis,
                ..Default::default()
            },
        );
        let Build::Ready(plan) = build else {
            panic!("{build:?}")
        };
        assert!(warnings.is_empty(), "{warnings:?}");
        let readable = proved(&plan, &key(&p, "readable", &[]));
        if covered_under_hypothesis {
            assert!(readable.is_empty(), "{readable:?}");
        } else {
            assert_eq!(readable, vec![true]);
        }
        assert!(proved(&plan, &key(&p, "ev", &[])).is_empty());
        assert_eq!(validate_all(&p, &plan), 4);
    }
}

#[test]
fn of_two_conditional_writers_each_event_is_computed_and_their_summary_proved() {
    // Exactly one writer applies on every run: that some writer applies is
    // a proof, which writer is computed.
    let p = loaded(
        "sort W; const wa, wb: W; input pick(w: W) exactly_one(group_by: ());
         relation ready() precedence; ready() :- pick(wa); ready() :- !pick(wa);
         relation writes() event; writes() :- pick(wa), ready();
         relation other_writes() event; other_writes() :- pick(wb), ready();
         relation some(); some() :- writes(); some() :- other_writes();
         relation done(); done() :- some(), !done_never();
         relation done_never(); done_never() :- !some();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    for event in ["writes", "other_writes"] {
        assert!(proved(&plan, &key(&p, event, &[])).is_empty());
    }
    assert_eq!(validate_all(&p, &plan), 2);
}

fn build_with_events(
    p: &denotate_ir_text::LoadedProgram,
    options: &Options,
) -> (Build, Vec<String>) {
    let (build, events) = Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Default::default(),
        Default::default(),
    )
    .unwrap()
    .build_with_events(options)
    .unwrap();
    (build, events.into_iter().map(|e| e.what).collect())
}

/// Two tasks that read each other's output: parse only on a response, build
/// only otherwise. `guards` defines `resp`, `pre` and `preb`, computed at the
/// root; `pre` and `preb` guard the tasks.
const GUARDS: &str = "resp() :- !i(); pre() :- resp(); preb() :- !resp();";
fn request_response(guards: &str) -> denotate_ir_text::LoadedProgram {
    request_response_with(guards, "")
}
fn request_response_with(guards: &str, selected: &str) -> denotate_ir_text::LoadedProgram {
    loaded(&format!(
        "sort V; const v1: V; input i(); input z();
         input ra(v: V) at_most_one(group_by: ()) result;
         input rb(v: V) at_most_one(group_by: ()) result;
         relation resp(); relation pre(); relation preb(); {guards}
         relation parse() event; parse() :- pre(), ready_p();
         relation build() event; build() :- preb(), ready_b();
         relation x(); x() :- parse(), ra(v1); x() :- resp(), z();
         relation y(); y() :- build(), rb(v1); y() :- !resp(), z();
         relation ready_p() precedence; ready_p() :- y(); ready_p() :- !y();
         relation ready_b() precedence; ready_b() :- x(); ready_b() :- !x();
         verification v {{ semantics: completion; assumptions: [{selected}]; obligations: []; }}"
    ))
}

#[test]
fn a_split_constant_reaches_the_guards_computed_before_it() {
    // On each arm of resp, a guard computed at the root folds to a constant
    // and kills its task: one split, no fix, and the waits resolve.
    let p = request_response(GUARDS);
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    let splits: Vec<&String> = events
        .iter()
        .filter(|e| e.starts_with("split on "))
        .collect();
    assert_eq!(splits.len(), 1, "{events:#?}");
    assert!(splits[0].starts_with("split on resp at []"), "{splits:?}");
    assert!(splits[0].ends_with("; refined 2 / 2"), "{splits:?}");
    assert!(
        !events.iter().any(|e| e.starts_with("fixed ")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 16);
    // Each guard's root computation gives its arm's constant, and each task
    // reads its result only after it was computed true.
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    for w in permitted(&e) {
        let (_, run) = validate(&e, &program, &plan, &w).unwrap();
        let resp = run.values[&key(&p, "resp", &[])];
        assert_eq!(run.values[&key(&p, "pre", &[])], resp);
        assert_eq!(run.values[&key(&p, "preb", &[])], !resp);
        assert_eq!(run.values[&key(&p, "parse", &[])], resp);
        assert_eq!(run.values[&key(&p, "build", &[])], !resp);
    }
    assert_eq!(early_reads(&p, &plan, "parse", &key(&p, "ra", &["v1"])), 0);
    assert_eq!(early_reads(&p, &plan, "build", &key(&p, "rb", &["v1"])), 0);
}

#[test]
fn a_fixed_constant_reaches_the_guards_computed_before_it() {
    // resp and pre are true on every permitted input, and preb reads pre.
    // A sweep of one question leaves the knot to fixes. resp, read by the
    // most open rules, is the one candidate the cap admits (C2): its fix
    // refines pre, computed before it, and through pre also preb, which
    // kills build: no second fix and no split.
    let p = request_response(
        "sort M; const m1: M; input kind(m: M) exactly_one(group_by: ());
         resp() :- kind(m1); pre() :- resp(); preb() :- !pre();",
    );
    let options = Options {
        max_split_candidates: 1,
        sweep_questions: Some(1),
        ..Default::default()
    };
    let (build, events) = build_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    let fixes: Vec<&String> = events.iter().filter(|e| e.starts_with("fixed ")).collect();
    assert_eq!(fixes.len(), 1, "{events:#?}");
    assert!(fixes[0].ends_with(": resp = true"), "{fixes:?}");
    assert!(
        !events.iter().any(|e| e.starts_with("split on ")),
        "{events:#?}"
    );
    let runs = validate_all(&p, &plan);
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    for w in permitted(&e) {
        let (_, run) = validate(&e, &program, &plan, &w).unwrap();
        assert!(!run.values[&key(&p, "preb", &[])]);
        assert!(!run.values[&key(&p, "build", &[])]);
        assert!(run.values[&key(&p, "parse", &[])]);
    }
    assert!(runs > 0);
    assert_eq!(early_reads(&p, &plan, "parse", &key(&p, "ra", &["v1"])), 0);
}

/// A knot p/q/r joined on g, whose computation `g = x ∧ k` a later split
/// on k folds. The knot u/v after it reads r, which no authored rule ties
/// to g, and z reads r again after the second join.
#[test]
fn a_split_after_a_join_folds_the_joined_values_through_their_selector() {
    let p = loaded(
        "input x(); input y(); input w();
         relation k(); k() :- y();
         relation g(); g() :- x(), k();
         relation witness(); witness() :- witness(), x(), y(); witness() :- !witness(), x(), y();
         relation p(); relation q(); relation r();
         p() :- g(), !q(); q() :- !g(), !p(), !r(); r() :- p(), !q();
         relation u(); relation v(); relation ww(); ww() :- w();
         u() :- k(), !v(), !ww(); v() :- k(), r(), !u(), w();
         relation z(); z() :- witness(), !u(), w();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    // k, read twice by the second knot, is its only candidate. Joined at
    // every split (C7) the plan replays too; the assertions below follow
    // the join of the stuck cycle alone, as the mechanism they check.
    let joined = ready(
        &p,
        &Options {
            branch_complete_arms: false,
            max_split_candidates: 1,
            ..Default::default()
        },
    );
    assert_eq!(validate_all(&p, &joined), 8);
    let options = Options {
        branch_complete_arms: false,
        max_split_candidates: 1,
        join_every_split: false,
        ..Default::default()
    };
    let (build, events) = build_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{events:#?}")
    };
    let splits: Vec<&String> = events
        .iter()
        .filter(|e| e.starts_with("split on "))
        .collect();
    assert!(splits[0].starts_with("split on g at []"), "{splits:?}");
    // On k = false, g folds to false. Only the join connects g to witness.
    assert!(splits[1].starts_with("split on k at []"), "{splits:?}");
    let witness = key(&p, "witness", &[]);
    let (yes, no) = plan
        .root()
        .steps
        .iter()
        .find_map(|s| match s {
            Step::Join {
                on,
                when_true: Some(yes),
                when_false: Some(no),
                supplies,
                ..
            } if *on == key(&p, "g", &[]) && supplies.contains(&witness) => Some((yes, no)),
            _ => None,
        })
        .expect("witness is supplied by the join on g");
    for (steps, expected) in [(yes, true), (no, false)] {
        assert!(steps.iter().any(|s| matches!(s,
            Step::Settle { fact, value, .. } if *fact == witness && *value == expected
        )));
    }
    let End::Branch {
        on,
        when_false: Some(arm),
        ..
    } = &plan.root().end
    else {
        panic!("expected a branch after the join")
    };
    assert_eq!(*on, key(&p, "k", &[]));
    // With the joined proof now known false, z's rule is dead. Its
    // computation must still wait for the join to publish witness.
    let z = key(&p, "z", &[]);
    assert!(arm.steps.iter().any(|s| matches!(s,
        Step::Compute { fact, expression, prerequisites, .. } if *fact == z &&
          expression.nodes.as_slice() == [denotate_plan::Term::Constant(false)] && prerequisites.contains(&witness)
    )), "z still reads witness at runtime: {}", outline(arm));
    assert_eq!(validate_all(&p, &plan), 8);
}

#[test]
fn a_value_every_arm_refines_alike_stays_constant_after_the_join() {
    // c is computed at the root and false on both arms of g. After the
    // join on g, t's first rule is dead and t computes its second alone.
    // The joined p and q differ between the arms and stay conditional.
    let p = loaded(
        "input x(); input y(); input w();
         relation g(); g() :- x();
         relation g2(); g2() :- g();
         relation c(); c() :- g(), !g2();
         relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p();
         relation t(); t() :- c(), p(), w(); t() :- w(), y();
         relation post(); post() :- p(), x(); post() :- q(), !x();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    // Joined at every split (C7) the plan replays too; t is then supplied
    // by the join. The assertions below follow the join of the stuck cycle
    // alone, whose continuation computes t.
    assert_eq!(
        validate_all(
            &p,
            &ready(
                &p,
                &Options {
                    branch_complete_arms: false,
                    ..Default::default()
                }
            )
        ),
        8
    );
    let branching = Options {
        branch_complete_arms: false,
        join_every_split: false,
        ..Default::default()
    };
    let (build, events) = build_with_events(&p, &branching);
    let Build::Ready(plan) = build else {
        panic!("{events:#?}")
    };
    let steps = &plan.root().steps;
    let join = steps
        .iter()
        .position(|s| matches!(s, Step::Join { on, .. } if *on == key(&p, "g", &[])))
        .unwrap_or_else(|| panic!("{}", outline(plan.root())));
    let Some(Step::Compute {
        expression,
        prerequisites,
        ..
    }) = steps[join + 1..]
        .iter()
        .find(|s| matches!(s, Step::Compute { fact, .. } if *fact == key(&p, "t", &[])))
    else {
        panic!("{}", outline(plan.root()))
    };
    let reads: BTreeSet<&AtomKey> = expression
        .nodes
        .iter()
        .filter_map(|t| match t {
            Term::Read(k) => Some(k),
            _ => None,
        })
        .collect();
    assert_eq!(
        reads,
        BTreeSet::from([&key(&p, "w", &[]), &key(&p, "y", &[])]),
        "{}",
        outline(plan.root())
    );
    assert!(prerequisites.contains(&key(&p, "c", &[])));
    // The arms established opposite raw x values. Their continuation
    // computes post against the selected arm and the original input.
    let post = key(&p, "post", &[]);
    assert!(
        steps[join + 1..]
            .iter()
            .any(|s| matches!(s, Step::Compute {fact, ..} if *fact == post))
    );
    assert_eq!(validate_all(&p, &plan), 8);
}

/// H's computation `h = hc = g2 = g` is folded on both arms of g: true,
/// with every fact settled, and false, with m and n left open.
fn folded_hypothesis(extra: &str) -> denotate_ir_text::LoadedProgram {
    loaded(&format!(
        "input x(); input y();
         relation g(); g() :- x();
         relation g2(); g2() :- g();
         relation hc(); hc() :- g2();
         relation h(); h() :- hc();
         relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p(), y();
         relation m(); relation n(); m() :- !g(), !n(), y(); n() :- !g(), !m(), y();
         {extra}
         verification v {{ semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }}"
    ))
}

#[test]
fn a_folded_hypothesis_keeps_its_rejection_and_certification_obligations() {
    // No root probe: classification is answered on the paths. H folded
    // false ends its arm only through the rejection question, and that
    // arm still owes classification existence; H folded true owes its
    // trace check and ambiguity.
    let p = folded_hypothesis("");
    let options = Options {
        classification_probe: Some(0),
        ..Default::default()
    };
    let (build, events) = build_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{events:#?}")
    };
    let split = events
        .iter()
        .find(|e| e.starts_with("split on g at []"))
        .unwrap_or_else(|| panic!("{events:#?}"));
    assert!(split.ends_with("; refined 3 / 3"), "{split}");
    let End::Branch {
        when_true: Some(t),
        when_false: Some(f),
        ..
    } = &plan.root().end
    else {
        panic!("{}", outline(plan.root()))
    };
    assert!(matches!(t.end, End::Complete), "{}", outline(plan.root()));
    assert!(matches!(f.end, End::Rejected), "{}", outline(plan.root()));
    let rejected = events
        .iter()
        .position(|e| e.starts_with("rejected [g = false]"))
        .unwrap_or_else(|| panic!("{events:#?}"));
    assert!(
        events[..rejected]
            .iter()
            .any(|e| e.starts_with("trace check at [g = true]")),
        "{events:#?}"
    );
    assert!(
        events.iter().any(|e| e
            .starts_with("scheduling finished; certifying 1 existence and 1 ambiguity regions")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 4);

    // A broken totality promise: a proof of a = false that no
    // interpretation supports where enabled holds. The folded accepted
    // arm's trace check still finds it.
    let p = folded_hypothesis("input enabled(); relation a(); a() :- !a(), enabled();");
    let (build, events) = build_with_events(&p, &options);
    let Build::Problems(problems) = build else {
        panic!("{build:?}\n{events:#?}")
    };
    assert!(
        problems
            .iter()
            .any(|q| matches!(q, Problem::ProcessingNoMeaning { path, .. }
            if *path == vec![(key(&p, "g", &[]), true)])),
        "{problems:#?}"
    );
}

#[test]
fn a_wait_cycle_live_after_folding_still_cannot_be_sequenced() {
    // Both guards fold to resp: on resp = false both tasks are dead, and on
    // resp = true both apply and wait on each other.
    let p = request_response("resp() :- !i(); pre() :- resp(); preb() :- resp();");
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            ..Default::default()
        };
        let (build, events) = build_with_events(&p, &options);
        let Build::Problems(problems) = build else {
            panic!("{build:?}\n{events:#?}")
        };
        let [Problem::CannotSequence { path, facts, .. }] = problems.as_slice() else {
            panic!("{problems:#?}\n{events:#?}")
        };
        // The Response path. pre and preb are each read once, so the split
        // is on resp, which they read (C3).
        assert_eq!(
            path.first(),
            Some(&(key(&p, "resp", &[]), true)),
            "{events:#?}"
        );
        assert!(path.iter().all(|(_, v)| *v), "{path:?}");
        for fact in ["parse", "build", "ready_p", "ready_b"] {
            assert!(facts.contains(&key(&p, fact, &[])), "{fact}: {facts:?}");
        }
    }
}

/// A live escape can hold a head open without a value or timing cycle.
fn without_knot(extra: &str) -> denotate_ir_text::LoadedProgram {
    loaded(&format!(
        "input z(); input go(); relation h(); h() :- go();
         relation build(); relation x(); relation y();
         x() :- build(); y() :- build();
         {extra}
         verification v {{ semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }}"
    ))
}

#[test]
fn with_no_frontier_the_most_read_fix_comes_first_and_before_the_proofs() {
    // 300 computed fill facts, each read by one rule of x (twice in its
    // body), come before k in fact order; k is true on every permitted
    // input and read by three open rules. Ranked by readers, k is in the
    // first fixing round, before any discovery, and its fix kills build.
    let names: Vec<String> = (1..=300).map(|n| format!("n{n}")).collect();
    let p = without_knot(&format!(
        "sort N; const {}: N; sort M; const m1: M;
         input kind(m: M) exactly_one(group_by: ());
         relation slot(n: N); {}
         relation fill(n: N); fill(X) :- slot(X), z();
         x() :- fill(X), fill(X), z();
         relation k(); k() :- kind(m1);
         x() :- k(), z();
         build() :- build(), !h(), !k();
         y() :- !k(), z();",
        names.join(", "),
        names
            .iter()
            .map(|n| format!("slot({n});"))
            .collect::<String>()
    ));
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    let fixed = events
        .iter()
        .position(|e| e.starts_with("fixed ") && e.contains(" at [] ") && e.ends_with(": k = true"))
        .unwrap_or_else(|| panic!("{events:#?}"));
    assert!(
        events[fixed].starts_with("fixed 1 of 256 candidates"),
        "{events:#?}"
    );
    assert!(
        !events[..fixed]
            .iter()
            .any(|e| e.starts_with("discovery ") || e.starts_with("proofs ")),
        "{events:#?}"
    );
    assert_eq!(plan.splits(), 0);
    validate_all(&p, &plan);
}

#[test]
fn an_unproductive_early_fix_leaves_the_proofs_their_turn() {
    // f1 and f2 vary, so the early fixing question finds nothing; build's
    // equation is false on every run, and the proof settles it.
    let p = without_knot(
        "relation f1(); f1() :- z(); relation f2(); f2() :- !z();
         build() :- build(), !h(), f1(), f2();",
    );
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert!(
        !events.iter().any(|e| e.starts_with("fixed ")),
        "{events:#?}"
    );
    let done = events.iter().find(|e| e.starts_with("done:")).unwrap();
    assert!(done.contains("\"plan_constants\""), "{done}");
    assert!(
        events
            .iter()
            .any(|e| e.starts_with("proofs at [] over every open fact")),
        "{events:#?}"
    );
    assert_eq!(proved(&plan, &key(&p, "build", &[])), vec![false]);
    assert_eq!(plan.splits(), 0);
    validate_all(&p, &plan);
}

/// Constraint lines of a term in a value knot t <-> t2, with one model on
/// every input: cb false makes l2 false (C3). l1 is read
/// twice in one body, l2 through the nested intermediate m, which also
/// reaches ca; l3 is read negatively, l4 by two rules (one of a computed
/// head), and H is read once.
fn lines(ca: &str) -> denotate_ir_text::LoadedProgram {
    loaded(&format!(
        "sort M; const m1: M; input kind(m: M) exactly_one(group_by: ());
         input a(); input b(); input w(); input z(); input q();
         relation ca(); {ca}
         relation cb(); cb() :- b();
         relation cw(); cw() :- w();
         relation cz(); cz() :- z();
         relation ch(); ch() :- q();
         relation m(); m() :- cb(), ca();
         relation l1(); l1() :- ca();
         relation l2(); l2() :- m();
         relation l3(); l3() :- cw();
         relation l4(); l4() :- cz();
         relation done(); done() :- l4();
         relation h(); h() :- ch();
         relation t(); relation t2();
         t() :- l1(), l1(), l2(), !l3(), l4(), h(), !t2();
         t2() :- !cb(), !t();
         verification v {{ semantics: completion; hypothesis: h; assumptions: []; obligations: []; }}"
    ))
}

#[test]
fn facts_read_once_pass_their_split_weight_to_what_they_read() {
    let p = lines("ca() :- a();");
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    validate_all(&p, &plan);
    let first = events
        .iter()
        .find(|e| e.starts_with("split candidates at []"))
        .unwrap_or_else(|| panic!("{events:#?}"));
    // cb is credited by both knot rules; ca once, though t's rule reaches
    // it through l1 and through l2 and m. Ties keep the order of encounter.
    assert_eq!(
        first, "split candidates at []: cb, ca, l3, l4, h; read once, passed through: l1, l2, m",
        "{events:#?}"
    );
}

#[test]
fn fixing_still_reaches_a_line_read_once_and_what_it_reads() {
    // ca and l1 are true on every permitted input. Only the fix list holds
    // l1, and it fixes both.
    let p = lines("ca() :- kind(m1);");
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    validate_all(&p, &plan);
    let fixed = events
        .iter()
        .find(|e| e.starts_with("fixed ") && e.contains(" at [] "))
        .unwrap_or_else(|| panic!("{events:#?}"));
    assert!(
        fixed.contains("l1 = true") && fixed.contains("ca = true"),
        "{fixed}"
    );
}

#[test]
fn a_wait_cycle_fed_by_a_fact_left_out_as_read_once_is_not_called_unsequenceable() {
    // As in the live wait cycle above, but parse has a second rule reading
    // l = c1 and c2, which is read once and passes its weight to them. On
    // resp = true a split on c1 or c2 settles nothing on either arm, while
    // l = true would let the path complete. The search left l out, so the
    // path is reported blocked, not CannotSequence.
    let live = "resp() :- !i(); pre() :- resp(); preb() :- resp();";
    let p = request_response(&format!(
        "{live} input s(); input u(); relation c1(); c1() :- s(); relation c2(); c2() :- u();
         relation l(); l() :- c1(), c2(); parse() :- l(), ready_p();"
    ));
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Problems(problems) = build else {
        panic!("{build:?}\n{events:#?}")
    };
    assert!(
        !problems
            .iter()
            .any(|q| matches!(q, Problem::CannotSequence { .. })),
        "{problems:#?}\n{events:#?}"
    );
    assert!(
        problems.iter().any(|q| matches!(q,
            Problem::Blocked { path, reason: denotate_plan::completion::Blocked::NoSplit, .. }
                if path.first() == Some(&(key(&p, "resp", &[]), true)))),
        "{problems:#?}\n{events:#?}"
    );
    assert!(
        events.iter().any(
            |e| e.starts_with("split candidates at [resp = true]: c1, c2;")
                && e.ends_with("passed through: l")
        ),
        "{events:#?}"
    );
}

/// Eight independent request/response wait cycles, each cut only by a
/// split on its own resp(k). Wait cycles do not join, so every arm splits
/// on the next one: 255 splits at depth 8.
fn eight_wait_cycles() -> denotate_ir_text::LoadedProgram {
    let ks: Vec<String> = (1..=8).map(|k| format!("k{k}")).collect();
    loaded(&format!(
        "sort K; const {}: K; input i(k: K); input z();
         relation slot(k: K); {}
         relation resp(k: K); resp(K) :- slot(K), !i(K);
         relation pre(k: K); pre(K) :- resp(K);
         relation preb(k: K); preb(K) :- slot(K), !resp(K);
         relation parse(k: K) event; parse(K) :- pre(K), ready_p(K);
         relation build(k: K) event; build(K) :- preb(K), ready_b(K);
         relation x(k: K); x(K) :- parse(K), z(); x(K) :- resp(K), z();
         relation y(k: K); y(K) :- build(K), z(); y(K) :- slot(K), !resp(K), z();
         relation ready_p(k: K) precedence; ready_p(K) :- y(K); ready_p(K) :- slot(K), !y(K);
         relation ready_b(k: K) precedence; ready_b(K) :- x(K); ready_b(K) :- slot(K), !x(K);
         verification v {{ semantics: completion; assumptions: []; obligations: []; }}",
        ks.join(", "),
        ks.iter().map(|k| format!("slot({k});")).collect::<String>()
    ))
}

#[test]
fn a_completion_plan_has_no_default_split_count() {
    // Without joins of every split, each arm splits on the next cycle.
    let p = eight_wait_cycles();
    let branching = Options {
        branch_complete_arms: false,
        join_every_split: false,
        ..Default::default()
    };
    let (build, events) = build_with_events(&p, &branching);
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert_eq!(plan.splits(), 255);
    assert_eq!(validate_all(&p, &plan), 512);
    // A count equal to the bound on a finished build is success.
    let exact = Options {
        branch_complete_arms: false,
        max_splits: Some(255),
        ..branching
    };
    assert!(matches!(build_with_events(&p, &exact).0, Build::Ready(_)));
    // Joined (C7), each cycle is planned once, one after the other.
    let (build, events) = build_with_events(
        &p,
        &Options {
            branch_complete_arms: false,
            ..Default::default()
        },
    );
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert_eq!(plan.splits(), 8);
    assert_eq!(
        events.iter().filter(|e| e.contains(": joined;")).count(),
        8,
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 512);
}

#[test]
fn an_explicit_split_count_stops_paths_as_a_limit_with_one_summary() {
    let p = eight_wait_cycles();
    for (bound, stopped) in [(254, 1), (1, 2)] {
        let options = Options {
            max_splits: Some(bound),
            join_every_split: false,
            ..Default::default()
        };
        let (build, events) = build_with_events(&p, &options);
        let Build::Problems(problems) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        assert_eq!(problems.len(), stopped, "{problems:#?}");
        assert!(
            problems.iter().all(|q| matches!(q,
                Problem::Blocked { reason: denotate_plan::completion::Blocked::Splits { bound: b }, .. }
                    if *b == bound)),
            "{problems:#?}"
        );
        let summaries: Vec<&String> = events
            .iter()
            .filter(|e| e.starts_with("splits limit "))
            .collect();
        assert_eq!(summaries.len(), 1, "{events:#?}");
        assert!(
            summaries[0].starts_with(&format!("splits limit {bound} reached: {stopped} paths")),
            "{summaries:?}"
        );
        assert!(
            !events.iter().any(|e| e.starts_with("blocked ")),
            "{events:#?}"
        );
    }
    // A depth limit stops each path at depth 3, and the siblings of a
    // stopped arm are still planned: all eight paths at that depth stop.
    let options = Options {
        max_split_depth: 3,
        join_every_split: false,
        ..Default::default()
    };
    let (build, events) = build_with_events(&p, &options);
    let Build::Problems(problems) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert_eq!(problems.len(), 8, "{problems:#?}");
    assert!(
        problems.iter().all(|q| matches!(q,
            Problem::Blocked { reason: denotate_plan::completion::Blocked::SplitDepth { bound: 3 }, path, .. }
                if path.len() == 3)),
        "{problems:#?}"
    );
    let summaries: Vec<&String> = events.iter().filter(|e| e.contains(" limit ")).collect();
    assert_eq!(summaries.len(), 1, "{events:#?}");
    assert!(
        summaries[0].starts_with("split depth limit 3 reached: 8 paths"),
        "{summaries:?}"
    );
}

#[test]
fn a_designated_fact_can_break_a_frontier_cycle_closed_by_a_wait() {
    let source = "input r() result; relation ready() precedence; ready() :- readable(); ready() :- !readable();
         relation applies() event; applies() :- ready();
         relation term(); term() :- applies(), r();
         relation h(); h() :- term();
         relation expected(); expected() :- term(); expected() :- expected(), !h();
         relation readable(); readable() :- expected();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }";
    let p = loaded(source);
    for validate_lowering in [false, true] {
        for designate in [false, true] {
            let (result, events) = build_with_events(
                &p,
                &Options {
                    validate_lowering,
                    hypothesis_settles: designate
                        .then(|| BTreeSet::from([key(&p, "expected", &[]).relation])),
                    ..Default::default()
                },
            );
            // Designated, expected's escape is left out (ask 39a): the knot
            // closed by the wait loses its self-loop.
            let knot = if designate {
                "frontier at []: 0 value-knot facts, 5 wait-knot facts"
            } else {
                "frontier at []: 0 value-knot facts, 6 wait-knot facts"
            };
            assert!(events.iter().any(|e| e == knot), "{events:#?}");
            if designate {
                let Build::Ready(plan) = result else {
                    panic!("{result:#?}\n{events:#?}")
                };
                assert_eq!(validate_all(&p, &plan), 2);
                assert_eq!(early_reads(&p, &plan, "applies", &key(&p, "r", &[])), 0);
            } else {
                assert!(
                    matches!(result, Build::Problems(ref issues) if issues.iter().any(|p| matches!(p, Problem::CannotSequence {..}))),
                    "{result:#?}"
                );
            }
        }
    }
    let with_value_knot = loaded(&format!("{source} relation q(); q() :- q();"));
    let (_, events) = build_with_events(&with_value_knot, &Options::default());
    assert_eq!(
        events
            .iter()
            .find(|e| e.starts_with("frontier at []"))
            .map(String::as_str),
        Some("frontier at []: 1 value-knot facts, 0 wait-knot facts")
    );
}

#[test]
fn exclusive_input_values_cut_the_writer_wait_cycle_on_either_arm() {
    // A truth on one slot excludes its siblings. A false slot leaves the
    // other two values possible. The independent slot has the same labels.
    for (decl, selected, exclusive) in [
        ("at_most_one(group_by: (slot))", "", true),
        ("exactly_one(group_by: (slot))", "", true),
        ("", "single", true),
        ("", "", false),
        ("at_least_one(group_by: (slot))", "", false),
    ] {
        let p = request_response_with(
            &format!(
                "sort S; const one, two: S; sort M; const a,b,c: M;
             input kind(slot:S,m:M) {decl};
             assumption single: at_most_one(kind,group_by:(slot));
             resp() :- kind(one,a); pre() :- kind(one,a); preb() :- kind(one,b);
             relation third(); third() :- kind(one,c);
             relation independent(); independent() :- x(), kind(two,b);
             relation remainder(); remainder() :- y(), kind(one,c);"
            ),
            selected,
        );
        for validate_lowering in [false, true] {
            let (build, events) = build_with_events(
                &p,
                &Options {
                    validate_lowering,
                    ..Default::default()
                },
            );
            if exclusive {
                let Build::Ready(plan) = build else {
                    panic!("{decl} {selected}: {build:#?}\n{events:#?}")
                };
                assert_eq!(plan.splits(), 1, "{events:#?}");
                // All three other computed tests are refined immediately
                // on the true arm, before the next SAT fixing round.
                let taken = events.iter().find(|e| e.starts_with("split on ")).unwrap();
                assert!(taken.contains("; refined 3 / "), "{taken}");
                assert!(
                    !events.iter().any(|e| e.starts_with("fixed ")),
                    "{events:#?}"
                );
                assert!(validate_all(&p, &plan) > 0);
                assert_eq!(early_reads(&p, &plan, "parse", &key(&p, "ra", &["v1"])), 0);
                assert_eq!(early_reads(&p, &plan, "build", &key(&p, "rb", &["v1"])), 0);
            } else {
                assert!(
                    matches!(build,Build::Problems(ref p) if p.iter().any(|x|matches!(x,Problem::CannotSequence{..}))),
                    "{build:#?}\n{events:#?}"
                );
            }
        }
    }
}

/// A wait cycle cut only by a split on `t`: p waits for y, y for b, b for
/// x, x for p; x reads `read` once p has fired.
fn request_cycle(t: &str, read: &str) -> String {
    format!(
        " relation p_{t}() event; p_{t}() :- {t}(), rp_{t}();
         relation b_{t}() event; b_{t}() :- !{t}(), rb_{t}();
         relation x_{t}(); x_{t}() :- p_{t}(), {read}();
         relation y_{t}(); y_{t}() :- b_{t}(), z();
         relation rp_{t}() precedence; rp_{t}() :- y_{t}(); rp_{t}() :- !y_{t}();
         relation rb_{t}() precedence; rb_{t}() :- x_{t}(); rb_{t}() :- !x_{t}();"
    )
}

/// A merchant example as wait cycles (C7): the merchant terms ss
/// (5541) and afd (5542), three transaction codes and three POS values,
/// each test cutting its own request cycle, and fuel consuming the
/// merchant tasks' results.
fn merchant_toy() -> denotate_ir_text::LoadedProgram {
    let mut text = String::from(
        "sort M; const m5541, m5542, mother: M; input mcc(m: M) exactly_one(group_by: ());
         sort P; const p10, p11, p20: P; input pcode(c: P) exactly_one(group_by: ());
         sort Q; const q13, q51, qother: Q; input pos(q: Q) exactly_one(group_by: ());
         input z(); input r_ss() result; input r_afd() result;
         relation ss(); ss() :- mcc(m5541); relation afd(); afd() :- mcc(m5542);
         relation c10(); c10() :- pcode(p10); relation c11(); c11() :- pcode(p11);
         relation c20(); c20() :- pcode(p20);
         relation d13(); d13() :- pos(q13); relation d51(); d51() :- pos(q51);
         relation dother(); dother() :- pos(qother);
         relation fuel(); fuel() :- x_ss(); fuel() :- x_afd();",
    );
    for t in ["ss", "afd"] {
        text.push_str(&request_cycle(t, &format!("r_{t}")));
    }
    for t in ["c10", "c11", "c20", "d13", "d51", "dother"] {
        text.push_str(&request_cycle(t, "z"));
    }
    text.push_str(" verification v { semantics: completion; assumptions: []; obligations: []; }");
    loaded(&text)
}

/// Complete or rejected ends of a plan tree.
fn leaves(b: &denotate_plan::completion::Block) -> usize {
    match &b.end {
        End::Branch {
            when_true,
            when_false,
            ..
        } => [when_true, when_false]
            .into_iter()
            .flatten()
            .map(|b| leaves(b))
            .sum(),
        _ => 1,
    }
}

/// The selectors of a plan's joins, at any depth, with repetitions.
fn joins_on(b: &denotate_plan::completion::Block) -> Vec<AtomKey> {
    let mut out = vec![];
    for step in steps_of(b) {
        if let Step::Join { on, .. } = step {
            out.push(on.clone());
        }
    }
    out
}

#[test]
fn local_case_splits_are_joined_and_the_rest_is_planned_once() {
    // Branching, the code × POS part is planned under each of the three
    // merchant cases: 3 × 3 × 3 = 27 leaves. Joined at every split, each
    // selector is one case step and the plan has one leaf. ss = true
    // excludes 5542, so afd's cycle is settled on that arm only: owed by
    // ss, and settled by the join on afd.
    let p = merchant_toy();
    let branching = ready(
        &p,
        &Options {
            join_every_split: false,
            ..Default::default()
        },
    );
    assert_eq!(
        leaves(branching.root()),
        27,
        "{}",
        outline(branching.root())
    );
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(joined) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    // The last split's arms are complete (ask 29): it branches, so the
    // joined plan ends in two leaves.
    assert_eq!(leaves(joined.root()), 2, "{}", outline(joined.root()));
    let on = joins_on(joined.root());
    for t in ["ss", "afd", "c10", "c11", "d13"] {
        assert_eq!(
            on.iter().filter(|k| **k == key(&p, t, &[])).count(),
            1,
            "{t}: {}",
            outline(joined.root())
        );
    }
    assert!(
        events
            .iter()
            .any(|e| e.starts_with("join on ss at [] (#1): joined;") && !e.contains("owed 0)")),
        "{events:#?}"
    );
    // Every permitted input computes the same values both ways, in both
    // execution orders, and reads a merchant result only after its task
    // fired.
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    for w in permitted(&e) {
        let (_, a) = validate(&e, &program, &branching, &w).unwrap();
        let (_, b) = validate(&e, &program, &joined, &w).unwrap();
        assert_eq!(a.values, b.values, "{w:?}");
    }
    for t in ["ss", "afd"] {
        let result = key(&p, &format!("r_{t}"), &[]);
        assert_eq!(
            early_reads(&p, &joined, &format!("p_{t}"), &result),
            0,
            "{t}"
        );
    }
}

/// Join outcomes (C7). The knot a/bb is cut by g; m2/n2 by s2 and stays
/// open on both arms of g, holding back what reads it there.
fn join_outcomes() -> denotate_ir_text::LoadedProgram {
    loaded(
        "input x(); input y(); input w(); input u();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();
         relation same(); same() :- a(); same() :- bb();
         relation diff(); diff() :- a();
         relation mixed(); mixed() :- a(), w(); mixed() :- bb();
         relation kd(); kd() :- g(); kd() :- !g(), m2(); kd() :- !g(), !m2();
         relation kv(); kv() :- g(); kv() :- !g(), m2();
         relation both(); both() :- m2(), u();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    )
}

#[test]
fn a_join_supplies_both_arm_facts_proves_parent_constants_and_owes_the_rest() {
    // same: true on both arms; diff: true / false; mixed: w / true; kd:
    // true on g's true arm only, and true on every run, so proved on the
    // parent; kv: true on the true arm only, and m2 on the other, so owed;
    // both: open on both arms until s2.
    let p = join_outcomes();
    for (validate_lowering, full_trace) in [(false, false), (true, false), (false, true)] {
        let (build, events) = build_with_events(
            &p,
            &Options {
                validate_lowering,
                full_trace,
                ..Default::default()
            },
        );
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        let join = events
            .iter()
            .find(|e| e.starts_with("join on g at [] (#1): joined;"))
            .unwrap_or_else(|| panic!("{events:#?}"));
        assert!(
            join.contains("on one 2 (eligible 2 in 2 scopes, proved 1, owed 1)"),
            "{join}"
        );
        let supplies = plan
            .root()
            .steps
            .iter()
            .find_map(|s| match s {
                Step::Join { on, supplies, .. } if *on == key(&p, "g", &[]) => Some(supplies),
                _ => None,
            })
            .unwrap();
        for f in ["a", "bb", "same", "diff", "mixed"] {
            assert!(supplies.contains(&key(&p, f, &[])), "{f}: {supplies:?}");
        }
        for f in ["kd", "kv", "both"] {
            assert!(!supplies.contains(&key(&p, f, &[])), "{f}: {supplies:?}");
        }
        // kd is proved after the join, on the parent's prerequisites only.
        assert!(
            plan.root().steps.iter().any(|s| matches!(s,
            Step::Settle { fact, value: true, prerequisites, .. }
                if *fact == key(&p, "kd", &[]) && !prerequisites.contains(&key(&p, "g", &[])))),
            "{}",
            outline(plan.root())
        );
        // kv's true value on one arm installs nothing: it is computed once
        // m2 is known.
        assert!(proved(&plan, &key(&p, "kv", &[])).is_empty());
        assert_eq!(validate_all(&p, &plan), 16);
    }
}

#[test]
fn an_owing_selector_is_branched_on_once_the_independent_work_is_done() {
    // o is true on g's true arm. On the false arm it reads m2, open until
    // s2 is split, and is false only once that frontier is gone: o is owed
    // by g. The join on s2 comes first; then g is branched on once. This is
    // the late demand alone: complete arms are joined and a locked
    // frontier waits (asks 29 and 31 off).
    let late = Options {
        branch_complete_arms: false,
        locked_owner_first: false,
        ..Default::default()
    };
    let p = loaded(
        "input x(); input y(); input w();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();
         relation o(); o() :- g(); o() :- !g(), o(), w(), !w(), m2();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    for sweep_questions in [Some(16), Some(1), None] {
        let options = Options {
            sweep_questions,
            ..late.clone()
        };
        let (build, events) = build_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        let at = |prefix: &str| {
            events
                .iter()
                .position(|e| e.starts_with(prefix))
                .unwrap_or_else(|| panic!("{prefix}: {events:#?}"))
        };
        let owed = at("join on g at [] (#1): joined;");
        assert!(events[owed].contains("owed 1)"), "{}", events[owed]);
        let again: Vec<&String> = events
            .iter()
            .filter(|e| e.starts_with("split on g again at []"))
            .collect();
        assert_eq!(
            again,
            ["split on g again at []: 1 facts owed"],
            "{events:#?}"
        );
        assert!(
            at("join on s2 at []") < at("split on g again"),
            "{events:#?}"
        );
        // At s2's join o is settled on one arm again: a second owner, with
        // no new proof offered for a fact already owed.
        let second = &events[at("join on s2 at [] (#1): joined;")];
        assert!(
            second.contains("on one 1 (eligible 0 in 0 scopes, proved 0, owed 1)"),
            "{second}"
        );
        let End::Branch { on, .. } = &plan.root().end else {
            panic!("{}", outline(plan.root()))
        };
        assert_eq!(*on, key(&p, "g", &[]));
        assert_eq!(plan.splits(), 3, "{}\n{events:#?}", outline(plan.root()));
        assert_eq!(validate_all(&p, &plan), 8);
    }
    // With two splits allowed, the owed branch is a limit stop, not a block.
    let (build, events) = build_with_events(
        &p,
        &Options {
            max_splits: Some(2),
            ..late
        },
    );
    let Build::Problems(problems) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert!(
        matches!(
            problems.as_slice(),
            [Problem::Blocked {
                reason: denotate_plan::completion::Blocked::Splits { bound: 2 },
                ..
            }]
        ),
        "{problems:#?}"
    );
}

#[test]
fn a_supply_behind_a_private_proof_branches_instead_of_joining() {
    // On g's true arm p is proved true (p = p or not p) and j is computed
    // from it; on the false arm j is true and p waits for m2. j is settled
    // on both arms, but its true-arm value rests on a proof private to that
    // arm, which only p's later value would be checked against: branch.
    let p = loaded(
        "input x(); input y(); input u(); input w();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();
         relation p(); p() :- g(), p(); p() :- g(), !p(); p() :- !g(), p(), m2(), w(), !w();
         relation j(); j() :- p(), u(); j() :- !g();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert!(
        events.iter().any(|e| e
            .starts_with("join on g at [] (#1): branched, a private proof of p behind a supply")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 16);
}

#[test]
fn a_rejecting_arm_still_branches() {
    // acc = !g and w: g's true arm rejects while m2 and n2 are still
    // open, so the split is not joined.
    let p = loaded(
        "input x(); input w(); input y();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();
         relation acc(); acc() :- !g(), w();
         verification v { semantics: completion; hypothesis: acc; assumptions: []; obligations: []; }",
    );
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert!(
        events
            .iter()
            .any(|e| e.starts_with("join on g at [] (#1): branched, an arm rejects")),
        "{events:#?}"
    );
    assert!(matches!(plan.root().end, End::Branch { .. }));
    assert_eq!(validate_all(&p, &plan), 8);
}

#[test]
fn a_join_reports_parent_proof_work_when_the_invocation_stops() {
    // Find the boundary between a completed discovery and its component
    // confirmation. Other planner questions may change the absolute call count.
    let p = join_outcomes();
    for quota in 1..=64 {
        let (build, events) = build_with_events(
            &p,
            &Options {
                max_oracle_calls: Some(quota),
                ..Default::default()
            },
        );
        let Some(split) = events
            .iter()
            .position(|e| e.starts_with("split on g at []:"))
        else {
            continue;
        };
        let after = &events[split + 1..];
        if after
            .iter()
            .any(|e| e.starts_with("stopped: plan_forced by oracle calls at []"))
            && !after.iter().any(|e| e.starts_with("split candidates"))
        {
            assert!(
                after
                    .iter()
                    .any(|e| e.starts_with("join on g at []") && e.contains("discovery 1")),
                "the join lost its completed discovery at the call limit: {after:#?}"
            );
            return;
        }
        if matches!(build, Build::Ready(_)) {
            break;
        }
    }
    panic!("no cutoff between discovery and confirmation at the join");
}

#[test]
fn a_shared_chain_of_join_supplies_fits_the_trace_question() {
    // Two arms compute the same chain. All 65 heads are supplied. Checking
    // each equation should not require encoding every preceding formula again.
    let mut source = String::from(
        "input x(); input z(); relation g(); g() :- x();
         relation a(); relation b(); a() :- g(), !b(); b() :- !g(), !a();
         relation v0(); v0() :- a(), z(); v0() :- b(), z();",
    );
    for i in 1..65 {
        source.push_str(&format!("relation v{i}(); v{i}() :- v{}(), z(); ", i - 1));
    }
    source.push_str("verification v { semantics: completion; assumptions: []; obligations: []; }");
    let p = loaded(&source);
    for join_every_split in [false, true] {
        let (build, _) = build_with_events(
            &p,
            &Options {
                full_trace: true,
                join_every_split,
                question_work: Some(50_000),
                ..Default::default()
            },
        );
        assert!(
            matches!(build, Build::Ready(_)),
            "join_every_split={join_every_split}: {build:?}"
        );
    }
}

#[test]
fn owed_facts_are_no_discovery_targets_on_a_later_branch() {
    // o is owed after the joins on s2 and g. The split on acc branches (one
    // arm rejects), so [acc = true] is a new context in which o is still
    // owed and the only open fact on the frontier: no discovery is asked
    // there until s2 is branched on again.
    let p = loaded(
        "input x(); input y(); input w(); input v();
         relation g(); g() :- x(); relation s2(); s2() :- y(); relation r(); r() :- v();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();
         relation q(); relation qn(); q() :- r(), !qn(), m2(); qn() :- !r(), !q();
         relation o(); o() :- g(); o() :- !g(), o(), w(), !w(), m2();
         relation acc(); acc() :- !q();
         verification v { semantics: completion; hypothesis: acc; assumptions: []; obligations: []; }",
    );
    // Under the defaults the owed fact meets a locked frontier after
    // branches; with complete arms joined and the late demand alone, after
    // the split on acc. Either way, no discovery is asked where it is the
    // owed open fact before its owner is branched on.
    for options in [
        Options::default(),
        Options {
            branch_complete_arms: false,
            locked_owner_first: false,
            ..Default::default()
        },
    ] {
        let (build, events) = build_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        let owner = events
            .iter()
            .find_map(|e| {
                e.strip_prefix("locked frontier at ")
                    .or_else(|| e.split_once(" again at ").map(|(_, rest)| rest))
            })
            .unwrap_or_else(|| panic!("{events:#?}"));
        let path = &owner[..owner.find("]:").unwrap() + 1];
        assert!(
            !events
                .iter()
                .any(|e| e.starts_with(&format!("discovery at {path} "))),
            "{path}: {events:#?}"
        );
        assert_eq!(validate_all(&p, &plan), 16);
    }
}

#[test]
fn a_join_preserves_opposite_computation_orders_on_its_arms() {
    // When g holds, p reads i and q reads p. On the other arm q reads j
    // and p reads q. Neither ordering works as a shared list of plain reads.
    let p = loaded(
        "input x(); input i(); input j(); relation g(); g() :- x();
         relation p(); p() :- g(), i(); p() :- !g(), q(), i();
         relation q(); q() :- !g(), j(); q() :- g(), p(), j();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    for full_trace in [false, true] {
        let plan = ready(
            &p,
            &Options {
                branch_complete_arms: false,
                full_trace,
                ..Options::default()
            },
        );
        let supplies = plan
            .root()
            .steps
            .iter()
            .find_map(|step| match step {
                Step::Join { on, supplies, .. } if *on == key(&p, "g", &[]) => Some(supplies),
                _ => None,
            })
            .expect("g joins the two arm computations");
        assert!(supplies.contains(&key(&p, "p", &[])) && supplies.contains(&key(&p, "q", &[])));
        assert_eq!(validate_all(&p, &plan), 8);
    }
}

#[test]
fn agreement_in_the_union_does_not_prove_a_one_arm_fact() {
    // kv is false when both selectors are false. That input has no model
    // for bad, so every model of the union gives kv=true. Its own cone varies.
    let p = loaded(
        "input x(); input y();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();
         relation kv(); kv() :- g(); kv() :- !g(), m2();
         relation bad(); bad() :- g(); bad() :- !g(), m2();
         bad() :- !g(), !m2(), !bad();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (_, events) = build_with_events(
        &p,
        &Options {
            max_split_candidates: 1,
            ..Default::default()
        },
    );
    let join = events
        .iter()
        .find(|e| e.starts_with("join on g at []"))
        .expect("join on g");
    assert!(
        join.contains("on one 2 (eligible 2 in 2 scopes, proved 1, owed 1)"),
        "{events:#?}"
    );
}

#[test]
fn a_split_with_a_complete_arm_branches_without_parent_proofs() {
    // m2/n2 die on the side of g where `side` holds, so that arm is
    // complete; on the other side they stay open. The split branches
    // (ask 29) before any parent proof, and the complete arm is an
    // ordinary checked leaf. With s2's knot independent of g, both arms
    // stay open and the split joins.
    for (side, label) in [("g()", "g = true"), ("!g()", "g = false")] {
        let p = loaded(&format!(
            "input x(); input y();
             relation g(); g() :- x(); relation s2(); s2() :- y();
             relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
             relation k(); k() :- {side};
             relation m2(); relation n2();
             m2() :- s2(), !n2(), !k(); n2() :- !s2(), !m2(), !k();
             verification v {{ semantics: completion; assumptions: []; obligations: []; }}"
        ));
        let (build, events) = build_with_events(&p, &Options::default());
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        assert!(
            events
                .iter()
                .any(|e| e.starts_with("join on g at [] (#1): branched, an arm is complete")),
            "{events:#?}"
        );
        assert!(
            !events.iter().any(|e| e.contains(": joined;")),
            "{events:#?}"
        );
        assert!(
            events
                .iter()
                .any(|e| e.starts_with(&format!("complete [{label}]"))),
            "{events:#?}"
        );
        assert!(
            events
                .iter()
                .any(|e| e.starts_with(&format!("trace check at [{label}]"))),
            "{events:#?}"
        );
        assert_eq!(validate_all(&p, &plan), 4);
    }
    let p = join_outcomes();
    let (_, events) = build_with_events(&p, &Options::default());
    assert!(
        events
            .iter()
            .any(|e| e.starts_with("join on g at [] (#1): joined;")),
        "{events:#?}"
    );
}

/// Questions of one kind from a build's closing event.
fn asked_kind(events: &[String], question: &str) -> usize {
    let done = events
        .iter()
        .find(|e| e.starts_with("done:") || e.starts_with("stopped:"))
        .unwrap_or_else(|| panic!("{events:#?}"));
    done.split(&format!("\"{question}\": "))
        .nth(1)
        .map_or(0, |n| {
            n.split(|c: char| !c.is_ascii_digit())
                .next()
                .unwrap()
                .parse()
                .unwrap()
        })
}

#[test]
fn proof_checks_are_shared_over_the_union_of_their_scopes() {
    // Four independent self-loops p = p or !p, each forced true. With a
    // precedence fact declared, every proof needs an original witness:
    // one union question covers all four (ask 30), and validated totality
    // likewise; the plan is the same either way.
    let mut source =
        String::from("input z(); relation rdy() precedence; rdy() :- z(); rdy() :- !z();");
    for i in 0..4 {
        source.push_str(&format!(
            " relation p{i}(); p{i}() :- p{i}(); p{i}() :- !p{i}();"
        ));
    }
    source.push_str(" verification v { semantics: completion; assumptions: []; obligations: []; }");
    let p = loaded(&source);
    for validate_lowering in [false, true] {
        let run = |batch_proof_checks| {
            let (build, events) = build_with_events(
                &p,
                &Options {
                    validate_lowering,
                    batch_proof_checks,
                    ..Default::default()
                },
            );
            let Build::Ready(plan) = build else {
                panic!("{build:#?}\n{events:#?}")
            };
            assert_eq!(validate_all(&p, &plan), 2);
            (outline(plan.root()), events)
        };
        let (batched, events) = run(true);
        assert_eq!(
            asked_kind(&events, "plan_exists (original witness, union)"),
            1
        );
        assert_eq!(asked_kind(&events, "plan_exists (original witness)"), 0);
        assert_eq!(
            asked_kind(&events, "plan_total (union)"),
            usize::from(validate_lowering)
        );
        assert_eq!(asked_kind(&events, "plan_total"), 0);
        let (single, events) = run(false);
        assert_eq!(asked_kind(&events, "plan_exists (original witness)"), 4);
        assert_eq!(batched, single);
    }
}

#[test]
fn an_empty_union_still_leaves_each_scope_its_own_witness() {
    // a = !u and !a has models only with u true, b = u and !b only with u
    // false: each is forced false in its own scope, which has a witness,
    // but the union has none. Both proofs are installed after the
    // individual questions. Validated, a's scope has no interpretation at
    // u = false: the union gap sends the scopes to their own questions,
    // which find a's violation, as without batching.
    let p = loaded(
        "input u(); relation rdy() precedence; rdy() :- u(); rdy() :- !u();
         relation a(); a() :- !u(), !a(); relation b(); b() :- u(), !b();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let (_, events) = build_with_events(&p, &Options::default());
    assert_eq!(
        asked_kind(&events, "plan_exists (original witness, union)"),
        1
    );
    assert_eq!(asked_kind(&events, "plan_exists (original witness)"), 2);
    assert!(
        events
            .iter()
            .any(|e| e.contains("settled 3 of 3") && e.contains("proof 2")),
        "{events:#?}"
    );
    for batch_proof_checks in [true, false] {
        let (build, events) = build_with_events(
            &p,
            &Options {
                validate_lowering: true,
                batch_proof_checks,
                ..Default::default()
            },
        );
        let Build::Problems(problems) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        assert!(
            matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "ordinary totality", literals, .. }]
                if literals.iter().any(|(k, _)| *k == key(&p, "a", &[]))),
            "{problems:#?}"
        );
    }
}

#[test]
fn a_join_shares_the_witness_of_its_parent_proofs() {
    // kd and kd2, true on g's true arm only and true on every run, are
    // proved on the parent path in their own scopes; with a precedence
    // fact declared each needs an original witness, and one union
    // question covers both. Without batching, two are asked. One candidate
    // per shortlist keeps g, first in fact order, the first split.
    let p = loaded(
        "input x(); input y(); input z();
         relation rdy() precedence; rdy() :- z(); rdy() :- !z();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();
         relation kd(); kd() :- g(); kd() :- !g(), m2(); kd() :- !g(), !m2();
         relation kd2(); kd2() :- g(); kd2() :- !g(), n2(); kd2() :- !g(), !n2();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    for (batch_proof_checks, witness) in [
        (true, "original witness 0 + 1 union"),
        (false, "original witness 2 + 0 union"),
    ] {
        let (build, events) = build_with_events(
            &p,
            &Options {
                batch_proof_checks,
                max_split_candidates: 1,
                ..Default::default()
            },
        );
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        let join = events
            .iter()
            .find(|e| e.starts_with("join on g at [] (#1): joined;"))
            .unwrap_or_else(|| panic!("{events:#?}"));
        assert!(
            join.contains("proved 2") && join.contains(witness),
            "{join}"
        );
        assert_eq!(validate_all(&p, &plan), 8);
    }
}

#[test]
fn a_locked_frontier_branches_on_its_owner_before_a_downstream_peel() {
    // o is owed by g (as above). Once s2 has branched, o alone is open on
    // the frontier and g owes it: the frontier is locked. z, downstream,
    // could be cut by a split on q. With ask 31 at its early position the
    // owner is taken first; with ask 38 (the default) the peel on q comes
    // first and the owner branch after it; without ask 31, the peel on q
    // comes before the late demand.
    let p = loaded(
        "input x(); input y(); input w(); input v();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();
         relation o(); o() :- g(); o() :- !g(), o(), w(), !w(), m2();
         relation q(); q() :- v(); relation z(); z() :- o(), q();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let at = |events: &[String], prefix: &str| {
        events
            .iter()
            .position(|e| e.starts_with(prefix))
            .unwrap_or_else(|| panic!("{prefix}: {events:#?}"))
    };
    let (build, events) = build_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    let locked = at(
        &events,
        "locked frontier at [s2 = true]: 1 facts, 1 owed; g owes 1",
    );
    assert!(
        at(&events, "split on q at [s2 = true]") < locked,
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 16);
    let (build, events) = build_with_events(
        &p,
        &Options {
            owner_after_turns: false,
            ..Default::default()
        },
    );
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    let locked = at(
        &events,
        "locked frontier at [s2 = true]: 1 facts, 1 owed; g owes 1",
    );
    assert!(
        events[locked + 1..]
            .iter()
            .find(|e| e.starts_with("split on "))
            .is_some_and(|e| e.starts_with("split on g at [s2 = true]")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 16);
    let (build, events) = build_with_events(
        &p,
        &Options {
            locked_owner_first: false,
            ..Default::default()
        },
    );
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert!(
        !events.iter().any(|e| e.starts_with("locked frontier")),
        "{events:#?}"
    );
    assert!(
        at(&events, "split on q at [s2 = true]") < at(&events, "split on g again at [s2 = true"),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 16);
    // At a split limit the owner branch is a limit stop, not a block.
    let (build, events) = build_with_events(
        &p,
        &Options {
            max_splits: Some(2),
            ..Default::default()
        },
    );
    let Build::Problems(problems) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert!(
        problems.iter().all(|q| matches!(
            q,
            Problem::Blocked {
                reason: denotate_plan::completion::Blocked::Splits { bound: 2 },
                ..
            }
        )),
        "{problems:#?}"
    );
}

#[test]
fn a_class_trial_keeps_terms_that_read_a_value_owner() {
    // Each term is true only for its own field value and y. The independent
    // cycle on s2 keeps the first value split from having a complete arm.
    // Once the selectors have joined, two term self-loops are owed. The
    // three value trials distinguish those terms even on the same y input.
    let mut source = String::from(
        "sort M; const m0, m1, m2: M; input x(m: M) exactly_one(group_by: ());
         input y(); input w();",
    );
    for i in 0..3 {
        source.push_str(&format!(
            " relation g{i}(); g{i}() :- x(m{i});
              relation a{i}(); relation b{i}();
              a{i}() :- g{i}(), !b{i}(); b{i}() :- !g{i}(), !a{i}();
              relation term{i}(); term{i}() :- g{i}(), y();
              term{i}() :- !g{i}(), term{i}(), w(), !w();"
        ));
    }
    source.push_str(
        " relation s2(); s2() :- y(); relation m2f(); relation n2();
          m2f() :- s2(), !n2(); n2() :- !s2(), !m2f();
          verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let p = loaded(&source);
    for validate_lowering in [false, true] {
        let (build, events) = build_with_events(
            &p,
            &Options {
                join_parent_proofs: false,
                max_split_candidates: 1,
                validate_lowering,
                ..Default::default()
            },
        );
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        assert_eq!(validate_all(&p, &plan), 12);
        let decision = events
            .iter()
            .find(|e| e.starts_with("owner classes at []:"))
            .unwrap_or_else(|| panic!("{events:#?}"));
        assert!(
            decision.contains("branch on")
                && ["{g0}", "{g1}", "{g2}"]
                    .iter()
                    .all(|m| decision.contains(m)),
            "{decision}"
        );
    }
}

#[test]
fn a_completed_batch_is_confirmed_before_forcing_the_rest_of_a_sweep() {
    let mut source =
        String::from("input z(); relation rdy() precedence; rdy() :- z(); rdy() :- !z();");
    for i in 0..150 {
        source.push_str(&format!(
            " relation p{i}(); p{i}() :- p{i}(); p{i}() :- !p{i}();"
        ));
    }
    source.push_str(" verification v { semantics: completion; assumptions: []; obligations: []; }");
    let p = loaded(&source);
    let (_, events) = build_with_events(
        &p,
        &Options {
            sweep_questions: None,
            max_oracle_calls: Some(100),
            ..Default::default()
        },
    );
    assert!(
        asked_kind(&events, "plan_exists (original witness, union)") > 0,
        "{events:#?}"
    );
}

/// Three values of one field, each cutting its own knot. val(v), owed by
/// value tests, is the value fact (its atom names the value); term2, also
/// owed, distinguishes m2 from the other values (ask 32). `card` is the
/// field's cardinality. With `own`, each val(v) also waits on m2f, so only
/// its own value's join owes it.
fn value_family(card: &str, own: bool) -> denotate_ir_text::LoadedProgram {
    value_family_with_term(
        card,
        own,
        "relation term2(); term2() :- x(m2), y(); term2() :- !x(m2), term2(), w(), !w();",
    )
}

fn value_family_with_term(card: &str, own: bool, term: &str) -> denotate_ir_text::LoadedProgram {
    let wait = if own { " m2f()," } else { "" };
    let mut source = format!(
        "sort M; const m0, m1, m2: M; input x(m: M) {card}(group_by: ());
         input y(); input w(); relation val(m: M); {term}"
    );
    for i in 0..3 {
        source.push_str(&format!(
            " relation g{i}(); g{i}() :- x(m{i});
              relation a{i}(); relation b{i}();
              a{i}() :- g{i}(), !b{i}(); b{i}() :- !g{i}(), !a{i}();
              val(m{i}) :- g{i}(), y(); val(m{i}) :- !g{i}(), val(m{i}),{wait} w(), !w();"
        ));
    }
    source.push_str(
        " relation s2(); s2() :- y(); relation m2f(); relation n2();
          m2f() :- s2(), !n2(); n2() :- !s2(), !m2f();
          verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    loaded(&source)
}

/// An optional field (ask 34) whose values m0..m2 have value tests g0..g2
/// (m1 stands for a declared "other" value); `values` > 3 adds values with
/// no test. Each val(v) shares a knot with the field's presence `present`,
/// defined by `presence`. `observers` are frontier terms reading the field.
fn presence_family(
    presence: &str,
    values: usize,
    observers: &str,
) -> denotate_ir_text::LoadedProgram {
    let constants: Vec<String> = (0..values).map(|i| format!("m{i}")).collect();
    let mut source = format!(
        "sort M; const {}: M; input x(m: M) at_most_one(group_by: ());
         input y(); input w(); input z(); relation val(m: M); relation present(); {presence}
         {observers}",
        constants.join(", ")
    );
    for i in 0..3 {
        source.push_str(&format!(
            " relation g{i}(); g{i}() :- x(m{i});
              relation a{i}(); relation b{i}();
              a{i}() :- g{i}(), !b{i}(); b{i}() :- !g{i}(), !a{i}();
              val(m{i}) :- g{i}(), y(); val(m{i}) :- g{i}(), val(m{i}), present(), w(), !w();"
        ));
    }
    source.push_str(
        " relation s2(); s2() :- y(); relation m2f(); relation n2();
          m2f() :- s2(), !n2(); n2() :- !s2(), !m2f();
          verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    loaded(&source)
}

/// pos, like a POS term, holds for a present value other than m2; term2
/// for m2 only.
const POS_TERM2: &str =
    "relation pos(); pos() :- x(m0), y(); pos() :- x(m1), y(); pos() :- pos(), w(), !w();
     relation term2(); term2() :- x(m2), y(); term2() :- !x(m2), term2(), w(), !w();";

/// The value tests' presence through their value facts.
const PRESENCE: &str = "present() :- val(m0); present() :- val(m1); present() :- val(m2);";

/// One value family build, with parent proofs off and one candidate per
/// shortlist so the value tests join in order.
fn family_build(
    p: &denotate_ir_text::LoadedProgram,
    owner_classes: bool,
) -> (denotate_plan::completion::Plan, Vec<String>) {
    family_build_with(
        p,
        Options {
            owner_classes,
            ..Default::default()
        },
    )
}

fn family_build_with(
    p: &denotate_ir_text::LoadedProgram,
    options: Options,
) -> (denotate_plan::completion::Plan, Vec<String>) {
    let (build, events) = build_with_events(
        p,
        &Options {
            join_parent_proofs: false,
            max_split_candidates: 1,
            ..options
        },
    );
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    (plan, events)
}

#[test]
fn a_locked_value_family_branches_at_its_class_boundary() {
    // At the lock, term2 and the other values' val facts are owed by all
    // three value tests. Leaving out the value facts, term2 separates m2
    // from the rest: the branch is on g2, not on g0, which owes as much and
    // joined first (ask 31 alone). On an optional field, absence is an
    // outcome no owner represents: ask 31's owner is taken.
    let p = value_family("exactly_one", false);
    let (plan, events) = family_build(&p, true);
    assert!(
        events
            .iter()
            .any(|e| e == "owner classes at []: {g0, g1} {g2}; branch on g2 (a singleton class)"),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 12);
    let (_, events) = family_build(&p, false);
    let locked = events
        .iter()
        .position(|e| e.starts_with("locked frontier at []"))
        .unwrap();
    assert!(
        events[locked + 1..]
            .iter()
            .find(|e| e.starts_with("split on "))
            .is_some_and(|e| e.starts_with("split on g0 at []")),
        "{events:#?}"
    );
    // On an optional field absence is compared too (ask 34); without it,
    // ask 31's owner is taken.
    let p = value_family("at_most_one", false);
    let (plan, events) = family_build(&p, true);
    assert!(
        events
            .iter()
            .any(|e| e == "owner classes at []: {g0, g1} {g2}; branch on g2 (a singleton class)"),
        "{events:#?}"
    );
    assert!(
        events
            .iter()
            .any(|e| e == "absence at []: equal to the class of g0"),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 16);
    let (plan, events) = family_build_with(
        &p,
        Options {
            absence_classes: false,
            ..Default::default()
        },
    );
    assert!(
        events
            .iter()
            .any(|e| e.starts_with("locked frontier at []")),
        "{events:#?}"
    );
    assert!(
        !events.iter().any(|e| e.starts_with("owner classes")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 16);
}

#[test]
fn one_class_covering_every_remaining_value_is_released_together() {
    // Each val(v) is owed by its own value test only. Once g2 is false the
    // remaining owners agree on the knot and cover every outcome left, so
    // they are released together; the branch on g0 that ask 31 would take
    // is not needed where nothing else stays open. On an optional field
    // they are released only with absence compared (ask 34).
    let p = value_family("exactly_one", true);
    let (plan, events) = family_build(&p, true);
    assert!(
        events.iter().any(|e| e
            == "owner classes at [g2 = false, s2 = false]: {g0, g1}; one class covers every outcome: released"),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 12);
    let (single, _) = family_build(&p, false);
    assert!(
        plan.splits() < single.splits(),
        "{} {}",
        plan.splits(),
        single.splits()
    );
    assert_eq!(validate_all(&p, &single), 12);
    let p = value_family("at_most_one", true);
    let (plan, events) = family_build(&p, true);
    assert!(events.iter().any(|e| e.contains("released")), "{events:#?}");
    assert_eq!(validate_all(&p, &plan), 16);
    let (plan, events) = family_build_with(
        &p,
        Options {
            absence_classes: false,
            ..Default::default()
        },
    );
    assert!(
        !events.iter().any(|e| e.contains("released")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 16);
}

#[test]
fn an_optional_field_compares_absence_at_its_class_boundary() {
    // present, one value fact per value under the same guard, is the
    // field's presence: left out of the comparison, g0 and g1 agree. pos
    // separates them from absence, term2 separates m2: the branch is on g2,
    // and absence is a class of its own with no owner to branch on.
    let p = presence_family(PRESENCE, 3, POS_TERM2);
    for validate_lowering in [false, true] {
        let (plan, events) = family_build_with(
            &p,
            Options {
                validate_lowering,
                ..Default::default()
            },
        );
        assert!(
            events.iter().any(|e| e
                == "owner classes at []: {g2} {g0, g1} {absence}; branch on g2 (a singleton class)"),
            "{events:#?}"
        );
        assert!(
            events
                .iter()
                .any(|e| e.starts_with("absence at []: differs from g2 on ")),
            "{events:#?}"
        );
        // Every permitted input, absence and each value, in both orders.
        assert_eq!(validate_all(&p, &plan), 32);
    }
    let (plan, events) = family_build_with(
        &p,
        Options {
            absence_classes: false,
            ..Default::default()
        },
    );
    assert!(
        !events.iter().any(|e| e.starts_with("owner classes")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 32);
}

#[test]
fn presence_stays_compared_unless_its_whole_definition_is_the_values() {
    // An unequal guard or an extra live rule leaves present an ordinary
    // observer, whose residual rule names each arm's own value; a value
    // with no test at the lock falls back to ask 31.
    for presence in [
        "present() :- val(m0); present() :- val(m1); present() :- val(m2), w();",
        "present() :- val(m0); present() :- val(m1); present() :- val(m2);
         present() :- val(m0), val(m1);",
    ] {
        let p = presence_family(presence, 3, POS_TERM2);
        let (plan, events) = family_build(&p, true);
        let classes = events
            .iter()
            .find(|e| e.starts_with("owner classes at []:"))
            .unwrap_or_else(|| panic!("{events:#?}"));
        assert!(classes.contains("{g0} {g1}"), "{presence}: {classes}");
        assert_eq!(validate_all(&p, &plan), 32);
    }
    let p = presence_family(PRESENCE, 4, POS_TERM2);
    let (plan, events) = family_build(&p, true);
    assert!(
        events
            .iter()
            .any(|e| e.starts_with("locked frontier at []")),
        "{events:#?}"
    );
    assert!(
        !events.iter().any(|e| e.starts_with("owner classes")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 40);
}

#[test]
fn values_alike_apart_from_absence_are_released_together() {
    // pos is present or zz: every value agrees on it, absence does not.
    // The values are released together; absence has no owner to branch on.
    let p = presence_family(
        PRESENCE,
        3,
        "relation pos(); pos() :- x(m0), y(); pos() :- x(m1), y(); pos() :- x(m2), y();
         pos() :- zz(), y(); pos() :- pos(), w(), !w(); relation zz(); zz() :- z();",
    );
    let (plan, events) = family_build(&p, true);
    assert!(
        events.iter().any(|e| e
            == "owner classes at [s2 = true]: {g0, g1, g2} {absence}; the values form one class apart from absence: released"),
        "{events:#?}"
    );
    assert!(
        events
            .iter()
            .any(|e| e == "absence at [s2 = true]: differs from g0 on pos"),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 32);
    let (plan, events) = family_build_with(
        &p,
        Options {
            absence_classes: false,
            ..Default::default()
        },
    );
    assert!(
        !events.iter().any(|e| e.contains("released")),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 32);
}

#[test]
fn a_term_with_a_field_value_argument_keeps_its_class_boundary() {
    // With y false every val is false, but eligible(m2) still distinguishes
    // the m2 input from m0 and m1. Its argument is the value it tests.
    for (declaration, head) in [
        ("eligible()", "eligible()"),
        ("eligible(m: M)", "eligible(m2)"),
    ] {
        let term = format!(
            "relation {declaration}; {head} :- x(m2), !y();
             {head} :- !x(m2), {head}, w(), !w();"
        );
        let p = value_family_with_term("exactly_one", false, &term);
        let (plan, events) = family_build(&p, true);
        assert_eq!(validate_all(&p, &plan), 12);
        let first = events
            .iter()
            .find(|e| e.starts_with("owner classes at []:"))
            .unwrap_or_else(|| panic!("{events:#?}"));
        assert!(first.contains("branch on g2"), "{head}: {first}");
    }
}

#[test]
fn a_value_family_with_different_guards_keeps_its_observer() {
    // The first two heads are always false; only m2 is eligible when y
    // is false. All three heads have a live rule reading their own input.
    let p = value_family_with_term(
        "exactly_one",
        false,
        "relation eligible(m: M);
         eligible(m0) :- x(m0), y(), !y();
         eligible(m1) :- x(m1), y(), !y();
         eligible(m2) :- x(m2), !y();
         eligible(m2) :- !x(m2), eligible(m2), w(), !w();",
    );
    let (plan, events) = family_build(&p, true);
    assert_eq!(validate_all(&p, &plan), 12);
    let first = events
        .iter()
        .find(|e| e.starts_with("owner classes at []:"))
        .unwrap_or_else(|| panic!("{events:#?}"));
    assert!(first.contains("branch on g2"), "{first}");
}

#[test]
fn a_stopped_join_reports_proofs_from_its_completed_batch() {
    // Each one-arm fact is forced in its own scope. The call limit leaves
    // room for a whole batch in the parent pass, but not for all scopes.
    let mut source = String::from(
        "input x(); input y(); input z();
         relation rdy() precedence; rdy() :- z(); rdy() :- !z();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();",
    );
    for i in 0..150 {
        source.push_str(&format!(
            " relation k{i}(); k{i}() :- g(); k{i}() :- !g(), m2(); k{i}() :- !g(), !m2();"
        ));
    }
    source.push_str(" verification v { semantics: completion; assumptions: []; obligations: []; }");
    let p = loaded(&source);
    let (_, events) = build_with_events(
        &p,
        &Options {
            max_split_candidates: 1,
            max_oracle_calls: Some(115),
            batch_forcing: false,
            ..Default::default()
        },
    );
    let stop = events
        .iter()
        .find(|e| {
            e.starts_with("join on g at []")
                && e.contains("stopped by oracle calls during parent proofs")
        })
        .unwrap_or_else(|| panic!("{events:#?}"));
    let count = stop
        .split_once(", proved ")
        .unwrap()
        .1
        .split(')')
        .next()
        .unwrap()
        .parse::<usize>()
        .unwrap();
    assert!(count > 0 && count < 150, "{stop}");
    assert!(asked_kind(&events, "plan_exists (original witness, union)") > 0);
}

#[test]
fn a_join_batches_its_forcing_questions() {
    // The same 150 one-arm facts, each forced in its own scope: with
    // ask 33 a few batched questions prove them all, each scope on its own
    // equations, within the call limit that stopped scope-by-scope forcing.
    let mut source = String::from(
        "input x(); input y(); input z();
         relation rdy() precedence; rdy() :- z(); rdy() :- !z();
         relation g(); g() :- x(); relation s2(); s2() :- y();
         relation a(); relation bb(); a() :- g(), !bb(); bb() :- !g(), !a();
         relation m2(); relation n2(); m2() :- s2(), !n2(); n2() :- !s2(), !m2();",
    );
    for i in 0..150 {
        source.push_str(&format!(
            " relation k{i}(); k{i}() :- g(); k{i}() :- !g(), m2(); k{i}() :- !g(), !m2();"
        ));
    }
    source.push_str(" verification v { semantics: completion; assumptions: []; obligations: []; }");
    let p = loaded(&source);
    let (_, events) = build_with_events(
        &p,
        &Options {
            max_split_candidates: 1,
            max_oracle_calls: Some(115),
            ..Default::default()
        },
    );
    let join = events
        .iter()
        .find(|e| e.starts_with("join on g at [] (#1): joined;"))
        .unwrap_or_else(|| panic!("{events:#?}"));
    assert!(join.contains("proved 150, owed 0"), "{join}");
    assert!(join.contains("forcing 0 ("), "{join}");
    assert!(
        join.contains("forcing batches 3 (")
            && join.contains(", 0 scopes on their own, 0 batches unsupported)"),
        "{join}"
    );
}
