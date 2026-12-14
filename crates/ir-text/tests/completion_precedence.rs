//! Precedence relations (plan 010): each declared ground fact has one value
//! on every permitted input, in every interpretation of its own dependency
//! cone. The checker certifies the whole vector in one question before the
//! planner may substitute it.
mod layer_one;
use denotate_check::{AtomKey, GroundAtom, completion_query::*};
use denotate_plan::{
    Options, Order,
    completion::{Build, Plan, Problem, Step},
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
        relation applies_a(); relation applies_b(); {applies}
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
fn call_literals_lead_from_a_wait_to_a_guarded_read() {
    let p = writers(
        "applies_a() :- g(), ready_a(); applies_b() :- !g(), ready_b();",
        VARYING,
    );
    let plan = ready(&p, &Options::default());
    assert_eq!(
        plan.waits(),
        &BTreeSet::from([
            (key(&p, "applies_a", &[]), true),
            (key(&p, "applies_b", &[]), true)
        ])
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
                reason: denotate_plan::completion::Blocked::SplitDepth,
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
fn a_double_negation_keeps_its_wait() {
    let p = loaded(
        "input go(); input raw();
        relation ready() precedence; ready() :- go(); ready() :- !go();
        relation not_ready(); not_ready() :- !ready();
        relation call(); call() :- !not_ready();
        relation value(); value() :- call(), raw();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    assert_eq!(
        plan.waits(),
        &BTreeSet::from([
            (key(&p, "not_ready", &[]), false),
            (key(&p, "call", &[]), true)
        ])
    );
    assert!(validate_all(&p, &plan) > 0);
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
         relation call(); call() :- ready();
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
        let plan = ready(
            &p,
            &Options {
                validate_lowering,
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
    }
}

#[test]
fn a_proof_through_double_negation_does_not_discharge_a_wait() {
    // nr_a is false on every run, but only once ready_a is computed:
    // proving it false would let A run before x is known.
    let p = writers(
        "relation nr_a(); nr_a() :- !ready_a();
        applies_a() :- g(), !nr_a(); applies_b() :- g(), ready_b();",
        VARYING,
    );
    let Build::Problems(problems) = build(&p, &Options::default()) else {
        panic!("a plan through a proved double negation")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::CannotSequence { .. }]),
        "{problems:#?}"
    );
}

#[test]
fn replay_rejects_a_proof_of_a_call_literal() {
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
fn values_after_a_declared_result_keep_their_proofs() {
    // c follows A's result and guards a read of the entry input go. Without
    // declared results go may be a result too, so y and c wait as well.
    let applies = "applies_a() :- g(), ready_a(); applies_b() :- !g(), ready_b();
        relation c(); c() :- y(); relation z(); z() :- c(), go();";
    let p = writers(applies, RESULTS);
    let calls = BTreeSet::from([
        (key(&p, "applies_a", &[]), true),
        (key(&p, "applies_b", &[]), true),
    ]);
    let plan = ready(&p, &Options::default());
    assert_eq!(plan.waits(), &calls);
    assert!(validate_all(&p, &plan) > 0);
    let p = writers(applies, VARYING);
    let plan = ready(&p, &Options::default());
    let mut conservative = calls;
    conservative.extend([(key(&p, "y", &[]), true), (key(&p, "c", &[]), true)]);
    assert_eq!(plan.waits(), &conservative);
    assert!(validate_all(&p, &plan) > 0);
}

#[test]
fn a_result_declaration_with_no_ground_facts_still_identifies_entry_inputs() {
    let p = loaded(
        "sort S; domain S = []; input r(v: S) result; input entry();
         relation wait() precedence; wait() :- entry(); wait() :- !entry();
         relation call(); call() :- wait();
         relation observed(); observed() :- call(), entry();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    assert!(plan.waits().is_empty(), "only the entry input is read");
    assert_eq!(validate_all(&p, &plan), 2);
}
