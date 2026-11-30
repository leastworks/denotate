use denotate_check::{GroundAtom, Limits, completion_query::*};
use denotate_ir_text::*;
fn loaded(text: &str) -> LoadedProgram {
    let s = SourceFile::new("file:///planning.den", 1, text);
    load(&ProgramMembership::single("root", [s.uri.clone()]), &[s]).unwrap()
}
fn engine(p: &LoadedProgram, queries: QueryLimits) -> Engine {
    let v = p.corpus.verifications().next().unwrap().id;
    let Preparation::Ready(e) = Engine::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        v,
        &Limits::default(),
        queries,
    )
    .unwrap() else {
        panic!()
    };
    e
}
fn atom(p: &LoadedProgram, name: &str) -> GroundAtom {
    GroundAtom::new(
        p.corpus.relations().find(|r| r.name == name).unwrap().id,
        [],
    )
}
const V: &str =
    "verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";

#[test]
fn classification_totality_covers_every_message_extending_the_input_pins() {
    let p = loaded(&format!(
        "input raw(); relation guard(); guard():-raw(); \
         relation odd(); odd():-!raw(),!odd(); relation h(); h():-guard(),!odd(); {V}"
    ));
    let e = engine(&p, Default::default());
    let options = CheckOptions::default();
    let raw = atom(&p, "raw");
    let guard = atom(&p, "guard");
    let pin = |a, v| RuntimePath::from([(a, v)]);
    // The raw pin selects the half of the input space with a model.
    assert!(matches!(
        e.planning_classification_total(&pin(raw, true), &options)
            .unwrap(),
        Search::None
    ));
    // A derived decision cannot filter out the message that has no model.
    let path = pin(guard, true);
    assert!(matches!(
        e.planning_classification_total(&path, &options).unwrap(),
        Search::Exists(_)
    ));
    let bounded = CheckOptions {
        max_worlds: 0,
        ..options
    };
    assert!(matches!(
        e.planning_classification_total(&path, &bounded).unwrap(),
        Search::Inconclusive(_)
    ));
}

#[test]
fn hypothesis_constant_does_not_erase_runtime_rejection() {
    let p = loaded(&format!("input raw();relation h();h():-raw();{V}"));
    let e = engine(&p, Default::default());
    let options = CheckOptions::default();
    assert_eq!(
        e.planning_context(&RuntimePath::new(), &options)
            .unwrap()
            .outcome,
        PathOutcome::Mixed
    );
    assert!(matches!(
        e.planning_constant(
            &RuntimePath::new(),
            &atom(&p, "raw"),
            ConstantScope::Classification,
            &options
        )
        .unwrap(),
        PlanningConstant::Proven { value: true, .. }
    ));
    for value in [false, true] {
        let path = RuntimePath::from([(atom(&p, "raw"), value)]);
        let expected = if value {
            PathOutcome::Accept
        } else {
            PathOutcome::Reject
        };
        for e in [&e, &engine(&p, Default::default())] {
            assert_eq!(
                e.planning_context(&path, &options).unwrap().outcome,
                expected
            );
            if !value {
                assert!(
                    matches!(e.planning_constant(&path,&atom(&p,"h"),ConstantScope::Classification,&options).unwrap(),PlanningConstant::ContextNotReady(c) if c.outcome==PathOutcome::Reject)
                );
            }
        }
    }
    assert!(
        e.planning_context(&RuntimePath::from([(atom(&p, "h"), true)]), &options)
            .is_err()
    );
}
#[test]
fn completion_constants_helpers_and_downstream_scopes_remain_separate() {
    let p = loaded(&format!(
        "relation p();p():-p();relation h();h():-p();relation helper();helper():-helper();relation broken();broken():-!broken();{V}"
    ));
    let e = engine(&p, Default::default());
    let path = RuntimePath::new();
    let opts = CheckOptions::default();
    assert_eq!(
        e.planning_context(&path, &opts).unwrap().outcome,
        PathOutcome::Accept
    );
    assert!(matches!(
        e.planning_constant(&path, &atom(&p, "p"), ConstantScope::Classification, &opts)
            .unwrap(),
        PlanningConstant::Proven { value: true, .. }
    ));
    assert!(matches!(
        e.planning_constant(&path, &atom(&p, "helper"), ConstantScope::Output, &opts)
            .unwrap(),
        PlanningConstant::Varying(_)
    ));
    assert!(matches!(
        e.planning_constant(&path, &atom(&p, "broken"), ConstantScope::Output, &opts)
            .unwrap(),
        PlanningConstant::NoInterpretation
    ));
    assert!(
        e.planning_constant(
            &path,
            &atom(&p, "helper"),
            ConstantScope::Classification,
            &opts
        )
        .is_err()
    );
}
#[test]
fn invalid_contract_and_empty_worlds_do_not_prove_constants() {
    for (definition, expected) in [
        ("a():-a();", PathOutcome::Invalid),
        ("", PathOutcome::NoPermittedInputs),
    ] {
        let p = loaded(&format!(
            "relation a();{definition}relation h();h();assumption valid:at_least_one(a,group_by:());verification v{{semantics:completion;hypothesis:h;decisions:[];assumptions:[valid];obligations:[];}}"
        ));
        let e = engine(&p, Default::default());
        assert_eq!(
            e.planning_context(&RuntimePath::new(), &Default::default())
                .unwrap()
                .outcome,
            expected
        );
        assert!(matches!(
            e.planning_constant(
                &RuntimePath::new(),
                &atom(&p, "h"),
                ConstantScope::Classification,
                &Default::default()
            )
            .unwrap(),
            PlanningConstant::ContextNotReady(_)
        ));
    }
}
#[test]
fn exhausted_path_query_is_inconclusive_and_does_not_contaminate_fresh_queries() {
    let p = loaded(&format!("input raw();relation h();h():-raw();{V}"));
    let e = engine(
        &p,
        QueryLimits {
            max_solves: 0,
            ..Default::default()
        },
    );
    assert_eq!(
        e.planning_context(&RuntimePath::new(), &Default::default())
            .unwrap()
            .outcome,
        PathOutcome::Inconclusive
    );
    assert_eq!(
        engine(&p, Default::default())
            .planning_context(&RuntimePath::new(), &Default::default())
            .unwrap()
            .outcome,
        PathOutcome::Mixed
    );
}
#[test]
fn runtime_outcome_matches_exhaustive_equations_including_reject_and_no_meaning() {
    let bodies = ["raw()", "!raw()", "p()", "!p()", "q()", "!q()"];
    let eval = |i: usize, raw: bool, p: bool, q: bool| [raw, !raw, p, !p, q, !q][i];
    for (i, a) in bodies.iter().enumerate() {
        for (j, b) in bodies.iter().enumerate() {
            let p = loaded(&format!(
                "input raw();relation p();relation q();p():-{a};q():-{b};relation h();h():-p(),q();{V}"
            ));
            let e = engine(&p, Default::default());
            for raw in [false, true] {
                let models: Vec<_> = (0..4)
                    .filter(|bits| {
                        let pv = bits & 1 != 0;
                        let qv = bits & 2 != 0;
                        pv == eval(i, raw, pv, qv) && qv == eval(j, raw, pv, qv)
                    })
                    .collect();
                let expected = if models.contains(&3) {
                    PathOutcome::Accept
                } else if models.is_empty() {
                    // No classification interpretation: invalid input, which
                    // the runtime plan rejects (024.38).
                    PathOutcome::Reject
                } else {
                    PathOutcome::Reject
                };
                let actual = e
                    .planning_context(
                        &RuntimePath::from([(atom(&p, "raw"), raw)]),
                        &Default::default(),
                    )
                    .unwrap();
                assert_eq!(actual.outcome, expected, "{a}, {b}, raw={raw}");
            }
        }
    }
}

#[test]
fn no_hypothesis_context_and_output_constants_do_not_consult_outside_equations() {
    let p = loaded(
        "input raw();relation bad();bad():-raw(),!bad();verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let e = engine(&p, Default::default());
    let path = RuntimePath::new();
    let opts = CheckOptions::default();
    assert_eq!(
        e.planning_context(&path, &opts).unwrap().outcome,
        PathOutcome::Accept
    );
    assert!(matches!(
        e.planning_constant(&path, &atom(&p, "raw"), ConstantScope::Output, &opts)
            .unwrap(),
        PlanningConstant::Varying(_)
    ));
    assert!(
        e.planning_constant(
            &path,
            &atom(&p, "raw"),
            ConstantScope::Classification,
            &opts
        )
        .is_err()
    );
}

#[test]
fn derived_path_pins_keep_their_definitions_in_every_scope() {
    // d is outside C(H). A pin on d must mean d's definition (d :- raw), in the
    // classification scope and in an empty output scope, never a constant fold.
    let p = loaded(&format!(
        "input raw();relation d();d():-raw();relation h();h():-raw();{V}"
    ));
    let e = engine(&p, Default::default());
    let d = |v| RuntimePath::from([(atom(&p, "d"), v)]);
    // d = true: reachable (raw = true has an H-model).
    assert!(matches!(
        e.planning_path_step(&d(true), None, true).unwrap(),
        PathStep::Forced { .. }
    ));
    // d = false means raw = false: no H-model, so unreachable under H.
    assert!(matches!(
        e.planning_path_step(&d(false), None, true).unwrap(),
        PathStep::Empty
    ));
    // Without H, in an empty output scope: both arms are permitted worlds.
    for v in [false, true] {
        assert!(matches!(
            e.planning_path_step(&d(v), Some(&std::collections::BTreeSet::new()), false)
                .unwrap(),
            PathStep::Forced { .. }
        ));
    }
    // The same without a hypothesis at all.
    let p = loaded(
        "input raw();relation d();d():-raw();relation out();out():-!d();verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let e = engine(&p, Default::default());
    for v in [false, true] {
        assert!(matches!(
            e.planning_path_step(
                &RuntimePath::from([(atom(&p, "d"), v)]),
                Some(&std::collections::BTreeSet::new()),
                false
            )
            .unwrap(),
            PathStep::Forced { .. }
        ));
    }
}

#[test]
fn skipping_every_known_constant_still_finds_an_empty_region() {
    // x :- i, !x has no interpretation where i holds; x is the only forcing
    // candidate. Skipping it (as a child path skips its ancestors' constants)
    // must not turn the empty region into a forced one.
    let p = loaded(&format!(
        "input i();relation x();x():-i(),!x();relation h();h():-!x();{V}"
    ));
    let e = engine(&p, Default::default());
    let on = |v| RuntimePath::from([(atom(&p, "i"), v)]);
    let x = atom(&p, "x");
    for skip in [vec![], vec![x.clone()]] {
        assert!(matches!(
            e.planning_path_step_skipping(&on(true), None, true, &skip)
                .unwrap(),
            PathStep::Empty
        ));
        // Where i is false, x is false and h holds: an interpretation exists;
        // a skipped constant is not reported again.
        match e
            .planning_path_step_skipping(&on(false), None, true, &skip)
            .unwrap()
        {
            PathStep::Forced { constants } => {
                assert_eq!(constants.iter().any(|(a, _)| *a == x), skip.is_empty());
            }
            other => panic!("{other:?}"),
        }
    }
}
