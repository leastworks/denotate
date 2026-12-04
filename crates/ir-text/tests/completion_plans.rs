use denotate_check::{AtomKey, GroundAtom, Limits};
use denotate_ir_text::*;
use denotate_plan::{
    Options, Order, Output,
    completion::{Build, Next, Outcome, Plan, Planner, Problem, Terminal},
};
use std::collections::{BTreeMap, BTreeSet};
fn loaded(text: &str) -> LoadedProgram {
    let s = SourceFile::new("file:///completion-plan.den", 1, text);
    load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap()
}
const V: &str = "verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";
fn atom(p: &LoadedProgram, name: &str) -> GroundAtom {
    GroundAtom::new(
        p.corpus.relations().find(|r| r.name == name).unwrap().id,
        [],
    )
}
fn key(p: &LoadedProgram, name: &str) -> AtomKey {
    AtomKey::from_atom(&p.keys, &atom(p, name)).unwrap()
}
fn build(p: &LoadedProgram, outputs: &[&str], opts: &Options) -> Build {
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
            .map(|n| Output {
                atom: atom(p, n),
                priority: 0,
            })
            .collect::<Vec<_>>(),
        opts,
    )
    .unwrap()
}
fn ready(b: Build) -> Plan {
    match b {
        Build::Ready(p) => p,
        other => panic!("{other:?}"),
    }
}
#[test]
fn actual_raw_drives_rejection_and_processing_never_runs_after_reject() {
    let p = loaded(&format!(
        "input raw();relation h();h():-raw();relation out();out():-raw();{V}"
    ));
    let plan = ready(build(&p, &["out"], &Options::default()));
    assert!(matches!(plan.terminal(), Some(Terminal::Test(_))));
    for raw in [false, true] {
        for order in [
            Order::Semantic,
            Order::ReverseSemantic,
            Order::OutputPriority,
        ] {
            let e = plan
                .execute_permitted(&BTreeMap::from([(key(&p, "raw"), raw)]), order, 1000)
                .unwrap();
            assert_eq!(matches!(e.outcome, Outcome::Accepted { .. }), raw);
            if let Outcome::Accepted { outputs } = e.outcome {
                assert!(outputs[&key(&p, "out")]);
            } else {
                assert!(!e.trace.contains(&key(&p, "out")));
            }
        }
    }
    assert!(
        plan.execute_permitted(&BTreeMap::new(), Order::Semantic, 1000)
            .is_err()
    );
    assert!(
        plan.execute_permitted(
            &BTreeMap::from([(key(&p, "raw"), true)]),
            Order::Semantic,
            0
        )
        .is_err()
    );
    let json = plan.to_json();
    assert_eq!(json["version"], 7);
    assert_eq!(json["semantics"], "completion");
    // The accepted region hangs off the accepting leaf: processing follows
    // acceptance by construction.
    assert_eq!(json["plan"]["next"]["kind"], "leaf");
    assert_eq!(json["plan"]["next"]["terminal"]["kind"], "classify");
    assert!(json["plan"]["next"]["accepted"]["nodes"].is_array());
    assert_eq!(
        json,
        ready(build(&p, &["out"], &Options::default())).to_json()
    );
}
#[test]
fn hypothesis_settles_self_support_without_a_least_fixpoint_kernel() {
    let p = loaded(&format!("relation p();p():-p();relation h();h():-p();{V}"));
    let plan = ready(build(&p, &["p"], &Options::default()));
    // Under H, h and p are constant true and their definitions hold: no check.
    assert!(matches!(plan.terminal(), Some(Terminal::Test(_))));
    for order in [
        Order::Semantic,
        Order::ReverseSemantic,
        Order::OutputPriority,
    ] {
        let e = plan
            .execute_permitted(&BTreeMap::new(), order, 1000)
            .unwrap();
        assert!(matches!(e.outcome,Outcome::Accepted{outputs} if outputs[&key(&p,"p")]));
    }
    assert!(!plan.to_json().to_string().contains("least-fixpoint"));
}
#[test]
fn all_rejected_is_complete_and_outside_contradictions_do_not_reject() {
    let p = loaded(&format!("relation h();relation bad();bad():-!bad();{V}"));
    let plan = ready(build(&p, &["bad"], &Options::default()));
    assert_eq!(plan.terminal(), Some(&Terminal::Reject));
    assert!(matches!(
        plan.root().next,
        Next::Leaf { accepted: None, .. }
    ));
    assert!(matches!(
        plan.execute_permitted(&BTreeMap::new(), Order::Semantic, 100)
            .unwrap()
            .outcome,
        Outcome::Rejected
    ));
    let p = loaded(&format!(
        "input raw();relation h();h():-raw();relation out();out();relation bad();bad():-!bad();{V}"
    ));
    assert!(matches!(
        build(&p, &["out"], &Options::default()),
        Build::Ready(_)
    ));
    // No classification interpretation at all: every input is invalid and
    // rejects (024.38), rather than blocking the plan.
    let p = loaded(&format!("relation h();h():-!h();relation out();out();{V}"));
    assert_eq!(
        ready(build(&p, &["out"], &Options::default())).terminal(),
        Some(&Terminal::Reject)
    );
}
#[test]
fn output_scope_needs_existence_on_every_accepted_observation_and_explicit_determinacy() {
    // true is a conditional constant where p has a model; raw=true has none.
    let p = loaded(&format!(
        "input raw();relation h();h();relation p();p():-!raw();p():-raw(),!p();{V}"
    ));
    let b = build(&p, &["p"], &Options::default());
    // The raw = true arm reaches acceptance with no processing interpretation.
    assert!(
        matches!(b,Build::Problem(ref p) if matches!(**p,Problem::MeaningFailure{ref path} if path.len() == 1)),
        "{b:?}"
    );
    let p = loaded(&format!(
        "relation h();h();relation p();p():-p();relation out();out();{V}"
    ));
    assert!(matches!(
        build(&p, &["out"], &Options::default()),
        Build::Ready(_)
    ));
    // p :- p has two values and nothing to split on: refused as ambiguous,
    // never guessed.
    assert!(
        matches!(build(&p,&["p"],&Options::default()),Build::Problem(p) if matches!(*p,Problem::Ambiguous{phase:"processing",..}))
    );
}
#[test]
fn union_of_output_cones_is_checked_and_helpers_need_not_be_unique() {
    let p = loaded(&format!(
        "relation h();h();relation helper();helper():-helper();relation a();a():-helper();a():-!a();relation b();b():-!helper();b():-!b();{V}"
    ));
    assert!(matches!(
        build(&p, &["a"], &Options::default()),
        Build::Ready(_)
    ));
    assert!(matches!(
        build(&p, &["b"], &Options::default()),
        Build::Ready(_)
    ));
    assert!(
        matches!(build(&p,&["a","b"],&Options::default()),Build::Problem(p) if matches!(*p,Problem::MeaningFailure{..}))
    );
}
#[test]
fn no_hypothesis_and_finite_absent_outputs_use_completion_without_kernels() {
    let p = loaded(
        "sort S;const a,b:S;domain S=[b];relation out(x:S);verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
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
    let r = p.corpus.relations().next().unwrap().id;
    let outputs = planner.relation_outputs(r, 0).unwrap();
    assert_eq!(outputs.len(), 1);
    let plan = ready(planner.build(&outputs, &Options::default()).unwrap());
    assert_eq!(
        plan,
        ready(planner.build(&outputs, &Options::default()).unwrap())
    );
    assert!(
        matches!(plan.execute_permitted(&BTreeMap::new(),Order::Semantic,1000).unwrap().outcome,Outcome::Accepted{outputs} if outputs.values().all(|v| !v))
    );
}
#[test]
fn selected_assumptions_are_separate_from_rejection_and_invalid_contracts_block_plans() {
    let p = loaded(
        "input raw();relation h();h():-raw();relation out();out();assumption absent:empty(raw);verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[absent];obligations:[];}",
    );
    assert_eq!(
        ready(build(&p, &["out"], &Options::default())).terminal(),
        Some(&Terminal::Reject)
    );
    let p = loaded(
        "input raw();relation h();h():-raw();relation out();out();assumption absent:empty(raw);assumption present:at_least_one(raw,group_by:());verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[absent,present];obligations:[];}",
    );
    assert!(matches!(
        build(&p, &["out"], &Options::default()),
        Build::NoPermittedWorlds
    ));
    let p = loaded(
        "relation h();h();relation p();p():-p();relation out();out();assumption absent:empty(p);verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[absent];obligations:[];}",
    );
    assert!(matches!(
        build(&p, &["out"], &Options::default()),
        Build::Problem(_)
    ));
}
#[test]
fn unresolved_mixed_cycles_and_resource_cutoffs_never_publish_partial_plans() {
    // A decision that varies under H with nothing to split on: refused as
    // ambiguous.
    let p = loaded(
        "relation p();p():-p();relation q();q():-q();relation h();h():-p();h():-q();relation out();out();verification checks{semantics:completion;hypothesis:h;decisions:[p];assumptions:[];obligations:[];}",
    );
    assert!(
        matches!(build(&p,&["out"],&Options::default()),Build::Problem(p) if matches!(*p,Problem::Ambiguous{phase:"classification",..}))
    );
    // With no declared decision, H forces the helper loop and runtime checks keep
    // the actual acceptance test: raw rejects when false.
    let p = loaded(&format!(
        "input raw();relation p();p():-p();relation h();h():-raw(),p();relation out();out();{V}"
    ));
    let plan = ready(build(&p, &["out"], &Options::default()));
    for raw in [false, true] {
        let run = plan
            .execute_permitted(
                &BTreeMap::from([(key(&p, "raw"), raw)]),
                Order::Semantic,
                1000,
            )
            .unwrap();
        assert_eq!(matches!(run.outcome, Outcome::Accepted { .. }), raw);
    }
    let p = loaded(&format!(
        "input raw();relation h();h():-raw();relation out();out();{V}"
    ));
    for options in [
        Options {
            max_nodes: 0,
            ..Default::default()
        },
        Options {
            max_oracle_calls: 0,
            ..Default::default()
        },
    ] {
        assert!(matches!(
            build(&p, &["out"], &options),
            Build::Inconclusive(_)
        ));
    }
}
#[test]
fn complete_plans_agree_with_independent_equation_enumeration_on_every_input() {
    let mut completed = 0;
    for left in 0..8 {
        for right in 0..8 {
            let equation = |head: &str, other: &str, kind| match kind {
                0 => String::new(),
                1 => format!("{head}();"),
                2 => format!("{head}():-{head}();"),
                3 => format!("{head}():-!{head}();"),
                4 => format!("{head}():-raw();"),
                5 => format!("{head}():-!raw();"),
                6 => format!("{head}():-{other}();"),
                _ => format!("{head}():-!{other}();"),
            };
            let p = loaded(&format!(
                "input raw();relation p();relation h();{}{}{V}",
                equation("p", "h", left),
                equation("h", "p", right)
            ));
            let result = build(&p, &["p"], &Options::default());
            let mut scope = BTreeSet::from([atom(&p, "h").relation]);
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
                    break;
                }
                scope = next;
            }
            let mut expected = Vec::new();
            for raw in [false, true] {
                let mut models = Vec::new();
                let mut classification_exists = false;
                let mut classification_accepts = false;
                for bits in 0..4 {
                    let values = BTreeMap::from([
                        (atom(&p, "raw").relation, raw),
                        (atom(&p, "p").relation, bits & 1 != 0),
                        (atom(&p, "h").relation, bits & 2 != 0),
                    ]);
                    let equation_holds = |id| {
                        values[&id]
                            == p.corpus
                                .rules()
                                .filter(|r| r.head.relation() == id)
                                .any(|r| {
                                    r.body.iter().all(|l| {
                                        values[&l.atom().relation()]
                                            == matches!(l, denotate_ir::Literal::Positive(_))
                                    })
                                })
                    };
                    let valid_class = ["p", "h"].iter().all(|n| {
                        let id = atom(&p, n).relation;
                        !scope.contains(&id) || equation_holds(id)
                    });
                    classification_exists |= valid_class;
                    classification_accepts |= valid_class && values[&atom(&p, "h").relation];
                    if ["p", "h"]
                        .iter()
                        .all(|n| equation_holds(atom(&p, n).relation))
                    {
                        models.push(values);
                    }
                }
                let accepted: Vec<_> = models
                    .iter()
                    .filter(|m| m[&atom(&p, "h").relation])
                    .collect();
                expected.push((
                    classification_exists,
                    classification_accepts,
                    accepted
                        .iter()
                        .map(|m| m[&atom(&p, "p").relation])
                        .collect::<BTreeSet<_>>(),
                ));
            }
            if let Build::Ready(plan) = result {
                completed += 1;
                for (raw, (_exists, accepts, outputs)) in [false, true].into_iter().zip(expected) {
                    // Inputs with no classification interpretation are invalid and
                    // must reject (024.38): `accepts` is false for them.
                    for order in [
                        Order::Semantic,
                        Order::ReverseSemantic,
                        Order::OutputPriority,
                    ] {
                        let run = plan
                            .execute_permitted(
                                &BTreeMap::from([(key(&p, "raw"), raw)]),
                                order,
                                10000,
                            )
                            .unwrap();
                        // Outcome first, before any output assertions.
                        assert_eq!(
                            matches!(run.outcome, Outcome::Accepted { .. }),
                            accepts,
                            "{left},{right},{raw}"
                        );
                        if let Outcome::Accepted { outputs: actual } = run.outcome {
                            assert_eq!(outputs, BTreeSet::from([actual[&key(&p, "p")]]));
                        }
                    }
                }
            } else {
                assert!(
                    !matches!(
                        result,
                        Build::Inconclusive(_) | Build::OracleInconclusive(_)
                    ),
                    "tiny defaults: {result:?}"
                );
            }
        }
    }
    assert!(
        completed > 20,
        "exercise successful plans as well as refusals"
    );
}

#[test]
fn direct_input_outputs_prepare_their_domains_without_changing_decisions() {
    for provider in ["eligible();", "eligible():-eligible();"] {
        let p = loaded(&format!(
            "relation eligible();{provider}input raw() within eligible;relation h();h();{V}"
        ));
        let b = build(&p, &["raw"], &Options::default());
        if provider == "eligible();" {
            let plan = ready(b);
            assert!(plan.inputs().contains(&key(&p, "raw")));
            for raw in [false, true] {
                let run = plan
                    .execute_permitted(
                        &BTreeMap::from([(key(&p, "raw"), raw)]),
                        Order::Semantic,
                        1000,
                    )
                    .unwrap();
                assert!(
                    matches!(run.outcome,Outcome::Accepted{outputs} if outputs[&key(&p,"raw")]==raw)
                );
            }
        } else {
            assert!(matches!(b,Build::Problem(p) if matches!(*p,Problem::InputDomains(_))));
        }
    }
}

#[test]
fn explicit_tuple_determinacy_does_not_require_its_siblings() {
    let p = loaded(
        "sort S;const a,b:S;relation h();h();relation out(x:S);out(a);out(b):-out(b);verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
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
    let r = p.corpus.relations().find(|r| r.name == "out").unwrap().id;
    for name in ["a", "b", "a"] {
        let v = p.corpus.constants().find(|c| c.name == name).unwrap().id;
        let result = planner
            .build(
                &[Output {
                    atom: GroundAtom::new(r, [v]),
                    priority: 0,
                }],
                &Options::default(),
            )
            .unwrap();
        assert_eq!(matches!(result, Build::Ready(_)), name == "a");
    }
}

/// Brute force over nullary programs: for each input assignment, whether an
/// interpretation of C(H) with H exists, and the output's values over full
/// interpretations of the output and classification scopes with H.
fn semantic(
    p: &LoadedProgram,
    inputs: &[&str],
    output: &str,
) -> Vec<(BTreeMap<String, bool>, bool, BTreeSet<bool>)> {
    let names: Vec<String> = p.corpus.relations().map(|r| r.name.clone()).collect();
    let derived: Vec<String> = names
        .iter()
        .filter(|n| !inputs.contains(&n.as_str()))
        .cloned()
        .collect();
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
    let class = closure(&["h"]);
    let mut full = closure(&[output]);
    full.extend(class.iter().copied());
    let mut out = vec![];
    for bits in 0..1usize << inputs.len() {
        let world: BTreeMap<String, bool> = inputs
            .iter()
            .enumerate()
            .map(|(i, n)| (n.to_string(), bits & (1 << i) != 0))
            .collect();
        let mut accepts = false;
        let mut outputs = BTreeSet::new();
        for d in 0..1usize << derived.len() {
            let mut values: BTreeMap<_, bool> = world.iter().map(|(n, v)| (id(n), *v)).collect();
            for (i, n) in derived.iter().enumerate() {
                values.insert(id(n), d & (1 << i) != 0);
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
            if !values[&id("h")] {
                continue;
            }
            let derived_in = |scope: &BTreeSet<denotate_ir::RelationId>| {
                scope
                    .iter()
                    .filter(|r| !inputs.iter().any(|n| id(n) == **r))
                    .all(|r| holds(*r))
            };
            if derived_in(&class) {
                accepts = true;
                if derived_in(&full) {
                    outputs.insert(values[&id(output)]);
                }
            }
        }
        out.push((world, accepts, outputs));
    }
    out
}

#[test]
fn driver_plans_keep_the_outcome_invariant_on_every_input() {
    let programs = [
        // Guarded self-admission (k3b shape): H forces h and readable; their
        // definitions stay as runtime checks, so tag = false rejects.
        (
            "input tag();input g();relation h();relation readable();h():-tag(),readable();readable():-h();relation out();out():-g();",
            vec!["tag", "g"],
            "out",
        ),
        // x :- j; x :- i, !x: i, !j has no interpretation and must reject.
        (
            "input i();input j();input k();relation x();x():-j();x():-i(),!x();relation h();h():-!x(),k();relation out();out():-k();",
            vec!["i", "j", "k"],
            "out",
        ),
        // A guarded odd loop: s makes the input invalid.
        (
            "input s();relation a();a():-s(),!a();relation h();h():-!a();relation out();out():-a();",
            vec!["s"],
            "out",
        ),
        // A helper that varies under H: the driver splits on s.
        (
            "input s();relation a();a():-s(),a();relation h();h():-!s();h():-s(),a();relation out();out():-a();",
            vec!["s"],
            "out",
        ),
        // Forcing finds a = b = false, implied only together; a plan that
        // substitutes a alone and computes b must still reject raw = true (no
        // interpretation at all there).
        (
            "input raw();relation a();relation b();a():-raw(),!a();a():-b(),raw();b():-raw(),!a();relation h();h():-!raw();h():-b();relation out();out();",
            vec!["raw"],
            "out",
        ),
        // An output with two values under H when i holds: never a complete plan.
        (
            "input i();relation h();h():-i();relation p();p():-p(),i();p():-!i();",
            vec!["i"],
            "p",
        ),
    ];
    let mut ready_plans = 0;
    let mut split_plans = 0;
    for (text, inputs, output) in programs {
        let p = loaded(&format!("{text}{V}"));
        let expected = semantic(&p, &inputs, output);
        match build(&p, &[output], &Options::default()) {
            Build::Ready(plan) => {
                ready_plans += 1;
                split_plans += usize::from(plan.splits() > 0);
                for (world, accepts, outputs) in &expected {
                    let observed = world.iter().map(|(n, v)| (key(&p, n), *v)).collect();
                    let run = plan
                        .execute_permitted(&observed, Order::Semantic, 10_000)
                        .unwrap();
                    assert_eq!(
                        matches!(run.outcome, Outcome::Accepted { .. }),
                        *accepts,
                        "{text} at {world:?}"
                    );
                    if let Outcome::Accepted { outputs: actual } = run.outcome {
                        assert_eq!(
                            *outputs,
                            BTreeSet::from([actual[&key(&p, output)]]),
                            "{text} at {world:?}"
                        );
                    }
                }
            }
            other => {
                // A refusal is allowed only where an accepted input has no unique output.
                assert!(
                    expected.iter().any(|(_, a, o)| *a && o.len() != 1),
                    "{text}: {other:?}"
                );
            }
        }
    }
    assert_eq!(ready_plans, 5);
    assert!(split_plans >= 1);
}

#[test]
fn input_group_pins_respect_w_and_keep_the_outcome_invariant() {
    // m is at most one of s1, s2 (W). m(s1) guards an odd loop (invalid input);
    // m(s2) needs a split to settle b. Every W world must get its outcome.
    let p = loaded(
        "sort S;const s1,s2:S;input m(x:S);assumption one:at_most_one(m,group_by:());\
         relation a();a():-m(s1),!a();relation b();b():-m(s2),b();b():-!m(s2);\
         relation h();h():-!a(),b();relation out();out():-b();\
         verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[one];obligations:[];}",
    );
    let plan = ready(build(&p, &["out"], &Options::default()));
    let m = |c: &str| {
        let sort = p.corpus.sorts().find(|s| s.name == "S").unwrap().id;
        let constant = p
            .corpus
            .constants()
            .find(|k| k.name == c && k.sort == sort)
            .unwrap()
            .id;
        AtomKey::from_atom(
            &p.keys,
            &GroundAtom::new(
                p.corpus.relations().find(|r| r.name == "m").unwrap().id,
                [constant],
            ),
        )
        .unwrap()
    };
    // W worlds: none, s1 alone, s2 alone. s1 has no interpretation (reject);
    // otherwise b holds under H (b :- !m(s2), or b :- m(s2), b with H) and accepts.
    for (s1, s2, accepts) in [
        (false, false, true),
        (true, false, false),
        (false, true, true),
    ] {
        let run = plan
            .execute_permitted(
                &BTreeMap::from([(m("s1"), s1), (m("s2"), s2)]),
                Order::Semantic,
                10_000,
            )
            .unwrap();
        assert_eq!(
            matches!(run.outcome, Outcome::Accepted { .. }),
            accepts,
            "s1={s1} s2={s2}"
        );
        if let Outcome::Accepted { outputs } = run.outcome {
            assert!(outputs[&key(&p, "out")]);
        }
    }
}

#[test]
fn a_pinned_atom_brings_only_its_live_definition_into_reachability() {
    // g = false, raw = true is accepted (h :- !g) but `bad` has no interpretation
    // there: no complete plan. On g = false the planner computes d := raw from its
    // live rule and may split on d; the dead rule d :- g, bad must not pull `bad`
    // into the reachability question and hide the failure as an unreachable arm.
    let p = loaded(
        "input g();input raw();input k1();input k2();relation h();h():-!g();\
         relation bad();bad():-raw(),!bad();\
         relation d();d():-!g(),raw();d():-g(),bad();\
         relation w1();w1():-g(),!w1(),k1();w1():-g(),!w1(),!k1();w1():-g(),!w1(),k2();w1():-g(),!w1(),!k2();\
         relation c1();relation c2();relation c3();\
         c1():-!d(),k1(),!c2();c1():-!d(),k2(),!c2();\
         c2():-!d(),!k1(),!k2(),!c3();c2():-!d(),k1(),k2(),!c3();\
         c3():-!d(),!k1(),!c1();c3():-!d(),!k2(),!c1();\
         relation out();out():-w1();out():-!d(),c1();out():-d();\
         verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["out"], &Options::default());
    let failure = |p: &Problem| matches!(p, Problem::MeaningFailure { .. });
    match &result {
        Build::Problem(p) => assert!(
            failure(p)
                || matches!(&**p, Problem::Paths { problems, .. } if problems.iter().any(failure)),
            "{result:?}"
        ),
        other => panic!("{other:?}"),
    }
}

#[test]
fn an_atom_computed_by_a_local_split_is_pure_only_if_its_live_rules_are() {
    // A local split on g computes d := raw in both arms, but d's live definition
    // still mentions `bad` (d :- g, !g, bad is not falsified without a pin on g):
    // d is not pure, so a split on d must not import bad's loop into
    // reachability and hide the accepted raw = true worlds' meaning failure.
    let p = loaded(
        "input g();input raw();input k1();input k2();relation h();h();\
         relation bad();bad():-raw(),!bad();\
         relation d();d():-!g(),raw();d():-g(),raw();d():-g(),!g(),bad();\
         relation c1();relation c2();relation c3();\
         c1():-!d(),k1(),!c2();c1():-!d(),k2(),!c2();\
         c2():-!d(),!k1(),!k2(),!c3();c2():-!d(),k1(),k2(),!c3();\
         c3():-!d(),!k1(),!c1();c3():-!d(),!k2(),!c1();\
         relation out();out():-!d(),c1();out():-d();\
         verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["out"], &Options::default());
    if let Build::Ready(plan) = &result {
        // A complete plan must still run on every input it accepts.
        for (g, raw) in [(false, false), (false, true), (true, false), (true, true)] {
            for (k1, k2) in [(false, false), (false, true), (true, false), (true, true)] {
                let observed = BTreeMap::from([
                    (key(&p, "g"), g),
                    (key(&p, "raw"), raw),
                    (key(&p, "k1"), k1),
                    (key(&p, "k2"), k2),
                ]);
                assert!(
                    plan.execute_permitted(&observed, Order::Semantic, 10_000)
                        .is_ok()
                );
            }
        }
        panic!("raw = true has no interpretation, so no plan is complete: {result:?}");
    }
}

#[test]
fn a_fact_is_never_a_split_candidate() {
    // f is a fact: its false arm is impossible, although it would kill both
    // loop rules and, by key order, win the tie with i. The stuck path splits
    // on the input only.
    let p = loaded(
        "input i();relation f();f();relation x();relation y();\
         x():-f(),i(),!y();y():-f(),i(),!x();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["x"], &Options::default());
    // With i the even loop has two values: the stuck path is i = true, and
    // it is refused as ambiguous.
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let Problem::Ambiguous { path, .. } = &**problem else {
        panic!("{result:?}")
    };
    assert_eq!(path, &vec![(key(&p, "i"), true)], "{result:?}");
}

#[test]
fn a_cycle_partly_settled_by_one_guard_is_joined_again_on_its_remainder() {
    // One component {x, y, z, w} (x reads z through a rule both c arms kill). The
    // arms of c settle x and y, and the remainder {z, w} the arms of d. Every
    // recorded fact keeps its order on its path, and the arms order x and y (z
    // and w) oppositely: a join on c, then one on d in the shared continuation,
    // not local splits and no fork.
    let p = loaded(
        "input c();input d();relation x();relation y();relation z();relation w();\
         x():-c(),!y();x():-c(),!c(),z();y():-!c(),!x();\
         z():-d(),!w(),x();w():-!d(),!z(),x();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["z", "w"], &Options::default());
    let Build::Ready(plan) = &result else {
        panic!("{result:?}")
    };
    assert_eq!((plan.splits(), plan.joins()), (0, 2), "{plan:?}");
}

#[test]
fn a_guarded_even_loop_joins_on_its_guard_to_keep_each_arms_order() {
    // The arms compute x and y in opposite orders. Recorded facts keep their
    // order on each path, so the plan joins on c (it was a local split before
    // facts were recorded), and it runs on every input.
    let p = loaded(
        "input c();relation x();relation y();x():-c(),!y();y():-!c(),!x();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["x", "y"], &Options::default());
    let Build::Ready(plan) = &result else {
        panic!("{result:?}")
    };
    assert_eq!((plan.splits(), plan.joins()), (0, 1), "{plan:?}");
    for c in [false, true] {
        let observed = BTreeMap::from([(key(&p, "c"), c)]);
        let e = plan
            .execute_permitted(&observed, Order::Semantic, 10_000)
            .unwrap();
        let Outcome::Accepted { outputs } = e.outcome else {
            panic!("{e:?}")
        };
        assert_eq!((outputs[&key(&p, "x")], outputs[&key(&p, "y")]), (c, !c));
    }
}

#[test]
fn a_two_hop_fact_is_never_a_split_candidate() {
    // f2 :- f1 with f1 a fact: f2 is known true on every path, so the stuck loop
    // splits on the input i only.
    let p = loaded(
        "input i();relation f1();f1();relation f2();f2():-f1();relation x();relation y();\
         x():-f2(),i(),!y();y():-f2(),i(),!x();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["x"], &Options::default());
    // With i the even loop has two values: the stuck path is i = true, and
    // it is refused as ambiguous.
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let Problem::Ambiguous { path, .. } = &**problem else {
        panic!("{result:?}")
    };
    assert_eq!(path, &vec![(key(&p, "i"), true)], "{result:?}");
}

#[test]
fn a_rule_dead_through_a_path_known_value_stays_out_of_the_checker_scope() {
    // The a_pinned_atom_.. repro with d's second rule dead on g = false only
    // through k2 :- k1, k1 :- !g (known true there, never pinned). The driver
    // treats d as pure and pins it; unless the checker also drops that rule,
    // `bad` returns to the reachability question and hides the failure.
    let p = loaded(
        "input g();input raw();input k1();input k2();relation h();h():-!g();\
         relation bad();bad():-raw(),!bad();\
         relation n1();n1():-!g();relation n2();n2():-n1();\
         relation d();d():-!g(),raw();d():-!n2(),bad();\
         relation w1();w1():-g(),!w1(),k1();w1():-g(),!w1(),!k1();w1():-g(),!w1(),k2();w1():-g(),!w1(),!k2();\
         relation c1();relation c2();relation c3();\
         c1():-!d(),k1(),!c2();c1():-!d(),k2(),!c2();\
         c2():-!d(),!k1(),!k2(),!c3();c2():-!d(),k1(),k2(),!c3();\
         c3():-!d(),!k1(),!c1();c3():-!d(),!k2(),!c1();\
         relation out();out():-w1();out():-!d(),c1();out():-d();\
         verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["out"], &Options::default());
    let failure = |p: &Problem| matches!(p, Problem::MeaningFailure { .. });
    match &result {
        Build::Problem(p) => assert!(
            failure(p)
                || matches!(&**p, Problem::Paths { problems, .. } if problems.iter().any(failure)),
            "{result:?}"
        ),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_grouped_input_under_a_pure_selector_is_a_split_candidate() {
    // The format is chosen by an at-most-one tag input, read only through the
    // pure selector sel(F); each format admits itself through a positive loop
    // (fr -> acc -> sat -> th -> fr) that only H settles once the format is
    // fixed. Splitting on a tag (siblings false, their selectors folded false)
    // beats splitting on a selector or a value, and the plan is exact: accept
    // iff one tag is set and its value holds, with fr true for that format only.
    let p = loaded(
        "sort F;const f0,f1,f2:F;relation fmt(f:F);fmt(f0);fmt(f1);fmt(f2);\
         input tag(f:F) within fmt;input val(f:F) within fmt;\
         assumption one:at_most_one(tag,group_by:());\
         relation sel(f:F);sel(F):-tag(F);\
         relation eng();relation fr(f:F);relation th(f:F);relation acc(f:F);relation sat(f:F);\
         th(F):-eng(),sel(F),sat(F);sat(F):-val(F),acc(F);acc(F):-fr(F);fr(F):-th(F);eng():-fr(F);\
         relation recognized();recognized():-fr(F);\
         verification checks{semantics:completion;hypothesis:recognized;decisions:[fr];assumptions:[one];obligations:[];}",
    );
    let of = |relation: &str, f: &str| {
        let r = p
            .corpus
            .relations()
            .find(|r| r.name == relation)
            .unwrap()
            .id;
        let c = p.corpus.constants().find(|c| c.name == f).unwrap().id;
        GroundAtom::new(r, [c])
    };
    let keyed = |a: GroundAtom| AtomKey::from_atom(&p.keys, &a).unwrap();
    let formats = ["f0", "f1", "f2"];
    let plan_with = |options: &Options| {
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
            &formats.map(|f| Output {
                atom: of("fr", f),
                priority: 0,
            }),
            options,
        )
        .unwrap()
    };
    // With a window of two candidates the pre-score decides: a tag reaches its
    // siblings' rules through the W group, so it ranks above the selectors.
    let narrow = plan_with(&Options {
        max_split_candidates: 2,
        ..Options::default()
    });
    let Build::Ready(narrow) = &narrow else {
        panic!("{narrow:?}")
    };
    let Next::Split { on, .. } = &narrow.root().next else {
        panic!("{narrow:?}")
    };
    assert_eq!(on.relation, keyed(of("tag", "f0")).relation, "{narrow:?}");
    let result = Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build(
        &formats.map(|f| Output {
            atom: of("fr", f),
            priority: 0,
        }),
        &Options::default(),
    )
    .unwrap();
    let Build::Ready(plan) = &result else {
        panic!("{result:?}")
    };
    let Next::Split { on, .. } = &plan.root().next else {
        panic!("{plan:?}")
    };
    assert_eq!(on.relation, keyed(of("tag", "f0")).relation, "{plan:?}");
    for chosen in [None, Some("f0"), Some("f1"), Some("f2")] {
        for vals in 0..8 {
            let val = |f: &str| vals & (1 << formats.iter().position(|g| *g == f).unwrap()) != 0;
            let observed: BTreeMap<_, _> = formats
                .iter()
                .flat_map(|f| {
                    [
                        (keyed(of("tag", f)), chosen == Some(*f)),
                        (keyed(of("val", f)), val(f)),
                    ]
                })
                .collect();
            let e = plan
                .execute_permitted(&observed, Order::Semantic, 10_000)
                .unwrap();
            match (chosen.filter(|c| val(c)), e.outcome) {
                (None, Outcome::Rejected) => {}
                (Some(c), Outcome::Accepted { outputs }) => {
                    for f in formats {
                        assert_eq!(outputs[&keyed(of("fr", f))], f == c);
                    }
                }
                (c, o) => panic!("{chosen:?} {vals}: {c:?} {o:?}"),
            }
        }
    }
}

#[test]
fn a_value_folded_during_a_round_resimplifies_its_readers() {
    // f1 is a fact: out's first rule is dead once f1 is known, so out := i.
    // The round's queue simplified out before f1 was folded and still waits on
    // the unsettled c1; with no split candidates at all, only another round
    // computes out.
    let p = loaded(
        "input i();relation f1();f1();relation c1();relation c2();c1():-!c2();c2():-!c1();\
         relation out();out():-!f1(),c1();out():-i();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let options = Options {
        max_split_candidates: 0,
        ..Options::default()
    };
    let result = build(&p, &["out"], &options);
    let Build::Ready(plan) = &result else {
        panic!("{result:?}")
    };
    for i in [false, true] {
        let e = plan
            .execute_permitted(&BTreeMap::from([(key(&p, "i"), i)]), Order::Semantic, 1000)
            .unwrap();
        let Outcome::Accepted { outputs } = e.outcome else {
            panic!("{e:?}")
        };
        assert_eq!(outputs[&key(&p, "out")], i);
    }
}

#[test]
fn a_stuck_self_admitting_decision_is_reported_as_ambiguous() {
    // With i, b :- b, i holds or not (h holds either way): two interpretations
    // with H differ on the decision b, in C(H) through h :- b. The split on i cuts b's rule in one arm; in the other, b's
    // loop has no split of its own and the checker confirms the pair.
    let p = loaded(
        "input i();relation h();h():-i();h():-b();relation b();b():-b(),i();\
         verification checks{semantics:completion;hypothesis:h;decisions:[b];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["b"], &Options::default());
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let Problem::Ambiguous {
        phase, differing, ..
    } = &**problem
    else {
        panic!("{result:?}")
    };
    assert_eq!(*phase, "classification");
    assert_eq!(differing.first(), Some(&key(&p, "b")), "{result:?}");
}

#[test]
fn a_stuck_self_admitting_output_is_reported_as_ambiguous() {
    let p = loaded(
        "input i();relation out();out():-out(),i();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["out"], &Options::default());
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let Problem::Ambiguous {
        phase, differing, ..
    } = &**problem
    else {
        panic!("{result:?}")
    };
    assert_eq!(*phase, "processing");
    assert_eq!(differing.first(), Some(&key(&p, "out")), "{result:?}");
}

#[test]
fn a_unique_stuck_component_is_not_reported_as_ambiguous() {
    // x :- x, i; x :- i: with i, x is true in every interpretation (no split
    // cuts the loop, yet it is unique); the question finds no pair and the
    // path continues as before.
    let p = loaded(
        "input i();relation x();x():-x(),i();x():-i();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["x"], &Options::default());
    assert!(
        !matches!(&result, Build::Problem(p) if matches!(**p, Problem::Ambiguous { .. })),
        "{result:?}"
    );
}

#[test]
fn a_helper_asked_about_in_classification_is_asked_again_as_an_output() {
    // a1/a2 is an even loop with no decision on it. Classification asks about it
    // on the root path (no pair on the decisions: none declared), then splits on
    // i; with i false, h holds without it. As the requested output, a1 is
    // ambiguous in processing, and classification's answer must not hide it.
    let p = loaded(
        "input i();relation a1();relation a2();a1():-!a2();a2():-!a1();\
         relation h();h():-!i();h():-i(),a1();\
         verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["a1"], &Options::default());
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    assert!(
        matches!(&**problem, Problem::Ambiguous { phase: "processing", differing, .. } if differing.first() == Some(&key(&p, "a1"))),
        "{result:?}"
    );
}

#[test]
fn a_split_that_leaves_the_cycle_whole_is_no_cut() {
    // On i = true, b :- b holds or not. Pinning k kills b :- b, k but leaves
    // b's self-loop whole, so it is no split of b's own: the path asks at once,
    // with no pin on k.
    let p = loaded(
        "input i();input k();relation h();h():-i();h():-b();relation b();b():-b(),i();b():-b(),k();\
         verification checks{semantics:completion;hypothesis:h;decisions:[b];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["b"], &Options::default());
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let Problem::Ambiguous { path, .. } = &**problem else {
        panic!("{result:?}")
    };
    assert!(path.iter().all(|(a, _)| *a != key(&p, "k")), "{result:?}");
}

#[test]
fn a_closed_positive_loop_asks_before_its_component_runs_out_of_cuts() {
    // b :- b closes a positive loop on every input: b is ambiguous at the root.
    // Its component {b, c} still has a cut (j kills c's rule), so the
    // uncut-component trigger alone would only ask after splitting.
    let p = loaded(
        "input j();input k();relation b();relation c();b():-b();b():-c(),k();c():-b(),j();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["b"], &Options::default());
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let Problem::Ambiguous {
        path, differing, ..
    } = &**problem
    else {
        panic!("{result:?}")
    };
    assert!(path.is_empty(), "{result:?}");
    assert_eq!(differing.first(), Some(&key(&p, "b")), "{result:?}");
}

#[test]
fn a_loop_some_input_closes_is_probed_on_the_unsplit_path() {
    // b :- b, i closes only where i holds; the optimistic trigger asks on the
    // root path (no pin on i) and the probe finds the pair there.
    let p = loaded(
        "input i();relation b();b():-b(),i();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["b"], &Options::default());
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let Problem::Ambiguous { path, .. } = &**problem else {
        panic!("{result:?}")
    };
    assert!(path.is_empty(), "{result:?}");
}

#[test]
fn a_cut_off_probe_leaves_the_path_to_its_full_question() {
    // With no probe allowance the root probe is cut off: the path splits on
    // and its uncut component asks the full question on i = true.
    let p = loaded(
        "input i();relation b();b():-b(),i();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let options = Options {
        probe_conflicts: 0,
        probe_propagations: 0,
        ..Options::default()
    };
    let result = build(&p, &["b"], &options);
    let Build::Problem(problem) = &result else {
        panic!("{result:?}")
    };
    let Problem::Ambiguous { path, .. } = &**problem else {
        panic!("{result:?}")
    };
    assert_eq!(path, &vec![(key(&p, "i"), true)], "{result:?}");
}

#[test]
fn atoms_a_local_split_settled_together_do_not_loop_the_pre_score() {
    // x and y are pure together (a local split on c) and read each other; the
    // split candidates for z and w walk below them into that cycle.
    let p = loaded(
        "input c();input j();relation x();relation y();x():-c(),!y();y():-!c(),!x();\
         relation z();relation w();z():-x(),!w(),j();w():-y(),!z(),j();\
         verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["z", "w"], &Options::default());
    assert!(
        matches!(&result, Build::Ready(_) | Build::Problem(_)),
        "{result:?}"
    );
}

#[test]
fn a_cut_off_emptiness_question_at_the_root_is_a_path_inconclusive() {
    // H is acyclic (a chain down to raw), so the root's plain pass sequences
    // classification and asks one emptiness question. With a propagation cap
    // the input contract passes but that question is cut off: the path reports
    // it instead of spending another oracle call (one is all it has).
    let chain: String = (0..200)
        .map(|n| format!("relation a{n}();a{n}():-a{}();", n + 1))
        .collect();
    let p = loaded(&format!(
        "input raw();relation a200();a200():-raw();{chain}relation h();h():-a0();relation out();out():-raw();{V}"
    ));
    let planner = Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        denotate_check::completion_query::QueryLimits {
            max_solves: 128,
            max_solver_polls: 100_000,
            max_conflicts: 100_000,
            max_propagations: 10,
        },
    )
    .unwrap();
    let result = planner
        .build(
            &[Output {
                atom: atom(&p, "out"),
                priority: 0,
            }],
            &Options {
                max_oracle_calls: 1,
                ..Options::default()
            },
        )
        .unwrap();
    assert!(
        matches!(&result, Build::Problem(p) if matches!(&**p, Problem::PathInconclusive { path, cause } if path.is_empty() && cause.phase == "completion planning path")),
        "{result:?}"
    );
}

#[test]
fn a_constant_sequencing_computes_from_a_substituted_one_resimplifies_its_readers() {
    // Under H (h :- !k), k :- k is forced false and substituted. In processing,
    // d :- k is then a constant false that is not pure (it rests on k), and
    // x :- d, x; x :- p must be re-simplified once d is fixed: x = p = i.
    let p = loaded(
        "input i();relation k();k():-k();relation h();h():-!k();\
         relation d();d():-k();relation p();p():-!k(),i();\
         relation x();x():-d(),x();x():-p();\
         verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let result = build(&p, &["x"], &Options::default());
    let Build::Ready(plan) = &result else {
        panic!("{result:?}")
    };
    for i in [false, true] {
        let e = plan
            .execute_permitted(&BTreeMap::from([(key(&p, "i"), i)]), Order::Semantic, 1000)
            .unwrap();
        let Outcome::Accepted { outputs } = e.outcome else {
            panic!("{e:?}")
        };
        assert_eq!(outputs[&key(&p, "x")], i);
    }
}

#[test]
fn a_reader_downstream_of_an_open_cycle_agrees_with_the_equations_on_every_input() {
    let programs = [
        // Either pin on g kills d's only read of the free helper u: d is raw
        // in both arms while u's cycle stays open.
        "input g();input raw();relation h();h();relation u();u():-u();\
         relation d();d():-g(),raw();d():-!g(),raw();d():-g(),!g(),u();",
        // Only the true arm needs u (= raw there); with g false u is free and
        // d is raw.
        "input g();input raw();relation h();h();relation u();u():-!g(),u();u():-g(),raw();\
         relation d();d():-g(),!u();d():-!g(),raw();",
    ];
    for text in programs {
        let p = loaded(&format!("{text}{V}"));
        let expected = semantic(&p, &["g", "raw"], "d");
        let plan = ready(build(&p, &["d"], &Options::default()));
        for (world, accepts, outputs) in &expected {
            let observed: BTreeMap<_, _> = world.iter().map(|(n, v)| (key(&p, n), *v)).collect();
            for order in [Order::Semantic, Order::ReverseSemantic] {
                let run = plan.execute_permitted(&observed, order, 10_000).unwrap();
                assert_eq!(
                    matches!(run.outcome, Outcome::Accepted { .. }),
                    *accepts,
                    "{text} at {world:?}"
                );
                if let Outcome::Accepted { outputs: actual } = run.outcome {
                    assert_eq!(
                        *outputs,
                        BTreeSet::from([actual[&key(&p, "d")]]),
                        "{text} at {world:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_cycle_below_another_through_a_reader_is_settled_once_that_cycle_settles() {
    // {p, q} reads the cycle above it only through the acyclic reader r. The
    // upstream cycle is joined first, then {p, q} on e: after the cycle's join
    // settles it outright, and after one whose c arm needs a nested join on d
    // for its remainder {z, w}. Each guarded even loop orders its two facts
    // oppositely in its arms, so every one is a join on its guard (they were
    // local splits before facts were recorded).
    let programs = [
        (
            "input c();input e();relation h();h();\
             relation x();relation y();x():-c(),!y();y():-!c(),!x();relation r();r():-x();",
            &["c", "e"][..],
        ),
        (
            "input c();input d();input e();relation h();h();\
             relation x();relation y();relation z();relation w();\
             x():-c(),!y();x():-c(),!c(),z();y():-!c(),!x();\
             z():-d(),!w(),x();w():-!d(),!z(),x();relation r();r():-z();",
            &["c", "d", "e"][..],
        ),
    ];
    for ((upstream, inputs), splits) in programs.into_iter().zip([(0, 2), (0, 3)]) {
        let text =
            format!("{upstream}relation p();relation q();p():-e(),!q(),r();q():-!e(),!p();{V}");
        let p = loaded(&text);
        let plan = ready(build(&p, &["p"], &Options::default()));
        assert_eq!((plan.splits(), plan.joins()), splits, "{text}: {plan:?}");
        for (world, accepts, outputs) in &semantic(&p, inputs, "p") {
            let observed: BTreeMap<_, _> = world.iter().map(|(n, v)| (key(&p, n), *v)).collect();
            for order in [Order::Semantic, Order::ReverseSemantic] {
                let run = plan.execute_permitted(&observed, order, 10_000).unwrap();
                assert_eq!(
                    matches!(run.outcome, Outcome::Accepted { .. }),
                    *accepts,
                    "{text} at {world:?}"
                );
                if let Outcome::Accepted { outputs: actual } = run.outcome {
                    assert_eq!(
                        *outputs,
                        BTreeSet::from([actual[&key(&p, "p")]]),
                        "{text} at {world:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn a_join_with_an_unreachable_arm_inlines_the_other() {
    // H = x through a guarded cycle, so processing does not know x. Off accepted
    // messages o and q form an even loop decided by x, and no accepted message
    // reaches its false arm: the proved infeasible arm is dropped, and the
    // other arm's work is inlined into the accepted region (no join, no fork).
    let p = loaded(
        "input x();input y();relation h();relation g();h():-x(),!g();g():-!x(),!h();\
         relation o();relation q();o():-x(),y();q():-x(),!y();o():-!x(),!q();q():-!x(),!o();\
         verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
    );
    let plan = ready(build(&p, &["o"], &Options::default()));
    assert_eq!((plan.splits(), plan.joins()), (0, 0), "{plan:?}");
    let json = plan.to_json();
    let leaf = &json["plan"]["next"];
    assert_eq!(leaf["terminal"]["kind"], "classify");
    let accepted = &leaf["accepted"];
    assert_eq!(accepted["next"]["kind"], "return", "{json}");
    let ids: Vec<_> = accepted["nodes"]
        .as_array()
        .unwrap()
        .iter()
        .map(|n| n["id"]["relation"]["named"]["name"].clone())
        .collect();
    assert!(ids.contains(&serde_json::json!("o")), "{json}");
    for (world, accepts, outputs) in &semantic(&p, &["x", "y"], "o") {
        let observed: BTreeMap<_, _> = world.iter().map(|(n, v)| (key(&p, n), *v)).collect();
        let run = plan
            .execute_permitted(&observed, Order::Semantic, 10_000)
            .unwrap();
        assert_eq!(matches!(run.outcome, Outcome::Accepted { .. }), *accepts);
        if let Outcome::Accepted { outputs: actual } = run.outcome {
            assert_eq!(*outputs, BTreeSet::from([actual[&key(&p, "o")]]));
        }
    }
}
