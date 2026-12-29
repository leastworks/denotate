//! Plan 010 controls: one whole-program plan per verification, branching only
//! on settled derived facts. Each permitted assignment runs in both orders;
//! the verdict agrees with the checker on H's cone, every settled value agrees
//! with its fact's original rules where the run's values decide them, and an
//! accepted or hypothesis-free complete run extends to a whole-program
//! interpretation.
mod layer_one;
use denotate_check::{AtomKey, GroundAtom, completion_query::*};
use denotate_ir_text::LoadedProgram;
use denotate_plan::{
    ExecutionError, Expression, Options, Order, Term,
    completion::{Block, Blocked, Build, End, Outcome, Problem, Step, Unsettled},
};
use layer_one::*;
use std::collections::{BTreeMap, BTreeSet};

#[test]
fn shipping_news_completion_schema_matches_its_classification_table() {
    let p = loaded(include_str!(
        "../../../editors/den/examples/shipping-news/12-completion-schema/program.den"
    ));
    let seal = key(&p, "expected", &["seal"]);
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([seal.relation.clone()])),
        ..Default::default()
    };
    let plan = ready(&p, &options);
    let engine = prepared(&p);
    let program = Program::new(&p, &engine);
    let worlds = permitted(&engine);
    assert_eq!(worlds.len(), 16);
    let intact = key(&p, "element_value", &["seal", "intact"]);
    for w in worlds {
        let carried = |field, value| w[&ground(&p, "carried", &[field, value])];
        let (verdict, run) = validate(&engine, &program, &plan, &w).unwrap();
        let bonded = carried("service", "bonded");
        assert_eq!(
            verdict == Verdict::Accepted,
            carried("service", "standard") || (bonded && carried("seal", "intact"))
        );
        if bonded {
            let at = |k: &AtomKey| run.trace.iter().position(|item| item == k).unwrap();
            assert!(at(&seal) < at(&intact));
            assert!(run.values[&seal]);
            assert_eq!(run.values[&intact], carried("seal", "intact"));
        }
    }
}

const CYCLE: &str = "
    input x(); input y();
    relation gate(); gate() :- x();
    relation extra(); extra() :- y();
    relation p(); relation q(); relation r();
    p() :- gate(), !q();
    q() :- !gate(), !p(), extra();
    r() :- p(); r() :- q();
    verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_cycle_is_closed_by_a_split_and_a_join() {
    let p = loaded(CYCLE);
    // Joined at every split (C7), r is settled on both arms and supplied by
    // the join too.
    let joined = ready(
        &p,
        &Options {
            branch_complete_arms: false,
            ..Default::default()
        },
    );
    assert!(steps_of(joined.root()).iter().any(|s| matches!(s,
        Step::Join { supplies, .. } if supplies.contains(&key(&p, "r", &[])))));
    assert_eq!(validate_all(&p, &joined), 4);
    // Joining the stuck cycle only, r is planned once after the join.
    let plan = ready(
        &p,
        &Options {
            branch_complete_arms: false,
            join_every_split: false,
            ..Options::default()
        },
    );
    let root = plan.root();
    assert_eq!(root.end, End::Complete, "{root:#?}");
    let join = root
        .steps
        .iter()
        .find_map(|s| match s {
            Step::Join {
                on,
                when_true,
                when_false,
                supplies,
                ..
            } => Some((on, when_true, when_false, supplies)),
            _ => None,
        })
        .expect("a join");
    assert_eq!(join.0, &key(&p, "gate", &[]));
    assert_eq!(
        join.3,
        &BTreeSet::from([key(&p, "p", &[]), key(&p, "q", &[])])
    );
    // The prerequisite `extra` is needed on the false arm only.
    let reads_extra = |arm: &Option<Vec<Step>>| {
        arm.iter().flatten().any(|s| match s {
            Step::Compute { prerequisites, .. } => prerequisites.contains(&key(&p, "extra", &[])),
            _ => false,
        })
    };
    assert!(!reads_extra(join.1) && reads_extra(join.2), "{join:#?}");
    // `r` is planned once, after the join.
    let r = key(&p, "r", &[]);
    let rs: Vec<_> = steps_of(root)
        .into_iter()
        .filter(|s| matches!(s, Step::Compute { fact, .. } if *fact == r))
        .collect();
    assert_eq!(rs.len(), 1);
    assert_eq!(validate_all(&p, &plan), 4);
    assert_eq!(plan.to_json()["version"], 10);
}

#[test]
fn a_self_supporting_fact_blocks_the_plan_with_its_rule() {
    let p = loaded(
        "input x(); relation p(); p() :- p();
         relation r(); r() :- x();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    // Why the fact stays open is explained with lowering validation.
    let validated = Options {
        validate_lowering: true,
        ..Options::default()
    };
    match build(&p, &validated) {
        Build::Problems(problems) => {
            let [
                Problem::Blocked {
                    path,
                    facts,
                    rules,
                    reason,
                    unsettled,
                    ..
                },
            ] = problems.as_slice()
            else {
                panic!("{problems:#?}")
            };
            assert!(path.is_empty());
            assert_eq!(facts, &vec![key(&p, "p", &[])]);
            assert_eq!(rules.len(), 1);
            assert_eq!(*reason, Blocked::NoSplit);
            assert!(
                matches!(unsettled.as_slice(), [(f, Unsettled::BothValues)] if *f == vec![key(&p, "p", &[])]),
                "{unsettled:?}"
            );
        }
        other => panic!("{other:#?}"),
    }
}

#[test]
fn a_self_loop_on_a_continuing_arm_names_that_arm_and_its_rule() {
    // The false arm settles p; on the true arm only p :- p remains.
    let p = loaded(
        "input x(); relation gate(); gate() :- x();
         relation p(); p() :- !gate(); p() :- gate(), p();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let validated = Options {
        validate_lowering: true,
        ..Options::default()
    };
    let Build::Problems(problems) = build(&p, &validated) else {
        panic!("a residual cycle blocks export")
    };
    let [
        Problem::Blocked {
            path,
            facts,
            rules,
            reason,
            unsettled,
            ..
        },
    ] = problems.as_slice()
    else {
        panic!("{problems:#?}")
    };
    assert_eq!(path, &vec![(key(&p, "gate", &[]), true)]);
    assert_eq!(facts, &vec![key(&p, "p", &[])]);
    // Only the self-loop: the first rule is dead on this arm.
    assert_eq!(rules.len(), 1, "{rules:?}");
    assert_eq!(*reason, Blocked::NoSplit);
    assert!(
        matches!(unsettled.as_slice(), [(_, Unsettled::BothValues)]),
        "{unsettled:?}"
    );
}

#[test]
fn the_whole_program_check_finds_computed_values_that_break_an_equation() {
    let p = loaded(
        "input flag(); relation r(); r() :- flag();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let (flag, r) = (ground(&p, "flag", &[]), ground(&p, "r", &[]));
    let computed = |nodes: Vec<PathTerm>| PlanPath {
        computed: vec![(
            r.clone(),
            PathFormula {
                root: nodes.len() - 1,
                nodes,
            },
        )],
        ..Default::default()
    };
    let violation = |path: &PlanPath| e.plan_violation(path, false).unwrap();
    // r computed from its rule: no run breaks an equation.
    assert!(matches!(
        violation(&computed(vec![PathTerm::Read(flag.clone())])),
        Search::None
    ));
    // r recorded true on every run: flag = false breaks r's equation.
    let Search::Exists(w) = violation(&computed(vec![PathTerm::Constant(true)])) else {
        panic!("a constant r contradicts r :- flag")
    };
    assert!(w.absent.contains(&flag));
}

/// H means the code is 200. The marker has an unconditional producer; the review
/// flag has no solution off 200.
const REVIEW: &str = "
    input code_200();
    relation accepted(); accepted() :- code_200();
    relation needs_review(); needs_review() :- !code_200(), !needs_review();
    relation marker(); marker(); marker() :- needs_review();
    verification v { semantics: completion; hypothesis: accepted; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_false_ordinary_promise_is_trusted_by_default_and_stops_validation() {
    // needs_review has no solution off 200, so its forced value false is
    // vacuous there: the lowering's totality promise is false. Trusted, the
    // plan installs it and the strict replay reports the unjustified proof
    // on that run; with validation the build stops before installing it.
    let p = loaded(REVIEW);
    let plan = ready(&p, &Options::default());
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    let code_200 = ground(&p, "code_200", &[]);
    let on = BTreeMap::from([(code_200.clone(), true)]);
    let off = BTreeMap::from([(code_200.clone(), false)]);
    let (verdict, run) = validate(&e, &program, &plan, &on).unwrap();
    assert_eq!(verdict, Verdict::Accepted);
    assert_eq!(run.values.get(&key(&p, "marker", &[])), Some(&true));
    let replay = validate(&e, &program, &plan, &off).unwrap_err();
    assert!(
        replay.contains("unjustified proof needs_review"),
        "{replay}"
    );
    let validated = Options {
        validate_lowering: true,
        ..Options::default()
    };
    let (validated_build, events) = built_with_events(&p, &validated);
    assert!(
        !events.iter().any(|e| e.what.starts_with("installed at ")),
        "{events:?}"
    );
    let Build::Problems(problems) = validated_build else {
        panic!("validation stops on the broken promise")
    };
    let needs_review = key(&p, "needs_review", &[]);
    assert!(
        matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "ordinary totality", literals, observation, .. }]
            if *literals == [(needs_review.clone(), false)] && observation.absent.contains(&code_200)),
        "{problems:#?}"
    );
    // Recording the marker false must fail validation.
    let marker = key(&p, "marker", &[]);
    let mut root = plan.root().clone();
    fn falsify(b: &mut Block, k: &AtomKey) {
        for s in &mut b.steps {
            if let Step::Compute {
                fact, expression, ..
            } = s
            {
                if fact == k {
                    *expression = Expression {
                        nodes: vec![Term::Constant(false)],
                        root: 0,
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
            for a in [when_true, when_false].into_iter().flatten() {
                falsify(a, k);
            }
        }
    }
    falsify(&mut root, &marker);
    let broken = plan.with_root(root);
    assert!(validate(&e, &program, &broken, &on).is_err());
}

#[test]
fn a_deleted_wait_is_detected() {
    let p = loaded(
        "input x(); relation a(); a() :- x(); relation b(); b() :- a();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    validate_all(&p, &plan);
    let a = key(&p, "a", &[]);
    let mut root = plan.root().clone();
    let mut deleted = false;
    for s in &mut root.steps {
        if let Step::Compute { prerequisites, .. } = s {
            deleted |= prerequisites.remove(&a);
        }
    }
    assert!(deleted);
    let broken = plan.with_root(root);
    let inputs = BTreeMap::from([(key(&p, "x", &[]), true)]);
    assert_eq!(
        broken
            .execute(&inputs, Order::ReverseSemantic, 1 << 20)
            .unwrap_err(),
        ExecutionError::InvalidPlan
    );
}

/// A field expectation: an active giving block establishes it, and while H is
/// false it may stay true without one (the escape rule). Terms read a carried
/// value once its field is expected.
const FIELDS: &str = "
    sort Block; sort Element; sort Outcome; sort Value; sort Term;
    relation block_gives(block: Block, element: Element, outcome: Outcome);
    relation block_holds(block: Block);
    relation expected(element: Element, outcome: Outcome);
    relation classified();
    expected(E, O) :- block_gives(B, E, O), block_holds(B);
    expected(E, O) :- block_gives(_, E, O), expected(E, O), !classified();
    const kind, f: Element;
    const kind_100, kind_200, other_kind, seven, ten, other_f: Value;
    const processing: Outcome;
    const always, for_funding: Block;
    const auth, funding, field_is_seven: Term;
    relation candidate(element: Element, value: Value);
    candidate(kind, kind_100); candidate(kind, kind_200); candidate(kind, other_kind);
    candidate(f, seven); candidate(f, ten); candidate(f, other_f);
    input message_value(element: Element, value: Value) within candidate
        at_most_one(group_by: element);
    relation element_value(element: Element, value: Value);
    relation term_holds(term: Term);
    element_value(E, V) :- expected(E, processing), message_value(E, V);
    block_holds(always);
    block_gives(always, kind, processing);
    block_holds(for_funding) :- term_holds(funding);
    block_gives(for_funding, f, processing);
    term_holds(auth) :- element_value(kind, kind_100);
    term_holds(funding) :- element_value(kind, kind_200), element_value(f, ten);
    term_holds(field_is_seven) :- element_value(f, seven);
    classified() :- term_holds(auth);
    classified() :- term_holds(funding);
    verification checks { semantics: completion; hypothesis: classified;
        decisions: [expected, term_holds]; assumptions: []; obligations: []; }";
const ESCAPE: &str = "expected(E, O) :- block_gives(_, E, O), expected(E, O), !classified();";

/// Advice: a mode on the 200 route, giving f itself or not.
fn with_advice(gives_field: bool) -> String {
    let funding = "term_holds(funding) :- element_value(kind, kind_200), element_value(f, ten);";
    assert_eq!(FIELDS.matches(funding).count(), 1);
    let mut src = FIELDS.replace(
        funding,
        "const mode: Element; const advice_mode: Value; const advice: Term;
        candidate(mode, advice_mode); block_gives(always, mode, processing);
        term_holds(funding) :- element_value(kind, kind_200), !element_value(mode, advice_mode), element_value(f, ten);
        term_holds(advice) :- element_value(kind, kind_200), element_value(mode, advice_mode);
        classified() :- term_holds(advice);",
    );
    if gives_field {
        src.push_str(
            "const for_advice: Block;
            block_holds(for_advice) :- term_holds(advice);
            block_gives(for_advice, f, processing);",
        );
    }
    src
}
fn expectations(p: &LoadedProgram) -> Options {
    Options {
        hypothesis_settles: Some(BTreeSet::from([
            key(p, "expected", &["f", "processing"]).relation
        ])),
        ..Default::default()
    }
}

#[test]
fn an_expected_field_is_settled_under_h_before_its_value_is_read() {
    for (src, accepted, total) in [
        (FIELDS.to_owned(), 5, 16),
        (with_advice(false), 13, 32),
        (with_advice(true), 13, 32),
    ] {
        let p = loaded(&src);
        let plan = ready(&p, &expectations(&p));
        let e = prepared(&p);
        let program = Program::new(&p, &e);
        let worlds = permitted(&e);
        assert_eq!(worlds.len(), total);
        let expected_f = key(&p, "expected", &["f", "processing"]);
        let seven = key(&p, "element_value", &["f", "seven"]);
        let ten = key(&p, "element_value", &["f", "ten"]);
        let unread = key(&p, "term_holds", &["field_is_seven"]);
        let mut count = 0;
        for w in &worlds {
            let (verdict, run) = validate(&e, &program, &plan, w)
                .unwrap_or_else(|m| panic!("{m} on {w:?}\n{}", outline(plan.root())));
            let at = |k: &AtomKey| run.trace.iter().position(|t| t == k);
            // A carried value is read only after its expectation is settled.
            for read in [&seven, &ten] {
                if let Some(i) = at(read) {
                    assert!(at(&expected_f).is_some_and(|g| g < i), "{w:?}");
                }
            }
            if verdict == Verdict::Accepted {
                count += 1;
                assert!(run.values.contains_key(&unread));
            }
        }
        assert_eq!(count, accepted, "{src}");
    }
}

#[test]
fn without_the_escape_rule_the_expectation_cannot_be_chosen() {
    let p = loaded(&FIELDS.replace(ESCAPE, ""));
    let options = Options {
        validate_lowering: true,
        ..expectations(&p)
    };
    // Validation stops on the expectation's check 2.
    let expected_f = key(&p, "expected", &["f", "processing"]);
    match build(&p, &options) {
        Build::Problems(problems) => assert!(
            matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "check 2", literals, .. }]
                if literals.iter().any(|(k, _)| *k == expected_f)),
            "{problems:#?}"
        ),
        Build::Ready(plan) => panic!("{}", outline(plan.root())),
        other => panic!("{other:#?}"),
    }
}

/// An admission whose conflict holds without eligibility; `eligible` is
/// read through a derived slot when `slot`, otherwise directly.
fn admission(slot: bool) -> String {
    let (decl, read) = if slot {
        (
            "relation eligible_slot(); eligible_slot() :- eligible();",
            "eligible_slot()",
        )
    } else {
        ("", "eligible()")
    };
    format!(
        "input eligible(); input review_result(); {decl}
         relation admission(); admission() :- admission();
         relation review_applies(); review_applies() :- admission();
         relation conflict(); conflict() :- admission(), !{read}, !conflict();
         relation accepted();
         accepted() :- admission(), review_applies(), review_result(), !conflict();
         relation receipt(); receipt() :- review_result();
         verification v {{ semantics: completion; hypothesis: accepted;
                          decisions: []; assumptions: []; obligations: []; }}"
    )
}

/// A raw toggle t behind k, read with the designated admission by line: a
/// split on k settles line on its false arm only.
const TOGGLED: &str = "input t(); input review_result();
     relation k(); k() :- t();
     relation admission(); admission() :- admission();
     relation line(); line() :- k(), admission();
     relation accepted(); accepted() :- admission(), review_result();
     verification v { semantics: completion; hypothesis: accepted;
                      decisions: []; assumptions: []; obligations: []; }";

/// A toggled build's events, with admission designated and ask 35 on or
/// off.
fn toggled(
    source: &str,
    one_sided_after_hypothesis: bool,
    max_splits: Option<usize>,
) -> (LoadedProgram, Build, Vec<String>) {
    let p = loaded(source);
    let admission = key(&p, "admission", &[]);
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([admission.relation.clone()])),
        one_sided_after_hypothesis,
        max_splits,
        ..Options::default()
    };
    let (build, events) = built_with_events(&p, &options);
    (p, build, events.into_iter().map(|e| e.what).collect())
}

fn position(events: &[String], prefix: &str) -> Option<usize> {
    events.iter().position(|e| e.starts_with(prefix))
}

/// line shares admission's knot and reads k: a split on k is one-sided on
/// the frontier turn. d1 and d2, downstream of admission, make m a
/// two-sided downstream split that cannot cut the knot.
const DOWNSTREAM: &str = "input t(); input u(); input review_result();
     relation k(); k() :- t(); relation m(); m() :- u();
     relation admission(); admission() :- admission();
     admission() :- line(), review_result(), !review_result();
     relation line(); line() :- k(), admission();
     relation d1(); d1() :- m(), admission(); relation d2(); d2() :- !m(), admission();
     relation accepted(); accepted() :- admission(), review_result();
     verification v { semantics: completion; hypothesis: accepted;
                      decisions: []; assumptions: []; obligations: []; }";

/// readable's escape reads H negatively and readable itself positively;
/// note's has the same shape but note is not designated.
const SELF_ESCAPE: &str = "input x(); input r();
     relation offered(); offered() :- x();
     relation readable(); readable() :- offered(); readable() :- readable(), !accepted();
     relation note(); note() :- offered(); note() :- note(), !accepted();
     relation accepted(); accepted() :- readable(), r();
     verification v { semantics: completion; hypothesis: accepted;
                      decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_designated_escape_is_left_out_under_h() {
    // Ask 39a: readable follows offered at the root, before any split; note's
    // escape stays, since note is not designated. Both modes replay.
    let p = loaded(SELF_ESCAPE);
    let readable = key(&p, "readable", &[]);
    for validate_lowering in [false, true] {
        let options = Options {
            hypothesis_settles: Some(BTreeSet::from([readable.relation.clone()])),
            validate_lowering,
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let events: Vec<String> = events.into_iter().map(|e| e.what).collect();
        let Build::Ready(plan) = build else {
            panic!("{build:#?}")
        };
        assert_eq!(validate_all(&p, &plan), 4);
        assert_eq!(
            plan.left_out().keys().cloned().collect::<Vec<_>>(),
            vec![readable.clone()]
        );
        assert_eq!(plan.left_out()[&readable].len(), 1);
        assert_eq!(plan.to_json()["leftOut"].as_array().map(Vec::len), Some(1));
        assert!(
            events
                .iter()
                .any(|e| e == "frontier at []: 0 value-knot facts, 0 wait-knot facts"),
            "{events:#?}"
        );
        assert!(
            steps_of(plan.root())
                .iter()
                .any(|step| matches!(step, Step::Compute { fact, .. } if *fact == readable)),
            "{}",
            outline(plan.root())
        );
    }
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([readable.relation.clone()])),
        escape_under_hypothesis: false,
        ..Options::default()
    };
    let (build, events) = built_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert!(plan.left_out().is_empty());
    assert!(
        events
            .iter()
            .any(|e| e.what == "frontier at []: 2 value-knot facts, 0 wait-knot facts"),
        "{events:#?}"
    );
    assert_eq!(validate_all(&p, &plan), 4);
}

/// H needs special to imply auth (ok). offered has the input auth and the
/// open block b2, in a knot with readable: under H, b2 implies auth.
const COVERED: &str = "input auth(); input special(); input w();
     relation offered(); offered() :- auth(); offered() :- b2();
     relation readable(); readable() :- offered(); readable() :- readable(), !h();
     relation b2(); b2() :- special(), w(), readable();
     relation ok(); ok() :- !special(); ok() :- auth();
     relation h(); h() :- ok(), readable();
     verification v { semantics: completion; hypothesis: h;
                      decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_rule_covered_under_h_is_left_out_on_its_path() {
    // Ask 39b: on ok's true arm, offered :- b2 is covered (no H-model has b2
    // without auth), so offered, readable and b2 are computed. Without it
    // the choice of readable under H fails there.
    let p = loaded(COVERED);
    let readable = key(&p, "readable", &[]);
    let offered = key(&p, "offered", &[]);
    for validate_lowering in [false, true] {
        let options = Options {
            hypothesis_settles: Some(BTreeSet::from([readable.relation.clone()])),
            validate_lowering,
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let events: Vec<String> = events.into_iter().map(|e| e.what).collect();
        assert!(
            events.iter().any(|e| e
                .starts_with("coverage under H at [ok = true]: 1 of 2 rules covered in 1 facts")),
            "{events:#?}"
        );
        // A mixed leaf: H is computed there, so its rejected inputs are
        // checked against H's classification equations.
        assert!(
            events
                .iter()
                .any(|e| e == "rejection verdict at [ok = true]: holds"),
            "{events:#?}"
        );
        let Build::Ready(plan) = build else {
            panic!("{build:#?}")
        };
        assert_eq!(validate_all(&p, &plan), 8);
        assert!(
            steps_of(plan.root()).iter().any(|step| matches!(step,
                Step::Compute { fact, covered, .. } if *fact == offered && covered.len() == 1)),
            "{}",
            outline(plan.root())
        );
        let (off, _) = built_with_events(
            &p,
            &Options {
                covered_under_hypothesis: false,
                ..options
            },
        );
        assert!(!matches!(off, Build::Ready(_)), "{off:#?}");
    }
}

#[test]
fn a_rejecting_run_may_rest_on_a_left_out_escape() {
    // b2 = false is proved on the whole program, where on the rejecting run
    // (special, not auth) only the escape supports readable = true. 39a
    // computes readable = false there, so b2's rule disagrees on that run
    // alone: the replay compares such values on accepted runs.
    let p = loaded(&COVERED.replace(
        "b2() :- special(), w(), readable();",
        "b2() :- special(), !readable();",
    ));
    let readable = key(&p, "readable", &[]);
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([readable.relation.clone()])),
        ..Options::default()
    };
    let (build, _) = built_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(validate_all(&p, &plan), 8);
}

#[test]
fn a_waiting_split_tries_h_before_the_downstream_turn() {
    // Ask 37: k waits as one-sided; the fallback under H comes before the
    // downstream turn, whose split on m gains nothing on the frontier.
    let p = loaded(DOWNSTREAM);
    let admission = key(&p, "admission", &[]);
    for hypothesis_before_downstream in [true, false] {
        let options = Options {
            hypothesis_settles: Some(BTreeSet::from([admission.relation.clone()])),
            one_sided_after_hypothesis: true,
            hypothesis_before_downstream,
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let events: Vec<String> = events.into_iter().map(|e| e.what).collect();
        let fallback =
            position(&events, "fallback under H at []").unwrap_or_else(|| panic!("{events:#?}"));
        let downstream = position(&events, "split on m at []");
        if hypothesis_before_downstream {
            assert!(
                events.iter().any(|e| e
                    == "one-sided turn at []: k waits for the fallback under H (rules-only gains: k 0 / 1)"),
                "{events:#?}"
            );
            assert!(downstream.is_none(), "{events:#?}");
        } else {
            assert!(downstream.is_some_and(|d| d < fallback), "{events:#?}");
        }
        let Build::Ready(plan) = build else {
            panic!("{build:#?}")
        };
        assert_eq!(validate_all(&p, &plan), 8);
    }
}

#[test]
fn a_one_sided_split_waits_for_the_choice_under_h() {
    // Split on k settles line on its false arm only. With ask 35 the
    // choice of admission under H comes first and settles line: no split.
    let (p, build, events) = toggled(TOGGLED, true, None);
    assert!(
        events.iter().any(|e| e
            == "one-sided turn at []: k waits for the fallback under H (rules-only gains: k 0 / 1)"),
        "{events:#?}"
    );
    assert!(
        position(&events, "fallback under H at []").is_some(),
        "{events:#?}"
    );
    assert!(position(&events, "split on k ").is_none(), "{events:#?}");
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(validate_all(&p, &plan), 4);
    let (p, build, events) = toggled(TOGGLED, false, None);
    let split = position(&events, "split on k at []").unwrap_or_else(|| panic!("{events:#?}"));
    let fallback =
        position(&events, "fallback under H at []").unwrap_or_else(|| panic!("{events:#?}"));
    assert!(split < fallback, "{events:#?}");
    assert!(
        !events.iter().any(|e| e.starts_with("one-sided")),
        "{events:#?}"
    );
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(validate_all(&p, &plan), 4);
    // Without a designation, or at a split limit, nothing waits.
    let p = loaded(TOGGLED);
    let options = Options {
        one_sided_after_hypothesis: true,
        ..Options::default()
    };
    let (_, events) = built_with_events(&p, &options);
    assert!(
        !events.iter().any(|e| e.what.starts_with("one-sided")),
        "{events:#?}"
    );
    let (_, limited, events) = toggled(TOGGLED, true, Some(0));
    assert!(
        !events.iter().any(|e| e.starts_with("one-sided")),
        "{events:#?}"
    );
    let (_, baseline, _) = toggled(TOGGLED, false, Some(0));
    assert_eq!(format!("{limited:?}"), format!("{baseline:?}"));
}

#[test]
fn a_deferred_one_sided_split_preserves_the_downstream_proof_turn() {
    let source = TOGGLED.replace(
        "relation line();",
        "relation e(); e() :- admission(), !admission(); relation line();",
    );
    let (p, build, events) = toggled(&source, true, None);
    let check = position(&events, "check 1 at []").unwrap_or_else(|| panic!("{events:#?}"));
    assert!(
        events[..check]
            .iter()
            .any(|event| { event == "proofs at [] over every open fact: 1 targets asked: e" }),
        "{events:#?}"
    );
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(validate_all(&p, &plan), 4);
}

#[test]
fn a_two_sided_split_is_taken_before_the_choice_under_h() {
    // k2 settles a reader on each arm: it is split on as before, and only
    // a later turn of one-sided splits waits for H.
    let source = TOGGLED.replace(
        "relation line(); line() :- k(), admission();",
        "relation line(); line() :- k(), admission();
         input t2(); relation k2(); k2() :- t2();
         relation l2(); l2() :- k2(), admission(); relation l3(); l3() :- !k2(), admission();",
    );
    let (p, build, events) = toggled(&source, true, None);
    let split = position(&events, "split on k2 at []").unwrap_or_else(|| panic!("{events:#?}"));
    let waits =
        position(&events, "one-sided turn at []: k waits").unwrap_or_else(|| panic!("{events:#?}"));
    assert!(split < waits, "{events:#?}");
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(validate_all(&p, &plan), 8);
}

#[test]
fn a_one_sided_split_returns_when_nothing_under_h_progresses() {
    // H does not read admission: no choice under H holds and no guided
    // split exists, so the saved split on k is taken, as without ask 35.
    let source = TOGGLED.replace(
        "accepted() :- admission(), review_result();",
        "accepted() :- review_result();",
    );
    let (_, build, events) = toggled(&source, true, None);
    let waits = position(&events, "one-sided turn at [accepted = true]: k waits")
        .unwrap_or_else(|| panic!("{events:#?}"));
    let taken = position(
        &events,
        "one-sided split on k at [accepted = true]: nothing under H progressed",
    )
    .unwrap_or_else(|| panic!("{events:#?}"));
    assert!(waits < taken, "{events:#?}");
    assert!(
        position(&events, "split on k at [accepted = true]").is_some_and(|s| s > taken),
        "{events:#?}"
    );
    let (_, baseline, _) = toggled(&source, false, None);
    assert_eq!(format!("{build:?}"), format!("{baseline:?}"));
}

#[test]
fn an_admission_check_2_rules_out_stops_validation_at_once() {
    // With nothing computed to split on, the fallback chooses admission at
    // the root, but without eligibility the conflict equation has no
    // interpretation: the first confirmed counterexample stops validation.
    let p = loaded(&admission(false));
    let admission = key(&p, "admission", &[]);
    let options = Options {
        validate_lowering: true,
        hypothesis_settles: Some(BTreeSet::from([admission.relation.clone()])),
        ..Options::default()
    };
    let Build::Problems(problems) = build(&p, &options) else {
        panic!("validation stops")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "check 2", path, choices, literals, observation }]
            if path.is_empty() && choices.is_empty() && *literals == [(admission.clone(), true)]
                && observation.absent.contains(&ground(&p, "eligible", &[]))),
        "{problems:#?}"
    );
}

#[test]
fn a_computed_split_comes_before_a_designated_choice() {
    // Read through a slot, eligibility is a computed split: it is taken
    // first, with no check 1 at the root or in a trial arm, and admission is
    // chosen on the eligible arm, where its promise holds. Both modes plan
    // and replay. The split settles nothing by rules on its true arm: with
    // ask 35 the choice under H comes first, at the root, where check 2
    // fails (see the batch 6 handoff); this keeps the earlier order.
    let p = loaded(&admission(true));
    let admission = key(&p, "admission", &[]);
    for validate_lowering in [true, false] {
        let options = Options {
            validate_lowering,
            hypothesis_settles: Some(BTreeSet::from([admission.relation.clone()])),
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:?}")
        };
        assert_eq!(validate_all(&p, &plan), 4);
        let split = events
            .iter()
            .position(|e| e.what.starts_with("split on eligible_slot at []"))
            .unwrap_or_else(|| panic!("{events:?}"));
        let first_check = events
            .iter()
            .position(|e| e.what.starts_with("check 1 at "))
            .unwrap_or_else(|| panic!("{events:?}"));
        assert!(split < first_check, "{events:?}");
        assert!(
            events[first_check]
                .what
                .starts_with("check 1 at [eligible_slot = true]"),
            "{events:?}"
        );
    }
}

/// Received scalars read through workspace terms; the Funding leaf excludes
/// the seven term, so 200/7 evaluates it on a rejecting run.
const WORKSPACE: &str = "
    sort Element; const kind, f: Element;
    sort Value; const kind_100, kind_200, other_kind, seven, ten, other_f: Value;
    sort Outcome; const processing: Outcome;
    sort Block; const always, for_funding: Block;
    sort Term; const auth, funding, field_is_seven: Term;
    sort Statement; const kind_is_100, kind_is_200, f_is_10, f_is_7: Statement;
    relation candidate(element: Element, value: Value);
    candidate(kind, kind_100); candidate(kind, kind_200); candidate(kind, other_kind);
    candidate(f, seven); candidate(f, ten); candidate(f, other_f);
    input message_value(element: Element, value: Value) within candidate;
    relation repeated_element(element: Element);
    relation scalar_message_value(element: Element, value: Value);
    scalar_message_value(E, V) :- message_value(E, V), !repeated_element(E);
    assumption one_message_value: at_most_one(scalar_message_value, group_by: element);
    relation block_holds(block: Block);
    relation block_gives(block: Block, element: Element, outcome: Outcome);
    relation expected(element: Element, outcome: Outcome);
    expected(E, O) :- block_gives(B, E, O), block_holds(B);
    relation readable(element: Element);
    readable(E) :- expected(E, processing);
    relation element_value(element: Element, value: Value);
    element_value(E, V) :- message_value(E, V), readable(E);
    relation element_present(element: Element);
    element_present(E) :- element_value(E, _);
    relation message_satisfies(statement: Statement);
    message_satisfies(kind_is_100) :- element_value(kind, kind_100);
    message_satisfies(kind_is_200) :- element_value(kind, kind_200);
    message_satisfies(f_is_10) :- element_value(f, ten);
    message_satisfies(f_is_7) :- element_value(f, seven);
    relation term_holds(term: Term);
    term_holds(auth) :- message_satisfies(kind_is_100);
    term_holds(funding) :- message_satisfies(kind_is_200), message_satisfies(f_is_10);
    term_holds(field_is_seven) :- message_satisfies(f_is_7);
    block_holds(always); block_gives(always, kind, processing);
    block_holds(for_funding) :- term_holds(funding);
    block_gives(for_funding, f, processing);
    relation leaf_classified();
    leaf_classified() :- term_holds(auth);
    leaf_classified() :- term_holds(funding), !term_holds(field_is_seven);
    expected(f, processing) :- expected(f, processing), !leaf_classified();
    verification checks { semantics: completion; hypothesis: leaf_classified;
        decisions: []; assumptions: [one_message_value]; obligations: []; }";

#[test]
fn the_seven_term_waits_for_its_expectation_on_a_rejecting_run() {
    let p = loaded(WORKSPACE);
    let plan = ready(&p, &expectations(&p));
    branches_on_derived(&plan);
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    let worlds = permitted(&e);
    assert_eq!(worlds.len(), 16);
    let expected_f = key(&p, "expected", &["f", "processing"]);
    let seven = key(&p, "term_holds", &["field_is_seven"]);
    let value = |e: &str, v: &str| ground(&p, "message_value", &[e, v]);
    let mut accepted = 0;
    let mut seven_before_rejection = 0;
    for w in &worlds {
        let (verdict, run) = validate(&e, &program, &plan, w)
            .unwrap_or_else(|m| panic!("{m} on {w:?}\n{}", outline(plan.root())));
        let at = |k: &AtomKey| run.trace.iter().position(|t| t == k);
        if let Some(i) = at(&seven) {
            assert!(at(&expected_f).is_some_and(|g| g < i), "{w:?}");
        }
        accepted += usize::from(verdict == Verdict::Accepted);
        if w[&value("kind", "kind_200")] && w[&value("f", "seven")] {
            assert_eq!(verdict, Verdict::Rejected);
            seven_before_rejection += usize::from(run.values.get(&seven) == Some(&true));
        }
    }
    assert_eq!(accepted, 5);
    assert_eq!(seven_before_rejection, 1);
}

#[test]
fn an_accepted_interpretation_without_a_whole_program_extension_blocks_export() {
    let p = loaded(
        "relation h(); h() :- h();
         relation downstream(); downstream() :- h(), !downstream();
         verification v { semantics: completion; hypothesis: h;
                          decisions: []; assumptions: []; obligations: []; }",
    );
    // h = true is accepted, and downstream has no value there: the blocked
    // path reports that accepted input.
    match build(&p, &Options::default()) {
        Build::Problems(problems) => assert!(
            matches!(problems.as_slice(), [Problem::ProcessingNoMeaning { .. }]),
            "{problems:#?}"
        ),
        Build::Ready(plan) => panic!("{}", outline(plan.root())),
        other => panic!("{other:#?}"),
    }
}
#[test]
fn a_runtime_or_waits_for_the_literal_that_eliminated_a_sibling() {
    let p = loaded(
        "input raw(); relation always(); always();
         relation head(); head() :- !always(); head() :- raw();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    let (head, always) = (key(&p, "head", &[]), key(&p, "always", &[]));
    let prerequisites = |b: &Block| {
        steps_of(b).into_iter().find_map(|s| match s {
            Step::Compute {
                fact,
                prerequisites,
                ..
            } if *fact == head => Some(prerequisites.clone()),
            _ => None,
        })
    };
    assert!(prerequisites(plan.root()).unwrap().contains(&always));
    assert_eq!(validate_all(&p, &plan), 2);
    let mut root = plan.root().clone();
    for s in &mut root.steps {
        if let Step::Compute {
            fact,
            prerequisites,
            ..
        } = s
        {
            if *fact == head {
                prerequisites.remove(&always);
            }
        }
    }
    // With `raw` true the second rule settles `head` alone; with it false
    // only `always` decides the first.
    let broken = plan.with_root(root);
    let inputs = BTreeMap::from([(key(&p, "raw", &[]), false)]);
    for order in [Order::Semantic, Order::ReverseSemantic] {
        assert!(
            broken.execute(&inputs, order, 1 << 20).is_err(),
            "{order:?}"
        );
    }
}

#[test]
fn a_proof_is_validated_before_its_own_value() {
    let p = loaded(
        "input code_200();
         relation accepted(); accepted() :- code_200();
         relation optional(); optional() :- !code_200(), optional();
         verification v { semantics: completion; hypothesis: accepted;
                          decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    assert_eq!(validate_all(&p, &plan), 2);
    let optional = key(&p, "optional", &[]);
    // Forge a proof of `optional = true` on the rejecting arm.
    let (definition, sources) = steps_of(plan.root())
        .into_iter()
        .find_map(|s| match s {
            Step::Compute {
                fact,
                definition,
                sources,
                ..
            }
            | Step::Settle {
                fact,
                definition,
                sources,
                ..
            } if *fact == optional => Some((definition.clone(), sources.clone())),
            _ => None,
        })
        .expect("optional is settled on the accepting arm");
    let forged = Step::Settle {
        fact: optional,
        value: true,
        hypothesis: false,
        promised: false,
        prerequisites: BTreeSet::from([key(&p, "accepted", &[])]),
        definition,
        sources,
    };
    let mut root = plan.root().clone();
    let End::Branch { when_false, .. } = &mut root.end else {
        panic!("{}", outline(plan.root()))
    };
    let rejecting = when_false.as_mut().unwrap();
    assert_eq!(rejecting.end, End::Rejected);
    rejecting.steps.push(forged);
    let broken = plan.with_root(root);
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    let off = BTreeMap::from([(ground(&p, "code_200", &[]), false)]);
    let error = validate(&e, &program, &broken, &off).unwrap_err();
    assert!(error.contains("unjustified proof"), "{error}");
}

#[test]
fn a_proven_rejection_ends_the_arm_without_further_proofs() {
    let loops: String = (0..16)
        .map(|i| format!("relation l{i}(); l{i}() :- l{i}();\n"))
        .collect();
    let p = loaded(&format!(
        "relation h();
         {loops}
         verification v {{ semantics: completion; hypothesis: h;
                          decisions: []; assumptions: []; obligations: []; }}"
    ));
    let options = Options {
        max_oracle_calls: Some(4),
        ..Options::default()
    };
    let plan = ready(&p, &options);
    assert_eq!(plan.root().end, End::Rejected);
    assert_eq!(validate_all(&p, &plan), 1);
}

#[test]
fn totality_keeps_an_input_literal_of_the_query() {
    let p = loaded(
        "input flag(); relation r(); r() :- flag();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let total = |literals: &[(GroundAtom, bool)]| match e
        .plan_total(
            &PlanPath::default(),
            &[],
            literals,
            PlanHypothesis::Omitted,
            &Default::default(),
        )
        .unwrap()
    {
        Search::None => true,
        Search::Exists(_) => false,
        other => panic!("{other:?}"),
    };
    let (flag, r) = (ground(&p, "flag", &[]), ground(&p, "r", &[]));
    assert!(total(&[]));
    for v in [false, true] {
        assert!(!total(&[(flag.clone(), v)]), "flag = {v}");
        assert!(!total(&[(r.clone(), v)]), "r = {v}");
    }
}

#[test]
fn an_unconditionally_true_hypothesis_is_proved_on_its_own_cone() {
    let p = loaded("input flag(); relation h(); h() :- h(); h() :- !h();
        relation result(); result() :- h(), flag();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let h = ground(&p, "h", &[]);
    let e = prepared(&p);
    for (sign, expected) in [(true, true), (false, false)] {
        let answer = e
            .plan_exists(
                &PlanPath::default(),
                &[h.clone()],
                &[(h.clone(), sign)],
                PlanHypothesis::Omitted,
            )
            .unwrap();
        assert_eq!(answer.decided(), expected, "{answer:?}");
    }
    let plan = ready(&p, &Options::default());
    assert_eq!(validate_all(&p, &plan), 2);
    assert!(steps_of(plan.root()).iter().any(|step| matches!(step,
        Step::Compute { fact, prerequisites, .. } if *fact == key(&p, "result", &[]) && prerequisites.contains(&key(&p, "h", &[]))
    )));
}
/// Each scope's own forcing answer, and the batched one (ask 33).
fn forced_both_ways(source: &str, scopes: &[&[&str]]) -> (Vec<PathForced>, ForcedBatch) {
    let p = loaded(source);
    let e = prepared(&p);
    let scopes: Vec<ScopeTargets> = scopes
        .iter()
        .map(|names| {
            let atoms: Vec<GroundAtom> = names.iter().map(|n| ground(&p, n, &[])).collect();
            ScopeTargets {
                scope: atoms.clone(),
                targets: atoms,
            }
        })
        .collect();
    let path = PlanPath::default();
    let alone = scopes
        .iter()
        .map(|t| {
            e.plan_forced(&path, &t.scope, &[], PlanHypothesis::Omitted, &t.targets)
                .unwrap()
        })
        .collect();
    let batch = e.plan_forced_batch(&path, &[], &scopes).unwrap();
    (alone, batch)
}

fn sorted(mut forced: Vec<(GroundAtom, bool)>) -> Vec<(GroundAtom, bool)> {
    forced.sort();
    forced
}

#[test]
fn batched_forcing_answers_each_scope_on_its_own_equations() {
    // u = u, a = u, b = !u and !b: every model of the union has u and a
    // true, yet in a's own cone u and a may both be false. Nested and
    // overlapping scopes share an open ancestor s.
    for (source, scopes) in [
        (
            "relation u(); u() :- u(); relation a(); a() :- u();
             relation b(); b() :- !u(), !b();
             verification v { semantics: completion; assumptions: []; obligations: []; }",
            vec![&["a"][..], &["b"]],
        ),
        (
            "input x(); relation s(); s() :- s();
             relation p(); p() :- s(); p() :- !s();
             relation q(); q() :- s(), x(); relation r(); r() :- p(), !q();
             verification v { semantics: completion; assumptions: []; obligations: []; }",
            vec![&["p"][..], &["q"], &["r"], &["p", "q"], &["r", "p"]],
        ),
    ] {
        let (alone, batch) = forced_both_ways(source, &scopes);
        assert!(!batch.unsupported && batch.cutoff.is_none(), "{batch:?}");
        for (own, batched) in alone.into_iter().zip(batch.scopes) {
            let PathForced::Forced(own) = own else {
                panic!("{own:?}")
            };
            assert_eq!(Some(sorted(own)), batched.map(sorted), "{source}");
        }
    }
    let (alone, batch) = forced_both_ways(
        "relation u(); u() :- u(); relation a(); a() :- u();
         relation b(); b() :- !u(), !b();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
        &[&["a"], &["b"]],
    );
    assert!(
        matches!(&alone[0], PathForced::Forced(f) if f.is_empty()),
        "{alone:?}"
    );
    assert_eq!(batch.scopes[0], Some(vec![]));
}

#[test]
fn batched_forcing_keeps_completed_scopes_at_a_cutoff() {
    let p = loaded(
        "input x(); relation v(); v() :- x();
        relation c(); c() :- x(); c() :- !x();
        verification v0 { semantics: completion; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let scopes = ["v", "c"].map(|name| {
        let a = ground(&p, name, &[]);
        ScopeTargets {
            scope: vec![a.clone()],
            targets: vec![a],
        }
    });
    let path = PlanPath::default();
    let prepare_cut = e
        .with_work_pool(0)
        .plan_forced_batch(&path, &[], &scopes)
        .unwrap();
    assert!(
        prepare_cut.cutoff.is_some() && prepare_cut.scopes == [None, None],
        "{prepare_cut:?}"
    );
    // The first solve witnesses both scopes. The second can only refute
    // v; proving c would require the third (unsatisfiable) solve.
    let until = std::time::Instant::now() + std::time::Duration::from_secs(60);
    let batch = e
        .planning_probe(2, until)
        .plan_forced_batch(&path, &[], &scopes)
        .unwrap();
    assert!(batch.cutoff.is_some(), "{batch:?}");
    assert_eq!(batch.scopes, [Some(vec![]), None], "{batch:?}");
}

#[test]
fn batched_forcing_applies_a_carried_choice_on_its_own_arm() {
    let p = loaded(
        "input x(); relation g(); g() :- x();
        relation u(); u() :- u(); relation a(); a() :- u();
        relation b(); b() :- !u();
        verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let [x, g, u, a, b] = ["x", "g", "u", "a", "b"].map(|n| ground(&p, n, &[]));
    let scopes = [a, b].map(|a| ScopeTargets {
        scope: vec![a.clone()],
        targets: vec![a],
    });
    for v in [false, true] {
        let path = PlanPath {
            inputs: BTreeMap::from([(x.clone(), v)]),
            computed: vec![(
                g.clone(),
                PathFormula {
                    root: 0,
                    nodes: vec![PathTerm::Read(x.clone())],
                },
            )],
            guarded: vec![(u.clone(), true, g.clone(), true)],
            ..Default::default()
        };
        let batch = e.plan_forced_batch(&path, &[], &scopes).unwrap();
        for (k, t) in scopes.iter().enumerate() {
            let PathForced::Forced(local) = e
                .plan_forced(&path, &t.scope, &[], PlanHypothesis::Omitted, &t.targets)
                .unwrap()
            else {
                panic!()
            };
            assert_eq!(local.len(), usize::from(v));
            assert_eq!(batch.scopes[k], Some(local));
        }
    }
}

#[test]
fn batched_forcing_discharges_independent_constants_together() {
    let mut source = String::from("input x();");
    for i in 0..12 {
        source.push_str(&format!(" relation c{i}(); c{i}() :- x(); c{i}() :- !x();"));
    }
    source.push_str(" verification v { semantics: completion; assumptions: []; obligations: []; }");
    let names: Vec<String> = (0..12).map(|i| format!("c{i}")).collect();
    let scopes: Vec<Vec<&str>> = names.iter().map(|n| vec![n.as_str()]).collect();
    let scopes: Vec<&[&str]> = scopes.iter().map(Vec::as_slice).collect();
    let (_, batch) = forced_both_ways(&source, &scopes);
    for forced in &batch.scopes {
        assert!(
            matches!(forced, Some(f) if f.len() == 1 && f[0].1),
            "{batch:?}"
        );
    }
    // One reference model and one unsatisfiable difference question.
    assert!(batch.solves <= 2, "{batch:?}");
}

#[test]
fn batched_existence_answers_like_each_question() {
    // Ask 40: one encoding for many literal sets, each answered as
    // plan_exists answers it over the batch's common scope.
    let p = loaded(
        "input x(); input y();
         relation g1(); g1() :- x(); relation g2(); g2() :- y();
         relation offered(); offered() :- g1(); offered() :- g2();
         relation h(); h() :- offered(), !g2();
         verification v { semantics: completion; hypothesis: h;
                          decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let atom = |n: &str| ground(&p, n, &[]);
    let questions: Vec<Vec<(GroundAtom, bool)>> = vec![
        vec![(atom("g2"), true)],
        vec![(atom("g1"), true), (atom("g2"), false)],
        vec![(atom("offered"), true), (atom("g1"), false)],
        vec![(atom("offered"), false), (atom("g1"), true)],
        vec![],
    ];
    let scope = vec![atom("offered"), atom("h")];
    let common: Vec<GroundAtom> = scope
        .iter()
        .cloned()
        .chain(questions.iter().flatten().map(|(a, _)| a.clone()))
        .collect();
    let path = PlanPath::default();
    for hypothesis in [PlanHypothesis::Omitted, PlanHypothesis::Holds] {
        let batch = e
            .plan_exists_batch(&path, &scope, &questions, hypothesis)
            .unwrap();
        assert!(batch.cutoff.is_none(), "{batch:?}");
        for (q, answer) in questions.iter().zip(&batch.answers) {
            let own = e.plan_exists(&path, &common, q, hypothesis).unwrap();
            assert_eq!(*answer, Some(own.decided()), "{hypothesis:?} {q:?}");
        }
    }
    // Under H, g2 is impossible: the rule offered :- g2 is covered.
    let batch = e
        .plan_exists_batch(&path, &scope, &questions[..1], PlanHypothesis::Holds)
        .unwrap();
    assert_eq!(batch.answers, vec![Some(false)]);
}

#[test]
fn grouped_existence_answers_like_each_group_alone() {
    // Ask 45: e = !e has no interpretation, so the union has none and every
    // question is asked again in its own scope; c's scope overlaps a's.
    let p = loaded(
        "input x(); relation a(); a() :- x(); relation c(); c() :- a();
         relation e(); e() :- !e();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let atom = |n: &str| ground(&p, n, &[]);
    let groups = vec![
        (
            vec![atom("a")],
            vec![vec![(atom("a"), true)], vec![(atom("a"), false)]],
        ),
        (
            vec![atom("c")],
            vec![vec![(atom("c"), true), (atom("a"), false)]],
        ),
        (vec![atom("e")], vec![vec![]]),
    ];
    let path = PlanPath::default();
    let (grouped, local) = e
        .plan_exists_groups(&path, &groups, PlanHypothesis::Omitted)
        .unwrap();
    assert_eq!(local, 3);
    for ((scope, questions), batch) in groups.iter().zip(&grouped) {
        let own = e
            .plan_exists_batch(&path, scope, questions, PlanHypothesis::Omitted)
            .unwrap();
        assert_eq!(own.answers, batch.answers, "{scope:?}");
    }
    assert_eq!(grouped[0].answers, vec![Some(true), Some(true)]);
    assert_eq!(grouped[1].answers, vec![Some(false)]);
    assert_eq!(grouped[2].answers, vec![Some(false)]);
    // Without the empty group, the union answers a's questions itself.
    let (grouped, local) = e
        .plan_exists_groups(&path, &groups[..2], PlanHypothesis::Omitted)
        .unwrap();
    assert_eq!(local, 1, "{grouped:?}");
    assert_eq!(grouped[0].answers, vec![Some(true), Some(true)]);
    assert_eq!(grouped[1].answers, vec![Some(false)]);
}

#[test]
fn an_empty_scope_leaves_the_batch_to_each_scope() {
    // e = !e has no interpretation: the union has no reference, nothing is
    // installed from emptiness, and each scope asks on its own.
    let (alone, batch) = forced_both_ways(
        "input x(); relation e(); e() :- !e(); relation c(); c() :- x(); c() :- !x();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
        &[&["e"], &["c"]],
    );
    assert!(matches!(alone[0], PathForced::Empty), "{alone:?}");
    assert!(batch.scopes.iter().all(Option::is_none), "{batch:?}");
}

#[test]
fn forcing_keeps_the_definitions_of_its_targets() {
    let p = loaded(
        "input raw(); relation observed(); observed() :- raw();
        verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let obs = ground(&p, "observed", &[]);
    let result = e
        .plan_forced(
            &PlanPath::default(),
            &[],
            &[],
            PlanHypothesis::Omitted,
            &[obs],
        )
        .unwrap();
    assert!(
        matches!(result,PathForced::Forced(ref l) if l.is_empty()),
        "{result:?}"
    );
}
#[test]
fn an_h_proof_needs_an_h_model_on_its_path() {
    let p=loaded("input code(); input bit(); relation kind(); kind() :- code();
        relation h(); h() :- kind();
        relation optional(); optional() :- kind(), bit(); optional() :- !kind(), optional();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let optional = key(&p, "optional", &[]);
    let k = key(&p, "kind", &[]);
    let plan = ready(
        &p,
        &Options {
            hypothesis_settles: Some(BTreeSet::from([optional.relation.clone()])),
            ..Default::default()
        },
    );
    validate_all(&p, &plan);
    let def = steps_of(plan.root())
        .iter()
        .find_map(|s| match s {
            Step::Compute {
                fact,
                definition,
                sources,
                ..
            }
            | Step::Settle {
                fact,
                definition,
                sources,
                ..
            } if fact == &optional => Some((definition.clone(), sources.clone())),
            _ => None,
        })
        .unwrap();
    fn forge(b: &mut Block, s: &Step) -> bool {
        if matches!(b.end, End::Rejected) {
            b.steps.push(s.clone());
            return true;
        }
        if let End::Branch {
            when_true,
            when_false,
            ..
        } = &mut b.end
        {
            return [when_true, when_false]
                .into_iter()
                .flatten()
                .any(|b| forge(b, s));
        }
        false
    }
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    // Both forgeries sit on the same rejected arm. Omitting its guard from
    // the stated prerequisites cannot supply a witness on another arm.
    for prerequisites in [BTreeSet::from([k]), BTreeSet::new()] {
        let mut root = plan.root().clone();
        assert!(
            forge(
                &mut root,
                &Step::Settle {
                    fact: optional.clone(),
                    value: true,
                    hypothesis: true,
                    promised: false,
                    definition: def.0.clone(),
                    sources: def.1.clone(),
                    prerequisites,
                }
            ),
            "{}",
            outline(plan.root())
        );
        let broken = plan.with_root(root);
        for w in permitted(&e)
            .iter()
            .filter(|w| !w[&ground(&p, "code", &[])])
        {
            let error = validate(&e, &program, &broken, w).unwrap_err();
            assert!(error.contains("unjustified proof"), "{error}");
        }
    }
}

#[test]
fn a_discarded_candidate_cannot_justify_another_choice() {
    let p=loaded("input raw(); relation h(); h();
        relation a(); a() :- a();
        relation other(); other() :- !a(), !other(); other() :- a(), raw();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let a = key(&p, "a", &[]);
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([
            a.relation.clone(),
            key(&p, "other", &[]).relation,
        ])),
        ..Default::default()
    };
    let e = prepared(&p);
    assert!(
        e.plan_exists(
            &PlanPath::default(),
            &[ground(&p, "a", &[])],
            &[(ground(&p, "a", &[]), false)],
            PlanHypothesis::Holds
        )
        .unwrap()
        .decided()
    );
    match build(&p, &options) {
        Build::Problems(problems) => {
            assert!(
                matches!(problems.as_slice(), [Problem::Blocked {
                reason: Blocked::NoSplit, facts, ..
            }] if facts.contains(&a)),
                "{problems:?}"
            );
        }
        Build::Ready(plan) => {
            assert_eq!(validate_all(&p, &plan), 2);
        }
        other => panic!("unexpected build result: {other:?}"),
    }
}

/// `plan_total` against exhaustive enumeration on small programs over inputs
/// i, j and derived a, b, c, with d = i and j as a computed path outcome:
/// literals of both polarities on inputs and derived facts, and each
/// reported counterexample is a run of the path with no interpretation.
#[test]
fn totality_agrees_with_enumeration_on_small_programs() {
    let mut seed: u64 = 0x7074_6f74;
    let mut next = |n: u64| {
        seed = seed
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) % n
    };
    let names = ["i", "j", "a", "b", "c", "d"];
    let (mut total, mut counterexamples) = (0, 0);
    for case in 0..150 {
        let mut rules: Vec<(usize, Vec<(usize, bool)>)> = vec![(5, vec![(0, true), (1, true)])];
        for head in 2..5 {
            for _ in 0..next(3) {
                let body = (0..1 + next(2))
                    .map(|_| (next(5) as usize, next(2) == 0))
                    .collect();
                rules.push((head, body));
            }
        }
        let mut text = String::from(
            "input i(); input j(); relation a(); relation b(); relation c(); relation d();",
        );
        for (head, body) in &rules {
            let body: Vec<String> = body
                .iter()
                .map(|(x, p)| format!("{}{}()", if *p { "" } else { "!" }, names[*x]))
                .collect();
            text += &format!("{}() :- {};", names[*head], body.join(","));
        }
        text += "verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }";
        let p = loaded(&text);
        let e = prepared(&p);
        let atom = |n: usize| ground(&p, names[n], &[]);
        for _ in 0..4 {
            let scope = vec![2 + next(3) as usize];
            let literals: Vec<(usize, bool)> = (0..next(3))
                .map(|_| ([0, 2, 3, 4][next(4) as usize], next(2) == 0))
                .collect();
            let outcome = (next(2) == 0).then(|| next(2) == 0);
            let path = PlanPath {
                computed: vec![(
                    atom(5),
                    PathFormula {
                        nodes: vec![
                            PathTerm::Read(atom(0)),
                            PathTerm::Read(atom(1)),
                            PathTerm::And(vec![0, 1]),
                        ],
                        root: 2,
                    },
                )],
                outcomes: outcome.map(|v| (atom(5), v)).into_iter().collect(),
                ..Default::default()
            };
            // The cone of the queried, literal and outcome facts.
            let mut cone: BTreeSet<usize> = scope.iter().copied().collect();
            cone.extend(literals.iter().map(|(x, _)| *x));
            if outcome.is_some() {
                cone.insert(5);
            }
            loop {
                let more: BTreeSet<usize> = rules
                    .iter()
                    .filter(|(h, _)| cone.contains(h))
                    .flat_map(|(_, b)| b.iter().map(|(x, _)| *x))
                    .collect();
                if more.is_subset(&cone) {
                    break;
                }
                cone.extend(more);
            }
            let interpretable = |w: usize| {
                (0..16usize).any(|d| {
                    let value = |x: usize| match x {
                        0 => w & 1 != 0,
                        1 => w & 2 != 0,
                        x => d & (1 << (x - 2)) != 0,
                    };
                    cone.iter().filter(|x| **x >= 2).all(|x| {
                        value(*x)
                            == rules
                                .iter()
                                .filter(|(h, _)| h == x)
                                .any(|(_, b)| b.iter().all(|(y, p)| value(*y) == *p))
                    }) && literals.iter().all(|(x, v)| value(*x) == *v)
                        && outcome.is_none_or(|v| value(5) == v)
                })
            };
            let on_path = |w: usize| outcome.is_none_or(|v| (w & 1 != 0 && w & 2 != 0) == v);
            let expected = (0..4).all(|w| !on_path(w) || interpretable(w));
            let query: Vec<(GroundAtom, bool)> =
                literals.iter().map(|(x, v)| (atom(*x), *v)).collect();
            let scope_atoms: Vec<GroundAtom> = scope.iter().map(|x| atom(*x)).collect();
            match e
                .plan_total(
                    &path,
                    &scope_atoms,
                    &query,
                    PlanHypothesis::Omitted,
                    &Default::default(),
                )
                .unwrap()
            {
                Search::None => {
                    assert!(expected, "case {case}: {text} {literals:?} {outcome:?}");
                    total += 1;
                }
                Search::Exists(w) => {
                    let bit = |x: usize| usize::from(w.present.contains(&atom(x)));
                    let w = bit(0) | bit(1) << 1;
                    assert!(
                        on_path(w) && !interpretable(w),
                        "case {case}: {text} {literals:?} {outcome:?} at {w}"
                    );
                    counterexamples += 1;
                }
                other => panic!("{other:?}"),
            }
        }
    }
    assert!(
        total > 100 && counterexamples > 100,
        "{total} total, {counterexamples} counterexamples"
    );
}

#[test]
fn a_free_input_can_be_the_hypothesis() {
    let p = loaded(
        "input h(); relation eq(); eq() :- h();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    assert_eq!(validate_all(&p, &plan), 2);
    for h in [false, true] {
        let run = plan
            .execute(
                &BTreeMap::from([(key(&p, "h", &[]), h)]),
                Order::Semantic,
                1 << 20,
            )
            .unwrap();
        let expected = if h {
            Outcome::Accepted
        } else {
            Outcome::Rejected
        };
        assert_eq!(run.outcome, expected);
        assert_eq!(run.values[&key(&p, "eq", &[])], h);
    }
}

#[test]
fn the_node_budget_covers_every_step_of_the_tree() {
    let p = loaded(
        "relation fact(); fact();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let budget = |max_nodes| {
        build(
            &p,
            &Options {
                branch_complete_arms: false,
                max_nodes,
                ..Default::default()
            },
        )
    };
    assert!(matches!(budget(0), Build::Inconclusive(_)));
    assert!(matches!(budget(1), Build::Ready(_)));
    // The cycle control: a join with its arm steps, and the steps after it.
    let p = loaded(CYCLE);
    let plan = ready(
        &p,
        &Options {
            branch_complete_arms: false,
            ..Default::default()
        },
    );
    let size = steps_of(plan.root()).len();
    for (max_nodes, fits) in [(size - 1, false), (size, true)] {
        let options = Options {
            branch_complete_arms: false,
            max_nodes,
            ..Default::default()
        };
        assert_eq!(
            matches!(build(&p, &options), Build::Ready(_)),
            fits,
            "{max_nodes}"
        );
    }
}

#[test]
fn an_ordinary_proof_settles_on_its_own_cone() {
    // c is total and forced true on its own cone. H's cone has no
    // interpretation when x is false: with H's equations in scope, c's
    // totality failed there. The local proof settles c; the no-meaning input
    // still blocks export.
    let p = loaded(
        "input x();
         relation bad(); bad() :- !x(), !bad();
         relation h(); h() :- x(), !bad();
         relation c(); c() :- c(); c() :- !c();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let c = ground(&p, "c", &[]);
    let total = |hypothesis| {
        e.plan_total(
            &PlanPath::default(),
            std::slice::from_ref(&c),
            &[(c.clone(), true)],
            hypothesis,
            &Default::default(),
        )
        .unwrap()
    };
    assert!(matches!(total(PlanHypothesis::Omitted), Search::None));
    assert!(matches!(
        total(PlanHypothesis::Unconstrained),
        Search::Exists(_)
    ));
    let options = Options {
        classification_probe: Some(0),
        ..Default::default()
    };
    let bad = key(&p, "bad", &[]);
    let x = ground(&p, "x", &[]);
    // Trusted, bad's vacuous value is installed and export is still
    // blocked; with validation the build stops on bad's broken promise at
    // x = false.
    let Build::Problems(problems) = build(&p, &options) else {
        panic!("classification no-meaning must block export")
    };
    let validated = Options {
        validate_lowering: true,
        ..options
    };
    let Build::Problems(checked) = build(&p, &validated) else {
        panic!("validation stops on bad's broken promise")
    };
    assert!(
        matches!(checked.as_slice(), [Problem::LoweringViolation { promise: "ordinary totality", literals, observation, .. }]
            if literals.iter().any(|(k, _)| *k == bad) && observation.absent.contains(&x)),
        "{checked:#?}"
    );
    let ck = key(&p, "c", &[]);
    assert!(
        !problems
            .iter()
            .any(|p| matches!(p, Problem::Blocked { unsettled, .. }
            if unsettled.iter().any(|(facts, _)| facts.contains(&ck)))),
        "{problems:#?}"
    );
}

#[test]
fn an_ordinary_proof_keeps_the_cone_of_h_it_depends_on() {
    // d reads H, so its cone holds bad: without x there is no
    // interpretation, so on every interpreted run d is true.
    let p = loaded(
        "input x();
         relation bad(); bad() :- !x(), !bad();
         relation h(); h() :- x(), !bad();
         relation d(); d() :- h();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let d = ground(&p, "d", &[]);
    let forced = e
        .plan_forced(
            &PlanPath::default(),
            &[],
            &[],
            PlanHypothesis::Omitted,
            std::slice::from_ref(&d),
        )
        .unwrap();
    assert!(
        matches!(&forced, PathForced::Forced(f) if f == &[(d.clone(), true)]),
        "{forced:?}"
    );
}

#[test]
fn check_2_keeps_the_equations_of_h() {
    // Under H, a is true (h needs k and a). With k false and a true, odd has
    // no interpretation: an equation found only in H's cone refuses the
    // choice, although a's own cone is total.
    let p = loaded(
        "input k();
         relation a(); a() :- a();
         relation odd(); odd() :- !k(), a(), !odd();
         relation h(); h() :- k(), a(); h() :- odd();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let a = ground(&p, "a", &[]);
    let total = |hypothesis| {
        e.plan_total(
            &PlanPath::default(),
            std::slice::from_ref(&a),
            &[(a.clone(), true)],
            hypothesis,
            &Default::default(),
        )
        .unwrap()
    };
    assert!(matches!(total(PlanHypothesis::Omitted), Search::None));
    assert!(matches!(
        total(PlanHypothesis::Unconstrained),
        Search::Exists(_)
    ));
    let options = Options {
        validate_lowering: true,
        hypothesis_settles: Some(BTreeSet::from([key(&p, "a", &[]).relation])),
        ..Default::default()
    };
    // Validation stops on the counterexample k = false.
    let ak = key(&p, "a", &[]);
    let Build::Problems(problems) = build(&p, &options) else {
        panic!("validation stops")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "check 2", literals, observation, .. }]
            if *literals == [(ak.clone(), true)] && observation.absent.contains(&ground(&p, "k", &[]))),
        "{problems:#?}"
    );
}

#[test]
fn trusted_and_validated_funding_lowerings_agree() {
    // The escape rule keeps the promise: both modes plan, agree on every
    // verdict, and on 200/7 the expectation, once chosen, lasts into the
    // rejecting trace. Only the validated plan proves check 2.
    let p = loaded(WORKSPACE);
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    let expected_f = key(&p, "expected", &["f", "processing"]);
    let value = |e: &str, v: &str| ground(&p, "message_value", &[e, v]);
    let mut verdicts = vec![];
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            ..expectations(&p)
        };
        let plan = ready(&p, &options);
        let promised: Vec<bool> = steps_of(plan.root())
            .iter()
            .filter_map(|s| match s {
                Step::Settle {
                    fact,
                    hypothesis: true,
                    promised,
                    ..
                } if *fact == expected_f => Some(*promised),
                _ => None,
            })
            .collect();
        assert!(!promised.is_empty(), "{}", outline(plan.root()));
        assert!(promised.iter().all(|p| *p != validate_lowering));
        let mut by_world = vec![];
        for w in permitted(&e) {
            let (verdict, run) = validate(&e, &program, &plan, &w)
                .unwrap_or_else(|m| panic!("{m} on {w:?}\n{}", outline(plan.root())));
            let kind_200 = w[&value("kind", "kind_200")];
            if kind_200 && w[&value("f", "ten")] && !w[&value("f", "seven")] {
                assert_eq!(verdict, Verdict::Accepted, "200/10 {w:?}");
            }
            if kind_200 && w[&value("f", "seven")] {
                assert_eq!(verdict, Verdict::Rejected, "200/7 {w:?}");
                assert_eq!(run.values.get(&expected_f), Some(&true), "200/7 {w:?}");
            }
            by_world.push(verdict);
        }
        verdicts.push(by_world);
    }
    assert_eq!(verdicts[0], verdicts[1]);
}

#[test]
fn a_valid_lowering_plans_the_same_in_both_modes() {
    // a is forced true on its own cone and total: trusted and validated
    // planning agree, and the strict replay accepts both in both orders.
    let p = loaded(
        "input x(); relation h(); h() :- a(), x(); relation a(); a() :- a(); a() :- !a();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let a = key(&p, "a", &[]);
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            ..Options::default()
        };
        let plan = ready(&p, &options);
        assert_eq!(validate_all(&p, &plan), 2);
        assert!(
            steps_of(plan.root()).iter().any(|s| matches!(s,
                Step::Settle { fact, value: true, hypothesis: false, promised, .. }
                    if *fact == a && *promised != validate_lowering)),
            "{}",
            outline(plan.root())
        );
    }
}

#[test]
fn an_empty_model_family_installs_nothing() {
    // b = ¬b has no interpretation on any input: forcing finds an empty
    // family, which is no constant even when totality is trusted.
    let p = loaded(
        "relation h(); h(); relation b(); b() :- !b();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    // b stays open, so the path blocks; its processing diagnosis then finds
    // the accepted input without a whole-program model.
    let Build::Problems(problems) = build(&p, &Options::default()) else {
        panic!("b stays open")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::ProcessingNoMeaning { path, .. }] if path.is_empty()),
        "{problems:#?}"
    );
}

/// h = i ∧ (a = gj) ∧ (b = gk), expanded into its four conjunctions; `A`
/// is a's equation.
fn joined_choices(a_rules: &str) -> String {
    format!(
        "input i(); input j(); input k();
         relation gj(); gj() :- j(); relation gk(); gk() :- k();
         relation a(); {a_rules}
         relation b(); b() :- b();
         relation h();
         h() :- i(), a(), gj(), b(), gk();
         h() :- i(), a(), gj(), !b(), !gk();
         h() :- i(), !a(), !gj(), b(), gk();
         h() :- i(), !a(), !gj(), !b(), !gk();
         verification v {{ semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }}"
    )
}
fn designating_a_and_b(p: &LoadedProgram, validate_lowering: bool) -> Options {
    Options {
        validate_lowering,
        hypothesis_settles: Some(BTreeSet::from([
            key(p, "a", &[]).relation,
            key(p, "b", &[]).relation,
        ])),
        ..Options::default()
    }
}

#[test]
fn a_choice_joined_on_one_arm_constrains_later_checks() {
    // b is upstream of a, so the first join installs b = k. On the later
    // gj = false arm check 1 gives a = false; at i = j = false, k = true the
    // carried b = true makes a's body b ∧ ¬i true. A false choice with a
    // true body breaks `B ⇒ d`, which the relaxation keeps, so validation
    // stops there.
    let p = loaded(&joined_choices("a() :- a(); a() :- b(), !i();"));
    let Build::Problems(problems) = build(&p, &designating_a_and_b(&p, true)) else {
        panic!("validation stops on a")
    };
    let (a, b) = (key(&p, "a", &[]), key(&p, "b", &[]));
    let (i, j, k) = (
        ground(&p, "i", &[]),
        ground(&p, "j", &[]),
        ground(&p, "k", &[]),
    );
    assert!(
        matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "check 2", choices, literals, observation, .. }]
            if *literals == [(a.clone(), false)]
                && choices.contains(&(b.clone(), true))
                && observation.absent.contains(&i)
                && observation.absent.contains(&j)
                && observation.present.contains(&k)),
        "{problems:#?}"
    );
}

#[test]
fn compatible_joined_choices_plan_and_replay_in_both_orders() {
    // With a = a any carried choice is compatible: validation passes, and
    // the plan replays in both orders on every assignment.
    let p = loaded(&joined_choices("a() :- a();"));
    for validate_lowering in [true, false] {
        let plan = ready(&p, &designating_a_and_b(&p, validate_lowering));
        assert_eq!(validate_all(&p, &plan), 8);
    }
}

#[test]
fn a_totality_cover_keeps_a_carried_choice_on_its_side_of_the_guard() {
    // The carried choice a = true holds where gj has the guard value. With
    // b = true, a = a ∧ ¬b has no interpretation there, so a run on the
    // active side is a counterexample, while the other side has a model. A
    // cover found on the inactive side must not count for the active one.
    let p = loaded(
        "input j(); relation gj(); gj() :- j(); relation guard(); guard() :- gj();
         relation a(); a() :- a(), !b(); relation b(); b() :- b();
         relation h(); h() :- b();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let engine = prepared(&p);
    let (a, b) = (ground(&p, "a", &[]), ground(&p, "b", &[]));
    let (j, gj) = (ground(&p, "j", &[]), ground(&p, "gj", &[]));
    let guard = ground(&p, "guard", &[]);
    for active in [false, true] {
        let mut path = PlanPath {
            computed: vec![
                (
                    gj.clone(),
                    PathFormula {
                        nodes: vec![PathTerm::Read(j.clone())],
                        root: 0,
                    },
                ),
                (
                    guard.clone(),
                    PathFormula {
                        nodes: vec![
                            PathTerm::Constant(true),
                            PathTerm::Constant(false),
                            PathTerm::If {
                                atom: gj.clone(),
                                when_true: 0,
                                when_false: 1,
                            },
                        ],
                        root: 2,
                    },
                ),
            ],
            guarded: vec![(a.clone(), true, guard.clone(), active)],
            ..Default::default()
        };
        let total = |path: &PlanPath, hypothesis| {
            engine
                .plan_total(
                    path,
                    std::slice::from_ref(&b),
                    &[(b.clone(), true)],
                    hypothesis,
                    &Default::default(),
                )
                .unwrap()
        };
        for hypothesis in [PlanHypothesis::Omitted, PlanHypothesis::Unconstrained] {
            path.inputs.insert(j.clone(), !active);
            assert!(matches!(total(&path, hypothesis), Search::None));
            path.inputs.insert(j.clone(), active);
            assert!(matches!(total(&path, hypothesis), Search::Exists(_)));
            path.inputs.clear();
            let unrestricted = total(&path, hypothesis);
            let Search::Exists(w) = unrestricted else {
                panic!("active={active}, {hypothesis:?}, unrestricted returned {unrestricted:?}");
            };
            assert!(if active {
                w.present.contains(&j)
            } else {
                w.absent.contains(&j)
            });
        }
    }
}

/// Compared and total equations from a build's trace-check events.
fn trace_counts(events: &[denotate_plan::completion::Event]) -> Vec<(usize, usize)> {
    events
        .iter()
        .filter_map(|e| {
            let w = e.what.strip_prefix("trace check at ")?;
            let w = &w[w.find("]: ")? + 3..];
            let mut n = w
                .split(|c: char| !c.is_ascii_digit())
                .filter(|t| !t.is_empty());
            Some((n.next()?.parse().ok()?, n.next()?.parse().ok()?))
        })
        .collect()
}
fn built_with_events(
    p: &LoadedProgram,
    options: &Options,
) -> (Build, Vec<denotate_plan::completion::Event>) {
    denotate_plan::completion::Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &denotate_check::Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build_with_events(options)
    .unwrap()
}

#[test]
fn the_reduced_trace_check_agrees_with_the_full_one() {
    let v = "verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }";
    let pure = format!("input x(); relation r(); r() :- x(); relation h(); h() :- r(); {v}");
    let proved = format!(
        "relation h(); h() :- h(); h() :- !h(); input x(); relation r(); r() :- h(), x(); {v}"
    );
    let enabled = format!(
        "input enabled(); relation expected(); expected() :- enabled(), expected(); relation h(); h() :- expected(); {v}"
    );
    let never = format!(
        "input x(); relation k(); k() :- x(), !x(); relation p(); relation q(); p() :- k(), !q(); q() :- !k(), !p();
         relation h(); h() :- p(); h() :- q(); {v}"
    );
    let cases: Vec<(&str, String, Options)> = vec![
        ("pure rule computation", pure, Options::default()),
        ("H proved", proved, Options::default()),
        ("trusted choice", enabled.clone(), Options::default()),
        (
            "one-sided fix",
            never,
            Options {
                sweep_questions: Some(1),
                ..Options::default()
            },
        ),
        (
            "join with choices on its arms",
            joined_choices("a() :- a();"),
            Options::default(),
        ),
    ];
    for (name, text, options) in cases {
        let p = loaded(&text);
        let settles = |p: &LoadedProgram| match name {
            "trusted choice" => Some(BTreeSet::from([key(p, "expected", &[]).relation])),
            "join with choices on its arms" => Some(BTreeSet::from([
                key(p, "a", &[]).relation,
                key(p, "b", &[]).relation,
            ])),
            _ => None,
        };
        let mut outcomes = vec![];
        let mut counts = vec![];
        for full_trace in [false, true] {
            let options = Options {
                full_trace,
                hypothesis_settles: settles(&p),
                ..options.clone()
            };
            let (build, events) = built_with_events(&p, &options);
            counts.push(trace_counts(&events));
            outcomes.push(match build {
                Build::Ready(plan) => {
                    // No mismatch on any accepted run: the strict replay
                    // compares every equation on every permitted input.
                    validate_all(&p, &plan);
                    "ready".to_string()
                }
                Build::Problems(problems) => {
                    for q in &problems {
                        // A returned witness breaks an equation on replay.
                        if let Problem::TraceViolation { facts, .. } = q {
                            assert!(!facts.is_empty(), "{name}: {problems:#?}");
                        }
                    }
                    format!(
                        "{:?}",
                        problems
                            .iter()
                            .map(std::mem::discriminant)
                            .collect::<Vec<_>>()
                    )
                }
                other => format!("{other:?}"),
            });
        }
        assert_eq!(outcomes[0], outcomes[1], "{name}");
        // The reduced check compares no more equations than the full one.
        for (reduced, full) in counts[0].iter().zip(&counts[1]) {
            assert!(
                reduced.0 <= full.0 && reduced.1 == full.1,
                "{name}: {counts:?}"
            );
        }
        if name == "pure rule computation" {
            assert_eq!(counts[0], vec![(0, 2)], "{name}");
        }
    }
}

#[test]
fn reduced_trace_preserves_each_accepted_mismatch_on_a_mixed_leaf() {
    let p = loaded(
        "input side(); input tag(); input raw();
         relation g(); g() :- side(); relation available(); available() :- raw();
         relation expected(); expected() :- available(), expected();
         relation h(); h() :- tag(), expected(); relation output(); output() :- h();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let atom = |name| ground(&p, name, &[]);
    let single = |term| PathFormula {
        nodes: vec![term],
        root: 0,
    };
    // A trusted choice sets expected to true. Its original equation reads
    // available, which must be encoded even in the reduced check. The
    // downstream output, computed from its rules, can be omitted.
    let reduced = PlanPath {
        computed: vec![
            (atom("g"), single(PathTerm::Read(atom("side")))),
            (atom("available"), single(PathTerm::Read(atom("raw")))),
            (atom("expected"), single(PathTerm::Constant(true))),
            (
                atom("h"),
                PathFormula {
                    nodes: vec![
                        PathTerm::Read(atom("tag")),
                        PathTerm::Read(atom("expected")),
                        PathTerm::And(vec![0, 1]),
                    ],
                    root: 2,
                },
            ),
        ],
        outcomes: vec![(atom("g"), true)],
        ..Default::default()
    };
    let mut full = reduced.clone();
    full.computed
        .push((atom("output"), single(PathTerm::Read(atom("h")))));
    let worlds = permitted(&e);
    assert_eq!(worlds.len(), 8);
    for inputs in worlds {
        let mut reduced = reduced.clone();
        reduced.inputs = inputs.clone();
        full.inputs = inputs.clone();
        for accepted in [false, true] {
            let mismatch = inputs[&atom("side")]
                && !inputs[&atom("raw")]
                && (!accepted || inputs[&atom("tag")]);
            for answer in [
                e.plan_violation(&full, accepted).unwrap(),
                e.plan_violation_of(&reduced, accepted, &[atom("expected")])
                    .unwrap(),
            ] {
                match answer {
                    Search::Exists(w) => {
                        assert!(mismatch, "{inputs:?}, accepted={accepted}");
                        for (a, value) in &inputs {
                            assert_eq!(w.present.contains(a), *value);
                        }
                    }
                    Search::None => assert!(!mismatch, "{inputs:?}, accepted={accepted}"),
                    other => panic!("undecided trace check: {other:?}"),
                }
            }
        }
    }
}

/// gc breaks the cycle p/q on both arms; gf settles ten readers of the open
/// self-loop r on each arm, none of them cyclic.
fn cycle_or_fan_out(with_cycle: bool) -> String {
    let mut text =
        String::from("input x(); input y(); relation gf(); gf() :- y(); relation r(); r() :- r();");
    for i in 0..10 {
        text.push_str(&format!(
            " relation e{i}(); e{i}() :- gf(), r(); relation f{i}(); f{i}() :- !gf(), r();"
        ));
    }
    if with_cycle {
        text.push_str(
            " relation gc(); gc() :- x(); relation p(); relation q(); p() :- gc(), !q(); q() :- !gc(), !p();",
        );
    }
    text.push_str(
        " relation h(); h() :- r(); verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    text
}

#[test]
fn splits_are_ranked_by_the_cycle_facts_they_settle() {
    // gf settles twenty facts, gc four; gc settles cycle facts on both arms
    // and comes first.
    let p = loaded(&cycle_or_fan_out(true));
    let (_, events) = built_with_events(&p, &Options::default());
    let split = events
        .iter()
        .find(|e| e.what.starts_with("split on"))
        .unwrap_or_else(|| panic!("{events:?}"));
    assert!(split.what.starts_with("split on gc at []"), "{split:?}");
    assert!(split.what.contains("frontier gain 2 / 2"), "{split:?}");
    // With only r's self-loop on the frontier, gf is read downstream of it:
    // on the downstream turn the all-fact score chooses.
    let p = loaded(&cycle_or_fan_out(false));
    let (_, events) = built_with_events(&p, &Options::default());
    let split = events
        .iter()
        .find(|e| e.what.starts_with("split on"))
        .unwrap_or_else(|| panic!("{events:?}"));
    assert!(split.what.starts_with("split on gf at []"), "{split:?}");
    assert!(split.what.contains("frontier gain 0 / 0"), "{split:?}");
}

#[test]
fn a_fixed_outcome_can_change_discovery_on_the_same_permitted_inputs() {
    // b = b varies in its own scope. z = !z && !b can only be false,
    // so the plan computes g = false on both inputs. This fix alone
    // settles neither b nor p by rules. With g's cone, b is forced true
    // by z's equation, and the rule for p is then false.
    let p = loaded(
        "input i(); relation b(); b() :- b(); relation z(); z() :- !z(), !b();
         relation g(); g() :- z(); g() :- i(), !i();
         relation p(); p() :- !g(), p(), !b();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let defaults = Options::default();
    for (max_split_depth, max_splits) in [
        (defaults.max_split_depth, defaults.max_splits),
        (0, defaults.max_splits),
        (defaults.max_split_depth, Some(0)),
    ] {
        let options = Options {
            sweep_questions: Some(1),
            max_split_depth,
            max_splits,
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:#?}")
        };
        assert!(
            batches(&events)
                .iter()
                .any(|w| w.contains(" at [] ") && w.contains("g = false")),
            "{events:?}"
        );
        assert_eq!(plan.splits(), 0);
        assert_eq!(validate_all(&p, &plan), 2);
    }
}

#[test]
fn offered_discovery_models_count_only_as_models_of_the_question() {
    // t = x and y. At the root t varies; with x false it is agreed false,
    // though a root model with x and y true shows t true.
    let p = loaded(
        "input x(); input y(); input z();
         relation t(); t() :- x(), y(); relation u(); u() :- z(); relation g(); g() :- x();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let engine = prepared(&p);
    let targets: Vec<GroundAtom> = ["t", "u"].iter().map(|n| ground(&p, n, &[])).collect();
    let discover_with = |path: &PlanPath, offered: &[DiscoveryModel], directed| {
        let d = engine
            .plan_discovery_reusing_with_phase(
                path,
                &targets,
                &[],
                PlanHypothesis::Omitted,
                &targets,
                1,
                None,
                offered,
                directed,
            )
            .unwrap();
        assert!(d.cutoff.is_none() && d.unanswered.is_empty(), "{d:?}");
        d
    };
    let discover =
        |path: &PlanPath, offered: &[DiscoveryModel]| discover_with(path, offered, false);
    let answer = |d: &Discovery| {
        (
            d.varies.iter().cloned().collect::<BTreeSet<_>>(),
            d.agreed.iter().cloned().collect::<BTreeSet<_>>(),
        )
    };
    let root = PlanPath::default();
    let first = discover(&root, &[]);
    assert_eq!(first.varies.len(), 2);
    // The same question again: the offers answer it with no new round.
    let again = discover(&root, &first.models);
    assert_eq!(answer(&again), answer(&first));
    assert_eq!(again.rounds, 0, "{again:?}");
    assert!(again.reused > 0);
    // With x false, root models where t holds are not models: replayed,
    // refused, and t stays agreed.
    let off = PlanPath {
        inputs: BTreeMap::from([(ground(&p, "x", &[]), false)]),
        ..Default::default()
    };
    let fresh = discover(&off, &[]);
    let offered = discover(&off, &first.models);
    assert_eq!(answer(&offered), answer(&fresh));
    assert_eq!(
        offered.agreed,
        vec![(targets[0].clone(), false)],
        "{offered:?}"
    );
    assert!(offered.replayed > offered.reused, "{offered:?}");

    // A joined choice uses a computed guard rather than an input pin.
    // When x holds the interpretation must make t false. When x is false
    // t's own definition already makes it false.
    let guard = ground(&p, "g", &[]);
    let joined = PlanPath {
        computed: vec![(
            guard.clone(),
            PathFormula {
                nodes: vec![PathTerm::Read(ground(&p, "x", &[]))],
                root: 0,
            },
        )],
        guarded: vec![(targets[0].clone(), false, guard, true)],
        ..Default::default()
    };
    let joined_answer = discover(&joined, &first.models);
    assert_eq!(answer(&joined_answer), answer(&discover(&joined, &[])));
    assert_eq!(joined_answer.agreed, vec![(targets[0].clone(), false)]);

    // The smaller question dropped t's equation. Its projections cannot
    // supply the read atoms of the larger question.
    let smaller = engine
        .plan_discovery(
            &root,
            &targets[1..],
            &[],
            PlanHypothesis::Omitted,
            &targets[1..],
            1,
        )
        .unwrap();
    let wider = discover(&root, &smaller.models);
    assert_eq!(wider.replayed, 0);
    assert_eq!(answer(&wider), answer(&first));

    // Repeated copies of the reference cannot witness variation. Screening
    // them still consumes the question's work allowance.
    let limited = engine.with_work_pool(3000);
    let repeated = vec![first.models[0].clone(); 4096];
    let limited_discovery = |offers: &[DiscoveryModel]| {
        limited
            .with_fresh_work_pool()
            .plan_discovery_reusing(
                &root,
                &targets,
                &[],
                PlanHypothesis::Omitted,
                &targets,
                1,
                None,
                offers,
            )
            .unwrap()
    };
    assert_eq!(answer(&limited_discovery(&repeated[..1])), answer(&first));
    let cut = limited_discovery(&repeated);
    assert!(cut.cutoff.is_some() && !cut.empty, "{cut:?}");
    assert!(cut.varies.is_empty() && cut.agreed.is_empty());
    assert_eq!(cut.unanswered, targets);

    // Directed phases change which models are found, never the answer.
    for path in [&root, &off, &joined] {
        assert_eq!(
            answer(&discover_with(path, &[], true)),
            answer(&discover(path, &[]))
        );
    }
}

#[test]
fn chunked_discovery_keeps_what_it_concluded() {
    // f is forced true (f = f ∨ ¬f), v and w follow free inputs.
    let p = loaded(
        "input x(); input y();
         relation f(); f() :- f(); f() :- !f();
         relation v(); v() :- x(); relation w(); w() :- y();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let engine = prepared(&p);
    let targets: Vec<GroundAtom> = ["f", "v", "w"].iter().map(|n| ground(&p, n, &[])).collect();
    let path = PlanPath::default();
    let discover = |e: &denotate_check::completion_query::Engine, width| {
        e.plan_discovery(
            &path,
            &targets,
            &[],
            PlanHypothesis::Omitted,
            &targets,
            width,
        )
        .unwrap()
    };
    // Completed: any width agrees with unchunked forcing.
    let PathForced::Forced(forced) = engine
        .plan_forced(&path, &targets, &[], PlanHypothesis::Omitted, &targets)
        .unwrap()
    else {
        panic!("forcing")
    };
    for width in [1, 2, 2000] {
        let d = discover(&engine, width);
        assert!(
            d.cutoff.is_none() && d.unanswered.is_empty() && !d.empty,
            "{d:?}"
        );
        let agreed: BTreeSet<_> = d.agreed.iter().cloned().collect();
        assert_eq!(agreed, forced.iter().cloned().collect(), "{width}");
        let varies: BTreeSet<_> = d.varies.iter().cloned().collect();
        assert_eq!(
            varies,
            BTreeSet::from([targets[1].clone(), targets[2].clone()])
        );
        assert!(d.widest <= width);
    }
    let far = std::time::Instant::now() + std::time::Duration::from_secs(60);
    // Cut before the first model: nothing is concluded.
    let d = discover(&engine.planning_probe(0, far), 1);
    assert!(
        d.cutoff.is_some() && d.varies.is_empty() && d.agreed.is_empty(),
        "{d:?}"
    );
    assert_eq!(d.unanswered.len(), 3, "{d:?}");
    let expired = engine.planning_probe(usize::MAX, std::time::Instant::now());
    let d = discover(&expired, 1);
    assert_eq!(d.cutoff.map(|c| c.resource), Some("deadline"));
    assert_eq!(d.unanswered, targets);
    // Cut after partial progress: the UNSAT chunk {f} is agreed, a later
    // chunk's differing model shows variation, and the rest is unanswered.
    let d = discover(&engine.planning_probe(3, far), 1);
    assert!(d.cutoff.is_some(), "{d:?}");
    assert_eq!(d.agreed, vec![(targets[0].clone(), true)], "{d:?}");
    assert!(d.varies.contains(&targets[1]), "{d:?}");
    let concluded: BTreeSet<_> = d.varies.iter().chain(&d.unanswered).cloned().collect();
    assert_eq!(
        concluded,
        BTreeSet::from([targets[1].clone(), targets[2].clone()]),
        "{d:?}"
    );
}

/// Ten downstream facts, declared first, each read through its own computed
/// premise; the frontier is the gated cycle p/q and the independent
/// self-loop r.
fn knot_behind_downstream_premises() -> String {
    let mut text = String::from("input x(); input y();");
    for i in 0..10 {
        text.push_str(&format!(
            " relation gd{i}(); gd{i}() :- y(); relation d{i}(); d{i}() :- gd{i}(), p();"
        ));
    }
    text.push_str(
        " relation gk(); gk() :- x(); relation p(); relation q(); p() :- gk(), !q(); q() :- !gk(), !p();
         relation gr(); gr() :- y(); relation r(); r() :- r(), gr();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    text
}

#[test]
fn frontier_premises_come_first_in_the_shortlist() {
    // A cap of three would be filled by downstream premises in fact order;
    // the frontier's premises (gk for the cycle, gr for the self-loop) come
    // first, and the downstream premises wait for a downstream turn.
    let p = loaded(&knot_behind_downstream_premises());
    for cap in [1, 3] {
        let options = Options {
            max_split_candidates: cap,
            ..Options::default()
        };
        let (_, events) = built_with_events(&p, &options);
        let split = events
            .iter()
            .find(|e| e.what.starts_with("split on"))
            .unwrap_or_else(|| panic!("{events:?}"));
        assert!(
            split.what.starts_with("split on gk at []")
                || split.what.starts_with("split on gr at []"),
            "{split:?}"
        );
        assert!(
            split.what.contains(&format!(
                "shortlist {} frontier premises of 2 eligible",
                cap.min(2)
            )),
            "{split:?}"
        );
    }
}

#[test]
fn downstream_facts_wait_for_the_cut_and_settle_by_evaluation() {
    // d reads the cycle p/q; while the frontier is open, discovery covers
    // only p and q, and after the split on g, d is computed by its rule.
    let p = loaded(
        "input x(); input y();
         relation g(); g() :- x(); relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p();
         relation d(); d() :- p(), y();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let (build, events) = built_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(validate_all(&p, &plan), 4);
    assert!(
        events.iter().any(|e| e
            .what
            .starts_with("discovery at [] over the frontier: 2 open facts")),
        "{events:?}"
    );
    assert!(
        !events.iter().any(|e| e.what.starts_with("downstream turn")),
        "{events:?}"
    );
}

#[test]
fn a_deferred_proof_gets_its_turn_before_the_path_blocks() {
    // The self-loop r cannot be cut. e = r ∧ ¬r reads it, so its proof
    // (e = false) is deferred; before the path blocks it gets its turn, and
    // the block names r alone.
    let p = loaded(
        "relation r(); r() :- r(); relation e(); e() :- r(), !r();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let (build, events) = built_with_events(&p, &Options::default());
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("downstream turn at []: 1 deferred")),
        "{events:?}"
    );
    let Build::Problems(problems) = build else {
        panic!("r stays open")
    };
    let (r, e) = (key(&p, "r", &[]), key(&p, "e", &[]));
    assert!(
        matches!(problems.as_slice(), [Problem::Blocked { facts, .. }] if *facts == [r.clone()] && !facts.contains(&e)),
        "{problems:#?}"
    );
}

#[test]
fn a_paused_sweep_takes_the_shared_ranking() {
    // One question per sweep pauses at once: the rules-only split comes
    // from the same ranking as the ordinary path, so gc (cycle gain on both
    // arms) is taken before gf's fan-out.
    let p = loaded(&cycle_or_fan_out(true));
    let options = Options {
        sweep_questions: Some(1),
        ..Options::default()
    };
    let (_, events) = built_with_events(&p, &options);
    let split = events
        .iter()
        .find(|e| e.what.starts_with("split on"))
        .unwrap_or_else(|| panic!("{events:?}"));
    assert!(split.what.starts_with("split on gc at []"), "{split:?}");
}

/// Six targets t_i, at most one true (one grouped input), and a forced f.
const PICKS: &str = "
    sort S; const s0, s1, s2, s3, s4, s5: S;
    input pick(s: S) at_most_one(group_by: ());
    relation t0(); t0() :- pick(s0); relation t1(); t1() :- pick(s1);
    relation t2(); t2() :- pick(s2); relation t3(); t3() :- pick(s3);
    relation t4(); t4() :- pick(s4); relation t5(); t5() :- pick(s5);
    relation f(); f() :- f(); f() :- !f();
    verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn an_unproductive_discovery_yields_and_keeps_its_conclusions() {
    let p = loaded(PICKS);
    let engine = prepared(&p);
    let names =
        |ns: &[&str]| -> Vec<GroundAtom> { ns.iter().map(|n| ground(&p, n, &[])).collect() };
    let ts = names(&["t0", "t1", "t2", "t3", "t4", "t5"]);
    let discover = |targets: &[GroundAtom], width, patience| {
        engine
            .plan_discovery_with_patience(
                &PlanPath::default(),
                targets,
                &[],
                PlanHypothesis::Omitted,
                targets,
                width,
                patience,
            )
            .unwrap()
    };
    // Before any agreement: each differing model shows at most two targets
    // vary, so two rounds without a confirmed chunk yield with a full chunk
    // standing. Variation is kept, the rest is unanswered, no cutoff.
    let d = discover(&ts, 1, Some(2));
    assert!(
        d.yielded && d.cutoff.is_none() && d.agreed.is_empty(),
        "{d:?}"
    );
    assert_eq!(d.rounds, 2, "{d:?}");
    assert!(!d.varies.is_empty() && !d.unanswered.is_empty(), "{d:?}");
    assert_eq!(d.varies.len() + d.unanswered.len(), 6, "{d:?}");
    assert_eq!(d.longest_gap, 2, "{d:?}");
    // A confirmed chunk resets the count: t0 varies, f is agreed, then two
    // more rounds without a confirmation yield.
    let mut order = vec![ts[0].clone(), ground(&p, "f", &[])];
    order.extend(ts[1..].iter().cloned());
    let d = discover(&order, 1, Some(2));
    assert!(d.yielded, "{d:?}");
    assert_eq!(d.agreed, vec![(ground(&p, "f", &[]), true)], "{d:?}");
    assert_eq!(d.rounds, 4, "{d:?}");
    // Below one full chunk the question finishes instead of yielding.
    let d = discover(&ts[..3], 4, Some(1));
    assert!(
        !d.yielded && d.unanswered.is_empty() && d.cutoff.is_none(),
        "{d:?}"
    );
    // Without patience it never yields.
    let d = discover(&ts, 1, None);
    assert!(!d.yielded && d.unanswered.is_empty(), "{d:?}");
    assert_eq!(d.varies.len(), 6, "{d:?}");
}

fn warnings(p: &LoadedProgram) -> Vec<denotate_plan::completion::Warning> {
    denotate_plan::completion::Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &denotate_check::Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build_with_diagnostics(&Options::default())
    .unwrap()
    .2
}

#[test]
fn an_input_only_cycle_is_flagged_and_still_planned() {
    use denotate_plan::completion::Warning;
    let v = "verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }";
    // A latch reading its guards and seed raw: no derived fact outside the
    // cycle is available as a split premise. At most one guard, as in the generator:
    // both guards without the seed leave the odd loop without a meaning.
    let guards = "sort S; const l, r: S; input g(s: S) at_most_one(group_by: ()); input sx();";
    let raw = format!(
        "{guards} relation lx(); relation lz(); lx() :- g(l), !lz(); lx() :- sx(); lz() :- lx(), g(r); {v}"
    );
    let p = loaded(&raw);
    let found = warnings(&p);
    assert!(
        matches!(found.as_slice(), [Warning::InputOnlyCycle { facts: 2, rules, inputs, count: 3 }]
            if rules.len() == 3 && inputs.len() == 3),
        "{found:#?}"
    );
    // The warning does not gate the build: the plan is still attempted.
    let (_, events) = built_with_events(&p, &Options::default());
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("input-only cycle at root (facts=2,")),
        "{events:?}"
    );
    // Read through reading rules, the same latch has derived facts to split
    // on: no warning, and the plan is ready and replays.
    let wrapped = format!(
        "{guards} relation on(s: S); on(S) :- g(S); relation ox(); ox() :- sx();
         relation lx(); relation lz(); lx() :- on(l), !lz(); lx() :- ox(); lz() :- lx(), on(r); {v}"
    );
    let p = loaded(&wrapped);
    assert_eq!(warnings(&p), vec![]);
    let (build, events) = built_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(validate_all(&p, &plan), 6);
    // A gated read inside a cycle is a reading rule: its gate depends on a
    // derived fact outside the cycle.
    let gated = format!(
        "input raw(); input ok();
         relation readable(); readable() :- ok(); relation value(); relation accepted();
         value() :- raw(), accepted(); accepted() :- readable(), !value(); accepted() :- readable(), value(); {v}"
    );
    assert_eq!(warnings(&loaded(&gated)), vec![]);
    // A cycle fed by another open cycle may be cut once that one settles; a
    // cycle reading no input is not this warning's concern.
    let fed = format!(
        "input a(); input b();
         relation p(); relation q(); p() :- a(), !q(); q() :- !p();
         relation m(); relation n(); m() :- p(), b(), !n(); n() :- !m(); {v}"
    );
    let found = warnings(&loaded(&fed));
    assert!(
        matches!(
            found.as_slice(),
            [Warning::InputOnlyCycle {
                facts: 2,
                count: 1,
                ..
            }]
        ),
        "only the upstream cycle p/q: {found:#?}"
    );
    let r = format!("relation r(); r() :- r(); {v}");
    assert_eq!(warnings(&loaded(&r)), vec![]);
}

#[test]
fn requesting_root_warnings_preserves_a_ready_plan_at_its_work_limit() {
    let mut text = String::from("input x(); relation r(); r() :- r(); r() :- !r(); r() :- x();");
    for i in 0..5 {
        text.push_str(&format!(
            " relation g{i}(); g{i}() :- x(); relation a{i}(); relation b{i}();
              a{i}() :- g{i}(), !b{i}(); b{i}() :- !g{i}(), !a{i}();"
        ));
    }
    text.push_str(" verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }");
    let p = loaded(&text);
    let planner = |max_work| {
        denotate_plan::completion::Planner::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            p.corpus.verifications().next().unwrap().id,
            &denotate_check::Limits {
                max_work,
                ..Default::default()
            },
            Default::default(),
        )
        .unwrap()
    };
    let options = Options::default();
    // Find a tight allowance for this fixture without making a work count a golden.
    let (mut low, mut high) = (0, 16_384);
    while high - low > 1 {
        let mid = (high + low) / 2;
        if matches!(planner(mid).build(&options).unwrap(), Build::Ready(_)) {
            high = mid;
        } else {
            low = mid;
        }
    }
    let planner = planner(high);
    let Build::Ready(plain) = planner.build(&options).unwrap() else {
        panic!("expected ready")
    };
    let (build, events, warnings) = planner.build_with_diagnostics(&options).unwrap();
    let Build::Ready(reported) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(plain.to_json(), reported.to_json());
    if warnings.is_empty() {
        assert!(
            events
                .iter()
                .any(|e| e.what.starts_with("root cycle warning scan incomplete"))
        );
    }
}

/// The proof and check 1 targets named on the root path before the first
/// split (trial arms run on their own paths).
fn targets_before_split(events: &[denotate_plan::completion::Event]) -> Vec<String> {
    events
        .iter()
        .take_while(|e| !e.what.starts_with("split on"))
        .filter(|e| e.what.contains(" at [] over "))
        .filter_map(|e| e.what.split_once(" targets asked: "))
        .flat_map(|(_, names)| names.split(", ").map(str::to_owned))
        .collect()
}

#[test]
fn a_downstream_cycle_waits_for_the_upstream_one() {
    // p/q is cut by g. m reads p, and the cycle r/t reads m and is cut by gd,
    // a premise only the downstream cycle reads. While p/q is open, nothing
    // asks about r or t and gd is no split candidate; after the cut r/t is
    // the frontier and gd splits it.
    let p = loaded(
        "input x(); input y(); input z();
         relation g(); g() :- x(); relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p();
         relation m(); m() :- p(), y();
         relation gd(); gd() :- z(); relation r(); relation t();
         r() :- m(), gd(), !t(); t() :- m(), !gd(), !r();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let (build, events) = built_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(validate_all(&p, &plan), 8);
    let splits: Vec<&str> = events
        .iter()
        .filter(|e| e.what.starts_with("split on"))
        .map(|e| e.what.as_str())
        .collect();
    assert!(splits[0].starts_with("split on g at []"), "{events:?}");
    assert!(
        splits.iter().any(|s| s.starts_with("split on gd")),
        "{events:?}"
    );
    assert!(
        events.iter().any(|e| e
            .what
            .starts_with("discovery at [] over the frontier: 2 open facts")),
        "{events:?}"
    );
    let early = targets_before_split(&events);
    assert!(early.iter().all(|t| t == "p" || t == "q"), "{early:?}");
    assert!(
        !events.iter().any(|e| e.what.starts_with("downstream turn")),
        "{events:?}"
    );
}

#[test]
fn downstream_self_loops_wait_for_the_cycle_they_read() {
    // The shape of the readable escapes on the corpus: self-loops rd_i that
    // read a larger cycle p/q. Only p and q are asked before the cut; the
    // self-loops settle after it.
    let mut text = String::from(
        "input x(); relation g(); g() :- x(); relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p();",
    );
    for i in 0..3 {
        text.push_str(&format!(
            " relation rd{i}(); rd{i}() :- rd{i}(), !p(); rd{i}() :- !rd{i}(), !p();"
        ));
    }
    text.push_str(
        " verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let p = loaded(&text);
    let (build, events) = built_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(validate_all(&p, &plan), 2);
    assert!(
        events.iter().any(|e| e
            .what
            .starts_with("discovery at [] over the frontier: 2 open facts")),
        "{events:?}"
    );
    let early = targets_before_split(&events);
    assert!(early.iter().all(|t| t == "p" || t == "q"), "{early:?}");
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("split on g at []")),
        "{events:?}"
    );
}

#[test]
fn independent_cycles_share_the_frontier() {
    // Two gated cycles and a live self-loop read nothing open: all three are
    // on the frontier at once.
    let p = loaded(
        "input x(); input y(); input z();
         relation g(); g() :- x(); relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p();
         relation k(); k() :- y(); relation u(); relation v(); u() :- k(), !v(); v() :- !k(), !u();
         relation gr(); gr() :- z(); relation r(); r() :- r(), gr(); r() :- !r(), gr();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let (build, events) = built_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(validate_all(&p, &plan), 8);
    assert!(
        events.iter().any(|e| e
            .what
            .starts_with("discovery at [] over the frontier: 5 open facts")),
        "{events:?}"
    );
}

#[test]
fn the_most_read_frontier_premise_survives_the_cap() {
    // ga comes first in fact order and is tested twice in one rule; gb is
    // read by two rules. Each rule counts once, so with a cap of one gb is
    // shortlisted, on the ordinary and the paused path alike.
    let p = loaded(
        "input x(); input y();
         relation ga(); ga() :- y(); relation gb(); gb() :- x();
         relation p(); relation q();
         p() :- ga(), ga(), !q(); p() :- gb(), !q(); q() :- !gb(), !p();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    for sweep_questions in [Some(16), Some(1)] {
        let options = Options {
            max_split_candidates: 1,
            sweep_questions,
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let split = events
            .iter()
            .find(|e| e.what.starts_with("split on"))
            .unwrap_or_else(|| panic!("{events:?}"));
        assert!(split.what.starts_with("split on gb at []"), "{split:?}");
        assert!(
            split
                .what
                .contains("shortlist 1 frontier premises of 2 eligible"),
            "{split:?}"
        );
        if let Build::Ready(plan) = build {
            validate_all(&p, &plan);
        }
    }
}

const LESSON_12: &str =
    include_str!("../../../editors/den/examples/shipping-news/12-completion-schema/program.den");
const LESSON_12_ESCAPE: &str = "expected(F) :- supplies(_, F), expected(F), !recognized();";

/// Lesson 12, escape rule included, plus a weight field that customs
/// supplies and only a duty reader consumes.
fn lesson_with_weight() -> String {
    assert_eq!(LESSON_12.matches(LESSON_12_ESCAPE).count(), 1);
    let mut text = LESSON_12.to_owned();
    let verification = text.find("verification shipments").unwrap();
    text.insert_str(
        verification,
        "const weight: Field; const heavy, light: Value;
         candidate(weight, heavy); candidate(weight, light);
         supplies(bonded_cargo, weight);
         relation duty(value: Value); duty(V) :- element_value(weight, V);
         ",
    );
    text
}

#[test]
fn a_downstream_expectation_follows_its_rule() {
    // expected(seal) is self-read and chosen under H. expected(weight) only
    // reads the customs block; its escape rule is no cycle, so it is never
    // chosen. While H is open its escape is live and it waits: a broken seal
    // rejects before it is computed, and the duty reader never sees a weight.
    let p = loaded(&lesson_with_weight());
    let seal = key(&p, "expected", &["seal"]);
    let weight = key(&p, "expected", &["weight"]);
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            hypothesis_settles: Some(BTreeSet::from([seal.relation.clone()])),
            ..Default::default()
        };
        let plan = ready(&p, &options);
        assert!(
            !steps_of(plan.root()).iter().any(|s| matches!(s,
                Step::Settle { fact, .. } if *fact == weight)),
            "{}",
            outline(plan.root())
        );
        let e = prepared(&p);
        let program = Program::new(&p, &e);
        let carried =
            |w: &BTreeMap<GroundAtom, bool>, f: &str, v: &str| w[&ground(&p, "carried", &[f, v])];
        let (mut broken, mut weighed) = (0, 0);
        for w in permitted(&e) {
            let (verdict, run) = validate(&e, &program, &plan, &w)
                .unwrap_or_else(|m| panic!("{m} on {w:?}\n{}", outline(plan.root())));
            if carried(&w, "service", "bonded") && carried(&w, "seal", "broken") {
                broken += 1;
                assert_eq!(verdict, Verdict::Rejected);
                // The seal is inspected to reject.
                assert_eq!(run.values.get(&seal), Some(&true), "{w:?}");
                assert_eq!(
                    run.values
                        .get(&key(&p, "element_value", &["seal", "broken"])),
                    Some(&true)
                );
                assert_ne!(run.values.get(&weight), Some(&true), "{w:?}");
                for v in ["heavy", "light"] {
                    assert_ne!(run.values.get(&key(&p, "duty", &[v])), Some(&true), "{w:?}");
                }
            }
            if carried(&w, "service", "bonded")
                && carried(&w, "seal", "intact")
                && carried(&w, "weight", "heavy")
            {
                weighed += 1;
                assert_eq!(run.values.get(&key(&p, "duty", &["heavy"])), Some(&true));
            }
        }
        assert_eq!((broken, weighed), (3, 1));
    }
}

#[test]
fn split_depth_defaults_to_64_and_fixes_take_none() {
    let defaults = Options::default();
    assert_eq!((defaults.max_split_depth, defaults.max_splits), (64, None));
    assert_eq!(defaults.stable_splits(), 128);
    assert_eq!(defaults.completion_splits(), None);
    // H = p: the g = false arm rejects, so the split branches.
    let branching = loaded(
        "input x(); relation g(); g() :- x(); relation p(); relation q();
         p() :- g(), !q(); q() :- !g(), !p();
         verification v { semantics: completion; hypothesis: p; decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(&branching, &defaults);
    assert_eq!(plan.splits(), 1);
    validate_all(&branching, &plan);
    let shallow = Options {
        max_split_depth: 0,
        ..Options::default()
    };
    let Build::Problems(problems) = build(&branching, &shallow) else {
        panic!("a depth of zero blocks the branch")
    };
    assert!(
        matches!(
            problems.as_slice(),
            [Problem::Blocked {
                reason: Blocked::SplitDepth { bound: 0 },
                ..
            }]
        ),
        "{problems:#?}"
    );
    // A one-sided fix takes no depth: two independent copies of the fixed
    // outcome control each need a fix of their g, one after the other, and
    // both fit under a limit of one.
    let copy = |n: usize| {
        format!(
            "relation b{n}(); b{n}() :- b{n}(); relation z{n}(); z{n}() :- !z{n}(), !b{n}();
             relation g{n}(); g{n}() :- z{n}(); g{n}() :- i(), !i();
             relation p{n}(); p{n}() :- !g{n}(), p{n}(), !b{n}();"
        )
    };
    let fixed = loaded(&format!(
        "input i(); {} {}
         verification v {{ semantics: completion; decisions: []; assumptions: []; obligations: []; }}",
        copy(1),
        copy(2)
    ));
    let one = Options {
        max_split_depth: 1,
        ..Options::default()
    };
    let (build, events) = built_with_events(&fixed, &one);
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    for g in ["g1", "g2"] {
        assert!(
            batches(&events)
                .iter()
                .any(|w| w.ends_with(&format!("solves: {g} = false"))),
            "{events:?}"
        );
    }
    assert_eq!(plan.splits(), 0);
    assert_eq!(validate_all(&fixed, &plan), 2);
}

#[test]
fn consecutive_designated_choices_keep_all_earlier_escapes() {
    let p = loaded(
        "input i(); relation a(); relation b(); relation h();
         a() :- i(), a(); a() :- i(), !a(); a() :- a(), !h();
         b() :- i(), b(); b() :- i(), !b(); b() :- b(), !h();
         h() :- i(), a(), b();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let options = Options {
        validate_lowering: true,
        hypothesis_settles: Some(BTreeSet::from([
            key(&p, "a", &[]).relation,
            key(&p, "b", &[]).relation,
        ])),
        ..Default::default()
    };
    let plan = ready(&p, &options);
    assert_eq!(validate_all(&p, &plan), 2);
}

#[test]
fn a_cut_knot_returns_to_rules_before_another_designated_choice() {
    let p = loaded(
        "input i(); input j(); relation a(); relation b(); relation h();
         a() :- i(), b(); a() :- i(), !b(); b() :- a(), j();
         h() :- i(), j(), a(), b();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([
            key(&p, "a", &[]).relation,
            key(&p, "b", &[]).relation,
        ])),
        ..Default::default()
    };
    let plan = ready(&p, &options);
    let choices = steps_of(plan.root())
        .into_iter()
        .filter(|s| {
            matches!(
                s,
                Step::Settle {
                    hypothesis: true,
                    ..
                }
            )
        })
        .count();
    assert_eq!(choices, 1, "{}", outline(plan.root()));
}

#[test]
fn one_deferred_split_slot_is_available_after_frontier_candidates_fail() {
    let text = cycle_or_fan_out(false).replace(
        "r() :- r();",
        "r() :- r(); input z(); relation ga(); ga() :- z(); r() :- r(), ga();",
    );
    let p = loaded(&text);
    let options = Options {
        max_split_candidates: 1,
        ..Default::default()
    };
    let (_, events) = built_with_events(&p, &options);
    let first_split = events.iter().find(|e| e.what.starts_with("split on"));
    assert!(
        first_split.is_some_and(|e| e.what.starts_with("split on gf at []")),
        "{events:?}"
    );
}

#[test]
fn a_cut_off_choice_is_retried_once_another_is_in_force() {
    // a and b are independent self-loops on the frontier. With one counted
    // world a's check 2 is cut off: nothing is installed for a. b's check 2
    // passes and b is chosen; the next sweep asks a again, with b in force.
    let p = loaded(
        "input h(); input x(); input y();
         relation g(); g() :- x(); relation k(); k() :- y();
         relation a(); a() :- h();
         a() :- a(), g(), k(); a() :- a(), g(), !k(); a() :- a(), !g(), k(); a() :- a(), !g(), !k();
         relation b(); b() :- h(); b() :- b();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let mut options = Options {
        validate_lowering: true,
        max_splits: Some(0),
        hypothesis_settles: Some(BTreeSet::from([
            key(&p, "a", &[]).relation,
            key(&p, "b", &[]).relation,
        ])),
        ..Default::default()
    };
    options.meaning.max_worlds = 1;
    let (build, events) = built_with_events(&p, &options);
    let checks: Vec<&str> = events
        .iter()
        .map(|e| e.what.as_str())
        .filter(|w| w.starts_with("check "))
        .collect();
    assert_eq!(
        checks,
        [
            "check 2 cut off: a = true by worlds",
            "check 1 at [] over the frontier: 2 targets asked: a, b",
            "check 2 cut off: a = true by worlds",
            "check 1 at [] over the frontier: 1 targets asked: a",
        ],
        "{events:?}"
    );
    let done = events
        .iter()
        .find(|e| e.what.starts_with("done:"))
        .unwrap_or_else(|| panic!("{events:?}"));
    assert!(
        done.what.contains("\"plan_total (check 2)\": 3"),
        "{done:?}"
    );
    let (a, b) = (key(&p, "a", &[]), key(&p, "b", &[]));
    let Build::Problems(problems) = build else {
        panic!("a stays unverified")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::Blocked { facts, .. }]
            if *facts == [a.clone()] && !facts.contains(&b)),
        "{problems:#?}"
    );
    assert!(
        events
            .iter()
            // The split limit stops the path, after the choice under H.
            .any(|e| e.what.starts_with("splits limit 0 reached: 1 paths")
                && e.what.contains("[]: ")
                && e.what.contains("under H 1")),
        "{events:?}"
    );
}

#[test]
fn lesson_12_needs_its_escape_rule_for_a_choice_under_h() {
    // With the escape rule, a chosen expectation keeps an interpretation on
    // runs that reject, and both modes plan and replay. Without it, check 2
    // has a counterexample on a broken seal and validation stops there.
    let with = loaded(LESSON_12);
    let seal = key(&with, "expected", &["seal"]);
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            hypothesis_settles: Some(BTreeSet::from([seal.relation.clone()])),
            ..Default::default()
        };
        let plan = ready(&with, &options);
        assert_eq!(validate_all(&with, &plan), 16);
    }
    let without = loaded(&LESSON_12.replace(LESSON_12_ESCAPE, ""));
    let options = Options {
        validate_lowering: true,
        hypothesis_settles: Some(BTreeSet::from([seal.relation.clone()])),
        ..Default::default()
    };
    let Build::Problems(problems) = build(&without, &options) else {
        panic!("validation stops on expected(seal)")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "check 2", literals, .. }]
            if *literals == [(key(&without, "expected", &["seal"]), true)]),
        "{problems:#?}"
    );
}

/// h and readable support each other; readable's escape keeps a chosen
/// readable an interpretation where tag is false.
const READABLE: &str = "input tag(); input g(); relation h(); relation readable();
    h() :- tag(), readable(); readable() :- h(); readable() :- readable(), !h();
    relation out(); out() :- g();
    verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_classification_cycle_with_no_split_is_cut_by_its_choice() {
    // Nothing computed cuts h/readable: the fallback chooses readable under
    // H, with branching allowed or not, and h rejects where tag is false.
    let p = loaded(READABLE);
    let readable = key(&p, "readable", &[]);
    for (validate_lowering, max_split_depth) in [(false, 64), (true, 64), (false, 0), (true, 0)] {
        let options = Options {
            validate_lowering,
            max_split_depth,
            hypothesis_settles: Some(BTreeSet::from([readable.relation.clone()])),
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:?}")
        };
        assert_eq!(plan.splits(), 0);
        assert!(
            steps_of(plan.root()).iter().any(|s| matches!(s,
                Step::Settle { fact, value: true, hypothesis: true, .. } if *fact == readable)),
            "{}",
            outline(plan.root())
        );
        assert_eq!(validate_all(&p, &plan), 4);
    }
}

#[test]
fn deferred_proofs_come_before_a_designated_choice() {
    // d is the frontier and only H decides it. e reads d and is false on
    // every run: the deferred turn proves it before any check 1 is asked.
    let p = loaded(
        "relation d(); d() :- d(); d() :- d(), !h();
         relation e(); e() :- d(), !d();
         relation h(); h() :- d();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let d = key(&p, "d", &[]);
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([d.relation.clone()])),
        ..Options::default()
    };
    let (build, events) = built_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(validate_all(&p, &plan), 1);
    let proof = events
        .iter()
        .position(|e| {
            (e.what.starts_with("proofs at [] over every open fact")
                || e.what.starts_with("installed at [] over every open fact"))
                && e.what.contains("e")
        })
        .unwrap_or_else(|| panic!("{events:?}"));
    let check = events
        .iter()
        .position(|e| e.what.starts_with("check 1 at []"))
        .unwrap_or_else(|| panic!("{events:?}"));
    assert!(proof < check, "{events:?}");
}

#[test]
fn a_paused_fallback_resumes_without_restarting() {
    // Three designated self-loops that H forces, one question per sweep:
    // the fallback pauses after each question and resumes where it stopped.
    // Each choice returns to rules first, so there is one fallback per
    // choice and no split trial between a pause and its resumption.
    let p = loaded(
        "relation a1(); a1() :- a1(); a1() :- a1(), !h();
         relation a2(); a2() :- a2(); a2() :- a2(), !h();
         relation a3(); a3() :- a3(); a3() :- a3(), !h();
         relation h(); h() :- a1(), a2(), a3();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let options = Options {
        sweep_questions: Some(1),
        hypothesis_settles: Some(
            ["a1", "a2", "a3"]
                .iter()
                .map(|r| key(&p, r, &[]).relation)
                .collect(),
        ),
        ..Options::default()
    };
    let (build, events) = built_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(validate_all(&p, &plan), 1);
    let fallbacks = events
        .iter()
        .filter(|e| e.what.starts_with("fallback under H"))
        .count();
    assert_eq!(fallbacks, 3, "{events:?}");
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("rules-only split trials: 0 in 0.00s")),
        "{events:?}"
    );
}

#[test]
fn completed_escape_values_agree_with_proofs_on_rejected_inputs() {
    // When i is false, d can support itself. The only whole-program model
    // then has d, b and c true. Computing d as false leaves b = !c, c = b.
    // A later proof must respect the value that execution will actually use.
    for base in ["", "input j(); d() :- j();"] {
        let p = loaded(&format!(
            "input i(); relation h(); h() :- i();
             relation d(); d() :- d(), !h(); {base}
             relation b(); b() :- h(); b() :- d(); b() :- !c();
             relation c(); c() :- b();
             verification v {{ semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }}"
        ));
        for validate_lowering in [true, false] {
            let options = Options {
                validate_lowering,
                ..Default::default()
            };
            let plan = ready(&p, &options);
            assert_eq!(validate_all(&p, &plan), if base.is_empty() { 2 } else { 4 });
        }
    }
}

#[test]
fn a_guided_split_can_use_the_deferred_turns_one_candidate() {
    // The dummy frontier guard never fixes a under H. The deferred guard g
    // does on both arms, because H means a = g.
    let p = loaded(
        "input y(); input z(); relation dummy(); dummy() :- z();
         relation g(); g() :- y();
         relation a(); a() :- a(); a() :- dummy(), a();
         relation h(); h() :- g(), a(); h() :- !g(), !a();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    for cap in [2, 1] {
        let options = Options {
            validate_lowering: true,
            max_split_candidates: cap,
            hypothesis_settles: Some([key(&p, "a", &[]).relation].into()),
            ..Default::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("guided split on g was needed at cap={cap}: {events:?}")
        };
        // Neither arm has settled a new fact at the split. Each arm's new
        // outcome must still allow its own last-resort choice.
        assert!(
            events.iter().any(|e| e
                .what
                .starts_with("split on g at []: open 2 -> arms 2 (gain 0) / 2 (gain 0)")),
            "{events:?}"
        );
        assert_eq!(validate_all(&p, &plan), 4);
    }
}

/// The batched fix events: every `fixed … in one question, N solves: …` line.
fn batches(events: &[denotate_plan::completion::Event]) -> Vec<&str> {
    events
        .iter()
        .map(|e| e.what.as_str())
        .filter(|w| w.starts_with("fixed ") && w.contains(" solves: "))
        .collect()
}

#[test]
fn constant_premises_are_fixed_in_one_batch() {
    // c1 = i ∧ ¬i and c3 = i ∨ ¬i never vary; c2 = j does. One batch fixes
    // c1 and c3 and drops c2, which the plan then splits on. Every run's
    // computed values agree with the batch: the fixed ones never change,
    // and c2 takes both values.
    let p = loaded(
        "input i(); input j();
         relation c1(); c1() :- i(), !i();
         relation c2(); c2() :- j();
         relation c3(); c3() :- i(); c3() :- !i();
         relation p(); relation q();
         p() :- c1(), !q(); p() :- c2(), c3(), !q(); q() :- !c2(), !p();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    for validate_lowering in [false, true] {
        let options = Options {
            validate_lowering,
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("{build:#?}\n{events:?}")
        };
        let fixed = batches(&events);
        assert!(
            fixed
                .iter()
                .any(|w| w.starts_with("fixed 2 of 3 candidates at []")
                    && w.contains("c1 = false")
                    && w.contains("c3 = true")
                    && !w.contains("c2")),
            "{events:?}"
        );
        assert_eq!(plan.splits(), 1);
        let e = prepared(&p);
        let program = Program::new(&p, &e);
        let mut seen = BTreeMap::<&str, BTreeSet<bool>>::new();
        for w in permitted(&e) {
            let (_, run) = validate(&e, &program, &plan, &w).unwrap();
            for c in ["c1", "c2", "c3"] {
                seen.entry(c)
                    .or_default()
                    .insert(run.values[&key(&p, c, &[])]);
            }
        }
        assert_eq!(seen["c1"], BTreeSet::from([false]));
        assert_eq!(seen["c3"], BTreeSet::from([true]));
        assert_eq!(seen["c2"], BTreeSet::from([false, true]));
    }
}

#[test]
fn a_computed_guard_is_fixed_by_its_computation_not_by_models() {
    // g = i, z = i ∧ ¬z, k = z ∨ j. Where i holds, z has no interpretation,
    // so every model has g false; but the plan computes g = i, which is
    // true there. An always-false candidate makes the batch observable. A
    // second frontier loop, y, reads g and never, so both are the batch's
    // candidates before any proof: only never is fixed.
    let p = loaded(
        "input i(); input j();
         relation g(); g() :- i();
         relation z(); z() :- i(), !z();
         relation y(); y() :- y(), g(), never();
         relation k(); k() :- z(); k() :- j();
         relation p(); relation q(); p() :- g(), !q(); q() :- k(), !p();
         relation never(); never() :- j(), !j(); p() :- never(), p();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let options = Options {
        max_split_depth: 0,
        sweep_questions: Some(1),
        ..Options::default()
    };
    let (build, events) = built_with_events(&p, &options);
    let fixed = batches(&events);
    assert!(
        fixed.iter().any(|w| w.starts_with("fixed 1 of 2 candidates at []")
            && w.ends_with("never = false")),
        "{events:?}"
    );
    let i = ground(&p, "i", &[]);
    assert!(
        matches!(&build, Build::Problems(ps) if ps.iter().any(|problem|
            matches!(problem, Problem::ProcessingNoMeaning { observation, .. } if observation.present.contains(&i))
        )),
        "{build:?}"
    );
}

#[test]
fn fixes_need_no_branch_budget_but_forks_do() {
    // k is never true; p and q settle once it is fixed. With no depth or
    // no splits left the fix is still made. A genuine fork is not.
    let fix = loaded(
        "input x(); relation k(); k() :- x(), !x();
         relation p(); relation q(); p() :- k(), !q(); q() :- !k(), !p();
         relation h(); h() :- p(); h() :- q();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let fork = loaded(
        "input x(); relation g(); g() :- x(); relation p(); relation q();
         p() :- g(), !q(); q() :- !g(), !p();
         verification v { semantics: completion; hypothesis: p; decisions: []; assumptions: []; obligations: []; }",
    );
    for limits in [(0, Some(128)), (64, Some(0))] {
        let options = Options {
            max_split_depth: limits.0,
            max_splits: limits.1,
            ..Options::default()
        };
        let plan = ready(&fix, &options);
        assert_eq!(plan.splits(), 0);
        assert_eq!(validate_all(&fix, &plan), 2);
        let Build::Problems(problems) = build(&fork, &options) else {
            panic!("the fork needs a branch: {limits:?}")
        };
        assert!(
            matches!(
                problems.as_slice(),
                [Problem::Blocked {
                    reason: Blocked::SplitDepth { bound: 0 } | Blocked::Splits { bound: 0 },
                    ..
                }]
            ),
            "{problems:#?}"
        );
    }
}

#[test]
fn the_schedule_does_not_depend_on_the_time_left() {
    // Question budgets are counted: with a different invocation timeout
    // the same questions, splits and outcome follow. Only timings differ.
    let run = |p: &LoadedProgram, options: &Options, seconds: u64| {
        let limits = denotate_check::Limits {
            timeout: std::time::Duration::from_secs(seconds),
            ..Default::default()
        };
        let (build, events) = denotate_plan::completion::Planner::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            p.corpus.verifications().next().unwrap().id,
            &limits,
            Default::default(),
        )
        .unwrap()
        .build_with_events(options)
        .unwrap();
        (
            format!("{build:?}"),
            events.iter().map(|e| untimed(&e.what)).collect::<Vec<_>>(),
        )
    };
    let lesson = loaded(LESSON_12);
    let lesson_options = Options {
        hypothesis_settles: Some(BTreeSet::from([
            key(&lesson, "expected", &["seal"]).relation
        ])),
        ..Options::default()
    };
    let fan = loaded(&cycle_or_fan_out(true));
    for (p, options) in [(&lesson, lesson_options), (&fan, Options::default())] {
        assert_eq!(run(p, &options, 20), run(p, &options, 600));
    }
}

/// An event with its elapsed-time figures blanked: " in 1.23s" and "(1.23s)".
fn untimed(what: &str) -> String {
    let mut out = String::new();
    let mut rest = what;
    while let Some(i) = [rest.find(" in "), rest.find('(')]
        .into_iter()
        .flatten()
        .min()
    {
        let skip = if rest[i..].starts_with('(') { 1 } else { 4 };
        out.push_str(&rest[..i + skip]);
        rest = &rest[i + skip..];
        let end = rest
            .find(|c: char| !(c.is_ascii_digit() || c == '.'))
            .unwrap_or(rest.len());
        if rest[end..].starts_with('s') && end > 0 {
            out.push('_');
            rest = &rest[end..];
        }
    }
    out.push_str(rest);
    out
}

/// t cuts p only by forcing (p = t, through p's own rules); g settles the
/// ten r_i by rules on its false arm only. The self-loops q0 and q1 read
/// neither, so g's arm stays below a peel (10 of 13 open facts, C8).
fn term_or_profile() -> String {
    let mut text = String::from(
        "input x(); input y(); input z();
         relation q0(); q0() :- q0(), z(); relation q1(); q1() :- q1(), z();
         relation t(); t() :- x(); relation g(); g() :- y();
         relation p(); p() :- t(), p(); p() :- t(), !p();",
    );
    for i in 0..10 {
        text.push_str(&format!(" relation r{i}(); r{i}() :- r{i}(), g();"));
    }
    text.push_str(
        " verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    text
}

#[test]
fn a_probed_two_sided_split_comes_before_a_one_sided_profile() {
    // Paused after one question, the split is taken by the shared ranking.
    // By rules alone g looks best (ten facts on one arm). Probed, g resolves
    // nothing on its true arm and t resolves p on both: t is taken.
    let p = loaded(&term_or_profile());
    let first = |ranking_probes| {
        let options = Options {
            sweep_questions: Some(1),
            ranking_probes,
            ..Options::default()
        };
        let (_, events) = built_with_events(&p, &options);
        let split = events
            .iter()
            .find(|e| e.what.starts_with("split on"))
            .unwrap_or_else(|| panic!("{events:?}"))
            .what
            .clone();
        (split, events)
    };
    let (rules, events) = first(0);
    assert!(rules.starts_with("split on g at []"), "{events:?}");
    let (probed, events) = first(8);
    assert!(probed.starts_with("split on t at []"), "{events:?}");
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("ranking probes at []") && e.what.contains("g 0 / ")),
        "{events:?}"
    );
}

#[test]
fn an_exhausted_ranking_work_pool_still_allows_the_rules_only_split() {
    let p = loaded(
        "input x(); relation t(); t() :- x();
         relation p(); p() :- t(), p(); p() :- t(), !p();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    for ranking_probes in [0, 8] {
        let options = Options {
            ranking_probes,
            ranking_probe_work: 1,
            sweep_questions: Some(1),
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("{build:?}\n{events:?}")
        };
        assert_eq!(plan.splits(), 1);
        assert_eq!(validate_all(&p, &plan), 2);
    }
}

#[test]
fn one_sided_and_unanswered_probes_keep_the_rules_order() {
    // Without t, g is the only candidate: probed one-sided, it is demoted,
    // not removed, and still taken.
    let only_g = term_or_profile().replace("relation p(); p() :- t(), p(); p() :- t(), !p();", "");
    let p = loaded(&only_g);
    let options = Options {
        sweep_questions: Some(1),
        ..Options::default()
    };
    let (_, events) = built_with_events(&p, &options);
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("split on g at []")),
        "{events:?}"
    );
    // With one solve per question every probe is cut off: each arm is
    // unknown, nothing is promoted or demoted, and the rules-only order
    // decides, as with no probes at all.
    let p = loaded(&term_or_profile());
    let split = |ranking_probes, solves| {
        let queries = QueryLimits {
            max_solves: solves,
            ..Default::default()
        };
        let (_, events) = denotate_plan::completion::Planner::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            p.corpus.verifications().next().unwrap().id,
            &denotate_check::Limits::default(),
            queries,
        )
        .unwrap()
        .build_with_events(&Options {
            sweep_questions: Some(1),
            ranking_probes,
            ..Options::default()
        })
        .unwrap();
        let probes = events
            .iter()
            .find(|e| e.what.starts_with("ranking probes at []"))
            .map(|e| e.what.clone());
        let split = events
            .iter()
            .find(|e| e.what.starts_with("split on"))
            .map(|e| e.what.split(':').next().unwrap().to_owned());
        (probes, split)
    };
    let (probes, cut) = split(8, 1);
    assert!(
        probes
            .as_ref()
            .is_some_and(|w| w.contains("t ? / ") || w.contains("t 2 / ?")),
        "{probes:?}"
    );
    assert_eq!(cut, split(0, 1).1, "{probes:?}");
}

#[test]
fn path_constants_match_enumeration_and_the_contradiction_loop() {
    // Random computations over four inputs and random outcomes: the
    // candidates `plan_constants` reports constant are exactly those with
    // one value on every input reaching the path, and the same set the
    // reachability and contradiction questions reach one witness at a time.
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut next = |n: u64| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed % n
    };
    let mut text = String::from("input x0(); input x1(); input x2(); input x3();");
    for k in 0..6 {
        text += &format!("relation c{k}(); c{k}() :- x0();");
    }
    text += "verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }";
    let p = loaded(&text);
    let e = prepared(&p);
    let input = |i: usize| ground(&p, &format!("x{i}"), &[]);
    let fact = |k: usize| ground(&p, &format!("c{k}"), &[]);
    let until = std::time::Instant::now() + std::time::Duration::from_secs(60);
    let constant_path = PlanPath {
        computed: vec![(
            fact(0),
            PathFormula {
                nodes: vec![PathTerm::Constant(true)],
                root: 0,
            },
        )],
        ..Default::default()
    };
    for cap in [0, 1] {
        let result = e
            .planning_probe(cap, until)
            .plan_constants(&constant_path, &[fact(0)])
            .unwrap();
        assert!(result.cutoff.is_some() && result.constants.is_empty());
        assert_eq!(result.solves, cap);
    }
    let (mut unreachable, mut constant, mut varying) = (0, 0, 0);
    for _ in 0..60 {
        // c_k = left op right, each side an input, an earlier c or a constant.
        let mut shapes = vec![];
        let mut computed = vec![];
        for k in 0..6 {
            let mut leaf = || match next(4) {
                0 if k > 0 => (1, next(k as u64) as usize),
                1 => (2, next(2) as usize),
                _ => (0, next(4) as usize),
            };
            let (l, r, op) = (leaf(), leaf(), next(3));
            let term = |(kind, i): (u8, usize)| match kind {
                0 => PathTerm::Read(input(i)),
                1 => PathTerm::Read(fact(i)),
                _ => PathTerm::Constant(i == 1),
            };
            let nodes = vec![
                term(l),
                term(r),
                PathTerm::Not(1),
                match op {
                    0 => PathTerm::And(vec![0, 1]),
                    1 => PathTerm::Or(vec![0, 1]),
                    _ => PathTerm::And(vec![0, 2]),
                },
            ];
            computed.push((fact(k), PathFormula { nodes, root: 3 }));
            shapes.push((l, r, op));
        }
        let eval = |bits: u8| {
            let mut v = [false; 6];
            for (k, (l, r, op)) in shapes.iter().enumerate() {
                let get = |(kind, i): (u8, usize), v: &[bool; 6]| match kind {
                    0 => bits >> i & 1 == 1,
                    1 => v[i],
                    _ => i == 1,
                };
                let (a, b) = (get(*l, &v), get(*r, &v));
                v[k] = match op {
                    0 => a && b,
                    1 => a || b,
                    _ => a && !b,
                };
            }
            v
        };
        let outcomes: Vec<(usize, bool)> = (0..next(3))
            .map(|_| (next(6) as usize, next(2) == 0))
            .collect();
        let candidates: Vec<usize> = (0..6)
            .filter(|k| !outcomes.iter().any(|(o, _)| o == k))
            .collect();
        let path = PlanPath {
            computed,
            outcomes: outcomes.iter().map(|(k, v)| (fact(*k), *v)).collect(),
            ..Default::default()
        };
        // Enumeration.
        let runs: Vec<[bool; 6]> = (0..16u8)
            .map(eval)
            .filter(|v| outcomes.iter().all(|(k, b)| v[*k] == *b))
            .collect();
        let expected: BTreeSet<(usize, bool)> = match runs.first() {
            None => BTreeSet::new(),
            Some(first) => candidates
                .iter()
                .filter(|k| runs.iter().all(|v| v[**k] == first[**k]))
                .map(|k| (*k, first[*k]))
                .collect(),
        };
        let grounds: Vec<GroundAtom> = candidates.iter().map(|k| fact(*k)).collect();
        let found = e.plan_constants(&path, &grounds).unwrap();
        assert!(found.cutoff.is_none());
        assert_eq!(found.reachable, !runs.is_empty());
        let index = |a: &GroundAtom| (0..6).find(|k| fact(*k) == *a).unwrap();
        let got: BTreeSet<(usize, bool)> = found
            .constants
            .iter()
            .map(|(a, v)| (index(a), *v))
            .collect();
        assert_eq!(got, expected, "{shapes:?} {outcomes:?}");
        // The question-per-witness loop.
        let on = |w: &denotate_check::Observation| {
            eval((0..4).fold(0u8, |b, i| b | (w.present.contains(&input(i)) as u8) << i))
        };
        let mut looped = BTreeSet::new();
        if let Search::Exists(w) = e.plan_reachable(&path).unwrap() {
            let first = on(&w);
            let mut proposals: Vec<(usize, bool)> =
                candidates.iter().map(|k| (*k, first[*k])).collect();
            loop {
                let literals: Vec<(GroundAtom, bool)> =
                    proposals.iter().map(|(k, v)| (fact(*k), *v)).collect();
                match e.plan_contradiction(&path, &literals).unwrap() {
                    Search::Exists(w) => {
                        let values = on(&w);
                        proposals.retain(|(k, v)| values[*k] == *v);
                    }
                    Search::None => break,
                    other => panic!("inconclusive reference question: {other:?}"),
                }
            }
            looped = proposals.into_iter().collect();
        }
        assert_eq!(got, looped);
        unreachable += runs.is_empty() as usize;
        constant += got.len();
        varying += (!runs.is_empty() && got.len() < candidates.len()) as usize;
    }
    assert!(unreachable > 0 && constant > 0 && varying > 0);
}

#[test]
fn a_fix_round_does_not_ask_again_what_an_earlier_round_showed_to_vary() {
    // v and u both compute XOR. Knowing either outcome alone determines
    // neither operand, so testing the memo still needs a fixing question. The
    // first round fixes k and shows v, w and u varying; fixing k keeps the
    // reachable inputs, so the next round on the path has nothing to ask.
    // A split adds an outcome: on each arm of the split on v, u is constant
    // and is fixed there.
    let p = loaded(
        "input x(); input y();
         relation v(); v() :- x(), !y(); v() :- !x(), y(); relation w(); w() :- y();
         relation u(); u() :- x(), !y(); u() :- !x(), y();
         relation k(); k() :- x(), !x();
         relation p(); relation q();
         p() :- v(), !q(); q() :- w(), !p(); p() :- k(), p(); q() :- u(), q();
         verification v1 { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let asked = |events: &[denotate_plan::completion::Event]| {
        events
            .iter()
            .find_map(|e| e.what.strip_prefix("done: "))
            .and_then(|done| done.split("\"plan_constants\": ").nth(1))
            .and_then(|n| n.split([',', '}']).next())
            .map_or(0, |n| n.trim().parse::<usize>().unwrap())
    };
    let options = Options {
        max_split_depth: 0,
        ..Options::default()
    };
    let (_, events) = built_with_events(&p, &options);
    let fixed = batches(&events);
    assert!(
        matches!(fixed.as_slice(), [w] if w.ends_with("solves: k = false")),
        "{events:?}"
    );
    assert_eq!(asked(&events), 1, "{events:?}");
    let (_, events) = built_with_events(&p, &Options::default());
    let fixed = batches(&events);
    for arm in ["u = true", "u = false"] {
        assert!(
            fixed.iter().any(|w| w.ends_with(&format!("solves: {arm}"))),
            "{events:?}"
        );
    }
}

/// Three independent self-loop knots whose candidates settle nothing by
/// rules alone (C5). z, read by five rules of q, never makes progress; on
/// c = true a proof settles p (p = c or d1); c3 and d1 are similar and
/// later in the shortlist.
fn no_rules_gain() -> String {
    "input x(); input y(); input w1(); input x3(); input w3(); input s();
     input v1(); input v2(); input v3(); input v4(); input v5();
     relation c(); c() :- x(); relation d1(); d1() :- w1();
     relation p(); p() :- c(), p(); p() :- c(), !p(); p() :- !c(), d1(), p(); p() :- !c(), d1(), !p();
     relation z(); z() :- y();
     relation q(); q() :- z(), q(), v1(); q() :- z(), q(), v2(); q() :- z(), q(), v3();
     q() :- z(), q(), v4(); q() :- z(), q(), v5(); q() :- q(), s();
     relation c3(); c3() :- x3(); relation d3(); d3() :- w3();
     relation p3(); p3() :- c3(), p3(); p3() :- c3(), !p3(); p3() :- !c3(), d3(), p3();
     verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }"
        .into()
}

/// The full trial arms a build ran to choose splits, from its closing event.
fn full_arms(events: &[denotate_plan::completion::Event]) -> usize {
    events
        .iter()
        .find_map(|e| e.what.split("full split trial arms: ").nth(1))
        .unwrap_or_else(|| panic!("{events:?}"))
        .parse()
        .unwrap()
}

#[test]
fn without_a_two_sided_probe_the_first_productive_full_trial_is_taken() {
    // z's arms make no progress and are skipped; c's true arm settles p by
    // a proof, so c is taken and c3, d1 and d3 are never tried. Neither
    // zero probes, all-one-sided probes nor cut-off probes confirm a
    // two-sided candidate.
    let p = loaded(&no_rules_gain());
    for (ranking_probes, probe_work) in [(0, None), (8, None), (8, Some(1))] {
        let mut options = Options {
            sweep_questions: None,
            ranking_probes,
            max_splits: Some(1),
            ..Options::default()
        };
        if let Some(work) = probe_work {
            options.ranking_probe_work = work;
        }
        let (_, events) = built_with_events(&p, &options);
        if probe_work.is_some() {
            assert!(
                events
                    .iter()
                    .any(|e| e.what.starts_with("ranking probes at []")
                        && e.what.contains("c ? / ?")),
                "{events:?}"
            );
        }
        let candidates = events
            .iter()
            .find(|e| e.what.starts_with("split candidates at []"))
            .unwrap_or_else(|| panic!("{events:?}"));
        assert!(
            candidates
                .what
                .starts_with("split candidates at []: z, c, c3, d1, d3;"),
            "{events:?}"
        );
        assert!(
            events
                .iter()
                .any(|e| e.what.starts_with("split on c at []")),
            "{ranking_probes} {probe_work:?}: {events:?}"
        );
        assert_eq!(
            full_arms(&events),
            4,
            "{ranking_probes} {probe_work:?}: {events:?}"
        );
    }
}

#[test]
fn a_two_sided_probe_keeps_the_full_trial_search() {
    // Settling first, the split is chosen from full trials. Probed, t is
    // two-sided and taken first. Unprobed, g leads the rules-only order,
    // makes progress on one arm and is taken without trying t (C5).
    let p = loaded(&term_or_profile());
    let first = |ranking_probes| {
        let options = Options {
            sweep_questions: None,
            ranking_probes,
            max_splits: Some(1),
            ..Options::default()
        };
        let (_, events) = built_with_events(&p, &options);
        let split = events
            .iter()
            .find(|e| e.what.starts_with("split on"))
            .unwrap_or_else(|| panic!("{events:?}"))
            .what
            .clone();
        (split, full_arms(&events), events)
    };
    let (split, arms, events) = first(8);
    assert!(split.starts_with("split on t at []"), "{events:?}");
    assert_eq!(arms, 2, "{events:?}");
    let (split, arms, events) = first(0);
    assert!(split.starts_with("split on g at []"), "{events:?}");
    assert_eq!(arms, 2, "{events:?}");
}

/// A peel fixture (C8): g = false kills the r self-loops; the arm g = true
/// rejects (acc = !g). Each pair a/b is settled on both arms of its h by
/// rules, so h ranks before g by rules alone. With `twin`, g2 kills the
/// same self-loops.
fn peel(r: usize, pairs: usize, twin: bool) -> String {
    let mut text = String::from("input y(); input y2(); relation g(); g() :- y();");
    if twin {
        text.push_str(" relation g2(); g2() :- y2();");
    }
    let guards = if twin { "g(), g2()" } else { "g()" };
    for i in 0..r {
        text.push_str(&format!(" relation r{i}(); r{i}() :- r{i}(), {guards};"));
    }
    for j in 0..pairs {
        text.push_str(&format!(
            " input x{j}(); relation h{j}(); h{j}() :- x{j}();
             relation a{j}(); relation b{j}(); a{j}() :- h{j}(), !b{j}(); b{j}() :- !h{j}(), !a{j}();"
        ));
    }
    text.push_str(
        " relation acc(); acc() :- !g();
         verification v { semantics: completion; hypothesis: acc; decisions: []; assumptions: []; obligations: []; }",
    );
    text
}

#[test]
fn the_first_peel_experiment_stops_the_trials_at_a_peel() {
    // g and g2 each have 20 readers. Both peel 20 of 22 facts on
    // false, but g2 also settles a0 and b0 on true. Listing order puts
    // g first, while the full rules-only ranking prefers g2.
    let source = peel(18, 0, true).replace(
        "relation acc();",
        "relation a0(); relation b0(); a0() :- g2(), !b0(); b0() :- !g2(), !a0();
         relation u(); u() :- u(), g(); relation vextra(); vextra() :- vextra(), g();
         relation acc();",
    );
    let p = loaded(&source);
    let trials = |events: &[denotate_plan::completion::Event]| {
        events
            .iter()
            .find_map(|e| e.what.strip_prefix("rules-only split trials: "))
            .and_then(|t| t.split(' ').next())
            .and_then(|n| n.parse::<usize>().ok())
            .unwrap_or_else(|| panic!("{events:?}"))
    };
    let (build, full) = built_with_events(&p, &Options::default());
    let Build::Ready(plan) = build else {
        panic!("{build:?}")
    };
    validate_all(&p, &plan);
    let options = Options {
        first_peel: true,
        ..Options::default()
    };
    let (build, first) = built_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{build:?}")
    };
    validate_all(&p, &plan);
    for (events, selector) in [(&full, "g2"), (&first, "g")] {
        let split = events
            .iter()
            .find(|e| e.what.starts_with("split on "))
            .unwrap();
        assert!(
            split
                .what
                .starts_with(&format!("split on {selector} at []")),
            "{events:?}"
        );
        assert!(
            events.iter().any(|e| e
                .what
                .starts_with(&format!("peel at []: {selector} settles"))),
            "{events:?}"
        );
    }
    assert!(trials(&first) < trials(&full), "{first:?}\n{full:?}");
}

#[test]
fn a_rejected_terminal_that_computes_h_true_blocks_export() {
    // The choice of readable at the root makes the computed H equal r, while
    // the arm offered = false rejects: an input with r reaches it computing
    // H true, so the trusted build reports it instead of exporting.
    let p = loaded(&SELF_ESCAPE.replace(
        "readable() :- readable(), !accepted();",
        "relation alias(); alias() :- readable(); readable() :- alias(), !accepted();",
    ));
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([key(&p, "readable", &[]).relation])),
        converge_before_split: true,
        cycle_under_hypothesis: true,
        ..Default::default()
    };
    let (build, events) = built_with_events(&p, &options);
    let Build::Problems(problems) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    let x = ground(&p, "x", &[]);
    let r = ground(&p, "r", &[]);
    assert!(
        problems.iter().any(|q| matches!(q,
            Problem::ContradictoryRejection { observation, .. }
                if observation.absent.contains(&x) && observation.present.contains(&r)
        )),
        "{problems:#?}"
    );
}

#[test]
fn a_split_settling_nine_tenths_of_the_open_facts_is_taken_without_probes() {
    // (r, pairs, open facts, peel): 18 of 20 is exactly 90%; 17 of 19 is
    // below; 19 of 21 is above with an odd remainder; 9 of 11 is below;
    // 1 of 1 is a peel.
    for (r, pairs, open, peeled) in [
        (18, 1, 20, true),
        (17, 1, 19, false),
        (19, 1, 21, true),
        (9, 1, 11, false),
        (1, 0, 1, true),
    ] {
        let p = loaded(&peel(r, pairs, false));
        for sweep_questions in [None, Some(1)] {
            let options = Options {
                sweep_questions,
                ..Options::default()
            };
            let (build, events) = built_with_events(&p, &options);
            let Build::Ready(plan) = build else {
                panic!("{build:?}\n{events:?}")
            };
            validate_all(&p, &plan);
            let peel = format!(
                "peel at []: g settles 0 / {r} of {open} open facts; ranking probes skipped"
            );
            // Successive joins can rank again at the same path. Check the
            // ranking that led to the first split, up to that split only.
            let first_split = events
                .iter()
                .position(|e| e.what.starts_with("split on "))
                .unwrap_or_else(|| panic!("{r}: {events:?}"));
            let ranking = &events[..first_split];
            let probes = ranking
                .iter()
                .any(|e| e.what.starts_with("ranking probes at []"));
            if peeled {
                assert!(ranking.iter().any(|e| e.what == peel), "{r}: {events:?}");
                assert!(!probes, "{r}: {events:?}");
                assert!(
                    events[first_split].what.starts_with("split on g at []"),
                    "{r}: {events:?}"
                );
            } else {
                assert!(probes, "{r}: {events:?}");
                assert!(
                    !ranking.iter().any(|e| e.what.starts_with("peel at []")),
                    "{r}: {events:?}"
                );
                assert!(
                    events[first_split].what.starts_with("split on h0 at []"),
                    "{r}: {events:?}"
                );
            }
        }
    }
    // Without the peel and without probes, h0 (two-sided by rules) leads
    // and is taken; with it, g outranks h0.
    let p = loaded(&peel(18, 1, false));
    let first = |ranking_peel| {
        let options = Options {
            ranking_peel,
            ranking_probes: 0,
            sweep_questions: None,
            ..Options::default()
        };
        let (_, events) = built_with_events(&p, &options);
        events
            .iter()
            .find(|e| e.what.starts_with("split on"))
            .unwrap_or_else(|| panic!("{events:?}"))
            .what
            .split(':')
            .next()
            .unwrap()
            .to_owned()
    };
    assert_eq!(first(false), "split on h0 at []");
    assert_eq!(first(true), "split on g at []");
    // Two candidates qualify: the first in the rules-only order wins.
    let p = loaded(&peel(18, 1, true));
    let (_, events) = built_with_events(&p, &Options::default());
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("peel at []: g settles")),
        "{events:?}"
    );
}

/// Tests of input values for the trial cache (C9). ta and tb imply the same
/// set (ct = v0, so not v1 or v2); tc false and td true both imply
/// ct(v1) false; te implies values in two exclusive groups; tf's true arm
/// requires two values of one group and implies nothing. Each test cuts
/// its own pair knot, so the splits join. ev, an event behind a wait,
/// reads tb and guards a result read.
fn value_tests() -> String {
    let mut text = String::from(
        "sort V; const v0, v1, v2: V; sort W; const w0, w1: W;
         input ct(v: V) at_most_one(group_by: ());
         input pc(w: W) exactly_one(group_by: ());
         input r() result;
         relation ta(); ta() :- ct(v0); relation tb(); tb() :- ct(v0);
         relation tc(); tc() :- ct(v1); relation td(); td() :- !ct(v1);
         relation te(); te() :- pc(w0), ct(v2); relation tf(); tf() :- ct(v0), ct(v1);
         relation rdy() precedence; rdy() :- ta(); rdy() :- !ta();
         relation ev() event; ev() :- rdy(), tb();
         relation out(); out() :- ev(), r();",
    );
    for t in ["ta", "tb", "tc", "td", "te", "tf"] {
        text.push_str(&format!(
            " relation a_{t}(); relation b_{t}(); a_{t}() :- {t}(), !b_{t}(); b_{t}() :- !{t}(), !a_{t}();"
        ));
    }
    text.push_str(
        " verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    text
}

#[test]
fn reused_input_effects_score_and_plan_as_recomputed_ones() {
    // Debug builds also compare every cached trial with an uncached one on
    // the same parent. Here the cache must be hit, and the scheduling
    // events and the plan must not depend on it.
    let p = loaded(&value_tests());
    let run = |trial_cache| {
        let options = Options {
            trial_cache,
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let Build::Ready(plan) = build else {
            panic!("{build:?}\n{events:?}")
        };
        validate_all(&p, &plan);
        let scheduling: Vec<String> = events
            .iter()
            .map(|e| e.what.clone())
            .filter(|w| {
                [
                    "split ",
                    "peel ",
                    "fixed ",
                    "ranking probes ",
                    "complete ",
                    "rejected ",
                    "joined",
                ]
                .iter()
                .any(|k| w.starts_with(k))
            })
            .collect();
        let closing = events
            .iter()
            .find(|e| e.what.starts_with("rules-only split trials"))
            .unwrap()
            .what
            .clone();
        (outline(plan.root()), scheduling, closing)
    };
    let (cached, cached_events, closing) = run(true);
    let hits: usize = closing
        .split("hits ")
        .nth(1)
        .and_then(|h| h.split(',').next())
        .unwrap()
        .parse()
        .unwrap();
    assert!(hits > 0, "{closing}");
    let (plain, plain_events, closing) = run(false);
    assert!(
        closing.contains("cache entries 0 holding 0 rows, declined 0, hits 0"),
        "{closing}"
    );
    assert_eq!(cached_events, plain_events);
    assert_eq!(cached, plain);
}

#[test]
fn a_trial_with_an_impossible_selector_matches_the_uncached_score() {
    // Setting test=true requires a. Excluding its siblings makes other
    // false and therefore test false. The trial still pins its selector
    // true until reachability is asked. Its readers must see that pin.
    let p = loaded(
        "sort V; const a,b,c: V; input kind(v: V) at_most_one(group_by: ());
         relation other(); other() :- kind(b); other() :- kind(c);
         relation test(); test() :- kind(a), other();
         relation alias(); alias() :- kind(a);
         relation reader(); reader() :- !test();
         relation latch(); latch() :- reader(), latch();
         relation x(); x() :- test(), !y(); relation y(); y() :- !test(), !x();
         relation u(); u() :- alias(), !v(); relation v(); v() :- !alias(), !u();
         verification checks { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    for trial_cache in [false, true] {
        let (_, events) = built_with_events(
            &p,
            &Options {
                trial_cache,
                question_work: Some(1),
                ranking_probes: 0,
                max_splits: Some(1),
                ..Options::default()
            },
        );
        assert!(
            events
                .iter()
                .any(|e| e.what.starts_with("split candidates at []") && e.what.contains("test")),
            "{events:?}"
        );
    }
}

#[test]
fn an_infeasible_full_trial_arm_fixes_the_selector_before_c5() {
    // Only line fits the fixing shortlist and it varies. Its split credit
    // passes to k, which is true throughout the input contract.
    let p = loaded(
        "sort V; const only: V; input kind(v: V) exactly_one(group_by: ());
         input i(); relation k(); k() :- kind(only);
         relation line(); line() :- k(), i();
         relation p(); p() :- line(), p();
         verification checks { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let (_, events) = built_with_events(
        &p,
        &Options {
            max_split_candidates: 1,
            ranking_probes: 0,
            sweep_questions: None,
            ..Options::default()
        },
    );
    assert!(
        events.iter().any(|e| e
            .what
            .starts_with("fixed k = true at []: the other outcome is unreachable")),
        "{events:?}"
    );
}

/// A counter from the closing event's trial summary.
fn trial_count(events: &[denotate_plan::completion::Event], name: &str) -> usize {
    events
        .iter()
        .find_map(|e| e.what.split(&format!("{name} ")).nth(1))
        .and_then(|n| n.split(|c: char| !c.is_ascii_digit()).next())
        .unwrap_or_else(|| panic!("{name}: {events:?}"))
        .parse()
        .unwrap()
}

/// The scheduling events of a build, without timings.
fn scheduling(events: &[denotate_plan::completion::Event]) -> Vec<String> {
    events
        .iter()
        .map(|e| e.what.clone())
        .filter(|w| {
            [
                "split ",
                "peel ",
                "fixed ",
                "ranking probes ",
                "complete ",
                "rejected ",
                "blocked ",
            ]
            .iter()
            .any(|k| w.starts_with(k))
        })
        .collect()
}

#[test]
fn an_input_effect_against_the_candidate_is_not_used_when_built_or_reused() {
    // test = kind(a) and (kind(b) or kind(c)): its true arm implies a, so
    // not b or c, and those inputs alone make test false. alias implies
    // the same set. Read by more rules, test comes first and the effect is
    // built on its arm; with alias first, test meets it on reuse. Either
    // way the trial falls back to pinning test first, and the scheduling
    // matches the build without the cache.
    for (test_readers, alias_readers) in [(3, 1), (1, 3)] {
        let mut text = String::from(
            "sort V; const a,b,c: V; input kind(v: V) at_most_one(group_by: ());
             relation other(); other() :- kind(b); other() :- kind(c);
             relation test(); test() :- kind(a), other();
             relation alias(); alias() :- kind(a);
             relation reader(); reader() :- !test();
             relation latch(); latch() :- reader(), latch();",
        );
        for (fact, n) in [("test", test_readers), ("alias", alias_readers)] {
            for i in 0..=n {
                text.push_str(&format!(
                    " relation x_{fact}{i}(); relation y_{fact}{i}();
                     x_{fact}{i}() :- {fact}(), !y_{fact}{i}(); y_{fact}{i}() :- !{fact}(), !x_{fact}{i}();"
                ));
            }
        }
        text.push_str(
            " verification checks { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
        );
        let p = loaded(&text);
        let run = |trial_cache| {
            built_with_events(
                &p,
                &Options {
                    trial_cache,
                    question_work: Some(1),
                    ranking_probes: 0,
                    max_splits: Some(1),
                    ..Options::default()
                },
            )
            .1
        };
        let cached = run(true);
        let first = if test_readers > alias_readers {
            "test"
        } else {
            "alias"
        };
        assert!(
            cached.iter().any(|e| e
                .what
                .starts_with(&format!("split candidates at []: {first},"))),
            "{cached:?}"
        );
        assert_eq!(trial_count(&cached, "cache entries"), 1, "{cached:?}");
        assert_eq!(trial_count(&cached, "hits"), 1, "{cached:?}");
        assert_eq!(
            trial_count(&cached, "not used against the candidate"),
            1,
            "{cached:?}"
        );
        assert_eq!(scheduling(&cached), scheduling(&run(false)));
    }
}

#[test]
fn input_effects_beyond_the_storage_bound_are_declined_once() {
    // 48 values with two aliases each, whose true arms share one set and
    // whose false arms share another: every shared effect refines nearly
    // the whole program, so retaining them all would exceed 16 times the
    // program's facts. Each declined set is built at most once, and the
    // scores do not depend on what was retained.
    let mut text = String::from("sort V; const ");
    let n = 48;
    text.push_str(
        &(0..n)
            .map(|i| format!("v{i}"))
            .collect::<Vec<_>>()
            .join(", "),
    );
    text.push_str(": V; input kind(v: V) at_most_one(group_by: ()); input z();");
    for i in 0..n {
        for a in 0..2 {
            text.push_str(&format!(
                " relation t{i}_{a}(); t{i}_{a}() :- kind(v{i});
                 relation k{i}_{a}(); k{i}_{a}() :- t{i}_{a}(), k{i}_{a}(), z();
                 relation m{i}_{a}(); m{i}_{a}() :- t{i}_{a}(), m{i}_{a}(), !z();"
            ));
        }
    }
    text.push_str(
        " verification checks { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let p = loaded(&text);
    let run = |trial_cache| {
        built_with_events(
            &p,
            &Options {
                trial_cache,
                ranking_probes: 0,
                ranking_peel: false,
                max_splits: Some(1),
                ..Options::default()
            },
        )
        .1
    };
    let cached = run(true);
    let (shared, built, declined, hits) = (
        trial_count(&cached, "shared by several arms"),
        trial_count(&cached, "cache entries"),
        trial_count(&cached, "declined"),
        trial_count(&cached, "hits"),
    );
    assert_eq!(shared, 2 * n, "{cached:?}");
    assert!(declined > 0 && built > 0, "{cached:?}");
    assert_eq!(built + declined, shared, "{cached:?}");
    assert_eq!(hits, built, "{cached:?}");
    assert_eq!(scheduling(&cached), scheduling(&run(false)));
}

#[test]
fn coverage_cannot_hide_a_processing_gap_on_an_accepted_input() {
    let p = loaded("input flag();
        relation x(); relation y(); x() :- y(); y() :- x(); y() :- flag();
        relation p(); relation q(); p() :- q();
        q() :- p(), !flag(); q() :- !p(), flag();
        relation h(); h() :- flag(), x();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let e = prepared(&p);
    let w = PlanPath {
        inputs: BTreeMap::from([(ground(&p, "flag", &[]), true)]),
        ..Default::default()
    };
    let scopes = |names: &[&str]| names.iter().map(|n| ground(&p, n, &[])).collect::<Vec<_>>();
    assert!(
        e.plan_exists(&w, &scopes(&["h"]), &[], PlanHypothesis::Holds)
            .unwrap()
            .decided()
    );
    assert!(
        !e.plan_exists(&w, &scopes(&["h", "p"]), &[], PlanHypothesis::Holds)
            .unwrap()
            .decided()
    );
    let mut exported = vec![];
    for validate_lowering in [false, true] {
        if let Build::Ready(plan) = build(
            &p,
            &Options {
                validate_lowering,
                ..Options::default()
            },
        ) {
            let inputs = BTreeMap::from([(key(&p, "flag", &[]), true)]);
            let run = plan.execute(&inputs, Order::Semantic, 1 << 20).unwrap();
            exported.push((validate_lowering, run.outcome));
        }
    }
    assert!(
        exported.is_empty(),
        "exported an input that accepts but has no processing interpretation: {exported:?}"
    );
}

#[test]
fn a_checked_escape_keeps_every_operand_needed_by_the_authored_trace() {
    let p = loaded("input i(); input j(); relation gate(); gate() :- !i(); gate() :- j();
         relation a(); a() :- i(), a(); a() :- i(), !a(); a() :- a(), !h(), gate();
         relation h(); h() :- i(), a();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    for full_trace in [true, false] {
        let options = Options {
            full_trace,
            validate_lowering: true,
            hypothesis_settles: Some(BTreeSet::from([key(&p, "a", &[]).relation])),
            ..Default::default()
        };
        let plan = denotate_plan::completion::Planner::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            p.corpus.verifications().next().unwrap().id,
            &denotate_check::Limits::default(),
            Default::default(),
        )
        .unwrap()
        .build(&options)
        .unwrap_or_else(|e| panic!("full_trace={full_trace}: {e:?}"));
        let Build::Ready(plan) = plan else {
            panic!("full_trace={full_trace}: {plan:?}")
        };
        assert_eq!(validate_all(&p, &plan), 4);
    }
}

/// A separate branch with a covered rule may not exempt this run's compute
/// step from either its retained definition or the replay of its authored rules.
fn mismatch_on_uncovered_arm(
    forge_definition: bool,
) -> (LoadedProgram, denotate_plan::completion::Plan) {
    let p = loaded("input i(); relation h(); h() :- i();
        relation x(); x() :- !i();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let plan = ready(&p, &Options::default());
    let x = key(&p, "x", &[]);
    let h = key(&p, "h", &[]);
    let get = |k: &AtomKey| {
        steps_of(plan.root())
            .into_iter()
            .find(|step| matches!(step, Step::Compute {fact, ..} if fact == k))
            .unwrap()
            .clone()
    };
    let falsity = Expression {
        nodes: vec![Term::Constant(false)],
        root: 0,
    };
    let mut yes = get(&x);
    if let Step::Compute {
        sources,
        covered,
        expression,
        definition,
        ..
    } = &mut yes
    {
        // On the true arm x's only rule has a false body. Omitting it
        // preserves x = false there.
        covered.append(sources);
        *expression = falsity.clone();
        *definition = falsity.clone();
    }
    let mut no = get(&x);
    if let Step::Compute {
        expression,
        definition,
        ..
    } = &mut no
    {
        // On the false arm x must be true. The first control corrupts the
        // computation alone; the second also corrupts the exported definition.
        *expression = falsity.clone();
        if forge_definition {
            *definition = falsity;
        }
    }
    let branch = |s| {
        Some(Box::new(Block {
            steps: vec![s],
            end: End::Complete,
        }))
    };
    let root = Block {
        steps: vec![get(&h)],
        end: End::Branch {
            on: h,
            when_true: branch(yes),
            when_false: branch(no),
        },
    };
    (p, plan.with_root(root))
}

#[test]
fn rejection_does_not_excuse_a_compute_mismatch_on_an_uncovered_arm() {
    let (p, plan) = mismatch_on_uncovered_arm(false);
    let x = key(&p, "x", &[]);
    for order in [Order::Semantic, Order::ReverseSemantic] {
        let run = plan.execute(
            &BTreeMap::from([(key(&p, "i", &[]), false)]),
            order,
            1 << 20,
        );
        assert!(matches!(run, Err(ExecutionError::DefinitionMismatch(f)) if f == x));
    }
}

#[test]
fn rejected_replay_does_not_inherit_coverage_from_another_arm() {
    let (p, plan) = mismatch_on_uncovered_arm(true);
    let e = prepared(&p);
    assert!(
        validate(
            &e,
            &Program::new(&p, &e),
            &plan,
            &BTreeMap::from([(ground(&p, "i", &[]), false)])
        )
        .is_err()
    );
}

const PARTIAL_CUT: &str = "input auth(); input w(); input u();
     relation f(); f() :- auth(); f() :- g(); f() :- k();
     relation g(); g() :- f(), w();
     relation k(); k() :- f(), u();
     relation ok(); ok() :- !w(), u(); ok() :- auth();
     relation h(); h() :- ok(), f();
     verification v { semantics: completion; hypothesis: h;
                      decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_partial_cut_under_h_reschedules_the_knot() {
    // Ask 39b: f :- g is covered (H needs w to imply auth), which breaks g
    // out of the knot {f, g, k} while f stays open with k. The cut alone is
    // progress: scheduling starts again on the smaller knot before f is
    // chosen under H.
    let p = loaded(PARTIAL_CUT);
    let f = key(&p, "f", &[]);
    for validate_lowering in [false, true] {
        let options = Options {
            hypothesis_settles: Some(BTreeSet::from([f.relation.clone()])),
            validate_lowering,
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let events: Vec<String> = events.into_iter().map(|e| e.what).collect();
        let cut = position(
            &events,
            "coverage under H at [ok = true]: 1 of 2 rules covered in 1 facts",
        )
        .unwrap_or_else(|| panic!("{events:#?}"));
        assert!(
            events[cut + 1..]
                .iter()
                .any(|e| e == "fallback under H at [ok = true]"),
            "{events:#?}"
        );
        let Build::Ready(plan) = build else {
            panic!("{build:#?}")
        };
        assert_eq!(validate_all(&p, &plan), 8);
    }
}

#[test]
fn a_free_hypothesis_can_finish_a_path_that_used_coverage() {
    let p = loaded("input h(); relation f(); relation g();
        f() :- !h(); f() :- g(); g() :- f(), !h();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let (built, events) = built_with_events(&p, &Options::default());
    let Build::Ready(plan) = built else {
        panic!("{built:#?}\n{events:#?}")
    };
    assert!(
        steps_of(plan.root())
            .iter()
            .any(|s| matches!(s, Step::Compute {covered,..} if !covered.is_empty()))
    );
    assert_eq!(validate_all(&p, &plan), 2);
}

#[test]
fn a_computed_branch_must_not_pin_the_interpretation_for_a_rejection_verdict() {
    // x and y classify flag=true as accepted, while the separate p/q cycle
    // has no processing interpretation there. Once q has been computed by
    // coverage, s is a usable selector, including on those very inputs.
    let p = loaded("input flag(); input filler(); input t();
        relation x(); relation y(); x() :- y(); y() :- x(), t(); y() :- flag();
        relation p(); relation q(); p() :- q();
        q() :- p(), !flag(); q() :- !p(), flag(); q() :- !flag(), filler();
        relation s(); s() :- q(); s() :- filler();
        relation line(); line() :- s(), x(); relation extra(); extra() :- !s(), x();
        relation h(); h() :- flag(), x();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let e = prepared(&p);
    let inputs = [("flag", true), ("filler", false), ("t", true)];
    let w = PlanPath {
        inputs: inputs
            .iter()
            .map(|(r, v)| (ground(&p, r, &[]), *v))
            .collect(),
        ..Default::default()
    };
    assert!(e.plan_hypothesis(&w, true).unwrap().decided());
    assert!(!e.plan_hypothesis(&w, false).unwrap().decided());
    let input_keys = inputs.iter().map(|(r, v)| (key(&p, r, &[]), *v)).collect();
    let mut exported = vec![];
    for validate_lowering in [false, true] {
        if let Build::Ready(plan) = build(
            &p,
            &Options {
                validate_lowering,
                ..Default::default()
            },
        ) {
            let run = plan.execute(&input_keys, Order::Semantic, 1 << 20).unwrap();
            exported.push((validate_lowering, run.outcome));
        }
    }
    assert!(
        exported.is_empty(),
        "exported despite the processing gap (validation, actual verdict): {exported:?}"
    );
}

/// d has an escape, but this rejected arm ends before d is computed.
fn rejection_with_unused_escape() -> (LoadedProgram, denotate_plan::completion::Plan) {
    let p = loaded("input i(); relation h(); h() :- i();
        relation d(); d() :- i(); d() :- d(), !h();
        relation r(); r() :- i(); relation z(); z() :- i(), d();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let plan = ready(
        &p,
        &Options {
            hypothesis_settles: Some(BTreeSet::from([key(&p, "d", &[]).relation])),
            ..Default::default()
        },
    );
    assert!(plan.left_out().contains_key(&key(&p, "d", &[])));
    (p, plan)
}

#[test]
fn an_unused_escape_cannot_excuse_an_unrelated_proof_mismatch() {
    let (p, plan) = rejection_with_unused_escape();
    let r = key(&p, "r", &[]);
    let forged = plan.with_root(Block {
        steps: vec![Step::Settle {
            fact: r.clone(),
            value: true,
            hypothesis: false,
            promised: true,
            prerequisites: BTreeSet::new(),
            sources: BTreeSet::new(),
            definition: Expression {
                nodes: vec![Term::Read(key(&p, "i", &[]))],
                root: 0,
            },
        }],
        end: End::Rejected,
    });
    let inputs = BTreeMap::from([(key(&p, "i", &[]), false)]);
    for order in [Order::Semantic, Order::ReverseSemantic] {
        assert!(matches!(forged.execute(&inputs, order, 1 << 20),
            Err(ExecutionError::DefinitionMismatch(f)) if f == r));
    }
}

#[test]
fn replay_does_not_exempt_readers_of_an_unexecuted_escape() {
    let (p, plan) = rejection_with_unused_escape();
    let truth = Expression {
        nodes: vec![Term::Constant(true)],
        root: 0,
    };
    let forged = plan.with_root(Block {
        steps: vec![Step::Compute {
            fact: key(&p, "z", &[]),
            expression: truth.clone(),
            definition: truth,
            prerequisites: BTreeSet::new(),
            sources: BTreeSet::new(),
            covered: BTreeSet::new(),
            implied: vec![],
        }],
        end: End::Rejected,
    });
    let engine = prepared(&p);
    let input = BTreeMap::from([(ground(&p, "i", &[]), false)]);
    // The authored z = i AND d is false even though d is unset.
    assert!(validate(&engine, &Program::new(&p, &engine), &forged, &input).is_err());
}

#[test]
fn private_join_omissions_do_not_exempt_a_later_value_of_the_same_fact() {
    let p = loaded("input i(); relation h(); h() :- i(); relation r(); r() :- i();
        relation after(); after() :- h(); relation z(); z() :- r();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let plan = ready(&p, &Options::default());
    let h = key(&p, "h", &[]);
    let r = key(&p, "r", &[]);
    let after = key(&p, "after", &[]);
    let step = |k: &AtomKey| {
        steps_of(plan.root())
            .into_iter()
            .find(|s| matches!(s, Step::Compute {fact,..} if fact == k))
            .unwrap()
            .clone()
    };
    let mut omitted = step(&r);
    if let Step::Compute {
        expression,
        definition,
        covered,
        sources,
        ..
    } = &mut omitted
    {
        // The false arm omits r's dead rule. Its value is private.
        covered.append(sources);
        *expression = Expression {
            nodes: vec![Term::Constant(false)],
            root: 0,
        };
        *definition = expression.clone();
    }
    let joined = Step::Join {
        on: h.clone(),
        prerequisites: BTreeSet::from([h.clone()]),
        when_true: Some(vec![step(&after)]),
        when_false: Some(vec![omitted, step(&after)]),
        supplies: BTreeSet::from([after.clone()]),
    };
    let mut later = step(&r);
    if let Step::Compute { prerequisites, .. } = &mut later {
        prerequisites.insert(after);
    }
    let z = key(&p, "z", &[]);
    let proof = Step::Settle {
        fact: z.clone(),
        value: true,
        hypothesis: false,
        promised: true,
        definition: Expression {
            nodes: vec![Term::Read(r.clone())],
            root: 0,
        },
        prerequisites: BTreeSet::from([r.clone()]),
        sources: BTreeSet::new(),
    };
    let inputs = BTreeMap::from([(key(&p, "i", &[]), false)]);
    let wrong_proof = plan.clone().with_root(Block {
        steps: vec![step(&h), joined.clone(), later.clone(), proof],
        end: End::Complete,
    });
    for order in [Order::Semantic, Order::ReverseSemantic] {
        assert!(
            matches!(wrong_proof.execute(&inputs, order, 1<<20), Err(ExecutionError::DefinitionMismatch(f)) if f==z)
        );
    }
    // Independently corrupt the continuation's recorded computation and
    // definition. Only the comparison with the authored r = i can catch it.
    if let Step::Compute {
        expression,
        definition,
        ..
    } = &mut later
    {
        *expression = Expression {
            nodes: vec![Term::Constant(true)],
            root: 0,
        };
        *definition = expression.clone();
    }
    let wrong_value = plan.clone().with_root(Block {
        steps: vec![step(&h), joined, later],
        end: End::Complete,
    });
    let e = prepared(&p);
    assert!(
        validate(
            &e,
            &Program::new(&p, &e),
            &wrong_value,
            &BTreeMap::from([(ground(&p, "i", &[]), false)])
        )
        .is_err()
    );
}

#[test]
fn a_clean_conjunct_can_decide_a_fact_with_an_omitted_prerequisite() {
    let p = loaded("input i(); relation h(); h() :- i();
        relation d(); d() :- i(); d() :- d(), !h();
        relation r(); r() :- i(), d(); relation z(); z() :- r();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let plan = ready(
        &p,
        &Options {
            hypothesis_settles: Some(BTreeSet::from([key(&p, "d", &[]).relation])),
            ..Default::default()
        },
    );
    let z = key(&p, "z", &[]);
    let mut root = plan.root().clone();
    let target = root
        .steps
        .iter_mut()
        .find(|s| matches!(s,Step::Compute{fact,..} if fact==&z))
        .unwrap();
    if let Step::Compute {
        prerequisites,
        definition,
        sources,
        ..
    } = target
    {
        *target = Step::Settle {
            fact: z.clone(),
            value: true,
            hypothesis: false,
            promised: true,
            prerequisites: prerequisites.clone(),
            definition: definition.clone(),
            sources: sources.clone(),
        };
    }
    let forged = plan.with_root(root);
    let inputs = BTreeMap::from([(key(&p, "i", &[]), false)]);
    for order in [Order::Semantic, Order::ReverseSemantic] {
        assert!(
            matches!(forged.execute(&inputs,order,1<<20),Err(ExecutionError::DefinitionMismatch(f)) if f==z)
        );
    }
}

#[test]
fn a_carried_choice_cannot_hide_a_classification_witness() {
    let p = loaded("input i(); relation guard(); guard() :- i();
        relation choice(); choice() :- i(); relation h(); h() :- i();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let e = prepared(&p);
    let [i, guard, choice, h] = ["i", "guard", "choice", "h"].map(|n| ground(&p, n, &[]));
    let mut path = PlanPath {
        computed: vec![
            (
                guard.clone(),
                PathFormula {
                    nodes: vec![PathTerm::Read(i.clone())],
                    root: 0,
                },
            ),
            (
                h.clone(),
                PathFormula {
                    nodes: vec![PathTerm::Constant(false)],
                    root: 0,
                },
            ),
        ],
        guarded: vec![(choice, false, guard, true)],
        ..Default::default()
    };
    // In an interpretation question the carried choice excludes i=true.
    assert!(matches!(
        e.plan_exists(&path, std::slice::from_ref(&h), &[], PlanHypothesis::Holds)
            .unwrap(),
        Search::None
    ));
    // Classification of a computed rejection must still see that input.
    path.outcomes.push((h, false));
    assert!(
        matches!(e.plan_hypothesis(&path,true).unwrap(), Search::Exists(w) if w.present.contains(&i))
    );
}

#[test]
fn an_omitted_escape_alone_requires_the_rejection_verdict_check() {
    // s is computed without the escape, but its authored cone contains p
    // and q. On flag=true this cone has no model, while H's own cone
    // requires acceptance. Branching on s must not hide those inputs.
    let p = loaded("input flag(); input filler();
        relation x(); relation y(); x() :- y(), flag(); y() :- x(); y() :- flag();
        relation p(); relation q(); p() :- q(); q() :- !p(), flag();
        relation s(); s() :- flag(); s() :- filler(); s() :- s(), !h(), p();
        relation line(); line() :- s(), x(); relation extra(); extra() :- !s(), x();
        relation h(); h() :- flag(), x();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([key(&p, "s", &[]).relation])),
        covered_under_hypothesis: false,
        ..Default::default()
    };
    let flag = ground(&p, "flag", &[]);
    assert!(matches!(build(&p, &options), Build::Problems(problems)
        if problems.iter().any(|problem| matches!(problem, Problem::RejectionViolation{observation,..} if observation.present.contains(&flag)))));
}

#[test]
fn a_group_recheck_keeps_the_roots_of_its_already_answered_rows() {
    // The first row brings in e's equation, which excludes x=true from
    // this group's common scope, even when only the second row is retried.
    let p = loaded(
        "input x(); relation e(); e() :- x(), !e();
         relation c(); c() :- x();
         verification v { semantics: completion; assumptions: []; obligations: []; }",
    );
    let engine = prepared(&p);
    let atom = |n: &str| ground(&p, n, &[]);
    let groups = [
        (
            vec![],
            vec![vec![(atom("e"), false)], vec![(atom("x"), true)]],
        ),
        (vec![atom("c")], vec![vec![]]),
    ];
    let path = PlanPath::default();
    let own = engine
        .plan_exists_batch(&path, &groups[0].0, &groups[0].1, PlanHypothesis::Omitted)
        .unwrap();
    assert_eq!(own.answers, [Some(true), Some(false)]);
    let (grouped, _) = engine
        .plan_exists_groups(&path, &groups, PlanHypothesis::Omitted)
        .unwrap();
    assert_eq!(grouped[0].answers, own.answers);
}

#[test]
fn a_cycle_choice_must_not_export_a_contradictory_rejected_terminal() {
    // The alias keeps this rule live with the CLI's escape option on.
    // For x=false and r=true, H requires rejection. Choosing readable
    // at the root instead computes H=true before the split on offered.
    let p = loaded(&SELF_ESCAPE.replace(
        "readable() :- readable(), !accepted();",
        "relation alias(); alias() :- readable(); readable() :- alias(), !accepted();",
    ));
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([key(&p, "readable", &[]).relation])),
        converge_before_split: true,
        cycle_under_hypothesis: true,
        implied_premises: true,
        converge_once_per_frontier: true,
        implied_shape_memory: true,
        cycle_probes: true,
        grouped_existence: true,
        batch_frontier_forcing: true,
        reuse_cycle_and_probes: true,
        retained_witnesses: true,
        ..Default::default()
    };
    let validation = build(
        &p,
        &Options {
            validate_lowering: true,
            ..options.clone()
        },
    );
    assert!(
        matches!(validation, Build::Problems(ref ps) if ps.iter().any(|problem|
        matches!(problem, Problem::LoweringViolation {promise: "check 2", ..})))
    );
    if let Build::Ready(plan) = build(&p, &options) {
        assert_eq!(validate_all(&p, &plan), 4);
    }
}
