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
    let plan = ready(&p, &Options::default());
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
    assert_eq!(plan.to_json()["version"], 8);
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
    let Build::Problems(problems) = build(&p, &validated) else {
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
fn without_the_escape_rule_designation_supplies_it() {
    // Designating expected relaxes a chosen expectation to `d ⇒ B ∨ ¬H` in
    // the questions that leave H open. The lowering without its escape rule
    // plans in both modes, still reads f on a rejected 200/7 run with
    // expected(f) unsupported, and agrees with the escape lowering.
    let with = loaded(FIELDS);
    let without = loaded(&FIELDS.replace(ESCAPE, ""));
    for validate_lowering in [false, true] {
        let mut verdicts = vec![];
        for p in [&with, &without] {
            let plan = ready(
                p,
                &Options {
                    validate_lowering,
                    ..expectations(p)
                },
            );
            let e = prepared(p);
            let program = Program::new(p, &e);
            let expected_f = key(p, "expected", &["f", "processing"]);
            let seven = key(p, "element_value", &["f", "seven"]);
            let value = |e: &str, v: &str| ground(p, "message_value", &[e, v]);
            let mut by_world = vec![];
            for w in permitted(&e) {
                let (verdict, run) = validate(&e, &program, &plan, &w)
                    .unwrap_or_else(|m| panic!("{m} on {w:?}\n{}", outline(plan.root())));
                if w[&value("kind", "kind_200")] && w[&value("f", "seven")] {
                    assert_eq!(verdict, Verdict::Rejected, "200/7 {w:?}");
                    assert_eq!(run.values.get(&expected_f), Some(&true), "200/7 {w:?}");
                    assert_eq!(run.values.get(&seven), Some(&true), "200/7 {w:?}");
                }
                by_world.push(verdict);
            }
            verdicts.push(by_world);
        }
        assert_eq!(
            verdicts[0], verdicts[1],
            "validate_lowering {validate_lowering}"
        );
    }
}

#[test]
fn an_admission_check_2_rules_out_stops_validation_at_once() {
    let p = loaded(
        "input eligible(); input review_result();
         relation eligible_slot(); eligible_slot() :- eligible();
         relation admission(); admission() :- admission();
         relation review_applies(); review_applies() :- admission();
         relation conflict(); conflict() :- admission(), !eligible_slot(), !conflict();
         relation accepted();
         accepted() :- admission(), review_applies(), review_result(), !conflict();
         relation receipt(); receipt() :- review_result();
         verification v { semantics: completion; hypothesis: accepted;
                          decisions: []; assumptions: []; obligations: []; }",
    );
    // Check 1 chooses admission at the root, but without eligibility the
    // conflict equation has no interpretation: the first confirmed
    // counterexample stops validation, before any split could narrow it.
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
    let forged = steps_of(plan.root())
        .into_iter()
        .find_map(|s| match s {
            Step::Settle { fact, .. } if *fact == optional => Some(s.clone()),
            _ => None,
        })
        .expect("optional is proved on the accepting arm");
    let Step::Settle {
        fact,
        definition,
        sources,
        ..
    } = forged
    else {
        unreachable!()
    };
    let forged = Step::Settle {
        fact,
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
                max_nodes,
                ..Default::default()
            },
        )
    };
    assert!(matches!(budget(0), Build::Inconclusive(_)));
    assert!(matches!(budget(1), Build::Ready(_)));
    // The cycle control: a join with its arm steps, and the steps after it.
    let p = loaded(CYCLE);
    let plan = ready(&p, &Options::default());
    let size = steps_of(plan.root()).len();
    for (max_nodes, fits) in [(size - 1, false), (size, true)] {
        let options = Options {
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
fn a_carried_true_choice_may_lack_support_where_h_is_false() {
    // a = a ∧ (i ∨ ¬b): at i = false, j = k = true the carried a = true and
    // b = true have no authored interpretation, but h needs i, so H is false
    // there and the relaxed choice `a ⇒ B ∨ ¬H` holds. Both modes plan, and
    // the rejected runs replay with a unsupported.
    let p = loaded(&joined_choices("a() :- a(), i(); a() :- a(), !b();"));
    for validate_lowering in [true, false] {
        let plan = ready(&p, &designating_a_and_b(&p, validate_lowering));
        assert_eq!(validate_all(&p, &plan), 8);
    }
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
    let options = Options {
        sweep_questions: Some(1),
        ..Default::default()
    };
    let (build, events) = built_with_events(&p, &options);
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:#?}")
    };
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("fixed g = false at []"))
    );
    assert_eq!(validate_all(&p, &plan), 2);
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

/// Lesson 12 without its escape rule, plus a weight field that customs
/// supplies and only a duty reader consumes.
fn lesson_with_weight() -> String {
    assert_eq!(LESSON_12.matches(LESSON_12_ESCAPE).count(), 1);
    let mut text = LESSON_12.replace(LESSON_12_ESCAPE, "");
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
    // reads the customs block: it is computed by its rule, never chosen, so a
    // broken seal leaves it false and the duty reader never sees a weight.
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
                assert_eq!(run.values.get(&weight), Some(&false), "{w:?}");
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
fn lesson_12_plans_the_same_with_and_without_its_escape_rule() {
    let with = loaded(LESSON_12);
    let without = loaded(&LESSON_12.replace(LESSON_12_ESCAPE, ""));
    for validate_lowering in [false, true] {
        let mut verdicts = vec![];
        for p in [&with, &without] {
            let options = Options {
                validate_lowering,
                hypothesis_settles: Some(BTreeSet::from([key(p, "expected", &["seal"]).relation])),
                ..Default::default()
            };
            let plan = ready(p, &options);
            let e = prepared(p);
            let program = Program::new(p, &e);
            let worlds = permitted(&e);
            assert_eq!(worlds.len(), 16);
            verdicts.push(
                worlds
                    .iter()
                    .map(|w| {
                        validate(&e, &program, &plan, w)
                            .unwrap_or_else(|m| panic!("{m} on {w:?}\n{}", outline(plan.root())))
                            .0
                    })
                    .collect::<Vec<_>>(),
            );
        }
        assert_eq!(verdicts[0], verdicts[1]);
        assert_eq!(
            verdicts[0]
                .iter()
                .filter(|v| **v == Verdict::Accepted)
                .count(),
            5
        );
    }
}

#[test]
fn a_relaxed_choice_needs_h_false_and_keeps_its_lower_bound() {
    // d(s1) and d(s2) are instances of one designated relation, each true
    // exactly when i; H is i. g carries a choice of d(s1) where j holds.
    let p = loaded(
        "input i(); input j(); sort S; const s1, s2: S;
         relation g(); g() :- j();
         relation d(x: S); d(s1) :- i(); d(s2) :- i();
         relation h(); h() :- i();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let (i, j, g, h) = (
        ground(&p, "i", &[]),
        ground(&p, "j", &[]),
        ground(&p, "g", &[]),
        ground(&p, "h", &[]),
    );
    let (d1, d2) = (ground(&p, "d", &["s1"]), ground(&p, "d", &["s2"]));
    let on = |i_value: bool, j_value: bool| PlanPath {
        inputs: BTreeMap::from([(i.clone(), i_value), (j.clone(), j_value)]),
        ..Default::default()
    };
    let exists = |path: &PlanPath, literals: &[(GroundAtom, bool)]| {
        let scope: Vec<GroundAtom> = literals.iter().map(|(a, _)| a.clone()).collect();
        e.plan_exists(path, &scope, literals, PlanHypothesis::Unconstrained)
            .unwrap()
            .decided()
    };
    let chosen = |path: PlanPath| PlanPath {
        chosen: vec![d1.clone()],
        ..path
    };
    // Unsupported and true: only as a choice, and only with H false.
    assert!(!exists(&on(false, false), &[(d1.clone(), true)]));
    assert!(exists(&chosen(on(false, false)), &[(d1.clone(), true)]));
    assert!(!exists(
        &chosen(on(false, false)),
        &[(d1.clone(), true), (h.clone(), true)]
    ));
    // The unchosen instance keeps its equation.
    assert!(!exists(
        &chosen(on(false, false)),
        &[(d1.clone(), true), (d2.clone(), true)]
    ));
    // A true body still needs a true head.
    assert!(!exists(&chosen(on(true, false)), &[(d1.clone(), false)]));
    // A carried choice is relaxed on its arm only.
    let carried = |guard_value: bool, j_value: bool| PlanPath {
        computed: vec![(
            g.clone(),
            PathFormula {
                nodes: vec![PathTerm::Read(j.clone())],
                root: 0,
            },
        )],
        guarded: vec![(d1.clone(), true, g.clone(), guard_value)],
        ..on(false, j_value)
    };
    assert!(exists(&carried(true, true), &[(d1.clone(), true)]));
    assert!(!exists(&carried(true, false), &[(d1.clone(), true)]));
    assert!(!exists(&carried(false, true), &[(d1.clone(), true)]));
}

#[test]
fn a_relaxed_check_2_does_not_certify_classification_existence() {
    // d = i ∨ (j ∧ ¬d), H = i ∧ d, d designated. Every H-model has d true.
    // At i = false, j = true completion needs d = ¬d: no meaning. The
    // relaxed check 2 admits d = true with H false there, but the original
    // classification is still certified and blocks export. The root probe
    // is skipped, so only final certification can find it.
    let p = loaded(
        "input i(); input j(); relation d(); d() :- i(); d() :- j(), !d();
         relation h(); h() :- i(), d();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    for validate_lowering in [true, false] {
        let options = Options {
            validate_lowering,
            classification_probe: Some(0),
            hypothesis_settles: Some(BTreeSet::from([key(&p, "d", &[]).relation])),
            ..Options::default()
        };
        let (build, events) = built_with_events(&p, &options);
        let Build::Problems(problems) = build else {
            panic!("{build:#?}\n{events:?}")
        };
        let (i, j) = (ground(&p, "i", &[]), ground(&p, "j", &[]));
        assert!(
            matches!(problems.as_slice(), [Problem::NoMeaning { observation, .. }]
                if observation.absent.contains(&i) && observation.present.contains(&j)),
            "{problems:#?}\n{events:?}"
        );
        assert!(
            events.iter().any(|e| e.what == "probe skipped"),
            "{events:?}"
        );
    }
}

#[test]
fn split_depth_defaults_to_64_and_fixes_take_none() {
    let defaults = Options::default();
    assert_eq!((defaults.max_split_depth, defaults.max_splits), (64, 128));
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
                reason: Blocked::SplitDepth,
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
            events
                .iter()
                .any(|e| e.what.starts_with(&format!("fixed {g} = false at "))),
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
         a() :- i(), a(); a() :- i(), !a();
         b() :- i(), b(); b() :- i(), !b();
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
fn a_carried_choice_can_be_active_on_either_join_arm() {
    let p = loaded(
        "input i(); input j(); relation d(); d() :- i();
         relation g(); g() :- j(); relation h(); h() :- i();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let engine = prepared(&p);
    let (i, j, d, g) = (
        ground(&p, "i", &[]),
        ground(&p, "j", &[]),
        ground(&p, "d", &[]),
        ground(&p, "g", &[]),
    );
    for value in [false, true] {
        let path = PlanPath {
            inputs: BTreeMap::from([(i.clone(), false), (j.clone(), value)]),
            computed: vec![(
                g.clone(),
                PathFormula {
                    nodes: vec![PathTerm::Read(j.clone())],
                    root: 0,
                },
            )],
            guarded: vec![
                (d.clone(), true, g.clone(), true),
                (d.clone(), true, g.clone(), false),
            ],
            ..Default::default()
        };
        assert!(
            matches!(
                engine
                    .plan_exists(
                        &path,
                        std::slice::from_ref(&d),
                        &[],
                        PlanHypothesis::Unconstrained
                    )
                    .unwrap(),
                Search::Exists(_)
            ),
            "j={value}"
        );
    }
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
fn a_choice_carried_on_both_arms_keeps_each_arms_value() {
    // d = i, g = j, H = i, d designated. A join carries a choice of d on
    // both arms of g; on runs with i false H is false, so an unsupported true
    // d is allowed on whichever arm is active.
    let p = loaded(
        "input i(); input j(); relation d(); d() :- i();
         relation g(); g() :- j(); relation h(); h() :- i();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let engine = prepared(&p);
    let (i, j, d, g) = (
        ground(&p, "i", &[]),
        ground(&p, "j", &[]),
        ground(&p, "d", &[]),
        ground(&p, "g", &[]),
    );
    let carried = |on_true: bool, on_false: bool, inputs: BTreeMap<GroundAtom, bool>| PlanPath {
        inputs,
        computed: vec![(
            g.clone(),
            PathFormula {
                nodes: vec![PathTerm::Read(j.clone())],
                root: 0,
            },
        )],
        guarded: vec![
            (d.clone(), on_true, g.clone(), true),
            (d.clone(), on_false, g.clone(), false),
        ],
        ..Default::default()
    };
    let scope = std::slice::from_ref(&d);
    let forced = |path: &PlanPath| match engine
        .plan_forced(path, scope, &[], PlanHypothesis::Unconstrained, scope)
        .unwrap()
    {
        PathForced::Forced(f) => f,
        other => panic!("{other:?}"),
    };
    let total = |path: &PlanPath| {
        matches!(
            engine
                .plan_total(
                    path,
                    scope,
                    &[],
                    PlanHypothesis::Unconstrained,
                    &Default::default()
                )
                .unwrap(),
            Search::None
        )
    };
    // The same value on both arms: d is true on every run, with each input
    // fixed and over an unrestricted cover.
    for j_value in [false, true] {
        let path = carried(
            true,
            true,
            BTreeMap::from([(i.clone(), false), (j.clone(), j_value)]),
        );
        assert_eq!(forced(&path), vec![(d.clone(), true)], "j={j_value}");
        assert!(total(&path), "j={j_value}");
    }
    let open = carried(true, true, BTreeMap::new());
    assert_eq!(forced(&open), vec![(d.clone(), true)]);
    assert!(total(&open));
    // Opposite values: each arm keeps its own pin. With i false both are
    // permitted; d then follows j and is forced on neither side alone.
    let opposite = carried(true, false, BTreeMap::from([(i.clone(), false)]));
    assert!(forced(&opposite).is_empty());
    assert!(total(&opposite));
    for (j_value, value) in [(true, true), (false, false)] {
        let path = carried(
            true,
            false,
            BTreeMap::from([(i.clone(), false), (j.clone(), j_value)]),
        );
        assert_eq!(forced(&path), vec![(d.clone(), value)], "j={j_value}");
        assert!(
            !engine
                .plan_exists(
                    &path,
                    scope,
                    &[(d.clone(), !value)],
                    PlanHypothesis::Unconstrained
                )
                .unwrap()
                .decided(),
            "j={j_value}"
        );
    }
    // With i true the false arm's choice contradicts d's true body.
    let contradicted = carried(
        true,
        false,
        BTreeMap::from([(i.clone(), true), (j.clone(), false)]),
    );
    assert!(!total(&contradicted));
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
        max_splits: 0,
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
            .any(|e| e.what.starts_with("blocked []") && e.what.contains("under H 1")),
        "{events:?}"
    );
}
