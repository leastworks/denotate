//! Level-1 controls carried over from v7's recorded-fact suite. The routes,
//! readiness and acceptance programs ran with code attached to facts; v8 has
//! no calls (layer 2), so each program now runs through the layer-1 harness:
//! every step sees only its prerequisites and the inputs, every value agrees
//! with the checker, and every order of ready steps gives the same run. The
//! task suites' programs join them, each task result a free input. The
//! compatibility questions are checker tests and are unchanged.
mod layer_one;
use denotate_check::{GroundAtom, Limits, completion_query::*};
use denotate_plan::{
    Options,
    completion::{Build, Problem},
};
use layer_one::*;
use std::collections::{BTreeMap, BTreeSet};

const ROUTES: &str = "
    input admissible();
    input forward();
    relation force_both_waits();
    input a_blue();
    input b_red();
    input extra_green();
    relation accepted();
    accepted() :- admissible();
    relation a_needs_b();
    a_needs_b() :- !forward();
    a_needs_b() :- force_both_waits();
    relation b_needs_a();
    b_needs_a() :- forward();
    b_needs_a() :- force_both_waits();
    relation a(); relation b();
    relation passed_a(); passed_a() :- a(); passed_a() :- !a();
    relation passed_b(); passed_b() :- b(); passed_b() :- !b();
    a() :- !a_needs_b();
    a() :- a_needs_b(), passed_b();
    b() :- !b_needs_a();
    b() :- b_needs_a(), passed_a();
    relation blue(); blue() :- a(), a_blue();
    relation red(); red() :- b(), b_red();
    relation extend(); extend() :- blue();
    relation green(); green() :- extend(), extra_green();
    relation passed_extend(); passed_extend() :- extend(); passed_extend() :- !extend();
    relation inspect(); inspect() :- passed_a(), passed_b(), passed_extend();
    verification v {
        semantics: completion;
        hypothesis: accepted;
        decisions: [a, b, extend, inspect, blue, red, green];
        assumptions: [];
        obligations: [];
    }";
const XOR_ROUTE: &str = "input x(); input y(); relation forward();
    forward() :- x(), !y(); forward() :- !x(), y();";

const READINESS: &str = "
    sort Step;
    const lookup, append, inspect: Step;
    sort Element;
    const x: Element;
    input message_flow();
    input message_blue();
    input enable_lookup();
    input enable_append();
    input lookup_blue();
    input append_blue();
    input inspected();
    relation ready(step: Step);
    ready(lookup) :- !message_flow(), enable_lookup();
    ready(append) :- !message_flow(), enable_append();
    relation writer_resolved(step: Step);
    writer_resolved(lookup) :- ready(lookup);
    writer_resolved(lookup) :- !ready(lookup);
    writer_resolved(append) :- ready(append);
    writer_resolved(append) :- !ready(append);
    relation element_settled(element: Element);
    element_settled(x) :- message_flow();
    element_settled(x) :- !message_flow(), writer_resolved(lookup), writer_resolved(append);
    ready(inspect) :- element_settled(x);
    relation x_blue();
    x_blue() :- message_flow(), message_blue();
    x_blue() :- ready(lookup), lookup_blue();
    x_blue() :- ready(append), append_blue();
    relation receipt();
    receipt() :- ready(inspect), inspected();
    // ORDER
    verification v {
        semantics: completion;
        decisions: [];
        assumptions: [];
        obligations: [];
    }";
/// A second, explicit description of the order. Never needed.
const LIBRARY_ORDER: &str = "
    relation reads_whole(step: Step, element: Element);
    reads_whole(inspect, x);
    relation may_write(step: Step, element: Element);
    may_write(lookup, x);
    may_write(append, x);
    relation after_step(reader: Step, writer: Step);
    after_step(R, W) :- reads_whole(R, E), may_write(W, E);";

fn pairs(n: usize) -> String {
    let mut src = String::new();
    for i in 1..=n {
        src += &format!(
            "input c{i}(); relation x{i}(); relation y{i}();
             x{i}() :- c{i}(), !y{i}(); y{i}() :- !c{i}(), !x{i}();\n"
        );
    }
    src + "relation both(); both() :- x1(), !y2();
        verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }"
}
const ACCEPTANCE: &str = "
    input x(); input g(); input r1();
    relation applies(); applies() :- g();
    relation h(); h() :- x(), applies(), r1();
    verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }";
fn lookup(ready: &str) -> String {
    format!(
        "input eligible(); input lookup_answer(); input enabled(); input r();
         relation base(); base();
         relation lookup_ready(); {ready}
         relation accepted(); accepted() :- eligible(), lookup_ready(), lookup_answer();
         relation receipt(); receipt() :- r();
         verification v {{ semantics: completion; hypothesis: accepted; decisions: []; assumptions: []; obligations: []; }}"
    )
}

const FUNDING: &str = "
    input code_200(); input f_carried(); input f_ten(); input review_result();
    relation f_expected(); relation f_readable(); relation f_is_ten();
    f_readable() :- f_carried(), f_expected();
    f_is_ten() :- f_readable(), f_ten();
    relation funding(); funding() :- code_200(), f_is_ten();
    relation auth(); auth() :- !code_200();
    f_expected() :- funding();
    relation leaf(); leaf() :- funding(); leaf() :- auth();
    relation review_applies(); review_applies() :- funding();
    relation outcome(); outcome() :- review_applies(), review_result();
    verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }";

/// What lowering validation finds for a recorded control.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Expected {
    /// A plan valid on every permitted assignment.
    Ready,
    /// A free input alone guards a cycle.
    Blocked,
    /// The designation of this fact breaks check 2: validation stops.
    Violation(&'static str),
}
/// Plans every program and validates it on every permitted assignment, or
/// expects the path to block where a free input alone guards a cycle, or a
/// designation's promise to fail.
fn plan_or_block(name: &str, text: &str, settles: &[&str], expected: Expected) {
    let p = loaded(text);
    let options = Options {
        validate_lowering: true,
        hypothesis_settles: Some(
            settles
                .iter()
                .map(|r| key(&p, r, &[]).relation)
                .collect::<BTreeSet<_>>(),
        ),
        ..Default::default()
    };
    match build(&p, &options) {
        Build::Ready(plan) => {
            assert!(
                expected == Expected::Ready,
                "{name}: expected {expected:?}\n{}",
                outline(plan.root())
            );
            validate_all(&p, &plan);
            branches_on_derived(&plan);
        }
        Build::Problems(problems) => match expected {
            Expected::Blocked => assert!(
                problems
                    .iter()
                    .all(|p| matches!(p, Problem::Blocked { .. })),
                "{name}: {problems:#?}"
            ),
            Expected::Violation(fact) => assert!(
                matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "check 2", literals, .. }]
                    if literals.iter().any(|(k, _)| *k == key(&p, fact, &[]))),
                "{name}: {problems:#?}"
            ),
            Expected::Ready => panic!("{name}: {problems:#?}"),
        },
        other => panic!("{name}: {other:#?}"),
    }
}

#[test]
fn recorded_controls_plan_at_level_one() {
    let slotted = |text: &str, flags: &[&str]| {
        let mut out = text.to_owned();
        for f in flags {
            out = out.replace(
                &format!("input {f}();"),
                &format!("input {f}_raw(); relation {f}(); {f}() :- {f}_raw();"),
            );
        }
        out
    };
    let readiness = READINESS.replace("// ORDER", "");
    let explicit = READINESS.replace("// ORDER", LIBRARY_ORDER);
    for (name, text, settles, expected) in [
        ("routes", ROUTES.to_owned(), &[][..], Expected::Ready),
        (
            "xor route",
            ROUTES.replace("input forward();", XOR_ROUTE),
            &[],
            Expected::Ready,
        ),
        (
            "both waits",
            ROUTES.replace("relation force_both_waits();", "input force_both_waits();"),
            &[],
            Expected::Ready,
        ),
        ("readiness", readiness, &[], Expected::Ready),
        (
            "readiness with an explicit order",
            explicit,
            &[],
            Expected::Ready,
        ),
        ("acceptance", ACCEPTANCE.to_owned(), &[], Expected::Ready),
        // Guarded even loops on free inputs: v7 split on c1, c2.
        ("pairs", pairs(2), &[], Expected::Blocked),
        (
            "pairs (read)",
            slotted(&pairs(2), &["c1", "c2"]),
            &[],
            Expected::Ready,
        ),
        (
            "lookup",
            lookup(
                "lookup_ready() :- enabled(), lookup_ready(); lookup_ready() :- enabled(), !lookup_ready();",
            ),
            &["lookup_ready"],
            Expected::Violation("lookup_ready"),
        ),
        (
            "lookup (read)",
            slotted(
                &lookup(
                    "lookup_ready() :- enabled(), lookup_ready(); lookup_ready() :- enabled(), !lookup_ready();",
                ),
                &["enabled", "eligible"],
            ),
            &["lookup_ready"],
            // Read through slots, the planner splits on enabled first (A8):
            // the choice is made where its promise holds.
            Expected::Ready,
        ),
        (
            "funding",
            FUNDING.to_owned(),
            &["f_expected"],
            Expected::Violation("f_expected"),
        ),
        (
            "funding (read)",
            slotted(FUNDING, &["code_200", "f_carried", "f_ten"]),
            &["f_expected"],
            // Read through slots, the planner splits first (A8).
            Expected::Ready,
        ),
    ] {
        plan_or_block(name, &text, settles, expected);
    }
}

/// Programs of v7's task suites (task calls were layer 2 and are gone): each
/// result is a free input here.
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
const SHARED: &str = "\
    input a();input b();input c();input xa();input xb();input xc();\
    input ra();input rb();input rc();input merged();\
    relation on_a();on_a():-a();relation on_b();on_b():-b();relation on_c();on_c():-c();\
    relation seen_a();seen_a():-on_a(),ra();relation seen_b();seen_b():-on_b(),rb();\
    relation seen_c();seen_c():-on_c(),rc();\
    relation out();out():-merged();relation both();both():-seen_a(),seen_b();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
const CROSS: &str = "\
    input kind();input fa_out();input fb_out();\
    relation fa_arg();fa_arg():-kind();fa_arg():-!kind(),fb_out();\
    relation fb_arg();fb_arg():-!kind();fb_arg():-kind(),fa_out();\
    relation oa();oa():-fa_out();relation ob();ob():-fb_out();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
const MESSAGE_PORT: &str = "\
    sort Port;const lookup_code:Port;\
    input kind();input has_code();input code();input found();\
    relation lookup_on();lookup_on():-kind();\
    relation recognized();recognized():-lookup_on(),found();\
    relation h();h():-has_code(),recognized();\
    relation missing(p:Port);missing(lookup_code):-lookup_on(),!has_code();\
    obligation supplied:empty(missing);\
    relation unsent();unsent():-kind(),!has_code();\
    assumption sent:empty(unsent);\
    verification processing{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[supplied];}\
    verification invocation{semantics:completion;decisions:[];assumptions:[];obligations:[supplied];}\
    verification contract{semantics:completion;decisions:[];assumptions:[sent];obligations:[supplied];}";
const MUTUAL: &str = "\
    sort Port;const fa_in,fb_in:Port;\
    input oa();input ob();relation always();always();\
    relation fa_on();fa_on():-always();relation fb_on();fb_on():-always();\
    relation missing(p:Port);missing(fa_in):-fa_on(),!fb_on();missing(fb_in):-fb_on(),!fa_on();\
    obligation supplied:empty(missing);\
    verification ports{semantics:completion;decisions:[];assumptions:[];obligations:[supplied];}";
const DESTINATION: &str = "\
    input a();input b();input p();\
    input a_v0();input a_v1();input b_v0();input b_v1();input p_v0();input p_v1();\
    relation a_on();a_on():-a();relation b_on();b_on():-b(),!a();relation p_on();p_on():-p();\
    relation d_v0();d_v0():-a_on(),a_v0();d_v0():-b_on(),b_v0();d_v0():-p_on(),p_v0();\
    relation d_v1();d_v1():-a_on(),a_v1();d_v1():-b_on(),b_v1();d_v1():-p_on(),p_v1();\
    relation d_present();d_present():-d_v0();d_present():-d_v1();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
const DESTINATION_REFERENCE: &str = "\
    input a();input b();input p();input r_v0();input r_v1();input c_v0();input c_v1();\
    relation a_on();a_on():-a();relation b_on();b_on():-b(),!a();relation p_on();p_on():-p();\
    relation computes();computes():-a_on();computes():-b_on();\
    relation d_v0();d_v0():-computes(),r_v0();d_v0():-p_on(),c_v0();\
    relation d_v1();d_v1():-computes(),r_v1();d_v1():-p_on(),c_v1();\
    relation d_present();d_present():-d_v0();d_present():-d_v1();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
const PARTIAL_CLASSIFICATION: &str = "\
    input x();input r();relation g();relation d();\
    g():-!d();d():-!x();d():-g(),!x();\
    relation odd();odd():-!odd(),!x();relation h();h():-g(),r(),!odd();\
    verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";
const PROGRAM: &str = "\
    input x();input g();input g2();input r1();input r2();input s();input w_out();\
    relation h();h():-x(),g(),r1();\
    verification v{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";
const ELEMENT: &str = "\
    input run_whole();input run_partial();input run_reader();\
    input whole_a();input whole_b();input part_b();input observed();input also_seen();\
    relation has_a();has_a():-run_whole(),whole_a();\
    relation has_b();has_b():-run_whole(),whole_b();has_b():-run_partial(),part_b();\
    relation seen();seen():-run_reader(),observed();\
    verification v{semantics:completion;decisions:[];assumptions:[];obligations:[];}";

#[test]
fn task_programs_plan_at_level_one() {
    for (name, text) in [
        ("control", CONTROL),
        ("shared", SHARED),
        ("cross", CROSS),
        ("mutual", MUTUAL),
        // Its first verification: processing under H.
        ("message port", MESSAGE_PORT),
        ("destination", DESTINATION),
        ("destination reference", DESTINATION_REFERENCE),
        ("applicable", PROGRAM),
        ("element", ELEMENT),
    ] {
        plan_or_block(name, text, &[], Expected::Ready);
    }
    // odd :- !odd, !x has no value where x is false.
    let p = loaded(PARTIAL_CLASSIFICATION);
    let Build::Problems(problems) = build(&p, &Options::default()) else {
        panic!("classification no-meaning blocks export")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::NoMeaning { .. }]),
        "{problems:#?}"
    );
}

/// Independent enumeration for the joint-compatibility query: every input
/// assignment extending `pins`, and for each, whether some assignment of the
/// derived atoms satisfies every completion equation and `literals`.
/// Returns the input assignments with no such interpretation.
fn uncovered(
    engine: &Engine,
    pins: &[(GroundAtom, bool)],
    literals: &[(GroundAtom, bool)],
) -> Vec<BTreeMap<GroundAtom, bool>> {
    let g = engine.original_program();
    let inputs: Vec<GroundAtom> = g.input_atoms().cloned().collect();
    let derived: Vec<GroundAtom> = g.atoms().filter(|a| !inputs.contains(a)).cloned().collect();
    let rules: Vec<_> = g.rules().collect();
    let mut out = vec![];
    for bits in 0..(1u32 << inputs.len()) {
        let world: BTreeMap<GroundAtom, bool> = inputs
            .iter()
            .enumerate()
            .map(|(i, a)| (a.clone(), bits & (1 << i) != 0))
            .collect();
        if pins.iter().any(|(a, v)| world[a] != *v) {
            continue;
        }
        let covered = (0..(1u32 << derived.len())).any(|d| {
            let mut v = world.clone();
            for (i, a) in derived.iter().enumerate() {
                v.insert(a.clone(), d & (1 << i) != 0);
            }
            let holds = |x: &GroundAtom| v[x];
            derived.iter().all(|a| {
                let body = rules.iter().filter(|r| r.head.atom == *a).any(|r| {
                    r.body.iter().all(|l| {
                        holds(&l.term.atom)
                            == matches!(l.polarity, denotate_check::Polarity::Positive)
                    })
                });
                body == holds(a)
            }) && literals.iter().all(|(a, b)| v[a] == *b)
        });
        if !covered {
            out.push(world);
        }
    }
    out
}

#[test]
fn joint_compatibility_agrees_with_enumeration() {
    let program = |body: &str| {
        format!(
            "{body} verification v {{ semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }}"
        )
    };
    let cases: Vec<(&str, String, Vec<(&str, bool)>, Vec<(&str, bool)>)> = vec![
        // An empty conjunction is ordinary classification totality.
        (
            "odd loop, empty",
            program("input bad(); relation x(); x() :- !x(), bad(); relation h(); h() :- x();"),
            vec![],
            vec![],
        ),
        // An acyclic definition queried against a value it can contradict.
        (
            "acyclic admission true",
            program(
                "input eligible(); relation admission(); admission() :- eligible(); relation h(); h() :- admission();",
            ),
            vec![],
            vec![("admission", true)],
        ),
        (
            "acyclic admission false",
            program(
                "input eligible(); relation admission(); admission() :- eligible(); relation h(); h() :- admission();",
            ),
            vec![],
            vec![("admission", false)],
        ),
        (
            "acyclic admission true, eligible pinned",
            program(
                "input eligible(); relation admission(); admission() :- eligible(); relation h(); h() :- admission();",
            ),
            vec![("eligible", true)],
            vec![("admission", true)],
        ),
    ];
    let two = program(
        "input eligible(); relation a1(); a1() :- a1(); relation a2(); a2() :- a2();
         relation c(); c() :- a1(), a2(), !eligible(), !c();
         relation h(); h() :- a1(), a2(), !c();",
    );
    let negative = program(
        "input x(); input z(); relation p(); p() :- p(), x(); p() :- z(); relation h(); h() :- !p();",
    );
    let mut cases = cases;
    // H itself can be an input. Without H both of its values are permitted,
    // and the classification equations need no producer to support either.
    for value in [false, true] {
        cases.push((
            "free input literal",
            program("input h();"),
            vec![],
            vec![("h", value)],
        ));
    }
    // Each admission alone is possible; together they exclude eligible=false.
    cases.push((
        "first admission alone",
        two.clone(),
        vec![],
        vec![("a1", true)],
    ));
    cases.push((
        "second admission alone",
        two.clone(),
        vec![],
        vec![("a2", true)],
    ));
    cases.push((
        "both admissions",
        two.clone(),
        vec![],
        vec![("a1", true), ("a2", true)],
    ));
    cases.push((
        "negative literal",
        negative.clone(),
        vec![],
        vec![("p", false)],
    ));
    cases.push((
        "negative literal, z pinned false",
        negative.clone(),
        vec![("z", false)],
        vec![("p", false)],
    ));
    let mut seen = BTreeSet::new();
    for (label, text, pins, literals) in &cases {
        let p = loaded(text);
        let Preparation::Ready(engine) = Engine::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            p.corpus.verifications().next().unwrap().id,
            &Limits::default(),
            QueryLimits::default(),
        )
        .unwrap() else {
            panic!("not prepared")
        };
        let pins: Vec<(GroundAtom, bool)> =
            pins.iter().map(|(n, v)| (ground(&p, n, &[]), *v)).collect();
        let literals: Vec<(GroundAtom, bool)> = literals
            .iter()
            .map(|(n, v)| (ground(&p, n, &[]), *v))
            .collect();
        let expected = uncovered(&engine, &pins, &literals);
        let path: RuntimePath = pins.iter().cloned().collect();
        let answer = engine
            .planning_classification_compatible(&path, &literals, &CheckOptions::default())
            .unwrap();
        match answer {
            Search::None => assert!(
                expected.is_empty(),
                "{label}: proved, but {expected:?} have none"
            ),
            Search::Exists(world) => {
                assert!(
                    !expected.is_empty(),
                    "{label}: a world, but every message is covered"
                );
                // The world is an actual uncovered message.
                let inputs: BTreeMap<GroundAtom, bool> = engine
                    .original_program()
                    .input_atoms()
                    .map(|a| (a.clone(), world.present.contains(a)))
                    .collect();
                assert!(expected.contains(&inputs), "{label}: {inputs:?} is covered");
            }
            other => panic!("{label}: {other:?}"),
        }
        if literals.is_empty() {
            // Agrees with ordinary classification totality.
            let total = engine
                .planning_classification_total(&path, &CheckOptions::default())
                .unwrap();
            assert_eq!(
                matches!(total, Search::None),
                expected.is_empty(),
                "{label}"
            );
        }
        seen.insert((*label, expected.is_empty()));
    }
    // Both outcomes occur, and both admissions together fail where each alone holds.
    assert!(
        seen.contains(&("first admission alone", true))
            && seen.contains(&("both admissions", false))
    );
    assert!(
        seen.contains(&("negative literal", false))
            && seen.contains(&("negative literal, z pinned false", true))
    );
    // A cutoff gives no certificate.
    let p = loaded(&two);
    let Preparation::Ready(engine) = Engine::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        QueryLimits::default(),
    )
    .unwrap() else {
        panic!("not prepared")
    };
    let literals = vec![(ground(&p, "a1", &[]), true), (ground(&p, "a2", &[]), true)];
    let cut = engine
        .planning_classification_compatible(
            &RuntimePath::new(),
            &literals,
            &CheckOptions {
                max_worlds: 0,
                ..CheckOptions::default()
            },
        )
        .unwrap();
    assert!(matches!(cut, Search::Inconclusive(_)), "{cut:?}");
}

#[test]
fn compatibility_distinguishes_out_of_scope_from_known_false() {
    let p = loaded(
        "relation outside(); outside(); relation h();
         verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let Preparation::Ready(engine) = Engine::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        QueryLimits::default(),
    )
    .unwrap() else {
        panic!("not prepared")
    };
    for value in [false, true] {
        let result = engine.planning_classification_compatible(
            &RuntimePath::new(),
            &[(ground(&p, "outside", &[]), value)],
            &CheckOptions::default(),
        );
        assert!(
            matches!(result, Err(denotate_check::CheckError::InvalidRequest(_))),
            "{result:?}"
        );
    }
    // The hypothesis itself belongs to the cone even when it has no producers.
    for value in [false, true] {
        let answer = engine
            .planning_classification_compatible(
                &RuntimePath::new(),
                &[(ground(&p, "h", &[]), value)],
                &CheckOptions::default(),
            )
            .unwrap();
        assert!(
            matches!(
                (value, &answer),
                (false, Search::None) | (true, Search::Exists(_))
            ),
            "{answer:?}"
        );
    }
}
