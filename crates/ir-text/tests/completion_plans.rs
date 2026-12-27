//! Whole-program completion plans on small programs (plan 010). Each Ready plan
//! runs on every permitted assignment through the layer-1 harness. A refusal
//! names its reason: a fact the path cannot settle (with why), classification
//! no-meaning or ambiguity, or an invalid contract.
mod layer_one;
use denotate_check::{AtomKey, Limits};
use denotate_ir_text::LoadedProgram;
use denotate_plan::{
    Options, Order,
    completion::{Build, End, Outcome, Planner, Problem, Unsettled},
};
use layer_one::*;
use std::collections::{BTreeMap, BTreeSet};

const V: &str = "verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";
const N: &str =
    "verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
fn k(p: &LoadedProgram, name: &str) -> AtomKey {
    key(p, name, &[])
}
fn settling(p: &LoadedProgram, relations: &[&str]) -> Options {
    Options {
        validate_lowering: true,
        hypothesis_settles: Some(
            relations
                .iter()
                .map(|r| k(p, r).relation)
                .collect::<BTreeSet<_>>(),
        ),
        ..Default::default()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Expect {
    /// Ready; every run validates; this many splits.
    Ready(usize),
    /// Ready, ending in a proven rejection at the root.
    Rejected,
    /// Blocked: these facts stay open, every unsettled group for this reason.
    Blocked(&'static [&'static str], Why),
    NoMeaning,
    Ambiguous(&'static str),
    /// An accepted input with no whole-program model under H.
    ProcessingNoMeaning,
    /// Lowering validation stops: this promise ("ordinary totality" or
    /// "check 2") fails for this fact on some input.
    LoweringViolation(&'static str, &'static str),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Why {
    BothValues,
    /// Some group failed the checks under H.
    Hypothesis,
}
fn expect(text: &str, settles: &[&str], expected: Expect) {
    let p = loaded(text);
    let options = settling(&p, settles);
    let result = build(&p, &options);
    match (expected, result) {
        (Expect::Ready(splits), Build::Ready(plan)) => {
            validate_all(&p, &plan);
            assert_eq!(plan.splits(), splits, "{text}\n{}", outline(plan.root()));
        }
        (Expect::Rejected, Build::Ready(plan)) => {
            assert_eq!(plan.root().end, End::Rejected, "{text}");
            validate_all(&p, &plan);
        }
        (Expect::Blocked(facts, why), Build::Problems(problems)) => {
            let [
                Problem::Blocked {
                    facts: open,
                    unsettled,
                    ..
                },
            ] = problems.as_slice()
            else {
                panic!("{text}: {problems:#?}")
            };
            let names: BTreeSet<String> = open.iter().map(label).collect();
            let expected: BTreeSet<String> = facts.iter().map(|f| f.to_string()).collect();
            assert_eq!(names, expected, "{text}");
            let matches = |u: &Unsettled| match (why, u) {
                (Why::BothValues, Unsettled::BothValues) => true,
                (Why::Hypothesis, Unsettled::HypothesisChecks(_)) => true,
                _ => false,
            };
            assert!(
                match why {
                    Why::Hypothesis => unsettled.iter().any(|(_, u)| matches(u)),
                    _ => !unsettled.is_empty() && unsettled.iter().all(|(_, u)| matches(u)),
                },
                "{text}: {unsettled:?}"
            );
        }
        (Expect::ProcessingNoMeaning, Build::Problems(problems)) => assert!(
            matches!(problems.as_slice(), [Problem::ProcessingNoMeaning { .. }]),
            "{text}: {problems:#?}"
        ),
        (Expect::LoweringViolation(promise, fact), Build::Problems(problems)) => assert!(
            matches!(problems.as_slice(), [Problem::LoweringViolation { promise: found, literals, .. }]
                if *found == promise && literals.iter().any(|(a, _)| *a == k(&p, fact))),
            "{text}: {problems:#?}"
        ),
        (Expect::NoMeaning, Build::Problems(problems)) => assert!(
            matches!(problems.as_slice(), [Problem::NoMeaning { .. }]),
            "{text}: {problems:#?}"
        ),
        (Expect::Ambiguous(decision), Build::Problems(problems)) => {
            let [Problem::Ambiguous { differing, .. }] = problems.as_slice() else {
                panic!("{text}: {problems:#?}")
            };
            assert_eq!(differing.first(), Some(&k(&p, decision)), "{text}");
        }
        (expected, Build::Ready(plan)) => {
            panic!("{text}: expected {expected:?}\n{}", outline(plan.root()))
        }
        (expected, other) => panic!("{text}: expected {expected:?}, got {other:#?}"),
    }
}

#[test]
fn an_input_drives_rejection_and_the_export_is_deterministic() {
    let text = format!("input raw();relation h();h():-raw();relation out();out():-raw();{V}");
    let p = loaded(&text);
    let plan = ready(&p, &Options::default());
    assert_eq!(validate_all(&p, &plan), 2);
    for raw in [false, true] {
        for order in [Order::Semantic, Order::ReverseSemantic] {
            let e = plan
                .execute(&BTreeMap::from([(k(&p, "raw"), raw)]), order, 1000)
                .unwrap();
            assert_eq!(e.outcome == Outcome::Accepted, raw);
            assert_eq!(e.values[&k(&p, "out")], raw);
        }
    }
    assert!(
        plan.execute(&BTreeMap::new(), Order::Semantic, 1000)
            .is_err()
    );
    assert!(
        plan.execute(&BTreeMap::from([(k(&p, "raw"), true)]), Order::Semantic, 0)
            .is_err()
    );
    let json = plan.to_json();
    assert_eq!(json["version"], 10);
    assert_eq!(json["semantics"], "completion");
    assert_eq!(json, ready(&p, &Options::default()).to_json());
}

#[test]
fn self_support_settles_only_when_designated_under_h() {
    let text = format!("relation p();p():-p();relation h();h():-p();{V}");
    // Without a designation p :- p keeps both values; h reads it.
    expect(&text, &[], Expect::Blocked(&["h", "p"], Why::BothValues));
    // Under H p is true, and p = true is compatible on every run.
    expect(&text, &["p"], Expect::Ready(0));
    let p = loaded(&text);
    let plan = ready(&p, &settling(&p, &["p"]));
    let run = plan
        .execute(&BTreeMap::new(), Order::Semantic, 1000)
        .unwrap();
    assert_eq!(run.outcome, Outcome::Accepted);
    assert!(run.values[&k(&p, "p")]);
    // A guarded helper: designated, it is settled under H; h stays computed
    // from the input, so raw = false rejects.
    let text = format!(
        "input raw();relation p();p():-p();relation h();h():-raw(),p();relation out();out();{V}"
    );
    expect(&text, &["p"], Expect::Ready(0));
}

#[test]
fn rejection_no_meaning_and_contradictions_on_accepted_runs() {
    // H has no producer: the root is a proven rejection; bad stays open.
    expect(
        &format!("relation h();relation bad();bad():-!bad();{V}"),
        &[],
        Expect::Rejected,
    );
    // No classification interpretation at all blocks export (plan 010, Q3).
    expect(
        &format!("relation h();h():-!h();relation out();out();{V}"),
        &[],
        Expect::NoMeaning,
    );
    // An accepted run needs the whole program: bad has no value there, so
    // the blocked path reports the accepted input as processing no-meaning.
    expect(
        &format!(
            "input raw();relation h();h():-raw();relation out();out();relation bad();bad():-!bad();{V}"
        ),
        &[],
        Expect::ProcessingNoMeaning,
    );
    expect(
        &format!("input raw();relation h();h();relation p();p():-!raw();p():-raw(),!p();{V}"),
        &[],
        Expect::LoweringViolation("ordinary totality", "p"),
    );
}

#[test]
fn every_derived_fact_must_settle_whether_or_not_it_is_read() {
    // v7 planned only requested outputs; these facts now block the plan.
    for (text, facts) in [
        (
            format!("relation h();h();relation p();p():-p();relation out();out();{V}"),
            &["p"][..],
        ),
        (
            format!(
                "relation h();h();relation helper();helper():-helper();relation a();a():-helper();a():-!a();{V}"
            ),
            &["helper"],
        ),
        (
            format!(
                "sort S;const a,b:S;relation h();h();relation out(x:S);out(a);out(b):-out(b);{V}"
            ),
            &["out(b)"],
        ),
        (
            format!(
                "input i();relation f1();f1();relation c1();relation c2();c1():-!c2();c2():-!c1();relation out();out():-!f1(),c1();out():-i();{N}"
            ),
            &["c1", "c2"],
        ),
        (
            format!(
                "input g();input raw();relation h();h();relation u();u():-u();relation d();d():-g(),raw();d():-!g(),raw();d():-g(),!g(),u();{V}"
            ),
            &["u", "d"],
        ),
    ] {
        expect(&text, &[], Expect::Blocked(facts, Why::BothValues));
    }
}

#[test]
fn a_program_without_facts_or_hypothesis_is_complete() {
    let text = "sort S;const a,b:S;domain S=[b];relation out(x:S);verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
    expect(text, &[], Expect::Ready(0));
    let p = loaded(text);
    assert!(ready(&p, &Options::default()).facts().is_empty());
}

#[test]
fn selected_assumptions_restrict_inputs_and_invalid_contracts_block_plans() {
    expect(
        "input raw();relation h();h():-raw();relation out();out();assumption absent:empty(raw);verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[absent];obligations:[];}",
        &[],
        // Every fact settles from its rules; the one permitted run rejects.
        Expect::Ready(0),
    );
    let p = loaded(
        "input raw();relation h();h():-raw();relation out();out();assumption absent:empty(raw);assumption present:at_least_one(raw,group_by:());verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[absent,present];obligations:[];}",
    );
    assert!(matches!(
        build(&p, &Options::default()),
        Build::NoPermittedWorlds
    ));
    let p = loaded(
        "relation h();h();relation p();p():-p();relation out();out();assumption absent:empty(p);verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[absent];obligations:[];}",
    );
    let Build::Problems(problems) = build(&p, &Options::default()) else {
        panic!("an invalid contract blocks the plan")
    };
    assert!(matches!(problems.as_slice(), [Problem::Context(_)]));
}

#[test]
fn a_decision_that_varies_under_h_is_refused_as_ambiguous() {
    expect(
        "relation p();p():-p();relation q();q():-q();relation h();h():-p();h():-q();relation out();out();verification checks{semantics:completion;hypothesis:h;decisions:[p];assumptions:[];obligations:[];}",
        &[],
        Expect::Ambiguous("p"),
    );
    expect(
        "input i();relation h();h():-i();h():-b();relation b();b():-b(),i();verification checks{semantics:completion;hypothesis:h;decisions:[b];assumptions:[];obligations:[];}",
        &[],
        Expect::Ambiguous("b"),
    );
}

#[test]
fn an_oracle_allowance_of_zero_names_the_question_it_stopped() {
    let p = loaded(&format!(
        "input raw();relation h();h():-raw();relation out();out();{V}"
    ));
    let options = Options {
        max_oracle_calls: Some(0),
        ..Default::default()
    };
    assert!(matches!(build(&p, &options), Build::Problems(ps)
            if matches!(ps.as_slice(), [Problem::Undecided { question: "planning_classification_total", cause, .. }]
                if cause.resource == "oracle calls")));
}

#[test]
fn a_free_input_never_breaks_a_cycle() {
    // v7 split on the input; a cycle guarded only by a free input now blocks.
    for (text, facts) in [
        (
            format!(
                "input i();relation f();f();relation x();relation y();x():-f(),i(),!y();y():-f(),i(),!x();{N}"
            ),
            &["x", "y"][..],
        ),
        (
            format!(
                "input c();input d();relation x();relation y();relation z();relation w();x():-c(),!y();x():-c(),!c(),z();y():-!c(),!x();z():-d(),!w(),x();w():-!d(),!z(),x();{N}"
            ),
            &["x", "y", "z", "w"],
        ),
        (
            format!("input i();relation out();out():-out(),i();{N}"),
            &["out"],
        ),
        // Unique on each run, yet no derived fact separates the runs.
        (
            format!("input i();relation x();x():-x(),i();x():-i();{N}"),
            &["x"],
        ),
    ] {
        expect(&text, &[], Expect::Blocked(facts, Why::BothValues));
    }
    // Under H the guard is a raw input too: readable = true is incompatible
    // where tag is false, and nothing derived tells those runs apart.
    expect(
        &format!(
            "input tag();input g();relation h();relation readable();h():-tag(),readable();readable():-h();relation out();out():-g();{V}"
        ),
        &["readable"],
        // readable's choice under H fails check 2 where tag is false.
        Expect::LoweringViolation("check 2", "readable"),
    );
    // H says nothing about a: check 1 fails, so a stays open, in both modes.
    expect(
        &format!("input k();relation h();h():-k();relation a();a():-a();{V}"),
        &["a"],
        Expect::Blocked(&["a"], Why::Hypothesis),
    );
}

#[test]
fn a_cycle_guarded_by_a_settled_fact_is_joined_on_it() {
    // The guarded even loop: one join on the gate, x = c and y = !c.
    let text = format!(
        "input c();relation gc();gc():-c();relation x();relation y();x():-gc(),!y();y():-!gc(),!x();{N}"
    );
    expect(&text, &[], Expect::Ready(1));
    let p = loaded(&text);
    let plan = ready(&p, &Options::default());
    for c in [false, true] {
        let e = plan
            .execute(&BTreeMap::from([(k(&p, "c"), c)]), Order::Semantic, 10_000)
            .unwrap();
        assert_eq!((e.values[&k(&p, "x")], e.values[&k(&p, "y")]), (c, !c));
    }
    // A cycle partly settled by one gate is joined again on its remainder.
    expect(
        &format!(
            "input c();input d();relation gc();gc():-c();relation gd();gd():-d();relation x();relation y();relation z();relation w();x():-gc(),!y();x():-gc(),!gc(),z();y():-!gc(),!x();z():-gd(),!w(),x();w():-!gd(),!z(),x();{N}"
        ),
        &[],
        Expect::Ready(2),
    );
    // H itself is a guarded cycle: its gate splits it, and the even loop o/q
    // below joins on the same gate.
    expect(
        "input x();input y();relation gx();gx():-x();relation h();relation g();h():-gx(),!g();g():-!gx(),!h();relation o();relation q();o():-gx(),y();q():-gx(),!y();o():-!gx(),!q();q():-!gx(),!o();verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}",
        &[],
        Expect::Ready(1),
    );
}

#[test]
fn a_constant_proved_under_h_resimplifies_its_readers() {
    // Designated k is false under H (h :- !k); then d is false and x = p = i.
    let text = "input i();relation k();k():-k();relation h();h():-!k();relation d();d():-k();relation p();p():-!k(),i();relation x();x():-d(),x();x():-p();".to_owned()
        + V;
    expect(
        &text,
        &[],
        Expect::Blocked(&["h", "k", "d", "p", "x"], Why::BothValues),
    );
    expect(&text, &["k"], Expect::Ready(0));
    let p = loaded(&text);
    let plan = ready(&p, &settling(&p, &["k"]));
    for i in [false, true] {
        let e = plan
            .execute(&BTreeMap::from([(k(&p, "i"), i)]), Order::Semantic, 1000)
            .unwrap();
        assert_eq!(e.outcome, Outcome::Accepted);
        assert_eq!(e.values[&k(&p, "x")], i);
    }
}

#[test]
fn guarded_invalid_inputs_are_classification_no_meaning() {
    // v7 rejected these inputs at runtime (024.38); export now blocks.
    for text in [
        "input i();input j();input k();relation x();x():-j();x():-i(),!x();relation h();h():-!x(),k();relation out();out():-k();",
        "input s();relation a();a():-s(),!a();relation h();h():-!a();relation out();out():-a();",
        "input raw();relation a();relation b();a():-raw(),!a();a():-b(),raw();b():-raw(),!a();relation h();h():-!raw();h():-b();relation out();out();",
    ] {
        expect(&format!("{text}{V}"), &[], Expect::NoMeaning);
    }
    expect(
        "sort S;const s1,s2:S;input m(x:S);assumption one:at_most_one(m,group_by:());relation a();a():-m(s1),!a();relation b();b():-m(s2),b();b():-!m(s2);relation h();h():-!a(),b();relation out();out():-b();verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[one];obligations:[];}",
        &[],
        Expect::NoMeaning,
    );
}

/// Every pair of the eight one-rule equations for p and h over one input:
/// a Ready plan accepts exactly where C(H) has an interpretation with H, and
/// an accepted run's p is p's value in a whole-program interpretation with H.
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
            let Build::Ready(plan) = build(&p, &Options::default()) else {
                continue;
            };
            completed += 1;
            validate_all(&p, &plan);
            let id = |n: &str| p.corpus.relations().find(|r| r.name == n).unwrap().id;
            for raw in [false, true] {
                let mut accepted = BTreeSet::new();
                let mut scope = BTreeSet::from([id("h")]);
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
                let mut class_accepts = false;
                for bits in 0..4 {
                    let values = BTreeMap::from([
                        (id("raw"), raw),
                        (id("p"), bits & 1 != 0),
                        (id("h"), bits & 2 != 0),
                    ]);
                    let holds = |r| {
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
                    let class = ["p", "h"]
                        .iter()
                        .all(|n| !scope.contains(&id(n)) || holds(id(n)));
                    class_accepts |= class && values[&id("h")];
                    if values[&id("h")] && holds(id("p")) && holds(id("h")) {
                        accepted.insert(values[&id("p")]);
                    }
                }
                for order in [Order::Semantic, Order::ReverseSemantic] {
                    let run = plan
                        .execute(&BTreeMap::from([(k(&p, "raw"), raw)]), order, 10_000)
                        .unwrap();
                    assert_eq!(
                        run.outcome == Outcome::Accepted,
                        class_accepts,
                        "{left},{right},{raw}"
                    );
                    if run.outcome == Outcome::Accepted {
                        let value = run.values.get(&k(&p, "p")).copied().unwrap_or(false);
                        assert!(accepted.contains(&value), "{left},{right},{raw}");
                    }
                }
            }
        }
    }
    assert!(completed > 20, "{completed} complete plans");
}

#[test]
fn planning_needs_a_completion_verification() {
    let p = loaded(
        "relation out();out();verification checks{decisions:[];assumptions:[];obligations:[];}",
    );
    assert!(
        Planner::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            p.corpus.verifications().next().unwrap().id,
            &Limits::default(),
            Default::default(),
        )
        .is_err()
    );
}
