//! Layer 1 controls (harness in `layer_one/mod.rs`): descriptor-free plans,
//! every free variable given, checked against the checker and structurally.
mod layer_one;
use denotate_check::{AtomKey, GroundAtom};
use denotate_plan::{
    Options,
    completion::{Build, Problem},
};
use layer_one::*;
use std::collections::{BTreeMap, BTreeSet};

/// The stip example: a message slot admitted by a block, a task applying
/// when it holds yes, and the task's port read into the workspace only where
/// the task computed it.
const STIP: &str = "
    sort Element; sort Value; sort Block; sort Task; sort Output;
    relation candidate(element: Element, value: Value);
    relation block_holds(block: Block);
    relation block_gives(block: Block, element: Element);
    relation block_triggers(block: Block, task: Task);
    relation whole_output(output: Output, task: Task, element: Element);
    relation port_candidate(element: Element, value: Value);
    port_candidate(E, V) :- whole_output(_, _, E), candidate(E, V);
    input message_value(element: Element, value: Value) within candidate;
    input field_result(element: Element, value: Value) within port_candidate;
    relation given(element: Element);
    given(E) :- block_gives(B, E), block_holds(B);
    relation precondition_holds(task: Task);
    relation task_applies(task: Task);
    task_applies(T) :- block_triggers(B, T), block_holds(B), precondition_holds(T);
    relation computes(element: Element);
    computes(E) :- whole_output(_, T, E), task_applies(T);
    relation element_value(element: Element, value: Value);
    element_value(E, V) :- given(E), message_value(E, V);
    element_value(E, V) :- computes(E), field_result(E, V);
    const stip_requested, stip_decision: Element;
    const yes, no, approve, decline: Value;
    const s_root: Block; const compute_stip: Task; const compute_stip_out: Output;
    candidate(stip_requested, yes); candidate(stip_requested, no);
    candidate(stip_decision, approve); candidate(stip_decision, decline);
    block_holds(s_root);
    block_gives(s_root, stip_requested);
    block_triggers(s_root, compute_stip);
    precondition_holds(compute_stip) :- element_value(stip_requested, yes);
    whole_output(compute_stip_out, compute_stip, stip_decision);
    verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_skipped_writer_leaves_the_workspace_empty_whatever_its_port() {
    let p = loaded(STIP);
    let engine = prepared(&p);
    let rules = Rules::new(&p, &engine);
    let outputs: Vec<GroundAtom> = [("stip_decision", "approve"), ("stip_decision", "decline")]
        .iter()
        .map(|(e, v)| ground(&p, "element_value", &[e, v]))
        .collect();
    for gated in [false, true] {
        let options = Options {
            gated_splits: gated,
            ..Options::default()
        };
        let Build::Ready(plan) = build(&p, &outputs, &options) else {
            panic!("no plan")
        };
        // The gate stays: the workspace value waits for computes.
        let computes = key(&p, "computes", &["stip_decision"]);
        for v in ["approve", "decline"] {
            let id = key(&p, "element_value", &["stip_decision", v]);
            let node = plan
                .nodes()
                .into_iter()
                .find(|n| n.id == id)
                .expect("a node");
            assert!(node.inputs.contains(&computes), "{gated}: {v}");
        }
        let mut cache = BTreeMap::new();
        let mut skipped = 0;
        for obs in observations(&engine) {
            let (v, t) = check(&p, &engine, &rules, &plan, &obs, &mut cache);
            assert!(v.failures.is_empty(), "{gated} {obs:?}: {:?}", v.failures);
            // No split on the port anywhere.
            assert!(!t.unjustified.iter().any(|u| u.contains("field_result")));
            let yes = obs[&ground(&p, "message_value", &["stip_requested", "yes"])];
            if !yes {
                skipped += 1;
                for v in ["approve", "decline"] {
                    let k = key(&p, "element_value", &["stip_decision", v]);
                    assert_eq!(t.processing.get(&k).copied().unwrap_or(false), false);
                }
            }
        }
        assert!(skipped > 0);
    }
}

/// k4 and its variants (see completion_recorded.rs), descriptor-free: the
/// review answer is a free variable read next to its guard.
const FUNDING: &str = "
    input mti_200(); input f_carried(); input f_ten(); input review_result();
    relation f_given(); relation f_readable(); relation f_is_ten();
    f_readable() :- f_carried(), f_given();
    f_is_ten() :- f_readable(), f_ten();
    relation funding(); funding() :- mti_200(), f_is_ten();
    relation auth(); auth() :- !mti_200();
    f_given() :- funding();
    relation leaf(); leaf() :- funding(); leaf() :- auth();
    relation review_applies(); review_applies() :- funding();
    relation outcome(); outcome() :- review_applies(), review_result();
    verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }";

fn controls() -> Vec<(&'static str, String, &'static str, &'static [&'static str])> {
    let k4b = FUNDING.replace(
        "leaf() :- funding();",
        "leaf() :- funding(), review_applies(), review_result();",
    );
    let k4b_indirect = k4b.replace(
        "review_applies() :- funding();",
        "review_applies() :- f_readable();",
    );
    let third = k4b
        .replace(
            "relation leaf();",
            "input g(); relation third(); third() :- mti_200(), g(); relation leaf(); leaf() :- third();",
        )
        .replace("funding() :- mti_200(), f_is_ten();", "funding() :- mti_200(), !g(), f_is_ten();");
    vec![
        ("k4", FUNDING.to_owned(), "outcome", &["f_given"]),
        ("k4b direct", k4b, "outcome", &["f_given"]),
        ("k4b indirect", k4b_indirect, "outcome", &["f_given"]),
        ("third 200 schema", third, "outcome", &["f_given"]),
        (
            "two admissions",
            "input ten(); input review_result();
             relation first(); relation second();
             first() :- second(); second() :- first(), ten();
             relation review_applies(); review_applies() :- first();
             relation leaf(); leaf() :- first(), review_applies(), review_result();
             verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }"
                .to_owned(),
            "leaf",
            &["first", "second"],
        ),
        (
            "provisional false under negation",
            "input x(); input y(); input z(); input review_result();
             relation p(); p() :- p(), x(); p() :- z();
             relation review_applies(); review_applies() :- !p(), y();
             relation leaf(); leaf() :- !p(), review_applies(), review_result();
             verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }"
                .to_owned(),
            "leaf",
            &["p"],
        ),
        (
            "admission excluded by a downstream equation",
            "input eligible(); input review_result();
             relation admission(); admission() :- admission();
             relation review_applies(); review_applies() :- admission();
             relation conflict(); conflict() :- admission(), !eligible(), !conflict();
             relation leaf(); leaf() :- admission(), review_applies(), review_result(), !conflict();
             verification v { semantics: completion; hypothesis: leaf; decisions: []; assumptions: []; obligations: []; }"
                .to_owned(),
            "leaf",
            &["admission"],
        ),
        (
            "lookup",
            "input eligible(); input lookup_answer(); input enabled();
             relation lookup_ready();
             lookup_ready() :- enabled(), lookup_ready(); lookup_ready() :- enabled(), !lookup_ready();
             relation accepted(); accepted() :- eligible(), lookup_ready(), lookup_answer();
             verification v { semantics: completion; hypothesis: accepted; decisions: []; assumptions: []; obligations: []; }"
                .to_owned(),
            "accepted",
            &[],
        ),
    ]
}

/// Lowering style: each message flag `f` is read only through a slot rule
/// `f_slot() :- slots_given(), f();` with a static admission, and the rules
/// read `f_slot()` instead (ports and self-admitted fields are unchanged).
fn slots(text: &str, flags: &[&str]) -> String {
    let mut out = text.to_owned();
    for f in flags {
        let decl = format!("input {f}();");
        assert!(out.contains(&decl), "{f}");
        out = out.replace(&decl, "@DECL@");
        let mut rewritten = String::new();
        let pattern = format!("{f}()");
        let mut rest = out.as_str();
        while let Some(i) = rest.find(&pattern) {
            let before = rest[..i].chars().last();
            let word = before.is_none_or(|c| !(c.is_alphanumeric() || c == '_'));
            rewritten.push_str(&rest[..i]);
            let slot = format!("{f}_slot()");
            rewritten.push_str(if word { &slot } else { &pattern });
            rest = &rest[i + pattern.len()..];
        }
        rewritten.push_str(rest);
        out = rewritten.replace(
            "@DECL@",
            &format!("{decl} relation {f}_slot(); {f}_slot() :- slots_given(), {f}();"),
        );
    }
    out.replacen(
        "verification",
        "relation slots_given(); slots_given(); verification",
        1,
    )
}

/// Controls that plan with both options. The others (the k4 family, whose
/// field is admitted only by Funding, and toy forms reading message flags
/// beside derived conditions) are unresolved in classification: no justified
/// split separates their messages.
const READY_WITH_SCOPE_AND_GATES: &[&str] = &[
    "provisional false under negation",
    "two admissions (slots)",
    "provisional false under negation (slots)",
    "admission excluded by a downstream equation (slots)",
    "lookup (slots)",
];

/// An unresolved classification, on one path or on each of several.
fn unresolved_classification(problem: &Problem) -> bool {
    match problem {
        Problem::Unresolved { phase, .. } => *phase == "classification",
        Problem::Paths { problems, .. } => problems.iter().all(unresolved_classification),
        _ => false,
    }
}

#[test]
fn descriptor_free_controls_keep_layer_one() {
    let mut failures = vec![];
    let mut all = controls();
    let flags: BTreeMap<&str, &[&str]> = BTreeMap::from([
        ("k4", &["mti_200"][..]),
        ("k4b direct", &["mti_200"][..]),
        ("k4b indirect", &["mti_200"][..]),
        ("third 200 schema", &["mti_200", "g"][..]),
        ("two admissions", &["ten"][..]),
        ("provisional false under negation", &["x", "y", "z"][..]),
        (
            "admission excluded by a downstream equation",
            &["eligible"][..],
        ),
        ("lookup", &["eligible", "enabled"][..]),
    ]);
    for (name, text, request, listed) in controls() {
        let leaked: &'static str = Box::leak(format!("{name} (slots)").into_boxed_str());
        all.push((leaked, slots(&text, flags[name]), request, listed));
    }
    for (name, text, request, listed) in all {
        let p = loaded(&text);
        let engine = prepared(&p);
        let rules = Rules::new(&p, &engine);
        let listed: BTreeSet<_> = listed.iter().map(|r| key(&p, r, &[]).relation).collect();
        for (config, scope, gated) in [
            ("baseline", None, false),
            ("scope", Some(listed.clone()), false),
            ("gated", None, true),
            ("scope+gated", Some(listed.clone()), true),
        ] {
            let options = Options {
                hypothesis_settles: scope,
                gated_splits: gated,
                ..Options::default()
            };
            let built = build(&p, &[ground(&p, request, &[])], &options);
            let ready = config != "scope+gated" || READY_WITH_SCOPE_AND_GATES.contains(&name);
            let Build::Ready(plan) = built else {
                let expected = !ready
                    && matches!(&built, Build::Problem(problem) if unresolved_classification(problem));
                eprintln!(
                    "LAYER1 {name} [{config}]: {}: {:.160}",
                    if expected { "unresolved" } else { "no plan" },
                    format!("{built:?}")
                );
                if !expected {
                    failures.push(format!("{name} [{config}]: no plan"));
                }
                continue;
            };
            if !ready {
                failures.push(format!("{name} [{config}]: plans; expected unresolved"));
            }
            let mut cache = BTreeMap::new();
            let (mut unjustified, mut traces, mut verdicts, mut no_meaning, mut accepted) =
                (0, 0, 0, 0, 0);
            let mut first = None;
            let observations = observations(&engine);
            for obs in &observations {
                let (v, _) = check(&p, &engine, &rules, &plan, obs, &mut cache);
                no_meaning += usize::from(v.no_meaning);
                accepted += usize::from(v.accepted);
                for f in &v.failures {
                    if f.starts_with("unjustified") {
                        unjustified += 1;
                    } else if f.starts_with("verdict") || f.starts_with("output") {
                        verdicts += 1;
                    } else {
                        traces += 1;
                    }
                    first.get_or_insert_with(|| {
                        format!(
                            "{f} at {:?}",
                            obs.iter()
                                .filter(|(_, b)| **b)
                                .map(|(a, _)| label(&AtomKey::from_atom(&p.keys, a).unwrap()))
                                .collect::<Vec<_>>()
                        )
                    });
                }
            }
            eprintln!(
                "LAYER1 {name} [{config}]: {} nodes, {} splits; {} observations ({accepted} accepted, {no_meaning} no meaning); unjustified splits {unjustified}, trace failures {traces}, verdict/output failures {verdicts}{}",
                plan.nodes().len(),
                plan.splits(),
                observations.len(),
                first.map(|f| format!("; first: {f}")).unwrap_or_default()
            );
            if verdicts > 0 {
                failures.push(format!("{name} [{config}]: verdicts"));
            }
            if config == "scope+gated" && (unjustified > 0 || traces > 0) {
                failures.push(format!("{name} [{config}]: layer 1"));
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn funding_keeps_its_admission_when_the_wire_observations_have_entry_read_sites() {
    let text = FUNDING.replace(
        "leaf() :- funding();",
        "leaf() :- funding(), review_applies(), review_result();",
    );
    let p = loaded(&slots(&text, &["mti_200", "f_carried", "f_ten"]));
    let options = Options {
        gated_splits: true,
        hypothesis_settles: Some(BTreeSet::from([key(&p, "f_given", &[]).relation])),
        ..Options::default()
    };
    let Build::Ready(plan) = build(&p, &[ground(&p, "leaf", &[])], &options) else {
        panic!("the wire observations are available before Funding admits the field");
    };
    let engine = prepared(&p);
    let rules = Rules::new(&p, &engine);
    let mut cache = BTreeMap::new();
    for obs in observations(&engine) {
        let (verdict, _) = check(&p, &engine, &rules, &plan, &obs, &mut cache);
        assert!(
            verdict.failures.is_empty(),
            "{obs:?}: {:?}",
            verdict.failures
        );
    }
}

#[test]
fn an_accepted_output_cannot_authorize_a_split_on_a_rejecting_path() {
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
    let options = Options {
        gated_splits: true,
        hypothesis_settles: Some(BTreeSet::from([key(&p, "admission", &[]).relation])),
        ..Options::default()
    };
    let Build::Ready(plan) = build(&p, &[ground(&p, "receipt", &[])], &options) else {
        panic!("eligibility is an available discriminator");
    };
    // Layer 1 first: the structural check finds the early split on its own.
    let engine = prepared(&p);
    let rules = Rules::new(&p, &engine);
    let mut cache = BTreeMap::new();
    for obs in observations(&engine) {
        let (verdict, _) = check(&p, &engine, &rules, &plan, &obs, &mut cache);
        assert!(
            verdict.failures.is_empty(),
            "{obs:?}: {:?}",
            verdict.failures
        );
    }
    let result = key(&p, "review_result", &[]);
    for answer in [false, true] {
        let inputs = BTreeMap::from([(key(&p, "eligible", &[]), false), (result.clone(), answer)]);
        let run = plan
            .execute_permitted(&inputs, denotate_plan::Order::Semantic, 100_000)
            .unwrap();
        assert_eq!(run.outcome, denotate_plan::completion::Outcome::Rejected);
        assert!(
            !run.branches.iter().any(|(on, _)| *on == result),
            "the receipt is returned only after acceptance; the review cannot apply here"
        );
    }
}
