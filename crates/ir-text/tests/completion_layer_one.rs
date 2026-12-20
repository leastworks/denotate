//! Layer 1 controls (harness in `layer_one/mod.rs`): descriptor-free plans,
//! every free variable supplied, checked against the checker and structurally.
mod layer_one;
use denotate_plan::{
    Options, Order,
    completion::{Build, Problem, Step},
};
use layer_one::*;
use std::collections::{BTreeMap, BTreeSet};

/// The slot example: a message slot admitted by a block, a task applying
/// when it holds yes, and the task's port read into the workspace only where
/// the task computed it.
const SLOT: &str = "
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
    relation expected(element: Element);
    expected(E) :- block_gives(B, E), block_holds(B);
    relation precondition_holds(task: Task);
    relation task_applies(task: Task);
    task_applies(T) :- block_triggers(B, T), block_holds(B), precondition_holds(T);
    relation computes(element: Element);
    computes(E) :- whole_output(_, T, E), task_applies(T);
    relation element_value(element: Element, value: Value);
    element_value(E, V) :- expected(E), message_value(E, V);
    element_value(E, V) :- computes(E), field_result(E, V);
    const slot_requested, slot_decision: Element;
    const yes, no, approve, decline: Value;
    const s_root: Block; const compute_slot: Task; const compute_slot_out: Output;
    candidate(slot_requested, yes); candidate(slot_requested, no);
    candidate(slot_decision, approve); candidate(slot_decision, decline);
    block_holds(s_root);
    block_gives(s_root, slot_requested);
    block_triggers(s_root, compute_slot);
    precondition_holds(compute_slot) :- element_value(slot_requested, yes);
    whole_output(compute_slot_out, compute_slot, slot_decision);
    verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_skipped_writer_leaves_the_workspace_empty_whatever_its_port() {
    let p = loaded(SLOT);
    let plan = ready(&p, &Options::default());
    assert!(validate_all(&p, &plan) > 0);
    // The workspace value waits for computes.
    let computes = key(&p, "computes", &["slot_decision"]);
    for v in ["approve", "decline"] {
        let id = key(&p, "element_value", &["slot_decision", v]);
        let waits = steps_of(plan.root()).into_iter().any(|s| {
            matches!(s, Step::Compute { fact, prerequisites, .. } if *fact == id && prerequisites.contains(&computes))
        });
        assert!(waits, "{v}");
    }
    let e = prepared(&p);
    let mut skipped = 0;
    for w in permitted(&e) {
        if w[&ground(&p, "message_value", &["slot_requested", "yes"])] {
            continue;
        }
        skipped += 1;
        let inputs = plan
            .inputs()
            .iter()
            .map(|k| (k.clone(), w[&Program::new(&p, &e).atoms[k]]))
            .collect();
        let run = plan.execute(&inputs, Order::Semantic, 1 << 20).unwrap();
        for v in ["approve", "decline"] {
            assert!(!run.values[&key(&p, "element_value", &["slot_decision", v])]);
        }
    }
    assert!(skipped > 0);
}

/// k4 and its variants (see completion_recorded.rs), descriptor-free: the
/// review answer is a free variable read next to its guard.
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
            "input g(); relation third(); third() :- code_200(), g(); relation leaf(); leaf() :- third();",
        )
        .replace("funding() :- code_200(), f_is_ten();", "funding() :- code_200(), !g(), f_is_ten();");
    vec![
        ("k4", FUNDING.to_owned(), "outcome", &["f_expected"]),
        ("k4b direct", k4b, "outcome", &["f_expected"]),
        ("k4b indirect", k4b_indirect, "outcome", &["f_expected"]),
        ("third 200 schema", third, "outcome", &["f_expected"]),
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

/// The controls' designations promise check 2, but only the lookup controls
/// designate nothing: each other control's choice under H fails check 2 on
/// some input (the K4 family has no escape rule for its expectation; the
/// workspace control in `completion_flow.rs` is the valid lowering).
/// Validation stops on that promise; trusted planning builds a plan that
/// the strict replay or the accepted-trace check rejects. Lookup blocks on
/// its raw flags and plans once they are read through slots.
fn broken_promise(name: &str) -> Option<&'static str> {
    let base = name.trim_end_matches(" (slots)");
    match base {
        "k4" | "k4b direct" | "k4b indirect" | "third 200 schema" => Some("f_expected"),
        "two admissions" => Some("first"),
        "provisional false under negation" => Some("p"),
        "admission excluded by a downstream equation" => Some("admission"),
        _ => None,
    }
}

#[test]
fn descriptor_free_controls_keep_layer_one() {
    let mut failures = vec![];
    let mut all = controls();
    let flags: BTreeMap<&str, &[&str]> = BTreeMap::from([
        ("k4", &["code_200"][..]),
        ("k4b direct", &["code_200"][..]),
        ("k4b indirect", &["code_200"][..]),
        ("third 200 schema", &["code_200", "g"][..]),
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
    for (name, text, _, listed) in all {
        let p = loaded(&text);
        for validate_lowering in [true, false] {
            let options = Options {
                validate_lowering,
                hypothesis_settles: Some(listed.iter().map(|r| key(&p, r, &[]).relation).collect()),
                ..Options::default()
            };
            let built = build(&p, &options);
            // Read through slots, these choices follow a split on the slot
            // (A8): the promise holds on each arm and the plan replays.
            let split_first = name.ends_with("(slots)")
                && [
                    "two admissions",
                    "provisional false under negation",
                    "admission excluded by a downstream equation",
                ]
                .contains(&name.trim_end_matches(" (slots)"));
            let outcome = match (&built, broken_promise(name), validate_lowering) {
                (Build::Ready(plan), Some(_), _) if split_first => {
                    validate_all(&p, plan);
                    branches_on_derived(plan);
                    true
                }
                // Validation names the broken promise.
                (Build::Problems(ps), Some(fact), true) => matches!(ps.as_slice(),
                    [Problem::LoweringViolation { promise: "check 2", literals, .. }]
                        if literals.iter().any(|(k, _)| *k == key(&p, fact, &[]))),
                // Trusted, a false promise cannot pass unnoticed.
                (Build::Problems(ps), Some(_), false) => ps
                    .iter()
                    .any(|q| matches!(q, Problem::TraceViolation { .. })),
                (Build::Ready(plan), Some(_), false) => {
                    let e = prepared(&p);
                    let program = Program::new(&p, &e);
                    permitted(&e)
                        .iter()
                        .any(|w| validate(&e, &program, plan, w).is_err())
                }
                (Build::Ready(plan), None, _) => {
                    validate_all(&p, plan);
                    branches_on_derived(plan);
                    name.ends_with("(slots)")
                }
                (Build::Problems(ps), None, _) => {
                    !name.ends_with("(slots)")
                        && ps.iter().all(|q| matches!(q, Problem::Blocked { .. }))
                }
                _ => false,
            };
            if !outcome {
                failures.push(format!(
                    "{name} (validate {validate_lowering}): {:.300}",
                    format!("{built:?}")
                ));
            }
        }
    }
    assert!(failures.is_empty(), "{failures:#?}");
}

#[test]
fn funding_with_slotted_observations_splits_before_its_choice() {
    // Funding's expectation has no escape rule, so a choice of it at the
    // root would fail check 2 where funding does not hold. Read through
    // slots, the planner splits first, the choice is made on the arm where
    // it holds, and both modes plan and replay. The slot split settles
    // nothing by rules on one arm; ask 35 would choose at the root first
    // (see the batch 6 handoff), so this keeps the earlier order.
    let text = FUNDING.replace(
        "leaf() :- funding();",
        "leaf() :- funding(), review_applies(), review_result();",
    );
    let p = loaded(&slots(&text, &["code_200", "f_carried", "f_ten"]));
    let f_expected = key(&p, "f_expected", &[]);
    for validate_lowering in [true, false] {
        let options = Options {
            validate_lowering,
            hypothesis_settles: Some(BTreeSet::from([f_expected.relation.clone()])),
            ..Options::default()
        };
        let plan = ready(&p, &options);
        validate_all(&p, &plan);
        assert!(plan.splits() >= 1, "{}", outline(plan.root()));
    }
}
