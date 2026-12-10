//! Classification as the plan is built (plan 010). A root probe with a small
//! share of the solve allowance reports a witness at once; on a cutoff the
//! loop splits on settled facts and each path answers classification
//! existence and ambiguity for the assignments reaching it. A blocked path
//! goes straight to processing diagnosis and reports the blocking facts.
mod layer_one;
use denotate_check::{Limits, completion_query::*};
use denotate_ir_text::LoadedProgram;
use denotate_plan::{
    Options,
    completion::{Build, Event, Planner, Problem, Refusal, Step, Unsettled},
};
use layer_one::*;
use std::collections::BTreeMap;

fn built(p: &LoadedProgram, options: &Options, queries: QueryLimits) -> (Build, Vec<Event>) {
    Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        queries,
    )
    .unwrap()
    .build_with_events(options)
    .unwrap()
}
/// No probe: every question is answered on the paths.
fn deferred() -> Options {
    Options {
        classification_probe: Some(0),
        ..Default::default()
    }
}
fn first(events: &[Event], prefix: &str) -> Option<usize> {
    events.iter().position(|e| e.what.starts_with(prefix))
}

/// A cycle that a gate on x breaks: H holds through p (x) or q (y).
const GATED: &str = "
    input x(); input y();
    relation g(); g() :- x();
    relation p(); relation q();
    p() :- g(), !q();
    q() :- !g(), !p(), y();
    relation h(); h() :- p(); h() :- q();";
const V: &str = "verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_split_limit_allows_proofs_to_finish_across_sweeps() {
    let mut source = format!("relation h(); h(); {V}");
    for i in 0..24 {
        source.push_str(&format!(
            " relation a{i}(); a{i}() :- a{i}(); a{i}() :- !a{i}();"
        ));
    }
    let p = loaded(&source);
    for options in [
        Options {
            max_splits: 0,
            ..Default::default()
        },
        Options {
            max_split_depth: 0,
            ..Default::default()
        },
    ] {
        let (build, _) = built(&p, &options, Default::default());
        let Build::Ready(plan) = build else {
            panic!("{build:#?}")
        };
        assert_eq!(plan.splits(), 0);
        assert_eq!(validate_all(&p, &plan), 1);
    }
}

#[test]
fn a_cheap_root_witness_is_reported_before_any_split() {
    let p = loaded(&format!(
        "input x(); relation h(); relation odd();
         h() :- x(); h() :- odd(); odd() :- !odd(), !x(); {V}"
    ));
    let (build, events) = built(&p, &Options::default(), Default::default());
    let Build::Problems(problems) = build else {
        panic!("no meaning without x blocks export")
    };
    let [Problem::NoMeaning { path, observation }] = problems.as_slice() else {
        panic!("{problems:#?}")
    };
    assert!(path.is_empty());
    assert!(observation.absent.contains(&ground(&p, "x", &[])));
    assert_eq!(
        first(&events, "witness: classification no-meaning"),
        Some(0),
        "{events:?}"
    );
    assert_eq!(first(&events, "split"), None);
    // The witness has no classification interpretation (the unsliced equations).
    let e = prepared(&p);
    let pinned = PlanPath {
        inputs: BTreeMap::from([(ground(&p, "x", &[]), false)]),
        ..Default::default()
    };
    assert!(
        !e.plan_exists(
            &pinned,
            &[ground(&p, "h", &[])],
            &[],
            PlanHypothesis::Omitted
        )
        .unwrap()
        .decided()
    );
}

#[test]
fn without_a_root_answer_the_plan_splits_and_each_path_answers() {
    let p = loaded(&format!("{GATED} {V}"));
    let (build, events) = built(&p, &deferred(), Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert!(plan.splits() > 0);
    assert!(first(&events, "probe skipped").is_some(), "{events:?}");
    assert!(first(&events, "split on").is_some(), "{events:?}");
    assert_eq!(validate_all(&p, &plan), 4);
}

/// x and y read one grouped input, so W excludes them together, and odd
/// has a value wherever W permits: existence needs covers over W.
const GROUPED: &str = "
    sort S; const sx, sy: S;
    input m(s: S) at_most_one(group_by: ());
    relation x(); x() :- m(sx);
    relation y(); y() :- m(sy);
    relation g(); g() :- x();
    relation p(); relation q();
    p() :- g(), !q();
    q() :- !g(), !p(), y();
    relation h(); h() :- p(); h() :- q();
    relation odd(); odd() :- g(), y(), !odd(); h() :- odd();";

#[test]
fn a_root_probe_cutoff_is_followed_by_a_split() {
    // A one-solve probe cannot cover W: it is cut, and the loop splits.
    let p = loaded(&format!("{GROUPED} {V}"));
    let options = Options {
        classification_probe: Some(1),
        ..Default::default()
    };
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    let cutoff = first(&events, "probe cutoff: classification existence")
        .unwrap_or_else(|| panic!("{events:?}"));
    let split = first(&events, "split on").unwrap_or_else(|| panic!("{events:?}"));
    assert!(cutoff < split, "{events:?}");
    assert_eq!(validate_all(&p, &plan), 3);
}

#[test]
fn no_meaning_on_one_arm_is_reported_on_that_arm() {
    // x and y together have no classification interpretation.
    let p = loaded(&format!(
        "{GATED} relation odd(); odd() :- g(), y(), !odd(); h() :- odd(); {V}"
    ));
    let (build, _) = built(&p, &deferred(), Default::default());
    let Build::Problems(problems) = build else {
        panic!("a reachable arm without meaning blocks export")
    };
    let found = problems.iter().find_map(|q| match q {
        Problem::NoMeaning { path, observation } => Some((path, observation)),
        _ => None,
    });
    let (path, w) = found.unwrap_or_else(|| panic!("{problems:#?}"));
    // Found on the arm that x and y reach, not over all of W.
    assert!(!path.is_empty(), "{problems:#?}");
    assert!(w.present.contains(&ground(&p, "x", &[])) && w.present.contains(&ground(&p, "y", &[])));
}

#[test]
fn ambiguity_on_one_arm_is_reported_on_that_arm() {
    // With x, p holds and d is free under H: two H-models differ on d.
    let p = loaded(&format!(
        "{GATED} relation d(); d() :- g(), d(); h() :- d();
         verification v {{ semantics: completion; hypothesis: h; decisions: [d]; assumptions: []; obligations: []; }}"
    ));
    let (build, _) = built(&p, &deferred(), Default::default());
    let Build::Problems(problems) = build else {
        panic!("an ambiguous reachable arm blocks export")
    };
    assert!(
        problems.iter().any(
            |q| matches!(q, Problem::Ambiguous { path, differing, observation: Some(_) }
            if !path.is_empty() && differing.contains(&key(&p, "d", &[])))
        ),
        "{problems:#?}"
    );
}

#[test]
fn a_question_cut_off_on_a_path_prevents_export() {
    // Two solves per question: each path's existence question is cut.
    let p = loaded(&format!("{GATED} {V}"));
    let queries = QueryLimits {
        max_solves: 2,
        ..Default::default()
    };
    let (build, _) = built(&p, &deferred(), queries);
    let Build::Problems(problems) = build else {
        panic!("an undecided path blocks export: {build:#?}")
    };
    assert!(
        problems.iter().any(
            |q| matches!(q, Problem::Undecided { question: "classification existence", cause, .. }
            if cause.resource == "solves")
        ),
        "{problems:#?}"
    );
}

#[test]
fn processing_failures_are_reported_with_their_witness() {
    // x is accepted, and d keeps both values there.
    let ambiguous = |decisions: &str| {
        loaded(&format!(
            "input x(); relation h(); h() :- x(); relation d(); d() :- x(), d();
             verification v {{ semantics: completion; hypothesis: h; decisions: [{decisions}]; assumptions: []; obligations: []; }}"
        ))
    };
    let p = ambiguous("d");
    let Build::Problems(problems) = build(&p, &Options::default()) else {
        panic!("two whole-program models differ on a selected decision")
    };
    let [
        Problem::ProcessingAmbiguous {
            differing,
            observation,
            ..
        },
    ] = problems.as_slice()
    else {
        panic!("{problems:#?}")
    };
    assert!(differing.contains(&key(&p, "d", &[])));
    assert!(observation.present.contains(&ground(&p, "x", &[])));
    // Variation on an unselected helper is no finding: the path is blocked.
    let p = ambiguous("h");
    let Build::Problems(problems) = build(&p, &Options::default()) else {
        panic!("d stays open")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::Blocked { facts, diagnosis: None, .. }] if *facts == vec![key(&p, "d", &[])]),
        "{problems:#?}"
    );
    // x is accepted, and bad has no value there.
    let p = loaded(&format!(
        "input x(); relation h(); h() :- x(); relation bad(); bad() :- x(), !bad(); {V}"
    ));
    let Build::Problems(problems) = build(&p, &Options::default()) else {
        panic!("an accepted input with no whole-program model")
    };
    let [Problem::ProcessingNoMeaning { observation, .. }] = problems.as_slice() else {
        panic!("{problems:#?}")
    };
    assert!(observation.present.contains(&ground(&p, "x", &[])));
}

#[test]
fn oracle_call_defaults_differ_by_planner_and_an_explicit_limit_wins() {
    let o = Options::default();
    assert_eq!(o.max_oracle_calls, None);
    assert_eq!(o.stable_oracle_calls(), 256);
    assert_eq!(o.completion_oracle_calls(), 4096);
    let explicit = Options {
        max_oracle_calls: Some(2),
        ..Default::default()
    };
    assert_eq!(explicit.completion_oracle_calls(), 2);
    let p = loaded(&format!("{GATED} {V}"));
    // The limit names the question it stopped, with every finding so far.
    assert!(matches!(build(&p, &explicit), Build::Problems(ps)
            if ps.iter().any(|q| matches!(q, Problem::Undecided { cause, .. } if cause.resource == "oracle calls"))));
}

#[test]
fn the_search_options_reach_the_checker() {
    // With the options each root question runs the configured split search,
    // which reports its leaves; the default search keeps no report.
    let p = loaded(&format!("{GROUPED} {V}"));
    let split = Options {
        completion_search: CheckOptions {
            prune: true,
            split_depth: 8,
            force: true,
            ..Default::default()
        },
        classification_probe: Some(usize::MAX),
        ..Default::default()
    };
    let (_, events) = built(&p, &split, Default::default());
    let records = |question: &str| -> usize {
        let e = events
            .iter()
            .find(|e| {
                e.what
                    .starts_with(&format!("checker splits after {question}:"))
            })
            .unwrap_or_else(|| panic!("{events:?}"));
        e.what
            .rsplit(", ")
            .next()
            .unwrap()
            .trim_end_matches(" records")
            .parse()
            .unwrap()
    };
    // Each question added its own record: the pair helper took the options.
    let existence = records("classification existence");
    assert!(existence >= 1, "{events:?}");
    assert!(
        records("classification ambiguity") > existence,
        "{events:?}"
    );
    let (_, events) = built(&p, &Options::default(), Default::default());
    assert_eq!(first(&events, "checker splits"), None, "{events:?}");
}

#[test]
fn certification_keeps_the_arms_apart_through_a_join() {
    // Each arm proves existence within one world; the undivided path needs
    // two. Execution joins on g, certification stays per arm.
    let p = loaded(
        "input x(); relation g(); g() :- x();
         relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p();
         relation h(); h() :- p(); h() :- q();
         verification v { semantics: completion; hypothesis: h; decisions: [p, q]; assumptions: []; obligations: []; }",
    );
    let mut options = deferred();
    options.meaning.max_worlds = 1;
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(plan.splits(), 1);
    validate_all(&p, &plan);
}

#[test]
fn a_found_witness_survives_a_later_limit() {
    let p = loaded(&format!(
        "input x(); relation h(); relation odd();
         h() :- x(); h() :- odd(); odd() :- !odd(), !x(); {V}"
    ));
    let options = Options {
        max_oracle_calls: Some(1),
        ..Default::default()
    };
    let (build, _) = built(&p, &options, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    assert!(
        problems
            .iter()
            .any(|q| matches!(q, Problem::NoMeaning { observation, .. }
            if observation.absent.contains(&ground(&p, "x", &[])))),
        "{problems:#?}"
    );
    // A root ambiguity carries its input: d differs only where x holds.
    let p = loaded(
        "input x(); relation d(); d() :- x(), d(); relation h(); h() :- d(); h() :- x();
         verification v { semantics: completion; hypothesis: h; decisions: [d]; assumptions: []; obligations: []; }",
    );
    let (build, _) = built(&p, &Options::default(), Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    assert!(
        problems.iter().any(
            |q| matches!(q, Problem::Ambiguous { path, observation: Some(w), .. }
            if path.is_empty() && w.present.contains(&ground(&p, "x", &[])))
        ),
        "{problems:#?}"
    );
}

#[test]
fn an_invocation_limit_names_the_question_and_path_it_stopped() {
    let p = loaded(&format!("{GATED} {V}"));
    let options = Options {
        max_oracle_calls: Some(3),
        classification_probe: Some(0),
        ..Default::default()
    };
    let (build, _) = built(&p, &options, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    assert!(
        problems.iter().any(
            |q| matches!(q, Problem::Undecided { cause, .. } if cause.resource == "oracle calls")
        ),
        "{problems:#?}"
    );
}

/// Two independent guarded pairs: a join on ga, then one on gz.
const TWO_JOINS: &str = "
    input x(); input y();
    relation ga(); ga() :- x(); relation gz(); gz() :- y();
    relation a(); relation b(); a() :- ga(), !b(); b() :- !ga(), !a();
    relation u(); relation v(); u() :- gz(), !v(); v() :- !gz(), !u();
    relation h(); h() :- u(); h() :- v();
    verification v { semantics: completion; hypothesis: h; decisions: [a, b, u, v]; assumptions: []; obligations: []; }";

#[test]
fn a_join_cutoff_is_pending_until_a_later_join_covers_its_inputs() {
    // At one world the arms of ga are cut; the arms of gz then cover every
    // input, so the plan is ready.
    let p = loaded(TWO_JOINS);
    let mut options = deferred();
    options.meaning.max_worlds = 1;
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert!(
        first(&events, "pending: classification existence").is_some(),
        "{events:?}"
    );
    assert_eq!(validate_all(&p, &plan), 4);
}

#[test]
fn a_limit_reports_the_branch_of_the_question_it_stopped() {
    let p = loaded(
        "input x(); relation ga(); ga() :- x();
         relation a(); relation b(); a() :- ga(), !b(); b() :- !ga(), !a();
         relation h(); h() :- a(); h() :- b();
         verification v { semantics: completion; hypothesis: h; decisions: [a, b]; assumptions: []; obligations: []; }",
    );
    let ga = key(&p, "ga", &[]);
    let mut arms = vec![];
    for cap in 3..12 {
        let options = Options {
            classification_probe: Some(0),
            max_oracle_calls: Some(cap),
            ..Default::default()
        };
        let (build, _) = built(&p, &options, Default::default());
        let Build::Problems(problems) = build else {
            continue;
        };
        let Some(Problem::Undecided { path, question, .. }) = problems.last() else {
            panic!("{problems:#?}")
        };
        if *question == "plan_classification_gap" {
            assert!(path.len() == 1 && path[0].0 == ga, "{cap}: {path:?}");
            arms.push(path[0].1);
        }
    }
    // The first cap stopping a join certification names the first arm
    // certified (ga = true), not the last arm a split trial asked about.
    assert_eq!(arms.first(), Some(&true), "{arms:?}");
}

#[test]
fn settling_under_h_yields_to_a_split_within_the_allowance() {
    // H needs all 28 designated d(i): each passes both checks under H, at two
    // questions apiece. The independent cycle p/q is split on g by rules
    // alone, and that split must come within 32 calls.
    let ids: Vec<String> = (0..28).map(|i| format!("n{i}")).collect();
    let needs: Vec<String> = ids.iter().map(|n| format!("d({n})")).collect();
    let p = loaded(&format!(
        "{GATED} sort N; const {}: N;
         relation d(n: N); d(X) :- d(X);
         relation core(); core() :- p(); core() :- q();
         relation hh(); hh() :- core(), {};
         {}",
        ids.join(", "),
        needs.join(", "),
        V.replace("hypothesis: h", "hypothesis: hh")
    ));
    let options = Options {
        max_oracle_calls: Some(32),
        classification_probe: Some(0),
        hypothesis_settles: Some([key(&p, "d", &["n0"]).relation].into()),
        ..Default::default()
    };
    let (_, events) = built(&p, &options, Default::default());
    assert!(
        events.iter().any(|e| e.what.starts_with("split on g at ")),
        "{events:?}"
    );
}

#[test]
fn a_check_1_disagreement_is_asked_again_once_s_grows() {
    // a's first check 1 leaves odd outside the query; once b is settled its
    // cone holds odd, and a = false under H would need odd <-> !odd.
    let p = loaded(
        "input h();
         relation a(); a() :- a();
         relation odd(); odd() :- h(), !a(), !odd();
         relation b(); b() :- h(); b() :- b(); b() :- odd();
         verification checks { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }",
    );
    let options = Options {
        hypothesis_settles: Some([key(&p, "a", &[]).relation, key(&p, "b", &[]).relation].into()),
        ..Default::default()
    };
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(plan.splits(), 0);
    assert_eq!(validate_all(&p, &plan), 2);
}

#[test]
fn a_cutoff_under_h_counts_as_an_attempt_in_its_sweep() {
    // Every a_i is cut off at one world; the sweeps must not restart at the
    // same candidates, so the proof-assisted split on r is reached.
    let mut source = String::from("input x(); relation r(); r() :- x();");
    let mut needs = vec![];
    for i in 0..28 {
        source.push_str(&format!(
            " relation a{i}(); a{i}() :- a{i}(), r(); a{i}() :- a{i}(), !r();"
        ));
        needs.push(format!("a{i}()"));
    }
    source.push_str(&format!(" relation h(); h() :- {}; {V}", needs.join(", ")));
    let p = loaded(&source);
    let mut options = Options {
        max_oracle_calls: Some(200),
        validate_lowering: true,
        hypothesis_settles: Some(
            (0..28)
                .map(|i| key(&p, &format!("a{i}"), &[]).relation)
                .collect(),
        ),
        ..Default::default()
    };
    options.meaning.max_worlds = 1;
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert!(plan.splits() >= 1);
    assert_eq!(validate_all(&p, &plan), 2);
}

/// Questions of one kind the build asked, from its closing event.
fn asked(events: &[Event], question: &str) -> usize {
    let done = events
        .iter()
        .find(|e| e.what.starts_with("done:") || e.what.starts_with("stopped:"))
        .unwrap_or_else(|| panic!("{events:?}"));
    done.what
        .split(&format!("\"{question}\": "))
        .nth(1)
        .map_or(0, |n| {
            n.split(|c: char| !c.is_ascii_digit())
                .next()
                .unwrap()
                .parse()
                .unwrap()
        })
}
fn reused(events: &[Event]) -> &str {
    &events
        .iter()
        .find(|e| {
            e.what
                .starts_with("classification existence from earlier evidence")
        })
        .unwrap_or_else(|| panic!("{events:?}"))
        .what
}

#[test]
fn a_checked_trace_covers_existence_on_the_runs_it_accepts() {
    // H true by its rule: the leaf's values are an interpretation on every
    // run, so existence is not asked.
    let p = loaded(&format!(
        "input x(); relation r(); r() :- x(); relation h(); h(); {V}"
    ));
    let (build, events) = built(&p, &deferred(), Default::default());
    assert!(matches!(build, Build::Ready(_)), "{build:#?}");
    assert_eq!(asked(&events, "plan_classification_gap"), 0, "{events:?}");
    assert!(reused(&events).contains("\"trace\": 1"), "{events:?}");
    // A mixed leaf: the runs it computes rejected are still asked.
    let p = loaded(&format!("input x(); relation h(); h() :- x(); {V}"));
    let (build, events) = built(&p, &deferred(), Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(validate_all(&p, &plan), 2);
    assert_eq!(asked(&events, "plan_classification_gap"), 1, "{events:?}");
    assert!(
        reused(&events).contains("\"trace, rejected runs asked\": 1"),
        "{events:?}"
    );
}

#[test]
fn a_mixed_trace_with_a_free_hypothesis_certifies_the_remaining_inputs() {
    let p = loaded(&format!("input h(); relation seen(); seen() :- h(); {V}"));
    let (build, events) = built(&p, &deferred(), Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(validate_all(&p, &plan), 2);
    assert_eq!(asked(&events, "plan_classification_gap"), 1);
}

/// A join on g: on g = true the designated d is chosen under H (check 2
/// covers that arm); on g = false d is false by its rule. `extra` adds rules
/// on the g = false arm.
fn join_with_one_certified_arm(extra: &str, h_false_arm: &str) -> String {
    format!(
        "input x(); input y(); input z();
         relation g(); g() :- x();
         relation p(); relation q(); p() :- g(), !q(); q() :- !g(), !p(), y();
         relation d(); d() :- d(), g();
         {extra}
         relation h(); h() :- p(), d(); h() :- q(){h_false_arm};
         {V}"
    )
}

#[test]
fn a_join_asks_existence_only_for_its_uncovered_arm() {
    let p = loaded(&join_with_one_certified_arm("", ""));
    let options = Options {
        validate_lowering: true,
        hypothesis_settles: Some([key(&p, "d", &[]).relation].into()),
        ..deferred()
    };
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(plan.splits(), 1);
    assert_eq!(validate_all(&p, &plan), 8);
    // The g = true arm is covered by its check 2; only g = false is asked.
    assert_eq!(asked(&events, "plan_classification_gap"), 1, "{events:?}");
    assert!(reused(&events).contains("\"check 2\": 1"), "{events:?}");
    // No meaning on the uncovered arm is still found there.
    let p = loaded(&join_with_one_certified_arm(
        "relation bad(); bad() :- !g(), z(), !bad();",
        ", !bad()",
    ));
    let options = Options {
        validate_lowering: true,
        hypothesis_settles: Some([key(&p, "d", &[]).relation].into()),
        ..deferred()
    };
    let (build, events) = built(&p, &options, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    let g = key(&p, "g", &[]);
    assert!(
        problems
            .iter()
            .any(|p| matches!(p, Problem::NoMeaning { path, .. }
            if path.contains(&(g.clone(), false)))),
        "{problems:#?}\n{events:?}"
    );
}

/// A designation whose promise fails where `enabled` is false: under H,
/// expected is true, but without enabled its only rule cannot hold.
const ENABLED: &str = "
    input enabled();
    relation expected(); expected() :- enabled(), expected();
    relation h(); h() :- expected();";
fn chosen(steps: &[&Step], fact: &denotate_check::AtomKey) -> Option<bool> {
    steps.iter().find_map(|s| match s {
        Step::Settle {
            fact: f,
            hypothesis: true,
            promised,
            ..
        } if f == fact => Some(*promised),
        _ => None,
    })
}

#[test]
fn a_designation_is_trusted_and_validated_only_on_request() {
    let p = loaded(&format!("{ENABLED} {V}"));
    let expected = key(&p, "expected", &[]);
    let designated = Options {
        hypothesis_settles: Some([expected.relation.clone()].into()),
        ..deferred()
    };
    // Trusted: check 1 holds at the root, so the choice is made on the
    // designation's promise, without check 2. The broken promise surfaces in
    // the accepted run's whole-program check, with enabled false; the
    // choice covers no classification existence.
    let (build, events) = built(&p, &designated, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    let enabled = ground(&p, "enabled", &[]);
    assert!(
        problems.iter().any(
            |p| matches!(p, Problem::TraceViolation { facts, observation, .. }
            if facts.contains(&expected) && observation.absent.contains(&enabled))
        ),
        "{problems:#?}"
    );
    assert_eq!(asked(&events, "plan_total"), 0, "{events:?}");
    assert!(!reused(&events).contains("check 2"), "{events:?}");
    assert_eq!(asked(&events, "plan_classification_gap"), 1, "{events:?}");
    // Validated: check 2 refuses the root choice, with enabled false as
    // the counterexample, and the path blocks naming it.
    let validated = Options {
        validate_lowering: true,
        ..designated.clone()
    };
    let (build, events) = built(&p, &validated, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    assert!(
        problems
            .iter()
            .any(|p| matches!(p, Problem::Blocked { unsettled, .. }
            if unsettled.iter().any(|(_, why)| matches!(why,
                Unsettled::HypothesisChecks(refusals) if refusals.iter().any(|r| matches!(r,
                    Refusal::Counterexample { fact, value: true, observation, .. }
                        if *fact == expected && observation.absent.contains(&enabled))))))),
        "{problems:#?}\n{events:?}"
    );
    // Without designations nothing is settled under H.
    let (build, _) = built(&p, &deferred(), Default::default());
    match build {
        Build::Ready(plan) => assert_eq!(chosen(&steps_of(plan.root()), &expected), None),
        Build::Problems(problems) => assert!(
            problems
                .iter()
                .all(|p| matches!(p, Problem::Blocked { .. })),
            "{problems:#?}"
        ),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_trusted_choice_still_needs_check_1() {
    // H says nothing about a: check 1 fails and the self-loop stays open.
    let p = loaded(&format!(
        "input k(); relation a(); a() :- a(); relation h(); h() :- k(); {V}"
    ));
    let a = key(&p, "a", &[]);
    let options = Options {
        hypothesis_settles: Some([a.relation.clone()].into()),
        ..deferred()
    };
    let (build, events) = built(&p, &options, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    assert!(
        problems.iter().any(|p| matches!(p, Problem::Blocked { facts, unsettled, .. }
            if facts.contains(&a) && unsettled.iter().any(|(_, why)| matches!(why, Unsettled::HypothesisChecks(r) if r.is_empty())))),
        "{problems:#?}\n{events:?}"
    );
}

#[test]
fn events_report_progress_in_facts() {
    // GATED: a split on g settles the cycle on each arm and joins; the split
    // and the end report settled and open facts.
    let p = loaded(&format!("{GATED} {V}"));
    let (build, events) = built(&p, &deferred(), Default::default());
    assert!(matches!(build, Build::Ready(_)), "{build:#?}");
    let split = events
        .iter()
        .find(|e| e.what.starts_with("split on g at []: open "))
        .unwrap_or_else(|| panic!("{events:?}"));
    assert!(split.what.contains(" -> arms "), "{split:?}");
    let ends: Vec<&str> = events
        .iter()
        .map(|e| e.what.as_str())
        .filter(|w| w.starts_with("complete [") || w.starts_with("rejected ["))
        .collect();
    assert!(!ends.is_empty(), "{events:?}");
    for end in ends {
        assert!(
            end.contains(": settled ") && end.ends_with("; open 0"),
            "{end}"
        );
    }
    // A stop names the path and its progress.
    let options = Options {
        max_oracle_calls: Some(1),
        ..deferred()
    };
    let (_, events) = built(&p, &options, Default::default());
    let stop = events
        .iter()
        .find(|e| e.what.starts_with("stopped:"))
        .unwrap_or_else(|| panic!("{events:?}"));
    assert!(stop.what.contains(" at []: settled "), "{stop:?}");
}

#[test]
fn a_stop_reports_its_own_question_and_current_progress() {
    let stop = |events: &[Event]| -> String {
        events
            .iter()
            .find(|e| e.what.starts_with("stopped:"))
            .unwrap_or_else(|| panic!("{events:?}"))
            .what
            .clone()
    };
    // A mixed leaf asks existence on its h = false runs, then ambiguity on
    // the whole leaf: each stop names its own question's path.
    let p = loaded(&format!("input x(); relation h(); h() :- x(); {V}"));
    let h = key(&p, "h", &[]);
    for (cap, question, path, at) in [
        (
            1,
            "plan_classification_gap",
            vec![(h.clone(), false)],
            "at [h = false]: ",
        ),
        (2, "plan_classification_pair", vec![], "at []: "),
    ] {
        let options = Options {
            max_oracle_calls: Some(cap),
            ..deferred()
        };
        let (build, events) = built(&p, &options, Default::default());
        let Build::Problems(problems) = build else {
            panic!("{build:#?}")
        };
        assert!(
            matches!(problems.last(), Some(Problem::Undecided { question: q, path: found, .. })
                if *q == question && *found == path),
            "{cap}: {problems:#?}"
        );
        let stop = stop(&events);
        assert!(stop.contains(at), "{cap}: {stop}");
    }
    // Four facts proved one by one: the stop counts every proof so far.
    let mut source = format!("relation h(); h(); {V}");
    for i in 0..4 {
        source.push_str(&format!(
            " relation p{i}(); p{i}() :- p{i}(); p{i}() :- !p{i}();"
        ));
    }
    let p = loaded(&source);
    let options = Options {
        max_oracle_calls: Some(8),
        ..deferred()
    };
    let (_, events) = built(&p, &options, Default::default());
    let stop = stop(&events);
    assert!(
        stop.contains("settled 4 of 5 (rules 1, proof 3, under H 0); open 1"),
        "{stop}"
    );
}
