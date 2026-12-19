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
    completion::{Build, Event, Planner, Problem, Step, Unsettled},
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
            max_splits: Some(0),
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
    let witness = first(&events, "witness: classification no-meaning");
    // The diagnostic may be appended after the cheap witness.
    assert_eq!(first(&events, "lowering promises"), Some(0));
    assert_eq!(witness, Some(1), "{events:?}");
    assert!(first(&events, "input-only cycle at root").is_some_and(|i| i > 1));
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
    // Trusted, odd's vacuous value is installed and the accepted run's trace
    // check fails at x and y; on that input the classification has no model,
    // which is what is reported. With validation the build stops on odd's
    // broken totality promise at the same input.
    let odd = key(&p, "odd", &[]);
    let (x, y) = (ground(&p, "x", &[]), ground(&p, "y", &[]));
    assert!(
        problems
            .iter()
            .any(|q| matches!(q, Problem::NoMeaning { observation, .. }
            if observation.present.contains(&x) && observation.present.contains(&y))),
        "{problems:#?}"
    );
    let validated = Options {
        validate_lowering: true,
        ..deferred()
    };
    let (build, _) = built(&p, &validated, Default::default());
    assert!(
        matches!(&build, Build::Problems(ps) if matches!(ps.as_slice(), [Problem::LoweringViolation { literals, observation, .. }]
            if literals.iter().any(|(k, _)| *k == odd) && observation.present.contains(&x) && observation.present.contains(&y))),
        "{build:#?}"
    );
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
    // d's self-loop blocks the arm; its processing diagnosis finds the two
    // models that differ on d.
    assert!(
        problems.iter().any(
            |q| matches!(q, Problem::ProcessingAmbiguous { path, differing, .. }
            if !path.is_empty() && differing.contains(&key(&p, "d", &[])))
        ),
        "{problems:#?}"
    );
}

#[test]
fn a_question_cut_off_on_a_path_prevents_export() {
    // Two solves per question: scheduling finishes, and the final existence
    // question is cut.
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
            |q| matches!(q, Problem::CertificationIncomplete { question: "classification existence", cause, .. }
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
    // Trusted, bad's vacuous value is installed and the accepted run's trace
    // check fails at x; on that exact input the classification accepts and
    // the whole program has no H-model, so it is reported as processing
    // no-meaning. With validation the build stops before installing it.
    let bad = key(&p, "bad", &[]);
    let x = ground(&p, "x", &[]);
    let Build::Problems(problems) = build(&p, &Options::default()) else {
        panic!("an accepted input with no whole-program model")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::ProcessingNoMeaning { observation, .. }]
            if observation.present.contains(&x)),
        "{problems:#?}"
    );
    let validated = Options {
        validate_lowering: true,
        ..Options::default()
    };
    let Build::Problems(problems) = build(&p, &validated) else {
        panic!("validation stops")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::LoweringViolation { literals, observation, .. }]
            if *literals == [(bad.clone(), false)] && observation.present.contains(&x)),
        "{problems:#?}"
    );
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
            |q| matches!(q, Problem::Undecided { cause, .. } | Problem::CertificationIncomplete { cause, .. }
                if cause.resource == "oracle calls")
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
fn certification_waits_for_the_whole_schedule_and_asks_the_join_arms() {
    // Scheduling finishes before any classification question; the final
    // pass asks the regions of ga's arms. One world per question cuts them:
    // scheduling finished, certification incomplete. Two worlds suffice.
    let p = loaded(TWO_JOINS);
    let ga = key(&p, "ga", &[]);
    let mut options = deferred();
    options.meaning.max_worlds = 1;
    let (build, events) = built(&p, &options, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::CertificationIncomplete { path, question: "classification existence", cause }]
            if path.len() == 1 && path[0].0 == ga && cause.resource == "worlds"),
        "{problems:#?}"
    );
    let finished = first(&events, "scheduling finished").unwrap_or_else(|| panic!("{events:?}"));
    assert!(
        events[..finished]
            .iter()
            .all(|e| !e.what.contains("classification")),
        "{events:?}"
    );
    options.meaning.max_worlds = 2;
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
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
            branch_complete_arms: false,
            classification_probe: Some(0),
            max_oracle_calls: Some(cap),
            ..Default::default()
        };
        let (build, _) = built(&p, &options, Default::default());
        let Build::Problems(problems) = build else {
            continue;
        };
        let (path, question) = match problems.last() {
            Some(Problem::Undecided { path, question, .. })
            | Some(Problem::CertificationIncomplete { path, question, .. }) => (path, question),
            _ => panic!("{problems:#?}"),
        };
        if *question == "classification existence" {
            assert!(path.len() == 1 && path[0].0 == ga, "{cap}: {path:?}");
            arms.push(path[0].1);
        }
    }
    // The first cap stopping a join arm's certification names the first arm
    // owed (ga = true), not the last arm a split trial asked about.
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
    // Every a_i is cut off at one world at the root; the sweeps must not
    // restart at the same candidates, so the split on r is reached (guided
    // by H discovery in its arms). Each arm then makes its 28 choices one
    // per turn, returning to ordinary scheduling between them (A8).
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
        max_oracle_calls: Some(400),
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
        reused(&events).contains("\"trace, rejected runs owed\": 1"),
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
fn a_join_owes_existence_for_its_arms_before_a_later_choice() {
    let p = loaded(&join_with_one_certified_arm("", ""));
    let options = Options {
        branch_complete_arms: false,
        validate_lowering: true,
        hypothesis_settles: Some([key(&p, "d", &[]).relation].into()),
        ..deferred()
    };
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    // The join on g settles p and q; d is chosen only on the actual path
    // (A8), after a guided split on g again.
    assert_eq!(plan.splits(), 2);
    assert_eq!(validate_all(&p, &plan), 8);
    // The join owes existence for both arms before d's choice, which A8
    // makes only on the actual path: its check 2 comes too late to cover
    // them, so final certification asks both.
    assert_eq!(asked(&events, "plan_total (check 2)"), 1, "{events:?}");
    assert_eq!(asked(&events, "plan_classification_gap"), 2, "{events:?}");
    // A witness on the uncovered region prevents export. Trusted, bad's
    // vacuous value is installed; the accepted runs' trace covers them, and
    // only the final certification of the rejected runs finds z without an
    // interpretation (x false). With validation, bad's broken totality
    // promise would stop the build first.
    let p = loaded(&format!(
        "input x(); input z();
         relation g(); g() :- x();
         relation d(); d() :- d(), g();
         relation bad(); bad() :- !g(), z(), !bad();
         relation h(); h() :- g(), d(), !bad();
         {V}"
    ));
    // Joined at every split (C7) the join owes existence on both arm
    // regions before any trace can cover them: the same verdict, with both
    // regions asked. Joining stuck cycles only, the trace covers one.
    let (x, z) = (ground(&p, "x", &[]), ground(&p, "z", &[]));
    let joined = Options {
        branch_complete_arms: false,
        hypothesis_settles: Some([key(&p, "d", &[]).relation].into()),
        ..deferred()
    };
    let (build, events) = built(&p, &joined, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::NoMeaning { observation, .. }]
            if observation.present.contains(&z) && observation.absent.contains(&x)),
        "{problems:#?}\n{events:?}"
    );
    let options = Options {
        branch_complete_arms: false,
        join_every_split: false,
        ..joined
    };
    let (build, events) = built(&p, &options, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::NoMeaning { observation, .. }]
            if observation.present.contains(&z) && observation.absent.contains(&x)),
        "{problems:#?}\n{events:?}"
    );
    // Only the uncovered region is asked; the accepted runs' trace covers
    // the rest.
    assert_eq!(asked(&events, "plan_classification_gap"), 1, "{events:?}");
    assert!(reused(&events).contains("trace"), "{events:?}");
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
    // Scheduling reported a problem, so no final certification runs; the
    // trace input's own diagnosis asks classification existence once.
    assert_eq!(asked(&events, "plan_classification_gap"), 1, "{events:?}");
    // Validated: check 2's first counterexample, enabled false, stops the
    // build.
    let validated = Options {
        validate_lowering: true,
        ..designated.clone()
    };
    let (build, events) = built(&p, &validated, Default::default());
    let Build::Problems(problems) = build else {
        panic!("{build:#?}")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::LoweringViolation { promise: "check 2", literals, observation, .. }]
            if *literals == [(expected.clone(), true)] && observation.absent.contains(&enabled)),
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
    // A mixed leaf owes existence on its h = false runs and ambiguity on the
    // whole leaf; the final certification names each region it stops on.
    let p = loaded(&format!("input x(); relation h(); h() :- x(); {V}"));
    let h = key(&p, "h", &[]);
    for (cap, question, path, at) in [
        (
            1,
            "classification existence",
            vec![(h.clone(), false)],
            "at [h = false]: ",
        ),
        (2, "classification ambiguity", vec![], "at []: "),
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
            matches!(problems.last(), Some(Problem::CertificationIncomplete { question: q, path: found, .. })
                if *q == question && *found == path),
            "{cap}: {problems:#?}"
        );
        let incomplete = events
            .iter()
            .find(|e| e.what.starts_with("certification incomplete:"))
            .unwrap_or_else(|| panic!("{events:?}"));
        assert!(incomplete.what.contains(at), "{cap}: {incomplete:?}");
    }
    // Four facts proved one by one (forcing and validated totality, each on
    // its own scope): the stop counts every proof so far.
    let mut source = format!("relation h(); h(); {V}");
    for i in 0..4 {
        source.push_str(&format!(
            " relation p{i}(); p{i}() :- p{i}(); p{i}() :- !p{i}();"
        ));
    }
    let p = loaded(&source);
    let options = Options {
        max_oracle_calls: Some(8),
        validate_lowering: true,
        batch_proof_checks: false,
        ..deferred()
    };
    // With totality asked once over the four scopes (ask 30), the same
    // allowance finishes.
    let batched = Options {
        batch_proof_checks: true,
        ..options.clone()
    };
    let (_, events) = built(&p, &batched, Default::default());
    assert!(
        !events.iter().any(|e| e.what.starts_with("stopped:")),
        "{events:?}"
    );
    assert_eq!(
        events
            .iter()
            .filter_map(|e| e.what.strip_prefix("done: "))
            .map(|d| d.contains("\"plan_total (union)\": 1"))
            .collect::<Vec<_>>(),
        [true],
        "{events:?}"
    );
    let (_, events) = built(&p, &options, Default::default());
    let stop = stop(&events);
    assert!(
        stop.contains("settled 4 of 5 (rules 1, proof 3, under H 0); open 1"),
        "{stop}"
    );
}

/// A fix of `literal` at the root, alone or in a batch of fixes.
fn fixed_at_root(events: &[Event], literal: &str) -> bool {
    events.iter().any(|e| {
        e.what.starts_with(&format!("fixed {literal} at []"))
            || (e.what.starts_with("fixed ")
                && e.what.contains(" at [] in ")
                && e.what.contains(literal))
    })
}
/// k is never true (x and !x), but only reachability shows it.
const NEVER: &str = "input x(); relation k(); k() :- x(), !x();";

#[test]
fn an_unreachable_outcome_fixes_the_fact_without_a_branch() {
    // The arm k = true is unreachable, so k = false holds on the path: the
    // batched fixes certify it before any split, and the cycle settles by
    // rules there, with no branch.
    let p = loaded(&format!(
        "{NEVER} relation p(); relation q(); p() :- k(), !q(); q() :- !k(), !p();
         relation h(); h() :- p(); h() :- q(); {V}"
    ));
    let options = Options {
        sweep_questions: Some(1),
        ..deferred()
    };
    let (build, events) = built(&p, &options, Default::default());
    let Build::Ready(plan) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert_eq!(plan.splits(), 0, "{events:?}");
    assert!(fixed_at_root(&events, "k = false"), "{events:?}");
    assert_eq!(validate_all(&p, &plan), 2);
    // The feasible arm need not settle anything: k = false still holds.
    let p = loaded(&format!(
        "{NEVER} relation p(); p() :- !k(), p(); relation h(); h() :- p(); {V}"
    ));
    let (build, events) = built(&p, &options, Default::default());
    assert!(fixed_at_root(&events, "k = false"), "{events:?}");
    let pk = key(&p, "p", &[]);
    assert!(
        matches!(&build, Build::Problems(ps) if ps.iter().any(|q| matches!(q, Problem::Blocked { facts, .. } if facts.contains(&pk)))),
        "{build:#?}"
    );
}

#[test]
fn the_split_with_the_most_progress_on_both_arms_is_taken_first() {
    // g3's cycle comes first in candidate order and settles three facts per
    // arm; g2's cycle settles four per arm, so g2 is taken first.
    let p = loaded(&format!(
        "input x(); input y();
         relation g3(); g3() :- x();
         relation r(); relation s(); r() :- g3(), !s(); s() :- !g3(), !r();
         relation g2(); g2() :- y();
         relation p(); relation q(); p() :- g2(), !q(); q() :- !g2(), !p();
         relation w(); w() :- p(); relation w2(); w2() :- w();
         relation h(); h() :- r(); h() :- s(); {V}"
    ));
    let (build, events) = built(&p, &deferred(), Default::default());
    let split = events
        .iter()
        .find(|e| e.what.starts_with("split on"))
        .unwrap_or_else(|| panic!("{events:?}"));
    assert!(split.what.starts_with("split on g2 at []"), "{split:?}");
    assert!(split.what.contains("(gain 4)"), "{split:?}");
    let Build::Ready(plan) = build else {
        panic!("{build:#?}")
    };
    assert_eq!(validate_all(&p, &plan), 4);
}

#[test]
fn a_blocked_schedule_starts_no_final_certification() {
    // GATED joins and completes its region; the unread d :- d then blocks.
    let p = loaded(&format!("{GATED} relation d(); d() :- d(); {V}"));
    let (build, events) = built(&p, &deferred(), Default::default());
    assert!(matches!(build, Build::Problems(_)), "{build:#?}");
    assert!(
        first(&events, "scheduling finished").is_none(),
        "{events:?}"
    );
    assert_eq!(asked(&events, "plan_classification_gap"), 0, "{events:?}");
    assert_eq!(asked(&events, "plan_classification_pair"), 0, "{events:?}");
}

#[test]
fn shared_discovery_is_asked_once_per_path_and_choices() {
    // 24 constants proved over several sweeps; one discovery serves them.
    let mut source = format!("relation h(); h(); {V}");
    for i in 0..24 {
        source.push_str(&format!(
            " relation a{i}(); a{i}() :- a{i}(); a{i}() :- !a{i}();"
        ));
    }
    let p = loaded(&source);
    let (build, events) = built(&p, &deferred(), Default::default());
    assert!(matches!(build, Build::Ready(_)), "{build:#?}");
    let discoveries = events
        .iter()
        .filter(|e| e.what.starts_with("discovery at []"))
        .count();
    assert_eq!(discoveries, 1, "{events:?}");
    assert_eq!(asked(&events, "plan_forced (discovery)"), 1, "{events:?}");
    assert_eq!(asked(&events, "plan_forced"), 24, "{events:?}");
}

#[test]
fn a_blocked_explanation_cut_off_keeps_the_block() {
    // d :- d is not forced; with lowering validation, explaining why takes
    // one totality question. A limit there still reports the block on d.
    let p = loaded(&format!("relation h(); h(); relation d(); d() :- d(); {V}"));
    let d = key(&p, "d", &[]);
    let mut seen = false;
    for cap in 1..16 {
        let options = Options {
            max_oracle_calls: Some(cap),
            validate_lowering: true,
            ..deferred()
        };
        let (build, events) = built(&p, &options, Default::default());
        let stopped_explaining = events
            .iter()
            .any(|e| e.what.starts_with("stopped: plan_total"));
        if !stopped_explaining {
            continue;
        }
        seen = true;
        let Build::Problems(problems) = build else {
            panic!("{build:#?}")
        };
        assert!(
            problems.iter().any(|q| matches!(q, Problem::Blocked { facts, diagnosis: Some(("unforced component", cause)), .. }
                if facts.contains(&d) && cause.resource == "oracle calls")),
            "{cap}: {problems:#?}"
        );
    }
    assert!(seen, "some cap stops the explanation");
    // With room, the block says why: both values. Trusted, it only says
    // that forcing found no constant.
    let validated = Options {
        validate_lowering: true,
        ..deferred()
    };
    let (build, _) = built(&p, &validated, Default::default());
    assert!(
        matches!(&build, Build::Problems(ps) if ps.iter().any(|q| matches!(q, Problem::Blocked { unsettled, .. }
            if unsettled.iter().any(|(facts, why)| facts.contains(&d) && matches!(why, Unsettled::BothValues))))),
        "{build:#?}"
    );
}

/// The whole program's verdict on one exact input: whether the
/// classification admits H there, and whether the whole program has a
/// model with H (without H when there is none).
fn processing_on(p: &LoadedProgram, w: &denotate_check::Observation) -> (bool, bool) {
    let e = prepared(p);
    let path = PlanPath {
        inputs: e
            .original_program()
            .input_atoms()
            .map(|a| (a.clone(), w.present.contains(a)))
            .collect(),
        ..Default::default()
    };
    let h = ground(p, "h", &[]);
    let accepted = e
        .plan_exists(&path, std::slice::from_ref(&h), &[], PlanHypothesis::Holds)
        .unwrap()
        .decided();
    let gap = e
        .plan_processing_gap(&path, &Default::default())
        .unwrap()
        .decided();
    (accepted, !gap)
}

#[test]
fn a_trace_counterexample_is_explained_on_its_own_input() {
    // expected is chosen under H on the designation's promise, which fails
    // where enabled is false: the plan computes h true where the authored
    // classification has no H-model. bad has no value where y holds, but
    // the classification accepts there: processing no-meaning. Both are
    // on one complete leaf; the report follows the trace input, whichever
    // of the two the trace check finds.
    let mismatch = "input enabled(); relation expected(); expected() :- enabled(), expected();
         relation h(); h() :- expected();";
    let no_meaning = "input x(); input y(); relation h(); h() :- x();
         relation bad(); bad() :- x(), y(), !bad();";
    let both = "input enabled(); input y();
         relation expected(); expected() :- enabled(), expected();
         relation bad(); bad() :- y(), !bad();
         relation h(); h() :- expected();";
    for full_trace in [false, true] {
        for (name, text) in [
            ("mismatch", mismatch),
            ("no meaning", no_meaning),
            ("both", both),
        ] {
            let p = loaded(&format!("{text} {V}"));
            let designated = p.corpus.relations().any(|r| r.name == "expected");
            let options = Options {
                full_trace,
                hypothesis_settles: designated.then(|| [key(&p, "expected", &[]).relation].into()),
                ..deferred()
            };
            let (build, events) = built(&p, &options, Default::default());
            let Build::Problems(problems) = build else {
                panic!("{name}: {build:#?}\n{events:?}")
            };
            let [problem] = problems.as_slice() else {
                panic!("{name}: {problems:#?}")
            };
            let (w, label) = match problem {
                Problem::ProcessingNoMeaning { observation, .. } => (observation, "no meaning"),
                Problem::TraceViolation {
                    observation,
                    diagnosis: None,
                    facts,
                    ..
                } => {
                    assert!(!facts.is_empty(), "{name}");
                    (observation, "mismatch")
                }
                other => panic!("{name}: {other:#?}"),
            };
            if name != "both" {
                assert_eq!(label, name, "{problem:#?}");
            }
            // The label agrees with the program's semantics on that input.
            let (accepted, modelled) = processing_on(&p, w);
            assert_eq!(
                label == "no meaning",
                accepted && !modelled,
                "{name}: {w:?}"
            );
        }
    }
    // On the combined leaf a search of the whole leaf finds processing
    // no-meaning even where the trace input is a mismatch.
    let p = loaded(&format!("{both} {V}"));
    let e = prepared(&p);
    assert!(
        e.plan_processing_gap(&PlanPath::default(), &Default::default())
            .unwrap()
            .decided()
    );
}

#[test]
fn a_trace_counterexample_without_h_is_explained() {
    // No hypothesis: bad's vacuous value is installed, and where y holds
    // the whole program has no model.
    let p = loaded(
        "input y(); relation bad(); bad() :- y(), !bad();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let y = ground(&p, "y", &[]);
    for full_trace in [false, true] {
        let options = Options {
            full_trace,
            ..Options::default()
        };
        let Build::Problems(problems) = build(&p, &options) else {
            panic!("y has no model")
        };
        assert!(
            matches!(problems.as_slice(), [Problem::ProcessingNoMeaning { observation, .. }]
                if observation.present.contains(&y)),
            "{problems:#?}"
        );
    }
    // Validated, bad's broken totality promise stops the build first.
    let validated = Options {
        validate_lowering: true,
        ..Options::default()
    };
    let Build::Problems(problems) = build(&p, &validated) else {
        panic!("validation stops")
    };
    assert!(
        matches!(
            problems.as_slice(),
            [Problem::LoweringViolation {
                promise: "ordinary totality",
                ..
            }]
        ),
        "{problems:#?}"
    );
}

#[test]
fn a_cut_off_trace_diagnosis_keeps_the_violation() {
    let p = loaded(&format!(
        "input x(); input y(); relation h(); h() :- x();
         relation bad(); bad() :- x(), y(), !bad(); {V}"
    ));
    let (x, y) = (ground(&p, "x", &[]), ground(&p, "y", &[]));
    let bad = key(&p, "bad", &[]);
    // A local limit: no world for the first diagnostic question.
    let mut local = deferred();
    local.meaning.max_worlds = 0;
    let (local_build, events) = built(&p, &local, Default::default());
    let Build::Problems(problems) = local_build else {
        panic!("{local_build:#?}")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::TraceViolation { facts, observation, diagnosis: Some(("classification existence", cause)), .. }]
            if facts.contains(&bad) && observation.present.contains(&x)
                && observation.present.contains(&y) && cause.resource == "worlds"),
        "{problems:#?}\n{events:?}"
    );
    // The invocation's oracle calls run out at the diagnosis: the violation
    // is still reported, with the cut-off question, before the stop.
    let enough = (1..64)
        .find(|n| {
            let options = Options {
                max_oracle_calls: Some(*n),
                ..deferred()
            };
            matches!(build(&p, &options), Build::Problems(ps)
                if matches!(ps.as_slice(), [Problem::ProcessingNoMeaning { .. }]))
        })
        .expect("enough calls to diagnose");
    let options = Options {
        max_oracle_calls: Some(enough - 1),
        ..deferred()
    };
    let Build::Problems(problems) = build(&p, &options) else {
        panic!("the calls run out")
    };
    assert!(
        matches!(problems.as_slice(), [
            Problem::TraceViolation { facts, diagnosis: Some(("processing existence", cause)), .. },
            Problem::Undecided { .. },
        ] if facts.contains(&bad) && cause.resource == "oracle calls"),
        "{problems:#?}"
    );
}

#[test]
fn a_trace_input_is_labelled_by_the_authored_program() {
    // Diagnostic level: the exact-input diagnosis on a supplied witness,
    // without an exported plan. Where x holds, d supports itself under H:
    // two whole-program H-models differ on the selected decision d.
    use denotate_plan::completion::{TraceDiagnosis, trace_diagnosis};
    let diagnose = |text: &str, present: &[&str]| {
        let p = loaded(text);
        let e = prepared(&p);
        let w = denotate_check::Observation {
            present: present.iter().map(|n| ground(&p, n, &[])).collect(),
            absent: Default::default(),
        };
        let mut asked = vec![];
        let d = trace_diagnosis(&e, &w, &Default::default(), &mut |q| {
            asked.push(q);
            Ok(())
        })
        .unwrap();
        (p, d, asked)
    };
    let (p, d, asked) = diagnose(
        "input x(); relation h(); h() :- x(); relation d(); d() :- x(), d();
         verification v { semantics: completion; hypothesis: h; decisions: [d]; assumptions: []; obligations: []; }",
        &["x"],
    );
    assert!(
        matches!(&d, TraceDiagnosis::Ambiguous(differing) if *differing == [ground(&p, "d", &[])]),
        "{d:?}"
    );
    assert_eq!(
        asked,
        [
            "plan_classification_gap",
            "plan_processing_gap",
            "plan_processing_pair"
        ]
    );
    // The same program on an input where d has one value: nothing to report.
    let (_, d, _) = diagnose(
        "input x(); relation h(); h() :- x(); relation d(); d() :- x(), d();
         verification v { semantics: completion; hypothesis: h; decisions: [d]; assumptions: []; obligations: []; }",
        &[],
    );
    assert!(matches!(d, TraceDiagnosis::Unexplained(None)), "{d:?}");
    // The classification itself has no model where x holds.
    let (_, d, asked) = diagnose(
        &format!(
            "input x(); relation odd(); odd() :- x(), !odd();
             relation h(); h() :- x(), odd(); {V}"
        ),
        &["x"],
    );
    assert!(
        matches!(d, TraceDiagnosis::ClassificationNoMeaning),
        "{d:?}"
    );
    assert_eq!(asked, ["plan_classification_gap"]);
    // No model where x holds: processing no-meaning, without the pair.
    let (_, d, asked) = diagnose(
        &format!("input x(); relation h(); h() :- x(); relation bad(); bad() :- x(), !bad(); {V}"),
        &["x"],
    );
    assert!(matches!(d, TraceDiagnosis::NoMeaning), "{d:?}");
    assert_eq!(asked, ["plan_classification_gap", "plan_processing_gap"]);
}

#[test]
fn a_deadline_or_cancellation_only_stops_the_build() {
    // Twenty-eight designated self-loops keep the planner busy. A deadline
    // already reached stops the build as a deadline, never with a plan
    // built from fallbacks; a cancelled caller gets the cancellation.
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
    let options = Options {
        hypothesis_settles: Some(
            (0..28)
                .map(|i| key(&p, &format!("a{i}"), &[]).relation)
                .collect(),
        ),
        ..Default::default()
    };
    let planner = |limits: &Limits| {
        Planner::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            p.corpus.verifications().next().unwrap().id,
            limits,
            Default::default(),
        )
        .unwrap()
    };
    let expired = Limits {
        timeout: std::time::Duration::ZERO,
        ..Default::default()
    };
    match planner(&expired).build(&options).unwrap() {
        Build::Inconclusive(denotate_check::CheckError::Deadline { .. }) => {}
        Build::Problems(problems) => assert!(
            problems.iter().any(
                |q| matches!(q, Problem::Undecided { cause, .. } if cause.resource == "deadline")
            ),
            "{problems:#?}"
        ),
        other => panic!("{other:#?}"),
    }
    let cancelled = Limits::default();
    cancelled.cancellation.cancel();
    assert!(matches!(
        planner(&cancelled).build(&options),
        Err(denotate_check::CheckError::Cancelled)
    ));
    // Without a deadline the same build plans.
    let unbounded = Limits {
        timeout: std::time::Duration::MAX,
        ..Default::default()
    };
    assert!(matches!(
        planner(&unbounded).build(&options).unwrap(),
        Build::Ready(_)
    ));
}

#[test]
fn a_deadline_at_a_question_keeps_its_row_through_the_warning_scan() {
    // The first ordinary proof outlasts the deadline (its progress callback
    // waits). The stop names that question and path, and the warning scan
    // after it neither runs on the stopped build nor replaces the rows.
    let mut source = String::from("input x(); relation r(); r() :- x();");
    for i in 0..4 {
        source.push_str(&format!(
            " relation a{i}(); a{i}() :- a{i}(), r(); a{i}() :- a{i}(), !r();"
        ));
    }
    source.push_str(" verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }");
    let p = loaded(&source);
    let waited = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stages = std::sync::Arc::new(std::sync::Mutex::new(vec![]));
    let (w, seen) = (waited.clone(), stages.clone());
    let limits = Limits {
        timeout: std::time::Duration::from_millis(100),
        progress: denotate_check::CheckingProgress::new(move |event| {
            seen.lock().unwrap().push(event.stage.to_string());
            if event.stage.starts_with("completion plan forcing")
                && !w.swap(true, std::sync::atomic::Ordering::Relaxed)
            {
                std::thread::sleep(std::time::Duration::from_millis(400));
            }
        }),
        ..Default::default()
    };
    let (build, events, warnings) = Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &limits,
        Default::default(),
    )
    .unwrap()
    .build_with_diagnostics(&Options::default())
    .unwrap();
    assert!(
        waited.load(std::sync::atomic::Ordering::Relaxed),
        "{:?}",
        stages.lock().unwrap()
    );
    let Build::Problems(problems) = build else {
        panic!("{build:#?}\n{events:?}")
    };
    assert!(
        matches!(problems.as_slice(), [Problem::Undecided { question, cause, .. }]
            if question.starts_with("plan_forced") && cause.resource == "deadline"),
        "{problems:#?}\n{events:?}"
    );
    assert!(warnings.is_empty());
    assert!(
        events
            .iter()
            .any(|e| e.what.starts_with("root cycle warning scan skipped")),
        "{events:?}"
    );
}

#[test]
fn caller_cancellation_during_the_trace_check_reaches_the_diagnostics_caller() {
    let p = loaded(
        "input x(); relation a(); a() :- x();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let mut limits = Limits::default();
    let caller = limits.cancellation.clone();
    limits.progress = denotate_check::CheckingProgress::new(move |event| {
        if event.stage == "completion plan whole program" {
            caller.cancel();
        }
    });
    let result = Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &limits,
        Default::default(),
    )
    .unwrap()
    .build_with_diagnostics(&Options::default());
    assert!(
        limits.cancellation.check().is_err(),
        "trace callback was missed"
    );
    assert!(
        matches!(result, Err(denotate_check::CheckError::Cancelled)),
        "{result:?}"
    );
}

#[test]
fn the_root_probe_shares_one_work_allowance() {
    // The root classification probes draw on one counted work allowance:
    // with none left they are cut off by work, deterministically, and the
    // questions go to the paths.
    let p = loaded(&format!(
        "{GATED} relation d(); d() :- g(), d(); h() :- d(); {V}"
    ));
    let options = Options {
        classification_probe_work: 1,
        ..Options::default()
    };
    let (_, events) = built(&p, &options, Default::default());
    assert!(
        events.iter().any(
            |e| e.what.starts_with("probe cutoff: classification existence")
                && e.what.contains("work")
        ),
        "{events:?}"
    );
}
