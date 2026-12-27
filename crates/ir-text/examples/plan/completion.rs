use super::*;
use denotate_check::completion_query as q;
use denotate_plan::completion::{
    Block, Blocked, Build, End, Planner, Problem, Refusal, Step, Unsettled, Warning,
};

pub(super) fn export(
    p: &LoadedProgram,
    args: &Args,
    v: denotate_ir::VerificationId,
) -> Result<(u8, Value), String> {
    let (limits, queries) = limits(args);
    let planner = Planner::prepare(&p.corpus, &p.domains, &p.keys, v, &limits, queries)
        .map_err(|e| e.to_string())?;
    let (build, events, warnings) = planner
        .build_with_diagnostics(&args.options)
        .map_err(|e| e.to_string())?;
    let mut sources = denotate_ir_text::origins::SourceIndex::new(&p.sources);
    let warnings = warnings
        .into_iter()
        .map(|w| match w {
            Warning::InputOnlyCycle {
                facts,
                rules,
                inputs,
                count,
            } => {
                Ok(json!({"code":"plan-input-only-cycle","cycleFacts":facts,
                    "origins":origins_json(p, &mut sources, &rules.into_iter().collect())?,
                    "inputs":inputs.iter().map(denotate_plan::atom_json).collect::<Vec<_>>(),"inputCount":count}))
            }
            Warning::HiddenWait {
                event,
                rule,
                alias,
                definition,
            } => Ok(json!({"code":"plan-hidden-wait",
                "event":denotate_plan::atom_json(&event),"alias":denotate_plan::atom_json(&alias),
                "origins":origins_json(p, &mut sources, &[rule, definition].into_iter().collect())?})),
            Warning::UnguardedRead { rule, input } => Ok(json!({"code":"plan-unguarded-read",
                "input":denotate_plan::atom_json(&input),
                "origins":origins_json(p, &mut sources, &[rule].into_iter().collect())?})),
        })
        .collect::<Result<Vec<_>, String>>()?;
    let (code, mut json) = match build {
        Build::Ready(plan) => {
            let mut j = plan.to_json();
            block_origins(p, &mut sources, plan.root(), &mut j["plan"])?;
            (0, j)
        }
        Build::NoPermittedWorlds => (2, json!({"state":"no-permitted-worlds"})),
        Build::Inconclusive(e) => (2, json!({"state":"inconclusive","reason":e.to_string()})),
        Build::OracleInconclusive(e) => (
            2,
            json!({"state":"inconclusive","phase":e.phase,"resource":e.resource}),
        ),
        Build::Problems(problems) => {
            let rows = problems
                .into_iter()
                .map(|q| problem_json(p, q))
                .collect::<Result<Vec<_>, _>>()?;
            let state = if rows.iter().all(|r| r["state"] == "inconclusive") {
                "inconclusive"
            } else {
                "unresolved"
            };
            (2, json!({"state":state,"problems":rows}))
        }
    };
    json["semantics"] = json!("completion");
    // Program forms the planner accepted but may be unable to finish.
    json["warnings"] = json!(warnings);
    // The lowering promises this result rests on.
    json["lowering"] = if args.options.validate_lowering {
        json!({"mode":"validated","trusted":[]})
    } else {
        json!({"mode":"trusted","trusted":["ordinary totality","designated check 2"]})
    };
    // Timed build steps: a measurement, never part of plan identity.
    json["events"] = json!(
        events
            .iter()
            .map(|e| json!({"atMs": e.at.as_secs_f64() * 1000.0, "what": e.what}))
            .collect::<Vec<_>>()
    );
    qualify_constants(p, &mut json);
    Ok((code, json))
}
/// Counted limits decide the work, the same whatever `--timeout-ms` says; a
/// deadline only when that flag is passed, and then it only stops the build.
pub(super) fn limits(args: &Args) -> (Limits, q::QueryLimits) {
    let (mut l, mut queries, explicit) = args.unscaled.clone();
    sat_policy::counted(&mut l, &mut queries, &explicit);
    l.completion_sizes = args.limits.completion_sizes.clone();
    (
        l,
        q::QueryLimits {
            max_solves: queries.max_solves,
            max_solver_polls: queries.max_solver_polls,
            max_conflicts: queries.max_conflicts,
            max_propagations: queries.max_propagations,
        },
    )
}
fn problem_json(p: &LoadedProgram, problem: Problem) -> Result<Value, String> {
    let atom = |a: &denotate_check::GroundAtom| {
        denotate_check::AtomKey::from_atom(&p.keys, a)
            .map(|a| denotate_plan::atom_json(&a))
            .map_err(|e| e.to_string())
    };
    let observation = |o: &denotate_check::Observation| -> Result<Value, String> {
        Ok(
            json!({"present":o.present.iter().map(&atom).collect::<Result<Vec<_>,_>>()?,"absent":o.absent.iter().map(&atom).collect::<Result<Vec<_>,_>>()?}),
        )
    };
    let model = |m: &q::Model| -> Result<Value, String> {
        Ok(
            json!({"observation":observation(&m.observation())?,"values":m.interpretation().map(|(a,v)|Ok(json!({"atom":atom(a)?,"value":v}))).collect::<Result<Vec<_>,String>>()?}),
        )
    };
    let atoms = |keys: &[denotate_check::AtomKey]| {
        keys.iter()
            .map(denotate_plan::atom_json)
            .collect::<Vec<_>>()
    };
    Ok(match problem {
        Problem::InputDomains(issues) => {
            let mut unknown = false;
            let mut rows = Vec::new();
            for issue in issues {
                let relation = |r| -> Result<Value, String> {
                    Ok(denotate_plan::atom_json(&denotate_check::AtomKey {
                        relation: p.keys.relation(r).map_err(|e| e.to_string())?.clone(),
                        arguments: vec![],
                    })["relation"]
                        .clone())
                };
                let mut row =
                    json!({"input":relation(issue.input)?,"provider":relation(issue.provider)?});
                match issue.failure {
                    q::InputDomainFailure::Ambiguous(pair) => {
                        row["reason"] = json!("multiple-meanings");
                        row["first"] = model(&pair.first)?;
                        row["second"] = model(&pair.second)?;
                    }
                    q::InputDomainFailure::NoMeaning => row["reason"] = json!("no-meaning"),
                    q::InputDomainFailure::NotNeeded => row["reason"] = json!("not-needed"),
                    q::InputDomainFailure::Inconclusive(c) => {
                        unknown = true;
                        row["reason"] = json!("inconclusive");
                        row["phase"] = json!(c.phase);
                        row["resource"] = json!(c.resource);
                    }
                }
                rows.push(row);
            }
            json!({"state":if unknown {"inconclusive"}else{"unresolved"},"code":"plan-meaning-failure","reason":"input-domains","issues":rows})
        }
        Problem::Context(c) => {
            let mut j = json!({"state":if c.outcome==q::PathOutcome::Inconclusive {"inconclusive"}else{"unresolved"},"code":"plan-meaning-failure","phase":"assumptions","outcome":format!("{:?}",c.outcome)});
            let mut cutoffs = Vec::new();
            let mut assumptions = Vec::new();
            for a in &c.assumptions {
                let key = p.keys.assumption(a.assumption).map_err(|e| e.to_string())?;
                let mut item = json!({"assumption":{"namespace":key.0.namespace.as_ref(),"name":key.0.name.as_ref()},"certified":a.certified()});
                if let q::Search::Exists(w) = &a.no_meaning {
                    item["reason"] = json!("no-meaning");
                    item["world"] = observation(w)?;
                }
                if let q::Search::Exists(pair) = &a.ambiguous {
                    item["reason"] = json!("multiple-truths");
                    item["first"] = model(&pair.models.first)?;
                    item["second"] = model(&pair.models.second)?;
                }
                for cause in [cause(&a.no_meaning), cause(&a.ambiguous)]
                    .into_iter()
                    .flatten()
                {
                    cutoffs.push(cause);
                }
                assumptions.push(item);
            }
            j["assumptions"] = json!(assumptions);
            j["inconclusive"] = json!(cutoffs);
            j
        }
        Problem::NoMeaning {
            path,
            observation: w,
        } => {
            json!({"state":"unresolved","code":"plan-meaning-failure","phase":"classification","reason":"no-meaning","path":path_json(&path),"world":observation(&w)?})
        }
        Problem::Ambiguous {
            path,
            differing,
            observation: w,
        } => {
            let mut j = json!({"state":"unresolved","code":"plan-multiple-meanings","phase":"classification","reason":"multiple-meanings","path":path_json(&path),"differing":atoms(&differing)});
            if let Some(w) = w {
                j["world"] = observation(&w)?;
            }
            j
        }
        Problem::ProcessingNoMeaning {
            path,
            observation: w,
        } => {
            json!({"state":"unresolved","code":"plan-meaning-failure","phase":"processing","reason":"no-meaning","path":path_json(&path),"world":observation(&w)?})
        }
        Problem::ProcessingAmbiguous {
            path,
            differing,
            observation: w,
        } => {
            json!({"state":"unresolved","code":"plan-multiple-meanings","phase":"processing","reason":"multiple-meanings","path":path_json(&path),"differing":atoms(&differing),"world":observation(&w)?})
        }
        Problem::TraceViolation {
            path,
            facts,
            observation: w,
            diagnosis,
        } => {
            json!({"state":"unresolved","code":"plan-trace-violation","phase":"whole-program","reason":"computed-values-break-equations","path":path_json(&path),"facts":atoms(&facts),"world":observation(&w)?,
                "diagnosis":diagnosis.map(|(question, c)| json!({"question":question,"phase":c.phase,"resource":c.resource}))})
        }
        Problem::ContradictoryRejection {
            path,
            observation: w,
        } => {
            json!({"state":"unresolved","code":"plan-trace-violation","phase":"classification","reason":"rejected-terminal-computes-acceptance","path":path_json(&path),"world":observation(&w)?})
        }
        Problem::RejectionViolation {
            path,
            observation: w,
        } => {
            json!({"state":"unresolved","code":"plan-trace-violation","phase":"classification","reason":"plan-rejects-an-accepted-input","path":path_json(&path),"world":observation(&w)?})
        }
        Problem::LoweringViolation {
            promise,
            path,
            choices,
            literals,
            observation: w,
        } => {
            json!({"state":"unresolved","code":"plan-lowering-violation","promise":promise,"path":path_json(&path),"choices":path_json(&choices),"literals":path_json(&literals),"world":observation(&w)?})
        }
        Problem::CertificationIncomplete {
            path,
            question,
            cause,
        } => {
            json!({"state":"inconclusive","code":"plan-certification-incomplete","phase":"certification","detail":"scheduling finished; certification incomplete","question":question,"checkerPhase":cause.phase,"resource":cause.resource,"path":path_json(&path)})
        }
        Problem::Undecided {
            path,
            question,
            cause,
        } => {
            json!({"state":"inconclusive","question":question,"phase":cause.phase,"resource":cause.resource,"path":path_json(&path)})
        }
        Problem::Precedence {
            varies,
            empty,
            unresolved,
            cutoff,
        } => {
            let varies = varies
                .into_iter()
                .map(|(fact, t, f)| {
                    Ok(json!({"fact":denotate_plan::atom_json(&fact),"whenTrue":observation(&t)?,"whenFalse":observation(&f)?}))
                })
                .collect::<Result<Vec<_>, String>>()?;
            let mut row = json!({"state":if cutoff.is_some() { "inconclusive" } else { "unresolved" },"code":"plan-precedence-uncertified","varies":varies,"empty":atoms(&empty),"unresolved":atoms(&unresolved)});
            if let Some(c) = cutoff {
                row["question"] = json!("precedence constancy");
                row["phase"] = json!(c.phase);
                row["resource"] = json!(c.resource);
            }
            row
        }
        Problem::CannotSequence { path, facts, rules } => {
            let mut sources = denotate_ir_text::origins::SourceIndex::new(&p.sources);
            let rules = rules
                .into_iter()
                .map(|(fact, rule)| {
                    Ok(json!({"fact":denotate_plan::atom_json(&fact),
                        "origins":origins_json(p, &mut sources, &std::collections::BTreeSet::from([rule]))?}))
                })
                .collect::<Result<Vec<_>, String>>()?;
            json!({"state":"unresolved","code":"plan-cannot-sequence","path":path_json(&path),"facts":atoms(&facts),"rules":rules})
        }
        Problem::Blocked {
            path,
            facts,
            rules,
            reason,
            unsettled,
            diagnosis,
        } => {
            let mut sources = denotate_ir_text::origins::SourceIndex::new(&p.sources);
            let rules = rules
                .into_iter()
                .map(|(fact, rule)| {
                    Ok(json!({"fact":denotate_plan::atom_json(&fact),
                        "origins":origins_json(p, &mut sources, &std::collections::BTreeSet::from([rule]))?}))
                })
                .collect::<Result<Vec<_>, String>>()?;
            let unsettled = unsettled
                .into_iter()
                .map(|(facts, why)| {
                    let mut row = json!({"facts":atoms(&facts)});
                    match why {
                        Unsettled::NoInterpretation(w) => {
                            row["reason"] = json!("no-interpretation");
                            row["world"] = observation(&w)?;
                        }
                        Unsettled::BothValues => row["reason"] = json!("both-values"),
                        Unsettled::Unforced => row["reason"] = json!("not-forced"),
                        Unsettled::HypothesisChecks(refusals) => {
                            row["reason"] = json!("hypothesis-checks");
                            if !refusals.is_empty() {
                                row["refusals"] = refusals
                                    .iter()
                                    .map(|r| {
                                        Ok(match r {
                                            Refusal::Cutoff { path, fact, value, cause } => json!({"check":"check 2","outcome":"inconclusive","path":path_json(path),"fact":denotate_plan::atom_json(fact),"value":value,"phase":cause.phase,"resource":cause.resource}),
                                        })
                                    })
                                    .collect::<Result<Vec<_>, String>>()?
                                    .into();
                            }
                        }
                        Unsettled::Inconclusive(c) => {
                            row["reason"] = json!("inconclusive");
                            row["phase"] = json!(c.phase);
                            row["resource"] = json!(c.resource);
                        }
                    }
                    Ok(row)
                })
                .collect::<Result<Vec<_>, String>>()?;
            let diagnosis = diagnosis.map(
                |(question, c)| json!({"question":question,"phase":c.phase,"resource":c.resource}),
            );
            // A configured split limit is a search limit: the path is
            // inconclusive, not shown to be blocked.
            let limit = match reason {
                Blocked::NoSplit => None,
                Blocked::SplitDepth { bound } => Some(("split-depth", bound)),
                Blocked::Splits { bound } => Some(("splits", bound)),
            };
            match limit {
                Some((resource, bound)) => {
                    json!({"state":"inconclusive","code":"plan-split-limit","resource":resource,"bound":bound,
                    "path":path_json(&path),"facts":atoms(&facts),"rules":rules,"unsettled":unsettled,"diagnosis":diagnosis})
                }
                None => {
                    json!({"state":"unresolved","code":"plan-value-unresolved","reason":"no-split",
                    "path":path_json(&path),"facts":atoms(&facts),"rules":rules,"unsettled":unsettled,"diagnosis":diagnosis})
                }
            }
        }
    })
}

fn cause<T>(search: &q::Search<T>) -> Option<Value> {
    match search {
        q::Search::Inconclusive(c) => Some(json!({"phase":c.phase,"resource":c.resource})),
        _ => None,
    }
}

fn path_json(path: &[(denotate_check::AtomKey, bool)]) -> Value {
    json!(
        path.iter()
            .map(|(a, v)| json!({"atom": denotate_plan::atom_json(a), "value": v}))
            .collect::<Vec<_>>()
    )
}
fn steps_origins(
    p: &LoadedProgram,
    sources: &mut denotate_ir_text::origins::SourceIndex<'_>,
    steps: &[Step],
    j: &mut Value,
) -> Result<(), String> {
    for (step, j) in steps.iter().zip(j.as_array_mut().unwrap()) {
        match step {
            Step::Compute { sources: rules, .. } | Step::Settle { sources: rules, .. } => {
                j["origins"] = origins_json(p, sources, rules)?;
            }
            Step::Join {
                when_true,
                when_false,
                ..
            } => {
                for (arm, name) in [(when_true, "then"), (when_false, "else")] {
                    if let Some(arm) = arm {
                        steps_origins(p, sources, arm, &mut j[name])?;
                    }
                }
            }
        }
    }
    Ok(())
}
fn block_origins(
    p: &LoadedProgram,
    sources: &mut denotate_ir_text::origins::SourceIndex<'_>,
    b: &Block,
    j: &mut Value,
) -> Result<(), String> {
    steps_origins(p, sources, &b.steps, &mut j["steps"])?;
    if let End::Branch {
        when_true,
        when_false,
        ..
    } = &b.end
    {
        for (arm, name) in [(when_true, "then"), (when_false, "else")] {
            if let Some(arm) = arm {
                block_origins(p, sources, arm, &mut j["end"][name])?;
            }
        }
    }
    Ok(())
}
