use crate::Result;
use denotate_check::*;
use denotate_ir::*;
use serde_json::{Value, json};
use std::collections::BTreeSet;

/// Snapshot-local identity. Export comparisons translate these through the IR
/// structural correspondence; publication uses explicit semantic keys below.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Identity {
    Assumption(AssumptionId),
    InconsistentAssumptions,
    EmptyInputUniverse,
    DownstreamWork,
    UnsupportedSemantics,
    Rejection(ObligationId),
    CompletionMeaning(&'static str),
    CompletionAssumption(AssumptionId, &'static str),
    CompletionInputDomain(RelationId),
    AllRejected,
    CircularSupport(BTreeSet<GroundAtom>),
    CompletionDeadProducer(RuleId),
    CompletionPruning(GroundAtom, &'static str),
    Notice(NoticeId),
    SubsumedProducer(RuleId),
    AssumedConclusion(AssumptionId, ObligationId),
    Coverage(ObligationId),
    Emptiness(ObligationId),
    Uniqueness {
        obligation: ObligationId,
        tuple: Vec<ConstantId>,
    },
    Group {
        obligation: ObligationId,
        tuple: Vec<ConstantId>,
    },
    Region(BTreeSet<GroundAtom>),
    Rewrite {
        rule: RuleId,
        literal: Option<OccurrenceId>,
    },
}
fn qualified(k: &QualifiedKey) -> Value {
    json!([k.namespace.as_ref(), k.name.as_ref()])
}
fn owner(k: &OwnerKey) -> Value {
    json!([k.namespace(), k.value()])
}
pub(crate) fn constant(k: &ConstantKey) -> Value {
    json!({"sort":qualified(&k.sort.0),"name":k.name.as_ref()})
}
pub(crate) fn relation(k: &RelationKey) -> Value {
    match k {
        RelationKey::Named(k) => json!({"named":qualified(k)}),
        RelationKey::Generated { owner: o, local } => {
            json!({"generated":{"owner":owner(o),"local":local}})
        }
    }
}
pub(crate) fn rule(k: &RuleKey) -> Value {
    match k {
        RuleKey::Library(k) => json!({"library":qualified(k)}),
        RuleKey::Installed { owner: o, local } => {
            json!({"installed":{"owner":owner(o),"local":local}})
        }
    }
}
fn occurrence(k: &OccurrenceKey) -> Value {
    match k {
        OccurrenceKey::Sort(k) => json!({"sort":qualified(&k.0)}),
        OccurrenceKey::Constant(k) => json!({"constant":constant(k)}),
        OccurrenceKey::Relation(k) => json!({"relation":relation(k)}),
        OccurrenceKey::Rule(k) => json!({"rule":rule(k)}),
        OccurrenceKey::Obligation(k) => json!({"obligation":qualified(&k.0)}),
        OccurrenceKey::Assumption(k) => json!({"assumption":qualified(&k.0)}),
        OccurrenceKey::Notice(k) => json!({"notice":qualified(&k.0)}),
        OccurrenceKey::Verification(k) => json!({"verification":qualified(&k.0)}),
        OccurrenceKey::Installed { owner: o, local } => {
            json!({"installed":{"owner":owner(o),"local":local}})
        }
        OccurrenceKey::Library {
            rule: r,
            atom,
            argument,
        } => json!({"library":{"rule":rule(r),"atom":atom,"argument":argument}}),
    }
}
pub fn atom_data(k: &AtomKey) -> Value {
    json!({"relation":relation(&k.relation),"arguments":k.arguments.iter().map(constant).collect::<Vec<_>>()})
}
impl Identity {
    /// A finding belongs to the selected verification as well as its group,
    /// region or rewrite. Null is reserved for low-level unnamed requests.
    pub fn data_in(
        &self,
        keys: &SemanticKeys,
        verification: Option<&VerificationKey>,
    ) -> Result<Value> {
        let mut data = self.data(keys)?;
        data["verification"] = verification.map(|v| qualified(&v.0)).unwrap_or(Value::Null);
        Ok(data)
    }

    /// Structured, arena-independent protocol data. Never Debug strings, rendered
    /// messages or ambiguous joined namespace/name strings.
    pub fn data(&self, keys: &SemanticKeys) -> Result<Value> {
        Ok(match self {
            Self::Assumption(id) => {
                json!({"assumption":qualified(&keys.assumption(*id)?.0),"check":"ground-cone"})
            }
            Self::SubsumedProducer(id) => {
                json!({"rule":rule(keys.rule(*id)?),"notice":"subsumed-producer"})
            }
            Self::CompletionPruning(head, context) => {
                json!({"head":atom_data(&AtomKey::from_atom(keys,head)?),"context":context,"notice":"completion-pruning"})
            }
            Self::Notice(id) => json!({"notice":qualified(&keys.notice(*id)?.0)}),
            Self::UnsupportedSemantics => json!({"context":"unsupported-semantics"}),
            Self::Rejection(id) => {
                json!({"obligation":qualified(&keys.obligation(*id)?.0),"component":"rejection"})
            }
            Self::CompletionMeaning(phase) => json!({"completionMeaning":phase}),
            Self::CompletionAssumption(id, phase) => {
                json!({"assumption":qualified(&keys.assumption(*id)?.0),"check":"completion","phase":phase})
            }
            Self::CompletionInputDomain(id) => {
                json!({"inputDomain":relation(keys.relation(*id)?),"check":"completion"})
            }
            Self::CompletionDeadProducer(id) => {
                json!({"deadProducer":rule(keys.rule(*id)?),"semantics":"completion"})
            }
            Self::AllRejected => json!({"context":"all-rejected"}),
            Self::CircularSupport(atoms) => {
                json!({"circularSupport":atoms.iter().map(|a| AtomKey::from_atom(keys,a)).collect::<std::result::Result<BTreeSet<_>,_>>()?.iter().map(atom_data).collect::<Vec<_>>()})
            }
            Self::DownstreamWork => json!({"context":"downstream-work"}),
            Self::EmptyInputUniverse => json!({"context":"empty-input-universe"}),
            Self::InconsistentAssumptions => json!({"context":"inconsistent-assumptions"}),
            Self::AssumedConclusion(a, o) => {
                json!({"assumption":qualified(&keys.assumption(*a)?.0),"obligation":qualified(&keys.obligation(*o)?.0),"notice":"assumed-conclusion"})
            }
            Self::Emptiness(id) => {
                json!({"obligation":qualified(&keys.obligation(*id)?.0),"component":"emptiness"})
            }
            Self::Coverage(id) => {
                json!({"obligation":qualified(&keys.obligation(*id)?.0), "component":"coverage"})
            }
            Self::Uniqueness { obligation, tuple } => {
                let mut data = Self::Group {
                    obligation: *obligation,
                    tuple: tuple.clone(),
                }
                .data(keys)?;
                data["component"] = json!("uniqueness");
                data
            }
            Self::Group { obligation, tuple } => {
                json!({"group":{"obligation":qualified(&keys.obligation(*obligation)?.0),"tuple":tuple.iter().map(|c| Ok(constant(keys.constant(*c)?))).collect::<Result<Vec<_>>>()?}})
            }
            Self::Region(atoms) => {
                json!({"region":atoms.iter().map(|a| AtomKey::from_atom(keys,a)).collect::<std::result::Result<BTreeSet<_>,_>>()?.iter().map(atom_data).collect::<Vec<_>>()})
            }
            Self::Rewrite { rule: r, literal } => {
                json!({"rewrite":{"rule":rule(keys.rule(*r)?),"literal":literal.map(|l| -> Result<Value> { Ok(occurrence(keys.bindings().key(l)?)) }).transpose()?}})
            }
        })
    }
}

fn group_identity(key: &GroupKey, results: &ScopedResults) -> Value {
    let mut identity = json!({"obligation":qualified(&key.obligation.0),
        "tuple":key.tuple.iter().map(constant).collect::<Vec<_>>()});
    if results
        .group_domains
        .get(&key.obligation)
        .is_some_and(|d| d.kind == Cardinality::ExactlyOne)
    {
        identity["component"] = json!("uniqueness");
    }
    identity
}

/// Checked advisory state and full replayed observations, shared by summaries
/// and diagnostic evidence.
pub fn notice_result_data(result: &NoticeResult) -> Value {
    let example = |e: &NoticeExample| {
        json!({
            "observation": {"present": e.observation.present.iter().map(atom_data).collect::<Vec<_>>(), "absent": e.observation.absent.iter().map(atom_data).collect::<Vec<_>>()},
            "scope": match e.replay_scope { ReplayScope::WholeProgram => "whole-program", ReplayScope::ConeOnly => "cone-only" },
        })
    };
    json!({"kind":"condition-variability", "state":result.state.label(),
        "reason":match &result.state {
            NoticeState::Unknown(NoticeUnknown::Unsupported)=>json!({"kind":"unsupported"}),
            NoticeState::Unknown(NoticeUnknown::Inconclusive(c))=>crate::with_limit_details(json!({"kind":"inconclusive","phase":c.phase,"resource":c.resource}), c.details),
            NoticeState::Unknown(NoticeUnknown::Deadline { phase, details })=>crate::with_limit_details(json!({"kind":"deadline","phase":phase,"resource":"deadline"}), *details),
            NoticeState::Unknown(NoticeUnknown::EmptyInputUniverse)=>json!({"kind":"empty-input-universe"}),
            NoticeState::Unknown(NoticeUnknown::InconsistentAssumptions)=>json!({"kind":"inconsistent-assumptions"}),
            _=>Value::Null,
        }, "whenTrue":result.when_true.as_ref().map(example), "whenFalse":result.when_false.as_ref().map(example)})
}

/// Diagnostic-only detail leaves the existing notice status summary unchanged.
pub fn notice_evidence_data(result: &NoticeResult) -> Value {
    let mut data = notice_result_data(result);
    match result.state {
        NoticeState::Unknown(NoticeUnknown::Unsupported) => {
            data["reason"]["blockingRegions"] = json!(
                result
                    .blockers
                    .keys()
                    .map(|k| k.0.iter().map(atom_data).collect::<Vec<_>>())
                    .collect::<Vec<_>>()
            );
        }
        NoticeState::Unknown(NoticeUnknown::Deadline { phase, .. }) => {
            data["reason"]["phase"] = json!(phase);
            data["reason"]["resource"] = json!("deadline");
        }
        _ => {}
    }
    data
}

/// Includes request backend/W even when checking exhausted before a report.
/// Proved groups remain status data, never diagnostic locations.
pub fn summary(results: &ScopedResults) -> Value {
    let kinds = |r: &ScopedResult| match r {
        ScopedResult::Proved => "proved",
        ScopedResult::Counterexample(..) => "counterexample",
        ScopedResult::Unsupported(_) => "unsupported",
        ScopedResult::Inconclusive(_) => "inconclusive",
    };
    let complete = !results.empty_input_universe
        && !results.inconsistent_assumptions
        && results.unfinished.is_none()
        && results.incomplete.is_empty()
        && results.unknown_atoms.is_empty()
        && results.emptiness.values().all(EmptinessResult::proved)
        && results.coverage.values().all(CoverageResult::proved)
        && results.regions.is_empty()
        && results
            .groups
            .values()
            .all(|r| matches!(r, ScopedResult::Proved));
    let mut summary = json!({
        "state":if results.empty_input_universe { "empty-input-universe" } else if results.inconsistent_assumptions { "inconsistent-assumptions" } else if complete { "proved" } else if results.emptiness.values().any(|e| e.present > 0) || results.coverage.values().any(|c| c.missing > 0) || results.groups.values().any(|r| matches!(r,ScopedResult::Counterexample(..))) || results.regions.values().any(|r| matches!(r.completion,RegionCompletion::NoMeaning{..})) { "findings" } else { "incomplete" },
        "consistency": if results.empty_input_universe { "empty-input-universe" } else if results.inconsistent_assumptions { "inconsistent" } else if results.unfinished.is_some() { "unknown" } else { "consistent" },
        "backend":{"backend":results.context.backend.backend,"configuration":results.context.backend.configuration},
        "activeAssumptions":results.context.constraints.iter().map(|c| json!({"kind":match c.kind() {Cardinality::AtMostOne=>"at-most-one",Cardinality::AtLeastOne=>"at-least-one",Cardinality::ExactlyOne=>"exactly-one",Cardinality::Empty=>"empty"},"relation":relation(c.relation()),"groupBy":c.group_by()})).collect::<Vec<_>>(),
        "groups":results.groups.iter().map(|(k,v)|json!({"identity":group_identity(k, results) ,"outcome":kinds(v),"reason":result_reason(v)})).collect::<Vec<_>>(),
        "regions":results.regions.iter().map(|(k,v)|json!({"identity":k.0.iter().map(atom_data).collect::<Vec<_>>(),"outcome":kinds(&v.outcome),"reason":result_reason(&v.outcome),"completionReason":match &v.completion { RegionCompletion::Inconclusive(r)=>Some(crate::exhaustion_data(&r.phase, &r.resource, r.details)),_=>None },"completion":match v.completion { RegionCompletion::NoContradiction => "no-contradiction", RegionCompletion::NoMeaning{..} => "no-meaning",RegionCompletion::Deferred(_) => "deferred",RegionCompletion::Inconclusive(_) => "inconclusive" }})).collect::<Vec<_>>(),
        "unfinished":results.unfinished.as_ref().map(|r|crate::exhaustion_data(&r.phase, &r.resource, r.details)),
        "incomplete":results.incomplete.iter().map(|(k,r)|crate::with_limit_details(json!({"region":k.0.iter().map(atom_data).collect::<Vec<_>>(),"phase":r.phase,"resource":r.resource}), r.details)).collect::<Vec<_>>()
    });
    if !results.input_universe.is_empty() {
        summary["inputUniverse"] = json!({"state": if results.empty_input_universe { "empty" } else { "nonempty" }, "declarations": results.input_universe.iter().map(|(r,c)| json!({"relation":relation(r), "kind":match c.kind { Cardinality::ExactlyOne => "exactly-one", Cardinality::AtLeastOne => "at-least-one", _ => "at-most-one" }, "groupBy":c.group_by,"empty":results.empty_input_declarations.contains(r)})).collect::<Vec<_>>()});
    }
    if !results.unknown_atoms.is_empty() {
        summary["unknownAtoms"] = json!(results.unknown_atoms.iter().map(|(a,u)| json!({
            "atom":atom_data(a), "causeAtom":atom_data(&u.atom),
            "reason":crate::exhaustion_data(u.reason.phase, u.reason.resource, u.reason.details)
        })).collect::<Vec<_>>());
    }
    if !results.context.notices.is_empty() {
        summary["notices"] = json!(results.context.notices.iter().map(|key| {
            let result = results.notices.get(key).map(notice_result_data).unwrap_or_else(|| json!({"kind":"condition-variability","state":"unknown","reason":{"kind":if results.empty_input_universe {"empty-input-universe"} else if results.inconsistent_assumptions {"inconsistent-assumptions"} else {"not-checked"}}}));
            json!({"identity":{"notice":qualified(&key.0)},"result":result})
        }).collect::<Vec<_>>());
    }
    if !results.emptiness.is_empty() {
        summary["emptiness"] = json!(results.emptiness.iter().map(|(key,e)| json!({
            "identity":{"obligation":qualified(&key.0),"component":"emptiness"},
            "outcome":if e.present > 0 {"counterexample"} else if e.proved() {"proved"} else {"inconclusive"},
            "complete":e.complete(), "unresolved":e.unresolved,
            "presentTuples":{"count":e.present,"exact":e.complete()},
            "examplesTruncated":e.present > e.examples.len(),
            "examples":e.examples.iter().map(|example| json!({
                "tuple":atom_data(&example.tuple),
                "observation":{"present":example.observation.present.iter().map(atom_data).collect::<Vec<_>>(),
                    "absent":example.observation.absent.iter().map(atom_data).collect::<Vec<_>>()},
                "scope":match example.replay_scope { ReplayScope::WholeProgram=>"whole-program",ReplayScope::ConeOnly=>"cone-only" },
                "producers":match &example.attribution {
                    Some(Attribution::Complete(evidence)) => evidence.instances.iter().map(|i| &i.rule).collect::<BTreeSet<_>>().into_iter().map(|r| occurrence(&OccurrenceKey::Rule(r.clone()))).collect::<Vec<_>>(),
                    _ => vec![],
                },
                "dependencyInputs":match &example.dependency_inputs {
                    Some(Attribution::Complete(inputs)) => json!({"state":"complete","inputs":inputs.iter().map(atom_data).collect::<Vec<_>>()}),
                    other => attribution_data(other.as_ref()),
                },
                "attribution":attribution_data(example.attribution.as_ref())
            })).collect::<Vec<_>>(),
            "reason":e.inconclusive.map(|r|crate::exhaustion_data(&r.phase, &r.resource, r.details))
        })).collect::<Vec<_>>());
    }
    if !results.coverage.is_empty() {
        summary["coverage"] = json!(results.coverage.iter().map(|(key,c)| json!({
            "identity":{"obligation":qualified(&key.0),"component":"coverage"},
            "outcome":if c.missing > 0 {"counterexample"} else if c.proved() {"proved"} else if c.inconclusive.is_some() {"inconclusive"} else {"unsupported"},
            "examinedGroups":c.examined,"missingGroups":{"count":c.missing,"exact":c.complete()},
            "complete":c.complete(),"noGroups":c.no_groups,"unsupportedGroups":c.unsupported,
            "reason":c.inconclusive.map(|r|crate::exhaustion_data(&r.phase, &r.resource, r.details))
        })).collect::<Vec<_>>());
    }
    if let Some(r) = &results.downstream_incomplete {
        summary["downstreamIncomplete"] = crate::exhaustion_data(&r.phase, &r.resource, r.details);
    }
    if !results.admission_skips.is_empty() {
        summary["admissionSkips"] = json!(
            results
                .admission_skips
                .iter()
                .map(admission_skip_data)
                .collect::<Vec<_>>()
        );
        for (value, region) in summary["regions"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .zip(results.regions.values())
        {
            if !region.admission_skips.is_empty() {
                value["admissionSkips"] = json!(
                    region
                        .admission_skips
                        .iter()
                        .map(admission_skip_data)
                        .collect::<Vec<_>>()
                );
            }
        }
    }
    summary
}

fn admission_skip_data(s: &KeyedAdmissionSkip) -> Value {
    json!({"attempt":s.kind.label(), "head":atom_data(&s.head),
        "rule":s.rule.as_ref().map(|r| json!({"rule":rule(&r.rule),"substitution":r.substitution.iter().map(|(v,c)|json!({"variable":{"sort":qualified(&v.sort.0),"name":v.name.as_ref()},"value":constant(c)})).collect::<Vec<_>>()})),
        "occurrence":s.occurrence.as_ref().map(occurrence),
        "reason":crate::exhaustion_data(&s.reason.phase,&s.reason.resource,s.reason.details)})
}

/// Witnesses carry their own observation and producing occurrences. The world
/// used to refute consistency is explicitly different from a replayed conflict.
pub fn evidence_data(finding: &crate::Finding<'_>, keys: &SemanticKeys) -> Result<Value> {
    let observation = |o: &Observation| -> Result<Value> {
        let atoms = |atoms: &BTreeSet<GroundAtom>| -> Result<Vec<Value>> {
            Ok(atoms
                .iter()
                .map(|a| AtomKey::from_atom(keys, a))
                .collect::<std::result::Result<BTreeSet<_>, _>>()?
                .iter()
                .map(atom_data)
                .collect())
        };
        Ok(json!({"present":atoms(&o.present)?,"absent":atoms(&o.absent)?}))
    };
    let producers = finding
        .contributions
        .iter()
        .filter(|c| c.role == crate::Role::Producer)
        .map(|c| Ok(occurrence(keys.bindings().key(c.occurrence)?)))
        .collect::<Result<Vec<_>>>()?;
    Ok(match &finding.evidence {
        crate::Evidence::Emptiness(e) => {
            json!({"kind":if e.present > 0 {"replayed-counterexample"} else {"no-witness"},
                "component":"emptiness", "complete":e.complete(), "unresolved":e.unresolved,
                "presentTuples":{"count":e.present,"exact":e.complete()},
                "examplesTruncated":e.present > e.examples.len(),
                "producers":producers,
                "reason":e.inconclusive.map(|r|crate::exhaustion_data(&r.phase, &r.resource, r.details)),
                "examples":e.examples.iter().map(|example| Ok(json!({
                    "tuple":atom_data(&AtomKey::from_atom(keys, &example.tuple)?),
                    "observation":observation(&example.observation)?,
                    "scope":match example.replay_scope { ReplayScope::WholeProgram=>"whole-program",ReplayScope::ConeOnly=>"cone-only" },
                    "producers":match &example.attribution {
                        Some(Attribution::Complete(evidence)) => evidence.values().filter_map(|step| match &step.evidence {
                            GroundEvidence::Derived { rule, .. } => Some(keys.rule(rule.source).cloned()),
                            _ => None,
                        }).collect::<std::result::Result<BTreeSet<_>,_>>()?.into_iter().map(|r| occurrence(&OccurrenceKey::Rule(r))).collect::<Vec<_>>(),
                        _ => vec![],
                    },
                    "dependencyInputs":dependency_inputs_data(example.dependency_inputs.as_ref(), keys)?,
                    "attribution":attribution_data(example.attribution.as_ref())
                }))).collect::<Result<Vec<_>>>()?
            })
        }
        crate::Evidence::Coverage(c) => json!({
            "kind":if c.missing > 0 {"replayed-coverage-counterexamples"} else {"no-witness"},
            "component":"coverage", "missingGroups":{"count":c.missing,"exact":c.complete()},
            "complete":c.complete(), "unsupportedGroups":c.unsupported,
            "reason":c.inconclusive.map(|r|crate::exhaustion_data(&r.phase, &r.resource, r.details)),
            "examples":c.examples.iter().map(|e| Ok(json!({
                "group":e.group.iter().map(|id|Ok(constant(keys.constant(*id)?))).collect::<Result<Vec<_>>>()?,
                "observation":observation(&e.observation)?,
                "dependencyInputs":dependency_inputs_data(e.dependency_inputs.as_ref(), keys)?,
                "scope": match e.replay_scope { ReplayScope::WholeProgram=>"whole-program",ReplayScope::ConeOnly=>"cone-only" }
            }))).collect::<Result<Vec<_>>>()?
        }),
        crate::Evidence::Group(g) => match &g.outcome {
            VerifiedOutcome::Counterexample(c) => {
                let mut data = json!({"kind":"replayed-counterexample","observation":observation(&c.observation)?,"dependencyInputs":dependency_inputs_data(c.dependency_inputs.as_ref(), keys)?,"tuples":c.tuples.iter().map(|a|Ok(atom_data(&AtomKey::from_atom(keys,a)?))).collect::<Result<Vec<_>>>()?,"scope":match c.replay_scope {ReplayScope::WholeProgram=>"whole-program",ReplayScope::ConeOnly=>"cone-only"},"producers":producers});
                if !c.incomplete_attribution.is_empty() {
                    data["incompleteAttribution"]=json!(c.incomplete_attribution.iter().map(|(a,c)|->Result<Value>{Ok(json!({"tuple":atom_data(&AtomKey::from_atom(keys,a)?),"reason":crate::exhaustion_data(c.phase,c.resource,c.details)}))}).collect::<Result<Vec<_>>>()?);
                }
                data
            }
            _ => json!({"kind":"no-witness","producers":producers}),
        },
        crate::Evidence::Region(r) => {
            let cycle = r
                .cycle
                .edges
                .iter()
                .map(|edge| {
                    Ok(crate::cycles::cycle_edge_data(
                        &AtomKey::from_atom(keys, &edge.consumer)?,
                        &AtomKey::from_atom(keys, &edge.provider)?,
                        edge.polarity == denotate_check::Polarity::Negative,
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            let mut data = match &r.completion {
                CompletionOutcome::NoMeaning(n) => {
                    json!({"kind":"no-meaning-observation","observation":observation(&n.observation)?,"producers":producers,"cycles":[cycle]})
                }
                _ => json!({"kind":"no-witness","producers":producers,"cycles":[cycle]}),
            };
            if !r.admission_skips.is_empty() {
                data["admissionSkips"] = json!(r.admission_skips.iter().map(|s| -> Result<Value> {
                    Ok(json!({"attempt":s.kind.label(),"head":atom_data(&AtomKey::from_atom(keys,&s.head)?),
                        "occurrence":s.occurrence.map(|o|keys.bindings().key(o).map(occurrence)).transpose()?,
                        "reason":crate::exhaustion_data(s.reason.phase,s.reason.resource,s.reason.details)}))
                }).collect::<Result<Vec<_>>>()?);
            }
            data
        }
    })
}

fn result_reason(result: &ScopedResult) -> Option<Value> {
    match result {
        ScopedResult::Inconclusive(r) => {
            Some(crate::exhaustion_data(&r.phase, &r.resource, r.details))
        }
        ScopedResult::Unsupported(UnsupportedReason::UnsettledNegativeCycle) => {
            Some(json!({"kind":"unsettled-negative-cycle"}))
        }
        ScopedResult::Unsupported(UnsupportedReason::DependsOnUnsettled(regions)) => Some(
            json!({"kind":"unsettled-dependencies","regions":regions.iter().map(|r|r.0.iter().map(atom_data).collect::<Vec<_>>()).collect::<Vec<_>>()}),
        ),
        _ => None,
    }
}

fn attribution_data<E>(attribution: Option<&Attribution<E>>) -> Value {
    match attribution {
        None => Value::Null,
        Some(Attribution::Complete(_)) => json!({"state":"complete"}),
        Some(Attribution::Incomplete(c)) => json!({
            "state":"incomplete", "reason":crate::exhaustion_data(c.phase, c.resource, c.details)
        }),
    }
}

fn dependency_inputs_data(
    scope: Option<&Attribution<BTreeSet<GroundAtom>>>,
    keys: &SemanticKeys,
) -> Result<Value> {
    Ok(match scope {
        Some(Attribution::Complete(inputs)) => json!({"state":"complete","inputs":inputs.iter()
            .map(|a| AtomKey::from_atom(keys, a)).collect::<std::result::Result<BTreeSet<_>,_>>()?
            .iter().map(atom_data).collect::<Vec<_>>()}),
        other => attribution_data(other),
    })
}
