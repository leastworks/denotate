use crate::{
    limits::{Budget, Result},
    symbolic::retain,
    *,
};
use biodivine_lib_bdd::op_function;
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Instant,
};

/// Dependency-closed ground scope, not just a Boolean function's input support.
/// Includes every possible defining instance and structural-absence premise.
#[derive(Debug, Clone)]
pub struct DependencyCone {
    pub roots: BTreeSet<GroundAtom>,
    pub facts: BTreeSet<GroundAtom>,
    pub rules: BTreeSet<GroundRuleId>,
    pub components: BTreeSet<ComponentId>,
    pub blocked_by: BTreeSet<ComponentId>,
}

/// The rules producing each head, by rule id, in program order. Owned, so
/// one index can serve the cones of many questions on the same program.
#[derive(Debug)]
pub(crate) struct ProducerIndex(BTreeMap<GroundAtom, Vec<GroundRuleId>>);
impl ProducerIndex {
    pub(crate) fn new(program: &GroundProgram, budget: &mut Budget<'_>) -> Result<Self> {
        let mut producers = BTreeMap::<_, Vec<_>>::new();
        for rule in program.rules() {
            budget.tick("dependency cones")?;
            producers
                .entry(rule.head.atom.clone())
                .or_default()
                .push(rule.id);
        }
        Ok(Self(producers))
    }
}
enum Producers<'p> {
    Own(BTreeMap<&'p GroundAtom, Vec<&'p GroundRule>>),
    Shared(&'p ProducerIndex),
}
pub(crate) struct ConeIndex<'p> {
    program: &'p GroundProgram,
    producers: Producers<'p>,
}
impl<'p> ConeIndex<'p> {
    pub(crate) fn new(program: &'p GroundProgram, budget: &mut Budget<'_>) -> Result<Self> {
        let mut producers = BTreeMap::<_, Vec<_>>::new();
        for rule in program.rules() {
            budget.tick("dependency cones")?;
            producers.entry(&rule.head.atom).or_default().push(rule);
        }
        Ok(Self {
            program,
            producers: Producers::Own(producers),
        })
    }
    /// Cones over a prebuilt index of the same program.
    pub(crate) fn shared(program: &'p GroundProgram, index: &'p ProducerIndex) -> Self {
        Self {
            program,
            producers: Producers::Shared(index),
        }
    }
    /// Each producer of `fact` in turn, without collecting them first, so
    /// the budget is checked per rule.
    fn each_producer(
        &self,
        fact: &GroundAtom,
        mut visit: impl FnMut(&'p GroundRule) -> Result<()>,
    ) -> Result<()> {
        match &self.producers {
            Producers::Own(map) => {
                for rule in map.get(fact).into_iter().flatten() {
                    visit(rule)?;
                }
            }
            Producers::Shared(index) => {
                for id in index.0.get(fact).into_iter().flatten() {
                    visit(self.program.rule(*id).ok_or(CheckError::InvalidRequest(
                        "a producer index from another program",
                    ))?)?;
                }
            }
        }
        Ok(())
    }
    pub(crate) fn build(
        &self,
        roots: impl IntoIterator<Item = GroundAtom>,
        budget: &mut Budget<'_>,
    ) -> Result<DependencyCone> {
        self.build_stopping(roots, |_| false, budget)
    }
    /// The cone of `roots`, entering no producer of a fact `stop` accepts:
    /// such a fact is a member with no rules of its own.
    pub(crate) fn build_stopping(
        &self,
        roots: impl IntoIterator<Item = GroundAtom>,
        stop: impl Fn(&GroundAtom) -> bool,
        budget: &mut Budget<'_>,
    ) -> Result<DependencyCone> {
        let mut cone = DependencyCone {
            roots: BTreeSet::new(),
            facts: BTreeSet::new(),
            rules: BTreeSet::new(),
            components: BTreeSet::new(),
            blocked_by: BTreeSet::new(),
        };
        for root in roots {
            budget.tick("dependency cones")?;
            self.program.validate_atom(&root)?;
            cone.roots.insert(root);
        }
        let mut pending: Vec<_> = cone.roots.iter().cloned().collect();
        while let Some(fact) = pending.pop() {
            budget.tick("dependency cones")?;
            if !cone.facts.insert(fact.clone()) {
                continue;
            }
            if self.program.is_possible(&fact)? {
                let component = self.program.component_for(&fact)?;
                cone.components.insert(component.id);
                for root in &component.blocked_by {
                    budget.tick("dependency cones")?;
                    cone.blocked_by.insert(*root);
                }
            }
            if stop(&fact) {
                continue;
            }
            self.each_producer(&fact, |rule| {
                budget.tick("dependency cones")?;
                cone.rules.insert(rule.id);
                for literal in rule.dependency_literals() {
                    budget.tick("dependency cones")?;
                    pending.push(literal.term.atom.clone());
                }
                // Joint replacement removes executable forwarding edges.
                // Keep their already-certified positive sources in replay
                // scopes so findings can still show authored derivations.
                for replacement in &rule.replacements {
                    budget.tick("joint evidence dependencies")?;
                    if let Some(literal) =
                        self.program.joint_premise(rule.id, replacement.occurrence)
                    {
                        if literal.polarity == Polarity::Positive {
                            pending.push(literal.term.atom.clone());
                        }
                    }
                }
                Ok(())
            })?;
        }
        Ok(cone)
    }
}
impl GroundProgram {
    pub fn dependency_cone(
        &self,
        roots: impl IntoIterator<Item = GroundAtom>,
        limits: &Limits,
    ) -> Result<DependencyCone> {
        limits.cancellation.check()?;
        let mut budget = Budget::new(limits);
        self.dependency_cone_with_budget(roots, &mut budget)
    }
    pub(crate) fn dependency_cone_with_budget(
        &self,
        roots: impl IntoIterator<Item = GroundAtom>,
        budget: &mut Budget<'_>,
    ) -> Result<DependencyCone> {
        ConeIndex::new(self, budget)?.build(roots, budget)
    }
}

#[derive(Debug, Clone)]
pub enum GroupOutcome {
    /// Proved only for this dependency-closed group, over every input observation.
    Proved,
    /// Raw nonempty violation condition; use verify_at_most_one for a replayed finding.
    Overlap(Condition),
    Unsupported,
    Inconclusive(Inconclusive),
}
#[derive(Debug, Clone)]
pub struct GroupCheck {
    pub group: AtMostOneGroup,
    pub cone: DependencyCone,
    pub outcome: GroupOutcome,
}
#[derive(Debug)]
pub struct PropertyReport {
    /// Independent of group outcomes; never implies obligations passed.
    pub whole_program_admitted: bool,
    pub unresolved_components: BTreeSet<ComponentId>,
    /// Nontrivial groups only; zero/one possible tuple needs no Boolean query.
    pub groups: Vec<GroupCheck>,
    pub metrics: SymbolicMetrics,
}

impl<const WITHIN_W: bool> SymbolicMeaning<'_, WITHIN_W> {
    /// Check all represented at_most_one obligations over every input assignment.
    /// Uses the selected permitted-world condition; an inconsistent context is
    /// an explicit error at this low-level property-query boundary.
    /// Budget exhaustion is explicit per group once indexing succeeds. Earlier
    /// completed groups are retained; internal failures still return an error.
    pub fn check_at_most_one(&self, limits: &Limits) -> Result<PropertyReport> {
        self.check_queries(limits, None)
    }
    pub(crate) fn check_queries(
        &self,
        limits: &Limits,
        mut queries: Option<&mut QueryRun<'_>>,
    ) -> Result<PropertyReport> {
        limits.cancellation.check()?;
        if !self.program.assumptions_consistent() {
            return Err(if self.program.input_universe_is_empty() {
                CheckError::EmptyInputUniverse
            } else {
                CheckError::InconsistentAssumptions
            });
        }
        let start = Instant::now();
        let mut budget = if queries.is_some() {
            Budget::tracked(limits)
        } else {
            Budget::new(limits)
        };
        let index = ConeIndex::new(self.program, &mut budget);
        if let Err(error) = &index {
            budget.failure(error);
        }
        if let Some(q) = queries.as_mut() {
            // Operational errors cannot commit a receipt.
            if let Err(error) = &index {
                Inconclusive::from_error(error.clone())?;
            }
            let dependency = if q.receipts.get(&QueryKey::Admission).is_some() {
                QueryKey::Admission
            } else {
                QueryKey::Preparation
            };
            budget.record(q.receipts, QueryKey::ConeIndex, [dependency])?;
        }
        let index = index?;
        let mut work = budget.used();
        let mut groups = Vec::new();
        let mut retained = 0;
        let mut retained_nodes = 0;
        let mut ordered: Vec<_> = self.program.at_most_one_groups().collect();
        if let Some(q) = queries.as_ref() {
            let keyed = ordered
                .into_iter()
                .map(|g| Ok((q.group(g)?, g)))
                .collect::<Result<BTreeMap<_, _>>>()?;
            ordered = keyed.into_values().collect();
        }
        #[cfg(any(test, feature = "test-support"))]
        if queries.is_some() {
            crate::accounting::test_schedule(&mut ordered);
        }
        for group in ordered {
            let _stage = limits.progress.sampled("uniqueness", true, || {
                CheckingTarget::Obligation(group.obligation)
            });
            let mut tuples: Vec<_> = group.tuples.iter().collect();
            if let Some(q) = queries.as_ref() {
                let keyed = tuples
                    .into_iter()
                    .map(|a| Ok((AtomKey::from_atom(q.keys, a).map_err(CheckError::Keys)?, a)))
                    .collect::<Result<BTreeMap<_, _>>>()?;
                tuples = keyed.into_values().collect();
            }
            if queries.is_some() {
                budget = Budget::tracked(limits);
                retained = 0;
            }
            let mut cone = DependencyCone {
                roots: group.tuples.iter().cloned().collect(),
                facts: BTreeSet::new(),
                rules: BTreeSet::new(),
                components: BTreeSet::new(),
                blocked_by: BTreeSet::new(),
            };
            let result = (|| -> Result<GroupOutcome> {
                budget.tick("property checks")?;
                cone = index.build(group.tuples.iter().cloned(), &mut budget)?;
                let outcome = if let Some(cause) = cone
                    .components
                    .iter()
                    .find_map(|id| self.inconclusive.get(id))
                {
                    GroupOutcome::Inconclusive(*cause)
                } else if let Some(unknown) = tuples.iter().find_map(|a| self.unknown.get(*a)) {
                    GroupOutcome::Inconclusive(unknown.reason)
                } else if !cone.blocked_by.is_empty() {
                    self.program
                        .admission_limit()
                        .map_or(GroupOutcome::Unsupported, GroupOutcome::Inconclusive)
                } else {
                    let mut violation = self.context.false_condition();
                    for (i, left) in tuples.iter().enumerate() {
                        for right in &tuples[i + 1..] {
                            budget.tick("property checks")?;
                            let pair = self.context.apply(
                                &self.known(left)?,
                                &self.known(right)?,
                                op_function::and,
                                &mut budget,
                            )?;
                            violation = self.context.apply(
                                &violation,
                                &pair,
                                op_function::or,
                                &mut budget,
                            )?;
                        }
                    }
                    let violation = self.context.restrict(&violation, &mut budget)?;
                    if violation.is_false() {
                        GroupOutcome::Proved
                    } else {
                        retained = retain(retained, 0, violation.node_count(), &mut budget)?;
                        GroupOutcome::Overlap(violation)
                    }
                };
                Ok(outcome)
            })();
            let outcome = match result {
                Ok(value) => value,
                Err(error) => {
                    budget.failure(&error);
                    GroupOutcome::Inconclusive(Inconclusive::from_error(error)?)
                }
            };
            if let Some(q) = queries.as_mut() {
                work += budget.used();
                retained_nodes += retained;
                budget.record(
                    q.receipts,
                    QueryKey::Property(q.group(group)?),
                    [QueryKey::Symbolic, QueryKey::ConeIndex],
                )?;
            }
            groups.push(GroupCheck {
                group: group.clone(),
                cone,
                outcome,
            });
        }
        let mut unresolved_components = BTreeSet::new();
        for component in self.program.components() {
            if component.cycle.is_some() {
                unresolved_components.insert(component.id);
            }
        }
        Ok(PropertyReport {
            whole_program_admitted: self.is_complete(),
            unresolved_components,
            groups,
            metrics: SymbolicMetrics {
                elapsed: start.elapsed(),
                work: if queries.is_some() {
                    work
                } else {
                    budget.used()
                },
                retained_condition_nodes: if queries.is_some() {
                    retained_nodes
                } else {
                    retained
                },
            },
        })
    }
}

impl GroundProgram {
    pub(crate) fn dependency_inputs_with_budget(
        &self,
        roots: impl IntoIterator<Item = GroundAtom>,
        budget: &mut Budget<'_>,
    ) -> Result<BTreeSet<GroundAtom>> {
        let cone = self.dependency_cone_with_budget(roots, budget)?;
        let mut inputs = BTreeSet::new();
        for atom in cone.facts {
            budget.tick("diagnostic dependency inputs")?;
            if self.inputs.contains(&atom) {
                inputs.insert(atom);
            }
        }
        Ok(inputs)
    }

    /// Optional display scopes are collected only after checking. Each witness has
    /// its own allowance, independent of verdicts and source attribution.
    pub(crate) fn annotate_diagnostic_inputs(
        &self,
        report: &mut Verification<'_>,
        limits: &Limits,
    ) -> Result<()> {
        let scope = |result: Result<BTreeSet<GroundAtom>>| -> Result<_> {
            Ok(Some(match result {
                Ok(inputs) => Attribution::Complete(inputs),
                Err(error) => {
                    limits.progress.failure(&error);
                    Attribution::Incomplete(Inconclusive::from_error(error)?)
                }
            }))
        };
        for group in &mut report.groups {
            if let VerifiedOutcome::Counterexample(example) = &mut group.outcome {
                let _stage = limits.progress.advisory(
                    "attribution",
                    CheckingTarget::Obligation(group.group.obligation),
                );
                example.dependency_inputs = scope(self.dependency_inputs_with_budget(
                    example.tuples.iter().cloned(),
                    &mut Budget::new(limits),
                ))?;
            }
        }
        for (id, report) in &mut report.coverage {
            let _stage = limits
                .progress
                .advisory("attribution", CheckingTarget::Obligation(*id));
            let shape = self
                .coverage
                .get(id)
                .ok_or(CheckError::Internal("missing coverage shape"))?;
            for example in &mut report.examples {
                let mut budget = Budget::new(limits);
                let result = (|| {
                    // An absent group has no witness tuple. Include every possible
                    // candidate in the group, including alternative producers.
                    let mut roots = Vec::new();
                    for atom in self.atoms() {
                        budget.tick("coverage diagnostic members")?;
                        if atom.relation == shape.relation
                            && shape
                                .columns
                                .iter()
                                .zip(&example.group)
                                .all(|(column, value)| atom.arguments[*column] == *value)
                        {
                            roots.push(atom.clone());
                        }
                    }
                    self.dependency_inputs_with_budget(roots, &mut budget)
                })();
                example.dependency_inputs = scope(result)?;
            }
        }
        Ok(())
    }
}
