//! Bounded planning questions. Runtime paths pin actual inputs, never H or an
//! H-justified derived value. Accepted-value proofs do not decide runtime acceptance.
use super::*;

#[derive(Debug, Clone, Copy)]
struct Settled {
    exists: bool,
    complete: bool,
}
/// The path outcome from the classification searches. Inputs with no
/// classification interpretation are invalid input that the runtime plan rejects
/// (024.38). No accepted world: every world rejects, whatever the no-meaning
/// search found. Universal acceptance needs rejection and no-meaning settled empty.
fn path_outcome(
    ambiguous: Settled,
    accepted: Settled,
    rejected: Settled,
    no_meaning: Settled,
) -> PathOutcome {
    if ambiguous.exists {
        PathOutcome::Invalid
    } else if !ambiguous.complete || !accepted.complete {
        PathOutcome::Inconclusive
    } else if !accepted.exists {
        PathOutcome::Reject
    } else if rejected.exists || no_meaning.exists {
        PathOutcome::Mixed
    } else if rejected.complete && no_meaning.complete {
        PathOutcome::Accept
    } else {
        PathOutcome::Inconclusive
    }
}
#[cfg(test)]
mod outcome_tests {
    use super::*;
    #[test]
    fn an_unsettled_no_meaning_search_never_certifies_universal_acceptance() {
        let s = |exists, complete| Settled { exists, complete };
        let (none, found, cut) = (s(false, true), s(true, true), s(false, false));
        // Accepted, no genuine reject, no-meaning cut off: not Accept.
        assert_eq!(
            path_outcome(none, found, none, cut),
            PathOutcome::Inconclusive
        );
        assert_eq!(path_outcome(none, found, none, none), PathOutcome::Accept);
        assert_eq!(path_outcome(none, found, none, found), PathOutcome::Mixed);
        // Nothing accepted: every world rejects, whatever no-meaning found.
        assert_eq!(path_outcome(none, none, none, cut), PathOutcome::Reject);
        assert_eq!(path_outcome(none, none, found, none), PathOutcome::Reject);
        assert_eq!(path_outcome(found, found, none, none), PathOutcome::Invalid);
        assert_eq!(
            path_outcome(cut, found, none, none),
            PathOutcome::Inconclusive
        );
    }
}

/// Facts observed at runtime. `planning_context` and `planning_constant` reject
/// derived pins, rather than treat a tentative H-justified value as a runtime
/// fact outside H. `planning_path_step` and `planning_discharged` accept a
/// derived pin only as the planner gives it: an atom computed from its rules
/// alone, down to inputs, so every interpretation shares its value.
pub type RuntimePath = BTreeMap<GroundAtom, bool>;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PathOutcome {
    NoPermittedInputs,
    Accept,
    Reject,
    Mixed,
    Invalid,
    Inconclusive,
}
#[derive(Debug, Clone)]
pub struct PlanningContext {
    pub outcome: PathOutcome,
    pub assumptions: Vec<AssumptionAnalysis>,
    pub classification: Option<Classification>,
    pub inconclusive: Option<Inconclusive>,
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ConstantScope {
    /// No processing equations may justify a classification step.
    Classification,
    /// Frozen live cone of the target, union C(H). No unrelated downstream rules.
    Output,
}
#[derive(Debug, Clone)]
pub enum PlanningConstant {
    Proven {
        value: bool,
        example: Model,
    },
    Varying(Pair),
    /// No scoped interpretation exists. Never a vacuous constant proof.
    NoInterpretation,
    ContextNotReady(Box<PlanningContext>),
    Inconclusive(Inconclusive),
}

impl Engine {
    /// Classify all certified W observations extending a runtime path. The
    /// selected contract is audited independently over U, exactly as in checking.
    /// Without H every certified observation is accepted; output meaning is a
    /// separate query and may still fail.
    /// One cumulative SAT allowance for this pass (its runs share it).
    pub fn planning_context(
        &self,
        path: &RuntimePath,
        options: &CheckOptions,
    ) -> Result<PlanningContext> {
        self.scoped().planning_context_in(path, options)
    }
    fn planning_context_in(
        &self,
        path: &RuntimePath,
        options: &CheckOptions,
    ) -> Result<PlanningContext> {
        // Validate pins even when the contract cannot be certified.
        let world = self.worlds_using(
            &WorldQuery {
                pins: path.iter().map(|(a, v)| (a.clone(), *v)).collect(),
                ..Default::default()
            },
            &mut Budget::new(&self.limits),
        )?;
        let assumptions = self.assumption_analysis(options)?;
        let mut result = PlanningContext {
            outcome: PathOutcome::Inconclusive,
            assumptions,
            classification: None,
            inconclusive: None,
        };
        if result.assumptions.iter().any(|a| !a.certified()) {
            result.outcome = if result
                .assumptions
                .iter()
                .any(|a| a.ambiguous.exists() || a.no_meaning.exists())
            {
                PathOutcome::Invalid
            } else {
                PathOutcome::Inconclusive
            };
            return Ok(result);
        }
        match world {
            WorldAnswer::NoWorld => {
                result.outcome = PathOutcome::NoPermittedInputs;
                return Ok(result);
            }
            WorldAnswer::Inconclusive(c) => {
                result.inconclusive = Some(c);
                return Ok(result);
            }
            WorldAnswer::World(_) => {}
        }
        if self.classification.is_none() {
            result.outcome = PathOutcome::Accept;
            return Ok(result);
        }
        let ambiguous = self.symbolic_pair_in(path, true, true, options, 1)?;
        let accepted =
            self.symbolic_accepted_in(path, matches!(ambiguous, Search::None), options, 1)?;
        let rejected = self.symbolic_rejected_in(path, options, 1)?;
        let no_meaning = self.symbolic_no_meaning_in(path, true, true, options, 1)?;
        // Inputs with no classification interpretation are invalid input that
        // the runtime plan rejects (024.38). No accepted world: every world
        // rejects, whatever the no-meaning search found. Universal acceptance
        // needs both rejection and no-meaning settled empty.
        let state = |exists: bool, complete: bool| Settled { exists, complete };
        result.outcome = path_outcome(
            state(ambiguous.exists(), ambiguous.complete()),
            state(accepted.exists(), accepted.complete()),
            state(rejected.exists(), rejected.complete()),
            state(no_meaning.exists(), no_meaning.complete()),
        );
        result.classification = Some(Classification {
            accepted,
            rejected,
            no_meaning,
            ambiguous,
            no_meaning_explanation: None,
        });
        Ok(result)
    }

    /// Prove a target constant over accepted interpretations, retaining helper
    /// freedom. This is a conditional value proof, NOT an acceptance certificate,
    /// proof of scoped existence for every observation, or permission to fabricate
    /// a raw input/task result. Runtime outcome is always `planning_context`.
    /// One cumulative SAT allowance for this pass (its runs share it).
    pub fn planning_constant(
        &self,
        path: &RuntimePath,
        target: &GroundAtom,
        scope: ConstantScope,
        options: &CheckOptions,
    ) -> Result<PlanningConstant> {
        self.scoped()
            .planning_constant_in(path, target, scope, options)
    }
    fn planning_constant_in(
        &self,
        path: &RuntimePath,
        target: &GroundAtom,
        scope: ConstantScope,
        options: &CheckOptions,
    ) -> Result<PlanningConstant> {
        self.program.validate_atom(target)?;
        if scope == ConstantScope::Classification && self.classification.is_none() {
            return Err(CheckError::InvalidRequest(
                "classification constant requires a hypothesis",
            ));
        }
        let context = self.planning_context(path, options)?;
        if !matches!(context.outcome, PathOutcome::Accept | PathOutcome::Mixed) {
            return Ok(PlanningConstant::ContextNotReady(Box::new(context)));
        }
        let answer = self.symbolic_search_in(path, "completion planning constant", 1, |s| {
            let mut members = self
                .classification
                .as_ref()
                .map_or_else(BTreeSet::new, |(_, m, _)| m.as_ref().clone());
            let mut cone = self.classification.as_ref().map_or_else(
                || self.cone.as_ref().clone(),
                |(c, _, _)| c.as_ref().clone(),
            );
            if scope == ConstantScope::Classification
                && !members.contains(target)
                && !self.input_relations.contains(&target.relation)
            {
                return Err(CheckError::InvalidRequest(
                    "target is outside classification scope",
                ));
            }
            if scope == ConstantScope::Output {
                members.extend(
                    self.program
                        .dependency_cone_with_budget([target.clone()], s.run.budget)?
                        .facts,
                );
                cone = self.cone.as_ref().clone();
                cone.rules.retain(|r| members.contains(&cone.atoms[r.head]));
            }
            let encoded = s.encode(&cone, true)?;
            let literal = if self.input_relations.contains(&target.relation) {
                s.run.input(target)?
            } else {
                self.program
                    .atom_index
                    .get(target)
                    .map(|i| encoded.encoding.vars[*i])
                    .unwrap_or(!s.run.truth)
            };
            if !s.solve(&[encoded.gate], &[])? {
                return Ok(None);
            }
            let values = s.values(&cone, &encoded)?;
            let mut first = self.model(values, ModelScope::Property);
            members.insert(target.clone());
            first.members = Some(Arc::new(members));
            let value = first.value(target).unwrap();
            if !s.solve(&[encoded.gate], &[if value { !literal } else { literal }])? {
                return Ok(Some(PlanningConstant::Proven {
                    value,
                    example: first,
                }));
            }
            let mut second = self.model(s.values(&cone, &encoded)?, ModelScope::Property);
            second.members = first.members.clone();
            Ok(Some(PlanningConstant::Varying(Pair { first, second })))
        })?;
        Ok(match answer {
            Search::Exists(a) => a,
            Search::None => PlanningConstant::NoInterpretation,
            Search::Inconclusive(c) => PlanningConstant::Inconclusive(c),
            Search::NotAnalysed => unreachable!(),
        })
    }
}

/// Output meaning in the frozen union of explicit root cones and C(H). The
/// requested atoms must be determined even when omitted from declared decisions;
/// other helpers remain free. Classification is audited independently first.
#[derive(Debug, Clone)]
pub struct PlanningOutputs {
    pub context: PlanningContext,
    pub members: BTreeSet<GroundAtom>,
    pub no_meaning: Search<Observation>,
    pub ambiguous: Search<Pair>,
}
impl PlanningOutputs {
    pub fn certified(&self) -> bool {
        matches!(
            self.context.outcome,
            PathOutcome::Accept | PathOutcome::Mixed
        ) && matches!(self.no_meaning, Search::None)
            && matches!(self.ambiguous, Search::None)
    }
}
impl Engine {
    /// One cumulative SAT allowance for this pass (its runs share it).
    pub fn planning_outputs(
        &self,
        path: &RuntimePath,
        targets: &BTreeSet<GroundAtom>,
        options: &CheckOptions,
    ) -> Result<PlanningOutputs> {
        self.scoped().planning_outputs_in(path, targets, options)
    }
    fn planning_outputs_in(
        &self,
        path: &RuntimePath,
        targets: &BTreeSet<GroundAtom>,
        options: &CheckOptions,
    ) -> Result<PlanningOutputs> {
        let mut budget = Budget::new(&self.limits);
        for atom in targets {
            budget.tick("completion planning scope")?;
            self.program.validate_atom(atom)?;
            if self
                .ignored_input_domains
                .iter()
                .any(|i| i.input == atom.relation)
            {
                return Err(CheckError::InvalidRequest(
                    "planning output input domain was omitted; use prepare_for_planning",
                ));
            }
        }
        let context = self.planning_context(path, options)?;
        let mut answer = PlanningOutputs {
            context,
            members: BTreeSet::new(),
            no_meaning: Search::NotAnalysed,
            ambiguous: Search::NotAnalysed,
        };
        if !matches!(
            answer.context.outcome,
            PathOutcome::Accept | PathOutcome::Mixed
        ) {
            return Ok(answer);
        }
        let mut members = self
            .program
            .dependency_cone_with_budget(targets.iter().cloned(), &mut budget)?
            .facts;
        if let Some((_, cm, _)) = &self.classification {
            members.extend(cm.iter().cloned());
        }
        budget.charge(
            self.cone.atoms.len() + self.cone.rules.len(),
            "completion planning scope",
        )?;
        let mut cone = self.cone.as_ref().clone();
        cone.rules.retain(|r| members.contains(&cone.atoms[r.head]));
        answer.members = members.clone();
        answer.no_meaning = self.symbolic_no_meaning_cone(path, false, true, options, 1, &cone)?;
        answer.ambiguous =
            self.symbolic_search_in(path, "completion planning output ambiguity", 1, |s| {
                let a = s.encode(&cone, true)?;
                let b = s.encode(&cone, true)?;
                let diff = s.difference_selected(&cone, &a, &b, Some(targets), false)?;
                if !s.solve(&[a.gate, b.gate, diff], &[])? {
                    return Ok(None);
                }
                let mut first = self.model(s.values(&cone, &a)?, ModelScope::Property);
                let mut second = self.model(s.values(&cone, &b)?, ModelScope::Property);
                let members = Arc::new(members);
                first.members = Some(members.clone());
                second.members = Some(members);
                Ok(Some(Pair { first, second }))
            })?;
        Ok(answer)
    }
}

/// One step of the planner's path driver on a runtime path (input pins only).
#[derive(Debug, Clone)]
pub enum PathStep {
    /// No permitted message on the path has an interpretation of the scope (with
    /// H when requested). Never a vacuous constant proof.
    Empty,
    /// Interpretations exist; `constants` are derived atoms of the scope with one
    /// value in all of them. Substituting some of them is exact only where
    /// `planning_discharged` confirms it for exactly that set.
    Forced {
        constants: Vec<(GroundAtom, bool)>,
    },
    Inconclusive(Inconclusive),
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Discharge {
    /// Every interpretation of the scope with these constants substituted
    /// satisfies their definitions: the substitution changes nothing.
    Implied,
    /// Not shown: the plan must check the definitions at runtime.
    NotImplied,
    Inconclusive(Inconclusive),
}
impl Engine {
    /// The scope cone: C(H) (`outputs` is `None`) or the output cones with C(H)
    /// (the base, with all its rules), plus, for the path's derived pins outside the
    /// base, their definitions through rules the path does not falsify. The
    /// planner pins only atoms whose live rules read inputs and such atoms, so
    /// this extension is acyclic on the path and unique: it adds no
    /// interpretation and imports no contradiction from outside the base.
    /// Returns the cone and the base members.
    fn planning_scope(
        &self,
        path: &RuntimePath,
        outputs: Option<&BTreeSet<GroundAtom>>,
        budget: &mut Budget<'_>,
    ) -> Result<(Cone, BTreeSet<GroundAtom>)> {
        let classification = match &self.classification {
            Some((c, cm, _)) => Some((c, cm)),
            None => None,
        };
        let mut base = match (outputs, classification) {
            (None, Some((_, cm))) => cm.as_ref().clone(),
            (None, None) => {
                return Err(CheckError::InvalidRequest(
                    "a classification step requires a hypothesis",
                ));
            }
            (Some(targets), _) => {
                for atom in targets {
                    self.program.validate_atom(atom)?;
                }
                let mut members = self
                    .program
                    .dependency_cone_with_budget(targets.iter().cloned(), budget)?
                    .facts;
                if let Some((_, cm)) = classification {
                    members.extend(cm.iter().cloned());
                }
                members
            }
        };
        let derived: Vec<_> = path
            .keys()
            .filter(|a| !self.input_relations.contains(&a.relation) && !base.contains(*a))
            .cloned()
            .collect();
        if outputs.is_none() && derived.is_empty() {
            let (c, cm) = classification.unwrap();
            return Ok((c.as_ref().clone(), cm.as_ref().clone()));
        }
        budget.charge(
            self.cone.atoms.len() + self.cone.rules.len(),
            "completion planning scope",
        )?;
        let pinned: BTreeMap<usize, bool> = path
            .iter()
            .filter_map(|(a, v)| self.program.atom_index.get(a).map(|i| (*i, *v)))
            .collect();
        let live = |r: &crate::sat_probe::Rule| {
            r.body
                .iter()
                .all(|(i, p)| pinned.get(i).is_none_or(|v| v == p))
        };
        let mut by_head = BTreeMap::<usize, Vec<usize>>::new();
        for (n, r) in self.cone.rules.iter().enumerate() {
            by_head.entry(r.head).or_default().push(n);
        }
        let base_index: BTreeSet<usize> = base
            .iter()
            .filter_map(|a| self.program.atom_index.get(a).copied())
            .collect();
        let mut extra = BTreeSet::new();
        let mut pending: Vec<usize> = derived
            .iter()
            .filter_map(|a| self.program.atom_index.get(a).copied())
            .collect();
        while let Some(x) = pending.pop() {
            budget.tick("completion planning scope")?;
            if base_index.contains(&x) || self.cone.input[x] || !extra.insert(x) {
                continue;
            }
            for n in by_head.get(&x).into_iter().flatten() {
                let r = &self.cone.rules[*n];
                if live(r) {
                    pending.extend(r.body.iter().map(|(i, _)| *i));
                }
            }
        }
        let mut cone = self.cone.as_ref().clone();
        cone.rules
            .retain(|r| base_index.contains(&r.head) || (extra.contains(&r.head) && live(r)));
        let members = std::mem::take(&mut base);
        Ok((cone, members))
    }
    /// Input pins and derived pins, by atom index.
    fn planning_pins(
        &self,
        path: &RuntimePath,
        budget: &mut Budget<'_>,
    ) -> Result<(Vec<(usize, bool)>, Vec<(usize, bool)>)> {
        let (mut inputs, mut derived) = (vec![], vec![]);
        for (atom, value) in path {
            budget.tick("completion planning path")?;
            if let Some(i) = self.program.atom_index.get(atom) {
                if self.input_relations.contains(&atom.relation) {
                    inputs.push((*i, *value));
                } else {
                    derived.push((*i, *value));
                }
            }
        }
        Ok((inputs, derived))
    }
    /// The driver's satisfiability and forcing question on `path`. Scope: C(H)
    /// when `outputs` is `None` (requires H), else the frozen union of the output
    /// cones and C(H). `hypothesis` adds H (ignored without one).
    pub fn planning_path_step(
        &self,
        path: &RuntimePath,
        outputs: Option<&BTreeSet<GroundAtom>>,
        hypothesis: bool,
    ) -> Result<PathStep> {
        self.planning_path_step_skipping(path, outputs, hypothesis, &[])
    }
    /// `planning_path_step` without re-proving `known`: constants the caller
    /// proved for a region containing this path, in the same scope and context
    /// (a child path inherits its ancestors'). They stay constant here; they are
    /// not reported again. The scope is untouched, and the path's satisfiability
    /// is still established (by forcing's solves, or by one solve when every
    /// candidate is known).
    pub fn planning_path_step_skipping(
        &self,
        path: &RuntimePath,
        outputs: Option<&BTreeSet<GroundAtom>>,
        hypothesis: bool,
        known: &[GroundAtom],
    ) -> Result<PathStep> {
        self.scoped()
            .planning_path_step_in(path, outputs, hypothesis, known)
    }
    fn planning_path_step_in(
        &self,
        path: &RuntimePath,
        outputs: Option<&BTreeSet<GroundAtom>>,
        hypothesis: bool,
        known: &[GroundAtom],
    ) -> Result<PathStep> {
        let limits = self.shared_limits(1);
        let mut budget = Budget::new(&limits);
        let (cone, members) = self.planning_scope(path, outputs, &mut budget)?;
        let (pins, derived) = self.planning_pins(path, &mut budget)?;
        let skip: BTreeSet<usize> = known
            .iter()
            .filter_map(|a| self.program.atom_index.get(a).copied())
            .collect();
        let forced = (|| {
            branches::force_on_path(
                self,
                Arc::new(cone.clone()),
                hypothesis,
                &pins,
                &derived,
                &skip,
                &mut budget,
            )
        })();
        let forced = match forced {
            Ok(f) => f,
            Err(error) => {
                self.limits.cancellation.check()?;
                return Ok(PathStep::Inconclusive(inconclusive(error)?));
            }
        };
        if forced.no_model {
            return Ok(PathStep::Empty);
        }
        if !forced.solved {
            // No forcing candidate, so forcing never solved: ask directly.
            match self.planning_solve(path, &cone, &derived, hypothesis)? {
                Search::Exists(()) => {}
                Search::None => return Ok(PathStep::Empty),
                Search::Inconclusive(c) => return Ok(PathStep::Inconclusive(c)),
                Search::NotAnalysed => unreachable!(),
            }
        }
        // Constants of the scope proper; the pins' extension is not reported.
        Ok(PathStep::Forced {
            constants: forced
                .constants
                .into_iter()
                .map(|(i, v)| (cone.atoms[i].clone(), v))
                .filter(|(a, _)| members.contains(a))
                .collect(),
        })
    }
    /// One solve: does the scope have an interpretation on `path` (with H when
    /// asked)? Input pins enter the world context; derived pins (values every
    /// interpretation shares) are assumptions on the encoding.
    fn planning_solve(
        &self,
        path: &RuntimePath,
        cone: &Cone,
        derived: &[(usize, bool)],
        hypothesis: bool,
    ) -> Result<Search<()>> {
        let inputs: RuntimePath = path
            .iter()
            .filter(|(a, _)| self.input_relations.contains(&a.relation))
            .map(|(a, v)| (a.clone(), *v))
            .collect();
        self.symbolic_search_in(&inputs, "completion planning path", 1, |s| {
            let encoded = s.encode(cone, hypothesis)?;
            let pins: Vec<_> = derived
                .iter()
                .map(|(i, v)| {
                    let l = encoded.encoding.vars[*i];
                    if *v { l } else { !l }
                })
                .collect();
            Ok(s.solve(&[encoded.gate], &pins)?.then_some(()))
        })
    }
    /// Whether every certified W observation extending `path` has an
    /// interpretation of the classification equations without H: `None` proves
    /// it (no classification no-meaning on the path), `Exists` gives a world
    /// that has none. With it, a value forced over the interpretations of C(H)
    /// without H holds on every such observation, rejecting ones included; a
    /// forcing answer alone covers only observations that have one. Only the
    /// path's input pins are used: the answer covers every observation
    /// extending them, a superset of the path when it pins derived atoms.
    /// Requires H. One cumulative SAT allowance for this pass.
    pub fn planning_classification_total(
        &self,
        path: &RuntimePath,
        options: &CheckOptions,
    ) -> Result<Search<Observation>> {
        let scoped = self.scoped();
        let this = &*scoped;
        if this.classification.is_none() {
            return Err(CheckError::InvalidRequest(
                "classification totality requires a hypothesis",
            ));
        }
        // Over all of W the configured search applies, splits included.
        if path.is_empty() {
            return this.symbolic_no_meaning(true, true, options, 1);
        }
        let inputs: RuntimePath = path
            .iter()
            .filter(|(a, _)| this.input_relations.contains(&a.relation))
            .map(|(a, v)| (a.clone(), *v))
            .collect();
        this.symbolic_no_meaning_in(&inputs, true, true, options, 1)
    }
    /// Whether every certified W observation extending `path`'s input pins has
    /// an interpretation of the classification equations without H in which
    /// every literal of `literals` holds together: `None` proves it, `Exists`
    /// gives a world that has none. The literals constrain the interpretation,
    /// never which observations are considered. Only input pins are used, so a
    /// proof covers the path; a world may lie off a branch a derived pin
    /// decides. Literals must belong to the classification cone. Requires H.
    /// One cumulative SAT allowance.
    pub fn planning_classification_compatible(
        &self,
        path: &RuntimePath,
        literals: &[(GroundAtom, bool)],
        options: &CheckOptions,
    ) -> Result<Search<Observation>> {
        if literals.is_empty() {
            return self.planning_classification_total(path, options);
        }
        let scoped = self.scoped();
        let this = &*scoped;
        let Some((cone, members, _)) = &this.classification else {
            return Err(CheckError::InvalidRequest(
                "classification compatibility requires a hypothesis",
            ));
        };
        let inputs: RuntimePath = path
            .iter()
            .filter(|(a, _)| this.input_relations.contains(&a.relation))
            .map(|(a, v)| (a.clone(), *v))
            .collect();
        let indexed = literals
            .iter()
            .map(|(a, v)| {
                if !members.contains(a) {
                    return Err(CheckError::InvalidRequest(
                        "compatibility literal outside the classification cone",
                    ));
                }
                // An in-scope atom omitted by sparse grounding is false.
                let i = this
                    .program
                    .atom_index
                    .get(a)
                    .copied()
                    .unwrap_or(cone.atoms.len() + 1);
                Ok((i, *v))
            })
            .collect::<Result<Vec<_>>>()?;
        this.symbolic_compatible_in(&inputs, &indexed, options, 1)
    }
    /// `planning_path_step` without forcing: whether the scope has an
    /// interpretation on `path` at all (one solve). `Forced` carries no
    /// constants.
    pub fn planning_nonempty(
        &self,
        path: &RuntimePath,
        outputs: Option<&BTreeSet<GroundAtom>>,
        hypothesis: bool,
    ) -> Result<PathStep> {
        let scoped = self.scoped();
        let this = &*scoped;
        let limits = this.shared_limits(1);
        let mut budget = Budget::new(&limits);
        let (cone, _) = this.planning_scope(path, outputs, &mut budget)?;
        let (_, derived) = this.planning_pins(path, &mut budget)?;
        Ok(
            match this.planning_solve(path, &cone, &derived, hypothesis)? {
                Search::Exists(()) => PathStep::Forced { constants: vec![] },
                Search::None => PathStep::Empty,
                Search::Inconclusive(c) => PathStep::Inconclusive(c),
                Search::NotAnalysed => unreachable!(),
            },
        )
    }
    /// Whether substituting exactly `constants` on `path` (in the same scope and
    /// context as `planning_path_step`) keeps the scope's interpretations.
    pub fn planning_discharged(
        &self,
        path: &RuntimePath,
        outputs: Option<&BTreeSet<GroundAtom>>,
        hypothesis: bool,
        constants: &[(GroundAtom, bool)],
    ) -> Result<Discharge> {
        let scoped = self.scoped();
        let this = &*scoped;
        let limits = this.shared_limits(1);
        let mut budget = Budget::new(&limits);
        let (cone, _) = this.planning_scope(path, outputs, &mut budget)?;
        let (pins, derived) = this.planning_pins(path, &mut budget)?;
        let result = (|| {
            let mut indexed = vec![];
            for (a, v) in constants {
                budget.tick("completion planning discharge")?;
                let i = *this
                    .program
                    .atom_index
                    .get(a)
                    .ok_or(CheckError::InvalidRequest("unknown substituted atom"))?;
                indexed.push((i, *v));
            }
            branches::implied_on_path(
                this,
                &cone,
                &indexed,
                hypothesis,
                &pins,
                &derived,
                &mut budget,
            )
        })();
        match result {
            Ok(true) => Ok(Discharge::Implied),
            Ok(false) => Ok(Discharge::NotImplied),
            Err(error) => {
                this.limits.cancellation.check()?;
                Ok(Discharge::Inconclusive(inconclusive(error)?))
            }
        }
    }
}
/// Whether the region of a path's input pins holds an observation with two
/// interpretations (under H when the verification has one) that differ on the
/// classification decisions (`outputs` is `None`) or on the outputs.
#[derive(Debug, Clone)]
pub enum PathAmbiguity {
    /// A confirmed pair; the atoms in which its interpretations differ (inputs
    /// excluded, in atom order, bounded), and the input assignment both share.
    Pair {
        differing: Vec<GroundAtom>,
        observation: Observation,
    },
    /// No such pair in the region.
    None,
    Inconclusive(Inconclusive),
}
impl Engine {
    /// The planner's stuck-path diagnosis: a pair of interpretations on the
    /// region of `path`'s input pins (derived pins are functions of inputs and
    /// are not needed: a pair anywhere in the region is a real ambiguity, so
    /// the build refuses; the path only places it).
    /// `cap`: (conflicts, propagations) for a probe; within the engine's own
    /// limits, and deterministic (a cutoff is inconclusive, never a verdict).
    pub fn planning_ambiguity(
        &self,
        path: &RuntimePath,
        outputs: Option<&BTreeSet<GroundAtom>>,
        cap: Option<(u64, u64)>,
        options: &CheckOptions,
    ) -> Result<PathAmbiguity> {
        let scoped = self.scoped();
        let capped;
        let this = match cap {
            Some((conflicts, propagations)) => {
                let mut caps = scoped.config.clone();
                caps.max_conflicts = caps.max_conflicts.min(conflicts);
                caps.max_propagations = caps.max_propagations.min(propagations);
                capped = scoped.sub_scope(caps);
                &capped
            }
            None => &*scoped,
        };
        let inputs: RuntimePath = path
            .iter()
            .filter(|(a, _)| this.input_relations.contains(&a.relation))
            .map(|(a, v)| (a.clone(), *v))
            .collect();
        let search = match outputs {
            None => {
                if this.classification.is_none() {
                    return Ok(PathAmbiguity::None);
                }
                // Over all of W the configured search applies, splits included.
                if inputs.is_empty() {
                    this.symbolic_pair(true, true, options, 1)?
                } else {
                    this.symbolic_pair_in(&inputs, true, true, options, 1)?
                }
            }
            Some(targets) => {
                let limits = this.shared_limits(1);
                let mut budget = Budget::new(&limits);
                let mut members = this
                    .program
                    .dependency_cone_with_budget(targets.iter().cloned(), &mut budget)?
                    .facts;
                if let Some((_, cm, _)) = &this.classification {
                    members.extend(cm.iter().cloned());
                }
                budget.charge(
                    this.cone.atoms.len() + this.cone.rules.len(),
                    "completion planning scope",
                )?;
                let mut cone = this.cone.as_ref().clone();
                cone.rules.retain(|r| members.contains(&cone.atoms[r.head]));
                let hypothesis = this.classification.is_some();
                let members = Arc::new(members);
                this.symbolic_search_in(&inputs, "completion planning output ambiguity", 1, |s| {
                    let a = s.encode(&cone, hypothesis)?;
                    let b = s.encode(&cone, hypothesis)?;
                    let diff = s.difference_selected(&cone, &a, &b, Some(targets), false)?;
                    if !s.solve(&[a.gate, b.gate, diff], &[])? {
                        return Ok(None);
                    }
                    let mut first = this.model(s.values(&cone, &a)?, ModelScope::Property);
                    let mut second = this.model(s.values(&cone, &b)?, ModelScope::Property);
                    first.members = Some(members.clone());
                    second.members = Some(members.clone());
                    Ok(Some(Pair { first, second }))
                })?
            }
        };
        Ok(match search {
            Search::Exists(pair) => {
                // The compared atoms (decisions or outputs) first, so the bound
                // never hides the one that failed determinacy.
                let compared = |a: &GroundAtom| match outputs {
                    None => this.decision(a),
                    Some(targets) => targets.contains(a),
                };
                let mut differing: Vec<_> = pair
                    .first
                    .differing_atoms(&pair.second)
                    .filter(|a| !this.input_relations.contains(&a.relation))
                    .cloned()
                    .collect();
                differing.sort_by_key(|a| !compared(a));
                differing.truncate(16);
                PathAmbiguity::Pair {
                    differing,
                    observation: pair.first.observation(),
                }
            }
            Search::None => PathAmbiguity::None,
            Search::Inconclusive(c) => PathAmbiguity::Inconclusive(c),
            Search::NotAnalysed => unreachable!(),
        })
    }
}
impl Engine {
    /// This engine set up for one planning invocation with the completion
    /// search options, as checking sets itself up: the pruning cache when
    /// `prune`, forcing and a branch report when splitting. Every question
    /// asked of the result uses that configuration.
    pub fn planning_configured(&self, options: &CheckOptions) -> Result<Engine> {
        let mut e = self.clone();
        e.forcing = options.force && options.split_depth > 0;
        if options.prune {
            let mut cache = pruning::Cache::for_engine(self);
            if options.split_depth > 0 {
                cache.enable_trials(self);
                if self.limits.completion_exploration {
                    cache.readonly = true;
                }
            }
            e.pruning = Some(Arc::new(std::sync::Mutex::new(cache)));
        }
        if options.split_depth > 0 || options.force {
            e.branches = Some(Arc::new(std::sync::Mutex::new(BranchReport::default())));
        }
        if options.prune && !(self.limits.completion_exploration && options.split_depth > 0) {
            if e.classification.is_some() {
                pruning::prepare(&e, true)?;
            }
            pruning::prepare(&e, false)?;
        }
        Ok(e)
    }
    /// What a configured engine's split searches recorded so far.
    pub fn planning_branches(&self) -> Option<BranchReport> {
        self.branches.as_ref().map(|b| b.lock().unwrap().clone())
    }
    /// A copy whose questions share at most `solves` solves and stop by
    /// `until`, inside this engine's own allowance and deadline: a bounded
    /// probe. Its time cutoff is reported as a deadline of its own phase.
    pub fn planning_probe(&self, solves: usize, until: std::time::Instant) -> Engine {
        let mut caps = self.config.clone();
        caps.max_solves = caps.max_solves.min(solves);
        let mut e = self.sub_scope(caps);
        e.limits.run_deadline = Some(match e.limits.run_deadline {
            Some(d) => d.min(until),
            None => until,
        });
        e
    }
    /// This engine with a fresh copy of its shared work allowance, if it
    /// has one: the next question does not draw on earlier questions' work.
    pub fn with_fresh_work_pool(&self) -> Engine {
        match &self.limits.work_pool {
            Some(pool) => self.with_work_pool(pool.cap()),
            None => self.clone(),
        }
    }
    /// The verification has a hypothesis, so classification questions apply.
    pub fn planning_has_hypothesis(&self) -> bool {
        self.classification.is_some()
    }
    /// This engine with a work allowance shared by all its searches (a
    /// `WorkPool`): one planner question, or one probe of many searches.
    pub fn with_work_pool(&self, work: usize) -> Engine {
        let mut e = self.clone();
        e.limits.work_pool = Some(crate::WorkPool::new(work));
        e
    }
    /// This engine with certified precedence constants substituted in its
    /// plan questions: each fact keeps its value and no equation, and cones
    /// stop there. Only for value questions whose models may come from a
    /// larger family (see plan 010, precedence relations).
    pub fn with_constants(&self, constants: &[(GroundAtom, bool)]) -> Result<Engine> {
        let mut map = BTreeMap::new();
        for (a, v) in constants {
            let i = *self
                .program
                .atom_index
                .get(a)
                .ok_or(CheckError::InvalidRequest(
                    "a substituted constant is not in the program",
                ))?;
            map.insert(i, *v);
        }
        let mut e = self.clone();
        e.constants = Arc::new(map);
        Ok(e)
    }
    /// This engine's per-question solve allowance.
    pub fn planning_solves(&self) -> usize {
        self.config.max_solves
    }
}
impl Engine {
    /// The declared at-most-one / exactly-one groups over inputs (W groups, and
    /// assumption groups whose members each read one input), as the split
    /// ranking reads them: `(exactly_one, members)`. The planner propagates them
    /// when it pins an input.
    pub fn planning_input_groups(&self) -> Result<Vec<(bool, Vec<GroundAtom>)>> {
        let limits = self.shared_limits(1);
        let mut budget = Budget::new(&limits);
        Ok(branches::value_groups(self, &mut budget)?
            .into_iter()
            .map(|(exact, members)| {
                (
                    exact,
                    members
                        .into_iter()
                        .map(|i| self.cone.atoms[i].clone())
                        .collect(),
                )
            })
            .collect())
    }
}
