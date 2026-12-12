//! Questions on one path of a whole-program plan (plan 010). The path is the
//! plan's own computation: the derived facts it settled before a branch, each
//! by a formula over inputs and earlier facts, and the branch outcomes taken.
//! W(P) is the set of permitted assignments whose computation takes those
//! outcomes; it is encoded on the input side, never through an interpretation.
//! Interpretations are of the dependency cone of the question's atoms, with the
//! outcomes and the caller's literals holding.
use super::*;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PathTerm {
    Constant(bool),
    /// An input, or a derived fact listed earlier in `PlanPath::computed`.
    Read(GroundAtom),
    Not(usize),
    And(Vec<usize>),
    Or(Vec<usize>),
    If {
        atom: GroundAtom,
        when_true: usize,
        when_false: usize,
    },
}
/// Children precede their parents.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PathFormula {
    pub nodes: Vec<PathTerm>,
    pub root: usize,
}
#[derive(Debug, Clone, Default)]
pub struct PlanPath {
    /// Input values fixed on the path (a diagnostic or a test pins a run).
    pub inputs: BTreeMap<GroundAtom, bool>,
    /// The plan's computation of settled derived facts, in an order where each
    /// formula reads only inputs and earlier entries.
    pub computed: Vec<(GroundAtom, PathFormula)>,
    /// Branch outcomes taken: computed facts and their values.
    pub outcomes: Vec<(GroundAtom, bool)>,
    /// Choices under H carried through a join, as `(fact, value, guard,
    /// guard value)`: on every assignment whose computed guard has the guard
    /// value, an interpretation gives the fact this value. The guard is a
    /// computed fact listed in `computed`.
    pub guarded: Vec<(GroundAtom, bool, GroundAtom, bool)>,
    /// Designated facts chosen under H on every run of the path, and a
    /// proposed choice. A question that leaves H open keeps `B ⇒ d` for each
    /// but relaxes `d ⇒ B` to `d ⇒ B ∨ ¬H`: an unsupported true choice
    /// needs H false. A carried choice in `guarded` is relaxed the same way
    /// on the runs its guard selects and keeps its equation elsewhere.
    pub chosen: Vec<GroundAtom>,
}
#[derive(Debug, Clone)]
pub enum PathForced {
    /// No assignment of W(P) has an interpretation with the literals.
    Empty,
    /// Targets with one value over every such assignment and interpretation.
    Forced(Vec<(GroundAtom, bool)>),
    Inconclusive(Inconclusive),
}
/// What a chunked discovery learned about its targets. Each conclusion is
/// kept when the question is cut off.
#[derive(Debug, Clone, Default)]
pub struct Discovery {
    /// Targets two interpretations of the scope disagree on.
    pub varies: Vec<GroundAtom>,
    /// Targets with one value in every interpretation of this scope: a
    /// tested chunk had no differing model.
    pub agreed: Vec<(GroundAtom, bool)>,
    /// Targets neither shown to vary nor tested when the question stopped.
    pub unanswered: Vec<GroundAtom>,
    /// No assignment of W(P) has an interpretation: nothing is learned.
    pub empty: bool,
    /// The limit that stopped the question, if any.
    pub cutoff: Option<Inconclusive>,
    /// Difference questions asked, and the widest difference clause.
    pub rounds: usize,
    pub widest: usize,
    /// Stopped by its patience: that many consecutive rounds without a
    /// confirmed chunk, with at least one full chunk still standing. A
    /// scheduling stop, not a solver cutoff; the rest is unanswered.
    pub yielded: bool,
    /// The longest run of rounds without a confirmed chunk, the initial and
    /// trailing runs included.
    pub longest_gap: usize,
}
/// How a plan question treats the hypothesis H. An ordinary proof settles a
/// step without H's cone; a choice under H keeps it for both of its checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PlanHypothesis {
    /// R is the question's roots: H's equations enter only through a
    /// dependency of one of them.
    Omitted,
    /// H's equations are in R and its truth is left open (check 2).
    Unconstrained,
    /// H's equations are in R and H holds (check 1).
    Holds,
}
impl PlanHypothesis {
    fn holds(self) -> bool {
        self == Self::Holds
    }
}
impl Engine {
    /// A permitted assignment whose computation takes the path's outcomes.
    pub fn plan_reachable(&self, path: &PlanPath) -> Result<Search<Observation>> {
        self.scoped().plan_reachable_in(path)
    }
    /// An assignment of W(P) with an interpretation of E(R) in which the
    /// outcomes and literals hold. R is `scope` and the atoms of the outcomes
    /// and literals, with H as `hypothesis` says. A literal may name an input.
    pub fn plan_exists(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
    ) -> Result<Search<Observation>> {
        self.scoped()
            .plan_exists_in(path, scope, literals, hypothesis)
    }
    /// An assignment of W(P) with no such interpretation, H's truth left
    /// open: `None` proves every assignment of the path has one. `hypothesis`
    /// is `Omitted` for an ordinary proof, `Unconstrained` for check 2.
    pub fn plan_total(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        options: &CheckOptions,
    ) -> Result<Search<Observation>> {
        if hypothesis.holds() {
            return Err(CheckError::InvalidRequest(
                "a totality question leaves H's truth open",
            ));
        }
        self.scoped()
            .plan_total_in(path, scope, literals, hypothesis, options)
    }
    /// The derived `targets` with one value over every assignment of W(P) and
    /// every interpretation of E(R) with the literals (H as `hypothesis`
    /// says); R includes the targets. This alone covers only
    /// assignments that have one: pair it with `plan_total` to cover the path.
    pub fn plan_forced(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        targets: &[GroundAtom],
    ) -> Result<PathForced> {
        self.scoped()
            .plan_forced_in(path, scope, literals, hypothesis, targets)
    }

    /// Like `plan_forced`, in chunks: each difference question covers at most
    /// `width` standing targets. A differing model shows every target it
    /// disagrees on varies; a chunk with no differing model is agreed in this
    /// scope. Conclusions so far survive a cutoff.
    pub fn plan_discovery(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        targets: &[GroundAtom],
        width: usize,
    ) -> Result<Discovery> {
        self.plan_discovery_with_patience(path, scope, literals, hypothesis, targets, width, None)
    }

    /// With patience configured, discovery yields after that many consecutive
    /// rounds without a confirmed chunk while a full chunk still stands.
    #[allow(clippy::too_many_arguments)]
    pub fn plan_discovery_with_patience(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        targets: &[GroundAtom],
        width: usize,
        patience: Option<usize>,
    ) -> Result<Discovery> {
        self.scoped().plan_discovery_in(
            path,
            scope,
            literals,
            hypothesis,
            targets,
            width.max(1),
            patience,
        )
    }
    /// An assignment of W(P) whose classification equations E({H}) have an
    /// interpretation with H = `value`. With classification existence on W,
    /// `None` for true establishes rejection on the path, and `None` for
    /// false proves H true there. The outcomes constrain only the assignment,
    /// never the interpretation.
    pub fn plan_hypothesis(&self, path: &PlanPath, value: bool) -> Result<Search<Observation>> {
        self.scoped().plan_hypothesis_in(path, value)
    }

    fn plan_hypothesis_in(&self, path: &PlanPath, value: bool) -> Result<Search<Observation>> {
        let Some((cone, _, h)) = &self.classification else {
            return Err(CheckError::InvalidRequest(
                "a plan hypothesis question requires a hypothesis",
            ));
        };
        let (cone, h) = (cone.clone(), *h);
        self.symbolic_search_in(&path.inputs, "completion plan hypothesis", 1, |s| {
            let mut pins = path_pins(s, path)?;
            let encoded = s.encode(&cone, false)?;
            // H omitted by sparse grounding is false.
            pins.push(match encoded.encoding.vars.get(h) {
                Some(l) if value => *l,
                Some(l) => !*l,
                None if value => !s.run.truth,
                None => s.run.truth,
            });
            Ok(s.solve(&[encoded.gate], &pins)?
                .then(|| s.world())
                .transpose()?)
        })
    }
    /// An assignment of W(P), accepted by the plan's own computation of H
    /// when `accepted`, on which the computed values of `path.computed`
    /// violate an equation of a computed fact. `None` proves that every such
    /// run's values satisfy the whole program's equations. Every derived fact
    /// a computed fact's rules read must itself be computed.
    pub fn plan_violation(&self, path: &PlanPath, accepted: bool) -> Result<Search<Observation>> {
        self.scoped().plan_violation_in(path, accepted, None)
    }
    /// `plan_violation` comparing only the equations of `heads`; every value
    /// they read must still be computed in `path.computed`. The other
    /// computed facts are values only, never compared.
    pub fn plan_violation_of(
        &self,
        path: &PlanPath,
        accepted: bool,
        heads: &[GroundAtom],
    ) -> Result<Search<Observation>> {
        self.scoped().plan_violation_in(path, accepted, Some(heads))
    }

    fn plan_violation_in(
        &self,
        path: &PlanPath,
        accepted: bool,
        heads: Option<&[GroundAtom]>,
    ) -> Result<Search<Observation>> {
        let h = match &self.classification {
            // H omitted by sparse grounding is false: no run is accepted.
            Some((c, _, h)) if accepted => match c.atoms.get(*h) {
                Some(h) => Some(h.clone()),
                None => return Ok(Search::None),
            },
            None if accepted => {
                return Err(CheckError::InvalidRequest(
                    "an accepted run requires a hypothesis",
                ));
            }
            _ => None,
        };
        let cone = self.cone.clone();
        self.symbolic_search_in(&path.inputs, "completion plan whole program", 1, |s| {
            let mut pins = path_pins(s, path)?;
            let mut defined = BTreeMap::<&GroundAtom, Lit>::new();
            for (atom, formula) in &path.computed {
                let l = formula_lit(s, formula, &defined)?;
                defined.insert(atom, l);
            }
            if let Some(h) = &h {
                // H is computed, or a free input of the assignment.
                pins.push(if self.input_relations.contains(&h.relation) {
                    s.run.input(h)?
                } else {
                    *defined.get(h).ok_or(CheckError::InvalidRequest(
                        "an accepted run computes the hypothesis",
                    ))?
                });
            }
            let mut rules = BTreeMap::<usize, Vec<usize>>::new();
            for (n, r) in cone.rules.iter().enumerate() {
                s.run.budget.tick("completion plan whole program")?;
                rules.entry(r.head).or_default().push(n);
            }
            let mut mismatches = vec![];
            let compared: Vec<(&GroundAtom, Lit)> = match heads {
                None => defined.iter().map(|(a, l)| (*a, *l)).collect(),
                Some(heads) => heads
                    .iter()
                    .map(|a| {
                        Ok((
                            a,
                            *defined.get(a).ok_or(CheckError::InvalidRequest(
                                "a compared head has no computation",
                            ))?,
                        ))
                    })
                    .collect::<Result<_>>()?,
            };
            for (atom, value) in compared {
                let Some(&i) = self.program.atom_index.get(atom) else {
                    continue;
                };
                let definition = if let Some(v) = cone.fixed[i] {
                    if v { s.run.truth } else { !s.run.truth }
                } else {
                    let mut bodies = vec![];
                    for n in rules.get(&i).into_iter().flatten() {
                        let mut body = vec![];
                        for (b, p) in &cone.rules[*n].body {
                            s.run.budget.tick("completion plan whole program")?;
                            let atom = &cone.atoms[*b];
                            let l = if cone.input[*b] {
                                s.run.input(atom)?
                            } else if let Some(v) = cone.fixed[*b] {
                                if v { s.run.truth } else { !s.run.truth }
                            } else {
                                *defined.get(atom).ok_or(CheckError::InvalidRequest(
                                    "a computed fact reads a fact the path does not compute",
                                ))?
                            };
                            body.push(if *p { l } else { !l });
                        }
                        bodies.push(if body.is_empty() {
                            s.run.truth
                        } else {
                            s.run.cnf.and(&body, s.run.budget)?
                        });
                    }
                    if bodies.is_empty() {
                        !s.run.truth
                    } else {
                        s.run.cnf.or(&bodies, s.run.budget)?
                    }
                };
                let high = s.run.cnf.and(&[value, !definition], s.run.budget)?;
                let low = s.run.cnf.and(&[!value, definition], s.run.budget)?;
                mismatches.extend([high, low]);
            }
            if mismatches.is_empty() {
                return Ok(None);
            }
            let any = s.run.cnf.or(&mismatches, s.run.budget)?;
            pins.push(any);
            Ok(s.solve(&[], &pins)?.then(|| s.world()).transpose()?)
        })
    }
    /// Classification existence on a path: an assignment of W(P) whose
    /// classification equations have no interpretation (without H). The
    /// outcomes constrain only the assignment. Like every path question
    /// here, a direct cover (or pair) search: `max_worlds` bounds it and
    /// the encoder uses the configured pruning views, but checker splitting
    /// and forcing do not apply.
    pub fn plan_classification_gap(
        &self,
        path: &PlanPath,
        options: &CheckOptions,
    ) -> Result<Search<Observation>> {
        let this = self.scoped();
        let (cone, h) = this.classification_parts("plan classification existence")?;
        this.plan_gap_in(
            path,
            "completion plan classification existence",
            &cone,
            false,
            None,
            h,
            options,
        )
    }
    /// Classification ambiguity on a path: an assignment of W(P) with two
    /// H-models of its classification equations that differ on a selected
    /// decision. Both share the assignment; earlier choices under H do not
    /// constrain them.
    pub fn plan_classification_pair(
        &self,
        path: &PlanPath,
    ) -> Result<Search<(Observation, Vec<GroundAtom>)>> {
        let this = self.scoped();
        let (cone, _) = this.classification_parts("plan classification ambiguity")?;
        let members = this.classification.as_ref().unwrap().1.clone();
        this.plan_pair_in(
            path,
            "completion plan classification ambiguity",
            &cone,
            Some(&members),
        )
    }
    /// Processing existence on a path: an accepted assignment of W(P) (its
    /// classification equations have an H-model) with no H-model of the whole
    /// program. Without H every assignment counts and the whole program is
    /// asked without H.
    pub fn plan_processing_gap(
        &self,
        path: &PlanPath,
        options: &CheckOptions,
    ) -> Result<Search<Observation>> {
        let this = self.scoped();
        let cone = this.cone.clone();
        match this.classification.clone() {
            Some((classification, _, h)) => this.plan_gap_in(
                path,
                "completion plan processing existence",
                &cone,
                true,
                Some(&classification),
                h,
                options,
            ),
            None => this.plan_gap_in(
                path,
                "completion plan processing existence",
                &cone,
                false,
                None,
                usize::MAX,
                options,
            ),
        }
    }
    /// Processing ambiguity on a path: an assignment of W(P) with two
    /// H-models of the whole program (models without H when there is none)
    /// that differ on a selected decision.
    pub fn plan_processing_pair(
        &self,
        path: &PlanPath,
    ) -> Result<Search<(Observation, Vec<GroundAtom>)>> {
        let this = self.scoped();
        let cone = this.cone.clone();
        this.plan_pair_in(path, "completion plan processing ambiguity", &cone, None)
    }

    fn classification_parts(&self, what: &'static str) -> Result<(Arc<Cone>, usize)> {
        let _ = what;
        match &self.classification {
            Some((c, _, h)) => Ok((c.clone(), *h)),
            None => Err(CheckError::InvalidRequest(
                "a classification question requires a hypothesis",
            )),
        }
    }
    /// An assignment of W(P) (with an H-model of `candidate`, if any) on
    /// which `target`, with H when `hypothesis`, has no interpretation.
    #[allow(clippy::too_many_arguments)]
    fn plan_gap_in(
        &self,
        path: &PlanPath,
        phase: &'static str,
        target: &Cone,
        hypothesis: bool,
        candidate: Option<&Cone>,
        h: usize,
        options: &CheckOptions,
    ) -> Result<Search<Observation>> {
        self.symbolic_search_in(&path.inputs, phase, 1, |s| {
            let reach = path_pins(s, path)?;
            let encoded = s.encode(target, hypothesis)?;
            let candidate = candidate.map(|c| s.encode(c, true)).transpose()?;
            let selector = s.gate()?;
            let mut active = vec![selector];
            active.extend(candidate.as_ref().map(|c| c.gate));
            loop {
                if !s.solve(&active, &reach)? {
                    return Ok(None);
                }
                s.run
                    .budget
                    .room(s.stats.rounds, options.max_worlds, phase, "worlds")?;
                s.stats.rounds += 1;
                let world = s.world()?;
                let pins = s.pins(&world)?;
                if !s.solve(&[encoded.gate], &pins)? {
                    return Ok(Some(world));
                }
                let values = s.values(target, &encoded)?;
                let cube = cover(
                    target,
                    &values,
                    (hypothesis && h < values.len()).then_some(h),
                    s.run.budget,
                )?;
                s.exclude(selector, &cube)?;
            }
        })
    }
    /// An assignment of W(P) with two models of `cone` under H that differ
    /// on a selected decision (inside `members`, if any).
    fn plan_pair_in(
        &self,
        path: &PlanPath,
        phase: &'static str,
        cone: &Cone,
        members: Option<&BTreeSet<GroundAtom>>,
    ) -> Result<Search<(Observation, Vec<GroundAtom>)>> {
        let hypothesis = self.classification.is_some();
        self.symbolic_search_in(&path.inputs, phase, 1, |s| {
            let pins = path_pins(s, path)?;
            let a = s.encode(cone, hypothesis)?;
            let b = s.encode(cone, hypothesis)?;
            let differ = s.difference_selected(cone, &a, &b, members, true)?;
            if !s.solve(&[a.gate, b.gate, differ], &pins)? {
                return Ok(None);
            }
            let world = s.world()?;
            let first = s.values(cone, &a)?;
            let second = s.values(cone, &b)?;
            let differing = cone
                .atoms
                .iter()
                .enumerate()
                .filter(|(i, atom)| {
                    !cone.input[*i] && first[*i] != second[*i] && self.compared(atom, members)
                })
                .map(|(_, atom)| atom.clone())
                .take(16)
                .collect();
            Ok(Some((world, differing)))
        })
    }
    fn plan_reachable_in(&self, path: &PlanPath) -> Result<Search<Observation>> {
        self.symbolic_search_in(&path.inputs, "completion plan path", 1, |s| {
            let pins = path_pins(s, path)?;
            Ok(s.solve(&[], &pins)?.then(|| s.world()).transpose()?)
        })
    }
    fn plan_exists_in(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
    ) -> Result<Search<Observation>> {
        let q = self.plan_question(path, scope, literals, hypothesis)?;
        self.symbolic_search_in(&path.inputs, "completion plan existence", 1, |s| {
            let mut pins = path_pins(s, path)?;
            let encoded = q.encode(s, hypothesis)?;
            pins.extend(interpretation_pins(s, &encoded, &q.assumed));
            pins.extend(q.guarded_pins(s, path, &encoded, &self.program.atom_index)?);
            if !s.solve(&[encoded.gate], &pins)? {
                return Ok(None);
            }
            Ok(Some(s.world()?))
        })
    }
    fn plan_total_in(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        options: &CheckOptions,
    ) -> Result<Search<Observation>> {
        let phase = "completion plan totality";
        let q = self.plan_question(path, scope, literals, hypothesis)?;
        let cone = &q.cone;
        // An input literal constrains the assignment: a cover must keep it
        // even where no producer reads the input.
        let required: Cube = q
            .assumed
            .iter()
            .filter_map(|(i, v)| i.filter(|i| cone.input[*i]).map(|i| (i, *v)))
            .collect();
        // A carried choice holds where its guard does: a cover keeps every
        // input a guard reads, so an interpretation found on one side of a
        // guard never covers the other.
        self.symbolic_search_in(&path.inputs, phase, 1, |s| {
            let guard_inputs = self.guard_inputs(path, cone, s.run.budget)?;
            let reach = path_pins(s, path)?;
            let target = q.encode(s, hypothesis)?;
            let mut assumed = interpretation_pins(s, &target, &q.assumed);
            assumed.extend(q.guarded_pins(s, path, &target, &self.program.atom_index)?);
            let selector = s.gate()?;
            loop {
                if !s.solve(&[selector], &reach)? {
                    return Ok(None);
                }
                s.run
                    .budget
                    .room(s.stats.rounds, options.max_worlds, phase, "worlds")?;
                s.stats.rounds += 1;
                let world = s.world()?;
                let mut pins = s.pins(&world)?;
                pins.extend(assumed.iter().copied());
                if !s.solve(&[target.gate], &pins)? {
                    return Ok(Some(world));
                }
                // The cover keeps this interpretation, literals included, on
                // every assignment it describes.
                let values = s.values(cone, &target)?;
                let mut cube = cover(cone, &values, None, s.run.budget)?;
                s.run
                    .budget
                    .charge(required.len() + guard_inputs.len(), phase)?;
                cube.extend(&required);
                for &i in &guard_inputs {
                    cube.insert(i, values[i]);
                }
                s.exclude(selector, &cube)?;
            }
        })
    }
    /// The inputs the guards of `path`'s carried choices read, through the
    /// path's computed formulas.
    fn guard_inputs(
        &self,
        path: &PlanPath,
        cone: &Cone,
        budget: &mut Budget<'_>,
    ) -> Result<Vec<usize>> {
        if path.guarded.is_empty() {
            return Ok(vec![]);
        }
        budget.charge(
            path.computed.len() + path.guarded.len(),
            "completion plan path",
        )?;
        let formulas: BTreeMap<&GroundAtom, &PathFormula> =
            path.computed.iter().map(|(a, f)| (a, f)).collect();
        let mut seen = BTreeSet::new();
        let mut inputs = BTreeSet::new();
        let mut pending: Vec<&GroundAtom> = path.guarded.iter().map(|(_, _, g, _)| g).collect();
        while let Some(a) = pending.pop() {
            if !seen.insert(a) {
                continue;
            }
            if let Some(&i) = self.program.atom_index.get(a) {
                if cone.input[i] {
                    inputs.insert(i);
                }
            }
            if let Some(f) = formulas.get(a) {
                budget.charge(f.nodes.len(), "completion plan path")?;
                for t in &f.nodes {
                    if let PathTerm::Read(b) | PathTerm::If { atom: b, .. } = t {
                        pending.push(b);
                    }
                }
            }
        }
        Ok(inputs.into_iter().collect())
    }
    #[allow(clippy::too_many_arguments)]
    fn plan_discovery_in(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        targets: &[GroundAtom],
        width: usize,
        patience: Option<usize>,
    ) -> Result<Discovery> {
        let phase = "completion plan discovery";
        let roots: Vec<GroundAtom> = scope.iter().chain(targets).cloned().collect();
        let candidates: Vec<usize> = targets
            .iter()
            .filter(|a| !self.input_relations.contains(&a.relation))
            .filter_map(|a| self.program.atom_index.get(a).copied())
            .collect();
        // Kept outside the search so a cutoff keeps what was concluded.
        let mut started = false;
        let mut standing: Vec<(usize, bool)> = vec![];
        let mut varies: Vec<usize> = vec![];
        let mut agreed: Vec<(usize, bool)> = vec![];
        let (mut rounds, mut widest) = (0, 0);
        // Rounds since the last confirmed chunk, and the longest such run.
        let (mut since, mut longest_gap, mut yielded) = (0, 0, false);
        let search = self.symbolic_search_in(&path.inputs, phase, 1, |s| {
            let q = self.plan_question(path, &roots, literals, hypothesis)?;
            let cone = &q.cone;
            let mut pins = path_pins(s, path)?;
            let encoded = q.encode(s, hypothesis)?;
            pins.extend(interpretation_pins(s, &encoded, &q.assumed));
            pins.extend(q.guarded_pins(s, path, &encoded, &self.program.atom_index)?);
            if !s.solve(&[encoded.gate], &pins)? {
                return Ok(None);
            }
            let values = s.values(cone, &encoded)?;
            standing = candidates.iter().map(|i| (*i, values[*i])).collect();
            started = true;
            while !standing.is_empty() {
                if patience.is_some_and(|p| since >= p) && standing.len() >= width {
                    yielded = true;
                    break;
                }
                // Leave room for the gate literal. If even one target cannot
                // fit, clause() reports the ordinary cumulative CNF cutoff.
                let available = s
                    .run
                    .budget
                    .limits
                    .max_dependencies
                    .saturating_sub(s.run.cnf.literals)
                    .saturating_sub(1);
                let count = standing.len().min(width).min(available.max(1));
                s.run.budget.charge(count, phase)?;
                let differs = s.gate()?;
                s.run.cnf.gate = Some(differs);
                let clause = standing[..count]
                    .iter()
                    .map(|(i, v)| {
                        let l = encoded.encoding.vars[*i];
                        if *v { !l } else { l }
                    })
                    .collect();
                s.run.cnf.clause(clause, s.run.budget)?;
                s.run.cnf.gate = None;
                rounds += 1;
                widest = widest.max(count);
                let found = s.solve(&[encoded.gate, differs], &pins)?;
                if found {
                    // Every standing target this model disagrees on varies.
                    s.run.budget.charge(standing.len(), phase)?;
                    let values = s.values(cone, &encoded)?;
                    standing.retain(|(i, v)| {
                        let same = values[*i] == *v;
                        if !same {
                            varies.push(*i);
                        }
                        same
                    });
                } else {
                    // No interpretation differs on this chunk: agreed here.
                    agreed.extend(standing.drain(..count));
                }
                if found {
                    since += 1;
                    longest_gap = longest_gap.max(since);
                } else {
                    since = 0;
                }
                s.retire(differs)?;
            }
            Ok(Some(()))
        })?;
        let name = |i: usize| self.cone.atoms[i].clone();
        let mut out = Discovery {
            varies: varies.iter().map(|i| name(*i)).collect(),
            agreed: agreed.iter().map(|(i, v)| (name(*i), *v)).collect(),
            rounds,
            widest,
            yielded,
            longest_gap,
            ..Default::default()
        };
        match search {
            Search::Exists(()) if yielded => {
                out.unanswered = standing.iter().map(|(i, _)| name(*i)).collect();
            }
            Search::Exists(()) => {}
            Search::None => out.empty = true,
            Search::Inconclusive(c) => {
                out.unanswered = if started {
                    standing.iter().map(|(i, _)| name(*i)).collect()
                } else {
                    candidates.iter().map(|i| name(*i)).collect()
                };
                out.cutoff = Some(c);
            }
            Search::NotAnalysed => unreachable!(),
        }
        Ok(out)
    }
    fn plan_forced_in(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        targets: &[GroundAtom],
    ) -> Result<PathForced> {
        let roots: Vec<GroundAtom> = scope.iter().chain(targets).cloned().collect();
        let q = self.plan_question(path, &roots, literals, hypothesis)?;
        let cone = &q.cone;
        let candidates: Vec<usize> = targets
            .iter()
            .filter(|a| !self.input_relations.contains(&a.relation))
            .filter_map(|a| self.program.atom_index.get(a).copied())
            .collect();
        let search = self.symbolic_search_in(&path.inputs, "completion plan forcing", 1, |s| {
            let mut pins = path_pins(s, path)?;
            let encoded = q.encode(s, hypothesis)?;
            pins.extend(interpretation_pins(s, &encoded, &q.assumed));
            pins.extend(q.guarded_pins(s, path, &encoded, &self.program.atom_index)?);
            if !s.solve(&[encoded.gate], &pins)? {
                return Ok(None);
            }
            let values = s.values(cone, &encoded)?;
            let mut forced: Vec<(usize, bool)> =
                candidates.iter().map(|i| (*i, values[*i])).collect();
            while !forced.is_empty() {
                s.run
                    .budget
                    .charge(forced.len(), "completion plan forcing")?;
                let differs = s.gate()?;
                s.run.cnf.gate = Some(differs);
                let clause = forced
                    .iter()
                    .map(|(i, v)| {
                        let l = encoded.encoding.vars[*i];
                        if *v { !l } else { l }
                    })
                    .collect();
                s.run.cnf.clause(clause, s.run.budget)?;
                s.run.cnf.gate = None;
                let found = s.solve(&[encoded.gate, differs], &pins)?;
                if found {
                    let values = s.values(cone, &encoded)?;
                    forced.retain(|(i, v)| values[*i] == *v);
                }
                s.retire(differs)?;
                if !found {
                    break;
                }
            }
            Ok(Some(forced))
        })?;
        Ok(match search {
            Search::Exists(forced) => PathForced::Forced(
                forced
                    .into_iter()
                    .map(|(i, v)| (cone.atoms[i].clone(), v))
                    .collect(),
            ),
            Search::None => PathForced::Empty,
            Search::Inconclusive(c) => PathForced::Inconclusive(c),
            Search::NotAnalysed => unreachable!(),
        })
    }
    /// The cone of the scope, the outcomes and the literals (and H unless
    /// omitted), and the
    /// literals that must hold in an interpretation: outcomes first. An atom
    /// that sparse grounding omitted is false.
    fn plan_question(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
    ) -> Result<Question> {
        if hypothesis != PlanHypothesis::Omitted && self.classification.is_none() {
            return Err(CheckError::InvalidRequest(
                "a plan question under H requires a hypothesis",
            ));
        }
        // Under H the relaxed equations are the authored ones.
        let escapes = !hypothesis.holds()
            && (!path.chosen.is_empty() || !path.guarded.is_empty())
            && self.classification.is_some();
        let limits = self.shared_limits(1);
        let mut budget = Budget::new(&limits);
        let assumed: Vec<(&GroundAtom, bool)> = path
            .outcomes
            .iter()
            .chain(literals)
            .map(|(a, v)| (a, *v))
            .collect();
        let mut roots = vec![];
        let carried = path.guarded.iter().map(|(a, ..)| a);
        for a in scope
            .iter()
            .chain(assumed.iter().map(|(a, _)| *a))
            .chain(carried)
            .chain(path.chosen.iter())
        {
            self.program.validate_atom(a)?;
            if self.program.atom_index.contains_key(a) {
                roots.push(a.clone());
            }
        }
        // An ordinary proof certifies its step on its own cone; a choice
        // under H keeps H's equations for both checks, and so does a relaxed
        // equation, which reads H.
        let h = self
            .classification
            .as_ref()
            .and_then(|(c, _, h)| c.atoms.get(*h));
        if let Some(h) = h.filter(|_| hypothesis != PlanHypothesis::Omitted || escapes) {
            roots.push(h.clone());
        }
        let members = self
            .program
            .dependency_cone_with_budget(roots, &mut budget)?
            .facts;
        budget.charge(
            self.cone.atoms.len() + self.cone.rules.len(),
            "completion plan scope",
        )?;
        let mut cone = self.cone.as_ref().clone();
        cone.rules.retain(|r| members.contains(&cone.atoms[r.head]));
        let assumed = assumed
            .into_iter()
            .map(|(a, v)| (self.program.atom_index.get(a).copied(), v))
            .collect();
        let mut q = Question {
            cone,
            assumed,
            relaxed: false,
            authored: BTreeMap::new(),
        };
        if escapes {
            let h = h.and_then(|h| self.program.atom_index.get(h).copied());
            let chosen: BTreeSet<usize> = path
                .chosen
                .iter()
                .filter_map(|a| self.program.atom_index.get(a).copied())
                .collect();
            // Carried only: relaxed on its arm alone.
            let guarded: BTreeSet<usize> = path
                .guarded
                .iter()
                .filter_map(|(a, ..)| self.program.atom_index.get(a).copied())
                .filter(|d| !chosen.contains(d))
                .collect();
            let relaxed: BTreeSet<usize> = chosen
                .iter()
                .chain(&guarded)
                .copied()
                .filter(|d| !q.cone.input[*d] && q.cone.fixed[*d].is_none())
                .collect();
            budget.charge(q.cone.rules.len() + relaxed.len(), "completion plan scope")?;
            // A carried choice keeps its authored equation off its arm.
            for r in q.cone.rules.iter() {
                if guarded.contains(&r.head) {
                    q.authored.entry(r.head).or_default().push(r.body.clone());
                }
            }
            for &d in &relaxed {
                q.authored.entry(d).or_default();
                // `d :- d, ¬H` gives exactly `d ⇔ B ∨ (d ∧ ¬H)`, that is
                // `B ⇒ d` and `d ⇒ B ∨ ¬H`, in this question's encoding only.
                let mut body = vec![(d, true)];
                body.extend(h.map(|h| (h, false)));
                q.cone.rules.push(Rule {
                    ground: None,
                    source: None,
                    head: d,
                    body,
                });
            }
            q.authored
                .retain(|d, _| guarded.contains(d) && relaxed.contains(d));
            q.relaxed = !relaxed.is_empty();
        }
        Ok(q)
    }
}
/// The scope of one plan question: its cone, the literals that must hold in
/// an interpretation (outcomes first), and the relaxed designated choices.
struct Question {
    cone: Cone,
    assumed: Vec<(Option<usize>, bool)>,
    /// The cone carries relaxed equations for designated choices.
    relaxed: bool,
    /// The authored bodies of each relaxed carried choice.
    authored: BTreeMap<usize, Vec<Vec<(usize, bool)>>>,
}
impl Question {
    /// A cached or reduced view is derived from the authored equations, so
    /// a relaxed cone is encoded as it stands.
    fn encode(&self, s: &mut Solver<'_, '_, '_>, hypothesis: PlanHypothesis) -> Result<Encoded> {
        if self.relaxed {
            s.encode_view(&self.cone, &self.cone, hypothesis.holds())
        } else {
            s.encode(&self.cone, hypothesis.holds())
        }
    }
    /// The carried choices' pins, and their authored equations on the runs
    /// where none of their guards selects an arm that chose them.
    fn guarded_pins(
        &self,
        s: &mut Solver<'_, '_, '_>,
        path: &PlanPath,
        encoded: &Encoded,
        index: &BTreeMap<GroundAtom, usize>,
    ) -> Result<Vec<Lit>> {
        let mut pins = guarded_pins(s, path, encoded, index)?;
        if self.authored.is_empty() {
            return Ok(pins);
        }
        let roots: Vec<&GroundAtom> = path.guarded.iter().map(|(_, _, g, _)| g).collect();
        let defined = path_defined(s, path, roots)?;
        let vars = &encoded.encoding.vars;
        // The arms on which each carried choice is in force.
        let mut arms = BTreeMap::<usize, Vec<Lit>>::new();
        for (fact, _, guard, guard_value) in &path.guarded {
            let Some(&d) = index.get(fact).filter(|d| self.authored.contains_key(d)) else {
                continue;
            };
            let g = *defined.get(guard).ok_or(CheckError::InvalidRequest(
                "a carried choice's guard has no computation",
            ))?;
            arms.entry(d)
                .or_default()
                .push(if *guard_value { g } else { !g });
        }
        for (d, on) in arms {
            let mut alternatives = on;
            alternatives.push(!vars[d]);
            for body in &self.authored[&d] {
                let lits: Vec<Lit> = body
                    .iter()
                    .map(|(b, p)| if *p { vars[*b] } else { !vars[*b] })
                    .collect();
                alternatives.push(if lits.is_empty() {
                    s.run.truth
                } else {
                    s.run.cnf.and(&lits, s.run.budget)?
                });
            }
            pins.push(s.run.cnf.or(&alternatives, s.run.budget)?);
        }
        Ok(pins)
    }
}
/// Assumptions that put the assignment on the path: each outcome's formula,
/// defined over the input literals, has the outcome's value.
fn path_pins(s: &mut Solver<'_, '_, '_>, path: &PlanPath) -> Result<Vec<Lit>> {
    let roots: Vec<&GroundAtom> = path.outcomes.iter().map(|(a, _)| a).collect();
    let defined = path_defined(s, path, roots)?;
    path.outcomes
        .iter()
        .map(|(a, v)| {
            let l = *defined.get(a).ok_or(CheckError::InvalidRequest(
                "a plan path outcome has no computation",
            ))?;
            Ok(if *v { l } else { !l })
        })
        .collect()
}
/// The plan's computation of `roots` and of what they read, transitively.
fn path_defined<'p>(
    s: &mut Solver<'_, '_, '_>,
    path: &'p PlanPath,
    roots: Vec<&'p GroundAtom>,
) -> Result<BTreeMap<&'p GroundAtom, Lit>> {
    let index: BTreeMap<&GroundAtom, usize> = path
        .computed
        .iter()
        .enumerate()
        .map(|(n, (a, _))| (a, n))
        .collect();
    let mut needed = vec![false; path.computed.len()];
    let mut pending = roots;
    while let Some(a) = pending.pop() {
        s.run.budget.tick("completion plan path")?;
        let Some(&n) = index.get(a) else {
            continue;
        };
        if std::mem::replace(&mut needed[n], true) {
            continue;
        }
        for t in &path.computed[n].1.nodes {
            match t {
                PathTerm::Read(b) | PathTerm::If { atom: b, .. } => pending.push(b),
                _ => {}
            }
        }
    }
    let mut defined = BTreeMap::<&GroundAtom, Lit>::new();
    for (n, (atom, formula)) in path.computed.iter().enumerate() {
        if needed[n] {
            let l = formula_lit(s, formula, &defined)?;
            defined.insert(atom, l);
        }
    }
    Ok(defined)
}
/// Interpretation pins for the choices a join carries: where the computed
/// guard has its value, the fact has the chosen value.
fn guarded_pins(
    s: &mut Solver<'_, '_, '_>,
    path: &PlanPath,
    encoded: &Encoded,
    index: &BTreeMap<GroundAtom, usize>,
) -> Result<Vec<Lit>> {
    if path.guarded.is_empty() {
        return Ok(vec![]);
    }
    let roots: Vec<&GroundAtom> = path.guarded.iter().map(|(_, _, g, _)| g).collect();
    let defined = path_defined(s, path, roots)?;
    let mut pins = vec![];
    for (fact, value, guard, guard_value) in &path.guarded {
        let g = *defined.get(guard).ok_or(CheckError::InvalidRequest(
            "a carried choice's guard has no computation",
        ))?;
        let g = if *guard_value { g } else { !g };
        let l = match index.get(fact) {
            Some(i) => encoded.encoding.vars[*i],
            None => !s.run.truth,
        };
        let l = if *value { l } else { !l };
        pins.push(s.run.cnf.or(&[!g, l], s.run.budget)?);
    }
    Ok(pins)
}
fn formula_lit(
    s: &mut Solver<'_, '_, '_>,
    f: &PathFormula,
    defined: &BTreeMap<&GroundAtom, Lit>,
) -> Result<Lit> {
    if f.root >= f.nodes.len() {
        return Err(CheckError::InvalidRequest("invalid plan path formula"));
    }
    let mut lits: Vec<Lit> = Vec::with_capacity(f.nodes.len());
    let truth = s.run.truth;
    for (n, t) in f.nodes.iter().enumerate() {
        s.run.budget.tick("completion plan path")?;
        let child = |i: &usize| {
            (*i < n)
                .then(|| lits[*i])
                .ok_or(CheckError::InvalidRequest("invalid plan path formula"))
        };
        let l = match t {
            PathTerm::Constant(v) => {
                if *v {
                    truth
                } else {
                    !truth
                }
            }
            PathTerm::Read(a) => read(s, a, defined)?,
            PathTerm::Not(i) => !child(i)?,
            PathTerm::And(xs) => {
                let xs = xs.iter().map(child).collect::<Result<Vec<_>>>()?;
                if xs.is_empty() {
                    truth
                } else {
                    s.run.cnf.and(&xs, s.run.budget)?
                }
            }
            PathTerm::Or(xs) => {
                let xs = xs.iter().map(child).collect::<Result<Vec<_>>>()?;
                if xs.is_empty() {
                    !truth
                } else {
                    s.run.cnf.or(&xs, s.run.budget)?
                }
            }
            PathTerm::If {
                atom,
                when_true,
                when_false,
            } => {
                let c = read(s, atom, defined)?;
                let (t, f) = (child(when_true)?, child(when_false)?);
                let on = s.run.cnf.and(&[c, t], s.run.budget)?;
                let off = s.run.cnf.and(&[!c, f], s.run.budget)?;
                s.run.cnf.or(&[on, off], s.run.budget)?
            }
        };
        lits.push(l);
    }
    Ok(lits[f.root])
}
fn read(
    s: &mut Solver<'_, '_, '_>,
    a: &GroundAtom,
    defined: &BTreeMap<&GroundAtom, Lit>,
) -> Result<Lit> {
    if s.run.engine.input_relations.contains(&a.relation) {
        return s.run.input(a);
    }
    defined.get(a).copied().ok_or(CheckError::InvalidRequest(
        "a plan path formula reads a fact computed later or not at all",
    ))
}
fn interpretation_pins(
    s: &Solver<'_, '_, '_>,
    encoded: &Encoded,
    assumed: &[(Option<usize>, bool)],
) -> Vec<Lit> {
    let falsity = !s.run.truth;
    assumed
        .iter()
        .map(|(i, v)| match i {
            Some(i) => {
                let l = encoded.encoding.vars[*i];
                if *v { l } else { !l }
            }
            None => {
                if *v {
                    falsity
                } else {
                    !falsity
                }
            }
        })
        .collect()
}
