//! Questions on one path of a whole-program plan (plan 010). The path is the
//! plan's own computation: the derived facts it settled before a branch, each
//! by a formula over inputs and earlier facts, and the branch outcomes taken.
//! W(P) is the set of permitted assignments whose computation takes those
//! outcomes; it is encoded on the input side, never through an interpretation.
//! Interpretations are of the dependency cone of the question's atoms, with the
//! outcomes and the caller's literals holding.
use super::*;
use std::rc::Rc;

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
}
#[derive(Debug, Clone)]
pub enum PathForced {
    /// No assignment of W(P) has an interpretation with the literals.
    Empty,
    /// Targets with one value over every such assignment and interpretation.
    Forced(Vec<(GroundAtom, bool)>),
    Inconclusive(Inconclusive),
}
/// One scope of a batched forcing question: its roots and the derived
/// targets proposed there.
#[derive(Debug, Clone, Default)]
pub struct ScopeTargets {
    pub scope: Vec<GroundAtom>,
    pub targets: Vec<GroundAtom>,
}
/// What a batch of existence questions concluded (see `plan_exists_batch`).
#[derive(Debug, Clone, Default)]
pub struct ExistsBatch {
    /// Per question, in order: whether an interpretation exists, or `None`
    /// when the batch stopped before it.
    pub answers: Vec<Option<bool>>,
    /// Solver calls.
    pub solves: usize,
    /// The limit that stopped the batch, if any.
    pub cutoff: Option<Inconclusive>,
}
/// What a batched forcing question concluded (see `plan_forced_batch`).
#[derive(Debug, Clone, Default)]
pub struct ForcedBatch {
    /// Per scope, in order: the targets forced in that scope's own question,
    /// or `None` when the batch left the scope for its own question.
    pub scopes: Vec<Option<Vec<(GroundAtom, bool)>>>,
    /// Solver calls.
    pub solves: usize,
    /// The batch was not asked: its context needs each scope's own encoding.
    pub unsupported: bool,
    /// The limit that stopped the question, if any.
    pub cutoff: Option<Inconclusive>,
}
/// Which proposed facts are constant over the reachable assignments of a
/// path, by their computation (see `plan_constants`).
#[derive(Debug, Clone, Default)]
pub struct PathConstants {
    /// Some permitted assignment reaches the path.
    pub reachable: bool,
    /// The candidates with one computed value on every reachable assignment.
    pub constants: Vec<(GroundAtom, bool)>,
    /// Solves, the first (reachability) included.
    pub solves: usize,
    /// The limit that stopped the question; nothing is concluded then.
    pub cutoff: Option<Inconclusive>,
}
/// Whether each declared precedence fact has one value on every permitted
/// input, in every interpretation of its own dependency cone (see
/// `plan_constancy`). Conclusions so far are kept when the question stops.
#[derive(Debug, Clone, Default)]
pub struct Constancy {
    /// Facts with one value, each witnessed by an interpretation.
    pub constant: Vec<(GroundAtom, bool)>,
    /// Facts that take both values: an input with an interpretation giving
    /// true, then one giving false (possibly the same input).
    pub varies: Vec<(GroundAtom, Observation, Observation)>,
    /// Facts whose cone has no interpretation on any permitted input: no
    /// constant is supplied.
    pub empty: Vec<GroundAtom>,
    /// Facts not decided when the question stopped.
    pub unresolved: Vec<GroundAtom>,
    /// The limit that stopped the question.
    pub cutoff: Option<Inconclusive>,
    pub solves: usize,
}
impl Constancy {
    /// Every fact has a witnessed single value.
    pub fn certified(&self) -> bool {
        self.varies.is_empty()
            && self.empty.is_empty()
            && self.unresolved.is_empty()
            && self.cutoff.is_none()
    }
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
    /// The reference and every model that showed a target to vary, for a
    /// later discovery on the same branch to offer back.
    pub models: Vec<DiscoveryModel>,
    /// Offered models replayed, and those that were models of this question.
    pub replayed: usize,
    pub reused: usize,
}
/// Stored values for the atoms a discovery read. A later question can use
/// them as assumptions and take its witness from its own successful solve.
#[derive(Clone)]
pub struct DiscoveryModel {
    atoms: std::sync::Arc<[usize]>,
    values: Vec<u64>,
}
impl DiscoveryModel {
    fn new(atoms: &std::sync::Arc<[usize]>, values: &[bool]) -> Self {
        let mut bits = vec![0u64; atoms.len().div_ceil(64)];
        for (k, a) in atoms.iter().enumerate() {
            if values[*a] {
                bits[k / 64] |= 1 << (k % 64);
            }
        }
        DiscoveryModel {
            atoms: atoms.clone(),
            values: bits,
        }
    }
    fn at(&self, position: usize) -> bool {
        self.values[position / 64] >> (position % 64) & 1 == 1
    }
    fn value(&self, atom: usize) -> Option<bool> {
        self.atoms.binary_search(&atom).ok().map(|k| self.at(k))
    }
}
impl std::fmt::Debug for DiscoveryModel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "DiscoveryModel({} atoms)", self.atoms.len())
    }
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
/// A limit reached while preparing a question (its cone or encoding) ends
/// that question as a cutoff, like a limit reached while solving. Other
/// errors, cancellation included, are passed on.
fn prepared<T>(answer: Result<T>, cut: impl FnOnce(Inconclusive) -> T) -> Result<T> {
    match answer {
        Err(e @ (CheckError::LimitExceeded { .. } | CheckError::Deadline { .. })) => {
            Ok(cut(inconclusive(e)?))
        }
        other => other,
    }
}
impl PlanHypothesis {
    fn holds(self) -> bool {
        self == Self::Holds
    }
}
impl Engine {
    /// A permitted assignment whose computation takes the path's outcomes.
    pub fn plan_reachable(&self, path: &PlanPath) -> Result<Search<Observation>> {
        prepared(self.scoped().plan_reachable_in(path), Search::Inconclusive)
    }
    /// A permitted assignment whose computation takes the path's outcomes
    /// and gives at least one of `proposals` the other value. Each proposed
    /// fact must be computed in `path.computed`; no proposal is assumed.
    /// `None` proves every proposal holds on every assignment of W(P).
    pub fn plan_contradiction(
        &self,
        path: &PlanPath,
        proposals: &[(GroundAtom, bool)],
    ) -> Result<Search<Observation>> {
        prepared(
            self.scoped().plan_contradiction_in(path, proposals),
            Search::Inconclusive,
        )
    }
    /// The candidates whose computed value is the same on every permitted
    /// assignment reaching the path: one reachable assignment proposes each
    /// candidate's value there, and each further solve looks for one that
    /// contradicts a standing proposal, dropping every proposal it
    /// contradicts. The same set as asking `plan_contradiction` until it
    /// finds none, in one encoding. Each candidate must be computed in
    /// `path.computed`.
    pub fn plan_constants(
        &self,
        path: &PlanPath,
        candidates: &[GroundAtom],
    ) -> Result<PathConstants> {
        prepared(
            self.scoped().plan_constants_in(path, candidates),
            |cutoff| PathConstants {
                cutoff: Some(cutoff),
                ..Default::default()
            },
        )
    }
    /// An assignment of W(P) with an interpretation of E(R) in which the
    /// outcomes and literals hold. R is `scope` and the atoms of the outcomes
    /// and literals, with H as `hypothesis` says. A literal may name an input.
    /// For each fact, one value witnessed in its own dependency cone on a
    /// permitted input and the other value impossible there: the original
    /// equations, no path, no H. One encoding serves every fact, each
    /// question activating exactly its fact's cone, so a fact is never
    /// judged on the inputs where another fact's equations have no solution.
    pub fn plan_constancy(&self, facts: &[GroundAtom]) -> Result<Constancy> {
        self.plan_constancy_in(facts)
    }
    pub fn plan_exists(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
    ) -> Result<Search<Observation>> {
        prepared(
            self.scoped()
                .plan_exists_in(path, scope, literals, hypothesis),
            Search::Inconclusive,
        )
    }
    /// Each retained discovery model's values of `atoms` (ask 45), `None` where a
    /// model does not cover an atom.
    pub fn discovery_values(
        &self,
        models: &[DiscoveryModel],
        atoms: &[GroundAtom],
    ) -> Vec<Vec<Option<bool>>> {
        let at: Vec<Option<usize>> = atoms
            .iter()
            .map(|a| self.program.atom_index.get(a).copied())
            .collect();
        models
            .iter()
            .map(|m| at.iter().map(|i| i.and_then(|i| m.value(i))).collect())
            .collect()
    }
    /// `plan_exists` for many literal sets on one path, over one common
    /// scope: `scope` and the atoms of every question's literals. One
    /// encoding serves the batch; each question's literals are assumptions.
    /// Answers found before a cutoff are retained.
    pub fn plan_exists_batch(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        questions: &[Vec<(GroundAtom, bool)>],
        hypothesis: PlanHypothesis,
    ) -> Result<ExistsBatch> {
        let mut out = ExistsBatch {
            answers: vec![None; questions.len()],
            ..Default::default()
        };
        if questions.is_empty() {
            return Ok(out);
        }
        let roots: Vec<GroundAtom> = scope
            .iter()
            .cloned()
            .chain(questions.iter().flatten().map(|(a, _)| a.clone()))
            .collect();
        let scoped = self.scoped();
        let prepared = prepared(
            scoped
                .plan_question(path, &roots, &[], hypothesis)
                .map(Some),
            |cut| {
                out.cutoff = Some(cut);
                None
            },
        )?;
        let Some((cone, assumed)) = prepared else {
            return Ok(out);
        };
        let at: Vec<Vec<(Option<usize>, bool)>> = questions
            .iter()
            .map(|q| {
                q.iter()
                    .map(|(a, v)| (scoped.program.atom_index.get(a).copied(), *v))
                    .collect()
            })
            .collect();
        let mut ledger = None;
        let answers = &mut out.answers;
        let search =
            scoped.symbolic_search_in(&path.inputs, "completion plan existence batch", 1, |s| {
                ledger = Some(s.run.ledger.clone());
                let mut pins = path_pins(s, path)?;
                let encoded = s.encode(&cone, hypothesis.holds())?;
                pins.extend(interpretation_pins(s, &encoded, &assumed));
                pins.extend(guarded_pins(
                    s,
                    path,
                    &encoded.encoding.vars,
                    &scoped.program.atom_index,
                )?);
                for (k, literals) in at.iter().enumerate() {
                    let mut assumptions = pins.clone();
                    assumptions.extend(interpretation_pins(s, &encoded, literals));
                    answers[k] = Some(s.solve(&[encoded.gate], &assumptions)?);
                }
                Ok(Some(()))
            });
        out.solves = ledger.map_or(0, |l| l.used().max_solves);
        if let Search::Inconclusive(c) = search? {
            out.cutoff = Some(c);
        }
        Ok(out)
    }
    /// `plan_exists_batch` for several groups at once (ask 45), each group
    /// a scope with its literal sets. One encoding over the union of every
    /// group's scope answers first: a model there restricts to a model of
    /// each group's own scope, so a question it answers with an
    /// interpretation is answered for that group too. A question with no
    /// model in the union, or left by a cutoff, is asked again in its own
    /// group's scope, which decides. Answers equal each group's own batch.
    pub fn plan_exists_groups(
        &self,
        path: &PlanPath,
        groups: &[(Vec<GroundAtom>, Vec<Vec<(GroundAtom, bool)>>)],
        hypothesis: PlanHypothesis,
    ) -> Result<(Vec<ExistsBatch>, usize)> {
        let scope: Vec<GroundAtom> = groups.iter().flat_map(|(s, _)| s.iter().cloned()).collect();
        let questions: Vec<Vec<(GroundAtom, bool)>> =
            groups.iter().flat_map(|(_, q)| q.iter().cloned()).collect();
        let union = if groups.len() > 1 {
            Some(self.plan_exists_batch(path, &scope, &questions, hypothesis)?)
        } else {
            None
        };
        let mut out = vec![];
        let mut local = 0;
        let mut at = 0;
        for (scope, questions) in groups {
            let shared: Vec<Option<bool>> = match &union {
                Some(u) => u.answers[at..at + questions.len()].to_vec(),
                None => vec![None; questions.len()],
            };
            at += questions.len();
            let open: Vec<usize> = (0..questions.len())
                .filter(|k| shared[*k] != Some(true))
                .collect();
            let mut answers = shared.clone();
            let mut solves = 0;
            let mut cutoff = None;
            if !open.is_empty() {
                local += 1;
                let asked: Vec<Vec<(GroundAtom, bool)>> =
                    open.iter().map(|k| questions[*k].clone()).collect();
                // The group's common cone includes the literals of rows
                // already answered by the union. Keep their equations as
                // roots without assuming their literal values on the retry.
                let mut roots = scope.clone();
                for (row, answer) in questions.iter().zip(&shared) {
                    if *answer == Some(true) {
                        roots.extend(row.iter().map(|(atom, _)| atom.clone()));
                    }
                }
                let own = self.plan_exists_batch(path, &roots, &asked, hypothesis)?;
                for (k, answer) in open.iter().zip(own.answers) {
                    answers[*k] = answer;
                }
                solves = own.solves;
                cutoff = own.cutoff;
            }
            out.push(ExistsBatch {
                answers,
                solves,
                cutoff,
            });
        }
        if let (Some(u), Some(first)) = (union, out.first_mut()) {
            first.solves += u.solves;
        }
        Ok((out, local))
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
        prepared(
            self.scoped()
                .plan_total_in(path, scope, literals, hypothesis, options),
            Search::Inconclusive,
        )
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
        prepared(
            self.scoped()
                .plan_forced_in(path, scope, literals, hypothesis, targets),
            PathForced::Inconclusive,
        )
    }

    /// `plan_forced` for several scopes of one path in one prepared encoding,
    /// with no hypothesis: each answer is the one its scope's own question
    /// gives. Each scope's equations hold only while it is selected, with
    /// the path's own (outcomes, literals, carried choices) always, so a
    /// model selecting one scope is an interpretation of that scope alone.
    /// A model selecting every scope gives the reference values; the batch
    /// then asks whether some selected scope has a model where one of its
    /// remaining targets differs, and a difference counts for each scope
    /// whose roots are all in force. When none is left the remaining
    /// targets are forced. No reference (an empty union), retained
    /// equations or a cutoff leave the scopes to their own questions.
    pub fn plan_forced_batch(
        &self,
        path: &PlanPath,
        literals: &[(GroundAtom, bool)],
        scopes: &[ScopeTargets],
    ) -> Result<ForcedBatch> {
        let unresolved = |cutoff| ForcedBatch {
            scopes: vec![None; scopes.len()],
            cutoff,
            ..Default::default()
        };
        let roots: Vec<GroundAtom> = scopes
            .iter()
            .flat_map(|t| t.scope.iter().chain(&t.targets))
            .cloned()
            .collect();
        let scoped = self.scoped();
        let (cone, assumed) = match prepared(
            scoped
                .plan_question(path, &roots, literals, PlanHypothesis::Omitted)
                .map(Ok),
            Err,
        )? {
            Ok(question) => question,
            Err(c) => return Ok(unresolved(Some(c))),
        };
        if !cone.retained.is_empty() {
            return Ok(ForcedBatch {
                unsupported: true,
                ..unresolved(None)
            });
        }
        let index = |a: &GroundAtom| scoped.program.atom_index.get(a).copied();
        let shared: Vec<usize> = path
            .outcomes
            .iter()
            .chain(literals)
            .map(|(a, _)| a)
            .chain(path.guarded.iter().map(|(a, ..)| a))
            .filter_map(index)
            .collect();
        let members: Vec<Vec<usize>> = scopes
            .iter()
            .map(|t| t.scope.iter().chain(&t.targets).filter_map(index).collect())
            .collect();
        let candidates: Vec<Vec<usize>> = scopes
            .iter()
            .map(|t| {
                t.targets
                    .iter()
                    .filter(|a| !scoped.input_relations.contains(&a.relation))
                    .filter_map(index)
                    .collect()
            })
            .collect();
        // Once every proposal in a scope has a countermodel, its empty
        // forcing answer is final even if another scope exhausts the budget.
        let mut completed = vec![None; scopes.len()];
        let mut ledger = None;
        let search =
            scoped.symbolic_search_in(&path.inputs, "completion plan batched forcing", 1, |s| {
                ledger = Some(s.run.ledger.clone());
                let world = s.run.world.vars.clone();
                let (vars, active) = encoding::encode_activated(
                    &cone,
                    &mut s.run.cnf,
                    s.run.truth,
                    &world,
                    s.run.budget,
                )?;
                let mut pins = path_pins(s, path)?;
                let falsity = !s.run.truth;
                for (i, v) in &assumed {
                    let l = i.map_or(falsity, |i| vars[i]);
                    pins.push(if *v { l } else { !l });
                }
                pins.extend(guarded_pins(s, path, &vars, &scoped.program.atom_index)?);
                pins.extend(shared.iter().filter_map(|i| active[*i]));
                let mut selectors = vec![];
                for roots in &members {
                    let selector = s.run.cnf.var(s.run.budget)?;
                    for r in roots {
                        if let Some(a) = active[*r] {
                            s.run.cnf.clause(vec![!selector, a], s.run.budget)?;
                        }
                    }
                    selectors.push(selector);
                }
                let value = |s: &Solver<'_, '_, '_>, l: Lit| {
                    s.run.cnf.solver.value_lit(l) == batsat::lbool::TRUE
                };
                // The reference: one model of every scope together, a model of
                // each scope on its own.
                let all: Vec<Lit> = pins.iter().chain(&selectors).copied().collect();
                if !s.solve(&[], &all)? {
                    return Ok(None);
                }
                let mut forced: Vec<Vec<(usize, bool)>> = candidates
                    .iter()
                    .map(|c| c.iter().map(|i| (*i, value(s, vars[*i]))).collect())
                    .collect();
                while forced.iter().any(|f| !f.is_empty()) {
                    s.run.budget.charge(
                        forced.iter().map(Vec::len).sum(),
                        "completion plan batched forcing",
                    )?;
                    let differs = s.gate()?;
                    s.run.cnf.gate = Some(differs);
                    let mut some = vec![];
                    for (k, f) in forced.iter().enumerate() {
                        if f.is_empty() {
                            continue;
                        }
                        let t = s.run.cnf.var(s.run.budget)?;
                        s.run.cnf.clause(vec![!t, selectors[k]], s.run.budget)?;
                        let clause = std::iter::once(!t)
                            .chain(f.iter().map(|(i, v)| if *v { !vars[*i] } else { vars[*i] }))
                            .collect();
                        s.run.cnf.clause(clause, s.run.budget)?;
                        some.push(t);
                    }
                    s.run.cnf.clause(some, s.run.budget)?;
                    s.run.cnf.gate = None;
                    let found = s.solve(&[differs], &pins)?;
                    if found {
                        for (k, f) in forced.iter_mut().enumerate() {
                            let whole = members[k]
                                .iter()
                                .all(|r| active[*r].is_none_or(|a| value(s, a)));
                            if whole {
                                f.retain(|(i, v)| value(s, vars[*i]) == *v);
                                if f.is_empty() {
                                    completed[k] = Some(Vec::new());
                                }
                            }
                        }
                    }
                    s.retire(differs)?;
                    if !found {
                        break;
                    }
                }
                Ok(Some(forced))
            });
        let solves = ledger.map_or(0, |l| l.used().max_solves);
        Ok(match search? {
            Search::Exists(forced) => ForcedBatch {
                scopes: forced
                    .into_iter()
                    .map(|f| {
                        Some(
                            f.into_iter()
                                .map(|(i, v)| (cone.atoms[i].clone(), v))
                                .collect(),
                        )
                    })
                    .collect(),
                solves,
                unsupported: false,
                cutoff: None,
            },
            Search::None => ForcedBatch {
                solves,
                ..unresolved(None)
            },
            Search::Inconclusive(c) => ForcedBatch {
                solves,
                scopes: completed,
                cutoff: Some(c),
                unsupported: false,
            },
            Search::NotAnalysed => unreachable!(),
        })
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
        self.plan_discovery_reusing(
            path,
            scope,
            literals,
            hypothesis,
            targets,
            width,
            patience,
            &[],
        )
    }

    /// With models of earlier discoveries offered. Each offer that could show
    /// a standing target to vary is replayed with every atom the question
    /// reads assumed at its value; only a model of this question counts.
    /// Solves start where the offers leave off.
    #[allow(clippy::too_many_arguments)]
    pub fn plan_discovery_reusing(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        targets: &[GroundAtom],
        width: usize,
        patience: Option<usize>,
        offered: &[DiscoveryModel],
    ) -> Result<Discovery> {
        self.plan_discovery_reusing_with_phase(
            path, scope, literals, hypothesis, targets, width, patience, offered, false,
        )
    }

    /// Directed discovery prefers the opposite of each chunk target's
    /// reference value. This can change the partial answer at a cutoff.
    #[allow(clippy::too_many_arguments)]
    pub fn plan_discovery_reusing_with_phase(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
        targets: &[GroundAtom],
        width: usize,
        patience: Option<usize>,
        offered: &[DiscoveryModel],
        directed: bool,
    ) -> Result<Discovery> {
        prepared(
            self.scoped().plan_discovery_in(
                path,
                scope,
                literals,
                hypothesis,
                targets,
                width.max(1),
                patience,
                offered,
                directed,
            ),
            |cutoff| Discovery {
                unanswered: targets.to_vec(),
                cutoff: Some(cutoff),
                ..Default::default()
            },
        )
    }
    /// An assignment of W(P) whose classification equations E({H}) have an
    /// interpretation with H = `value`. With classification existence on W,
    /// `None` for true establishes rejection on the path, and `None` for
    /// false proves H true there. The outcomes constrain only the assignment,
    /// never the interpretation.
    pub fn plan_hypothesis(&self, path: &PlanPath, value: bool) -> Result<Search<Observation>> {
        prepared(
            self.scoped().plan_hypothesis_in(path, value),
            Search::Inconclusive,
        )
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
        prepared(
            self.scoped().plan_violation_in(path, accepted, None),
            Search::Inconclusive,
        )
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
        prepared(
            self.scoped().plan_violation_in(path, accepted, Some(heads)),
            Search::Inconclusive,
        )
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
        prepared(
            this.plan_gap_in(
                path,
                "completion plan classification existence",
                &cone,
                false,
                None,
                h,
                options,
            ),
            Search::Inconclusive,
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
        prepared(
            this.plan_pair_in(
                path,
                "completion plan classification ambiguity",
                &cone,
                Some(&members),
            ),
            Search::Inconclusive,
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
        let answer = match this.classification.clone() {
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
        };
        prepared(answer, Search::Inconclusive)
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
        prepared(
            this.plan_pair_in(path, "completion plan processing ambiguity", &cone, None),
            Search::Inconclusive,
        )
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
    fn plan_contradiction_in(
        &self,
        path: &PlanPath,
        proposals: &[(GroundAtom, bool)],
    ) -> Result<Search<Observation>> {
        if proposals.is_empty() {
            return Ok(Search::None);
        }
        self.symbolic_search_in(&path.inputs, "completion plan constants", 1, |s| {
            let mut pins = path_pins(s, path)?;
            let defined = path_defined(s, path, proposals.iter().map(|(a, _)| a).collect())?;
            let mut differs = vec![];
            for (atom, value) in proposals {
                let l = *defined.get(atom).ok_or(CheckError::InvalidRequest(
                    "a proposed constant has no computation",
                ))?;
                differs.push(if *value { !l } else { l });
            }
            pins.push(s.run.cnf.or(&differs, s.run.budget)?);
            Ok(s.solve(&[], &pins)?.then(|| s.world()).transpose()?)
        })
    }
    fn plan_constants_in(
        &self,
        path: &PlanPath,
        candidates: &[GroundAtom],
    ) -> Result<PathConstants> {
        let phase = "completion plan constants";
        let mut ledger = None;
        let search = self.symbolic_search_in(&path.inputs, phase, 1, |s| {
            ledger = Some(s.run.ledger.clone());
            let pins = path_pins(s, path)?;
            let defined = path_defined(s, path, candidates.iter().collect())?;
            let lits = candidates
                .iter()
                .map(|a| {
                    defined.get(a).copied().ok_or(CheckError::InvalidRequest(
                        "a proposed constant has no computation",
                    ))
                })
                .collect::<Result<Vec<Lit>>>()?;
            if !s.solve(&[], &pins)? {
                return Ok(None);
            }
            let value = |s: &Solver<'_, '_, '_>, l: Lit| {
                s.run.cnf.solver.value_lit(l) == batsat::lbool::TRUE
            };
            let mut standing: Vec<(usize, bool)> = lits
                .iter()
                .enumerate()
                .map(|(i, l)| (i, value(s, *l)))
                .collect();
            while !standing.is_empty() {
                s.run.budget.charge(standing.len(), phase)?;
                let differs = s.gate()?;
                s.run.cnf.gate = Some(differs);
                let clause = standing
                    .iter()
                    .map(|(i, v)| if *v { !lits[*i] } else { lits[*i] })
                    .collect();
                s.run.cnf.clause(clause, s.run.budget)?;
                s.run.cnf.gate = None;
                let found = s.solve(&[differs], &pins)?;
                if found {
                    standing.retain(|(i, v)| value(s, lits[*i]) == *v);
                }
                s.retire(differs)?;
                if !found {
                    break;
                }
            }
            Ok(Some(standing))
        })?;
        let solves = ledger.map_or(0, |l| l.used().max_solves);
        Ok(match search {
            Search::Exists(standing) => PathConstants {
                reachable: true,
                constants: standing
                    .into_iter()
                    .map(|(i, v)| (candidates[i].clone(), v))
                    .collect(),
                solves,
                cutoff: None,
            },
            Search::None => PathConstants {
                solves,
                ..Default::default()
            },
            Search::Inconclusive(c) => PathConstants {
                solves,
                cutoff: Some(c),
                ..Default::default()
            },
            Search::NotAnalysed => unreachable!(),
        })
    }
    fn plan_constancy_in(&self, facts: &[GroundAtom]) -> Result<Constancy> {
        let phase = "completion precedence constancy";
        let mut out = Constancy::default();
        if facts.is_empty() {
            return Ok(out);
        }
        for a in facts {
            if self.input_relations.contains(&a.relation) {
                return Err(CheckError::InvalidRequest("a precedence fact is an input"));
            }
        }
        let path = PlanPath::default();
        let prepared = prepared(
            self.plan_question(&path, facts, &[], PlanHypothesis::Omitted)
                .map(Some),
            |cut| {
                out.cutoff = Some(cut);
                None
            },
        )?;
        let Some((cone, _)) = prepared else {
            out.unresolved = facts.to_vec();
            return Ok(out);
        };
        let at: Vec<Option<usize>> = facts
            .iter()
            .map(|a| self.program.atom_index.get(a).copied())
            .collect();
        // Per fact: a witness input for each value seen, and whether it is
        // decided (constant, varies or empty).
        // Several facts can share the same input witness from a single solve.
        let mut seen: Vec<[Option<Rc<Observation>>; 2]> = vec![[None, None]; facts.len()];
        let mut decided = vec![false; facts.len()];
        let mut constants = vec![None; facts.len()];
        let mut ledger = None;
        let search = self.symbolic_search_in(&BTreeMap::new(), phase, 1, |s| {
            ledger = Some(s.run.ledger.clone());
            let world = s.run.world.vars.clone();
            let (vars, active) = encoding::encode_activated(
                &cone,
                &mut s.run.cnf,
                s.run.truth,
                &world,
                s.run.budget,
            )?;
            let value = |s: &Solver<'_, '_, '_>, l: Lit| {
                s.run.cnf.solver.value_lit(l) == batsat::lbool::TRUE
            };
            // A model witnesses every fact whose cone it holds active.
            let record = |s: &mut Solver<'_, '_, '_>,
                          seen: &mut [[Option<Rc<Observation>>; 2]],
                          decided: &[bool]|
             -> Result<()> {
                let mut world = None;
                for (k, i) in at.iter().enumerate() {
                    s.run.budget.tick(phase)?;
                    let Some(i) = i else { continue };
                    if decided[k] || active[*i].is_some_and(|l| !value(s, l)) {
                        continue;
                    }
                    let v = value(s, vars[*i]);
                    if seen[k][v as usize].is_none() {
                        if world.is_none() {
                            world = Some(Rc::new(s.world()?));
                        }
                        seen[k][v as usize] = world.clone();
                    }
                }
                Ok(())
            };
            // Facts constant by their rules alone need only a witness: one
            // model with all their cones active, which also shows each cone
            // has an interpretation. Without one, each goes to its own
            // questions below, where an empty cone is found as such.
            let known = encoding::structural(&cone, s.run.budget)?;
            let settled: Vec<_> = at
                .iter()
                .enumerate()
                .filter_map(|(k, i)| i.and_then(|i| known[i].map(|v| (k, i, v))))
                .collect();
            if !settled.is_empty() {
                let gates: Vec<Lit> = settled.iter().filter_map(|&(_, i, _)| active[i]).collect();
                if s.solve(&[], &gates)? {
                    for (k, i, v) in settled {
                        s.run.budget.tick(phase)?;
                        if value(s, vars[i]) == v {
                            decided[k] = true;
                            constants[k] = Some(v);
                        }
                    }
                    if decided.contains(&false) {
                        record(s, &mut seen, &decided)?;
                    }
                }
            }
            for k in 0..facts.len() {
                if decided[k] {
                    continue;
                }
                let gate: Vec<Lit> = at[k].and_then(|i| active[i]).into_iter().collect();
                let Some(i) = at[k] else {
                    // No rule derives it: false wherever an input is permitted.
                    if s.solve(&[], &[])? {
                        constants[k] = Some(false);
                    } else {
                        out.empty.push(facts[k].clone());
                    }
                    decided[k] = true;
                    continue;
                };
                if seen[k].iter().all(Option::is_none) {
                    if !s.solve(&[], &gate)? {
                        decided[k] = true;
                        out.empty.push(facts[k].clone());
                        continue;
                    }
                    record(s, &mut seen, &decided)?;
                }
                if seen[k].iter().all(Option::is_some) {
                    continue;
                }
                let v = seen[k][1].is_some();
                let mut pins = gate.clone();
                pins.push(if v { !vars[i] } else { vars[i] });
                if s.solve(&[], &pins)? {
                    record(s, &mut seen, &decided)?;
                } else {
                    decided[k] = true;
                    constants[k] = Some(v);
                }
            }
            Ok(Some(()))
        });
        let search = search?;
        out.solves = ledger.map_or(0, |l| l.used().max_solves);
        for (k, [f, t]) in seen.into_iter().enumerate() {
            if let Some(v) = constants[k] {
                out.constant.push((facts[k].clone(), v));
                continue;
            }
            match (t, f) {
                (Some(t), Some(f)) => out.varies.push((
                    facts[k].clone(),
                    Rc::unwrap_or_clone(t),
                    Rc::unwrap_or_clone(f),
                )),
                _ if decided[k] => {}
                _ => out.unresolved.push(facts[k].clone()),
            }
        }
        if let Search::Inconclusive(c) = search {
            out.cutoff = Some(c);
        }
        Ok(out)
    }
    fn plan_exists_in(
        &self,
        path: &PlanPath,
        scope: &[GroundAtom],
        literals: &[(GroundAtom, bool)],
        hypothesis: PlanHypothesis,
    ) -> Result<Search<Observation>> {
        let (cone, assumed) = self.plan_question(path, scope, literals, hypothesis)?;
        self.symbolic_search_in(&path.inputs, "completion plan existence", 1, |s| {
            let mut pins = path_pins(s, path)?;
            let encoded = s.encode(&cone, hypothesis.holds())?;
            pins.extend(interpretation_pins(s, &encoded, &assumed));
            pins.extend(guarded_pins(
                s,
                path,
                &encoded.encoding.vars,
                &self.program.atom_index,
            )?);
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
        let (cone, assumed) = self.plan_question(path, scope, literals, hypothesis)?;
        // An input literal constrains the assignment: a cover must keep it
        // even where no producer reads the input.
        let required: Cube = assumed
            .iter()
            .filter_map(|(i, v)| i.filter(|i| cone.input[*i]).map(|i| (i, *v)))
            .collect();
        // A carried choice holds where its guard does: a cover keeps every
        // input a guard reads, so an interpretation found on one side of a
        // guard never covers the other.
        self.symbolic_search_in(&path.inputs, phase, 1, |s| {
            let guard_inputs = self.guard_inputs(path, &cone, s.run.budget)?;
            let reach = path_pins(s, path)?;
            let target = s.encode(&cone, false)?;
            let mut assumed = interpretation_pins(s, &target, &assumed);
            assumed.extend(guarded_pins(
                s,
                path,
                &target.encoding.vars,
                &self.program.atom_index,
            )?);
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
                let values = s.values(&cone, &target)?;
                let mut cube = cover(&cone, &values, None, s.run.budget)?;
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
        offered: &[DiscoveryModel],
        directed: bool,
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
        // The atoms this question reads, and the models kept for later.
        let mut kept: Vec<DiscoveryModel> = vec![];
        let (mut replayed, mut reused) = (0, 0);
        let search = self.symbolic_search_in(&path.inputs, phase, 1, |s| {
            let (cone, assumed) = self.plan_question(path, &roots, literals, hypothesis)?;
            let mut pins = path_pins(s, path)?;
            let encoded = s.encode(&cone, hypothesis.holds())?;
            pins.extend(interpretation_pins(s, &encoded, &assumed));
            pins.extend(guarded_pins(
                s,
                path,
                &encoded.encoding.vars,
                &self.program.atom_index,
            )?);
            let read: std::sync::Arc<[usize]> = match &encoded.encoding.validation {
                Some(v) => {
                    let mut atoms = v.read.clone();
                    atoms.sort_unstable();
                    atoms.into()
                }
                None => (0..encoded.encoding.vars.len()).collect(),
            };
            // Offered models first: one is replayed only when it could show a
            // standing target to vary, with every read atom assumed.
            for model in offered {
                if started && standing.is_empty() {
                    break;
                }
                s.run.budget.tick(phase)?;
                if model.atoms.len() < read.len() {
                    continue;
                }
                if started {
                    let difference = standing
                        .iter()
                        .position(|(i, v)| model.value(*i).is_some_and(|m| m != *v));
                    s.run
                        .budget
                        .charge(difference.map_or(standing.len(), |i| i + 1), phase)?;
                    if difference.is_none() {
                        continue;
                    }
                }
                let mut assumed = pins.clone();
                assumed.extend(read.iter().map_while(|a| {
                    let literal = encoded.encoding.vars[*a];
                    model.value(*a).map(|v| if v { literal } else { !literal })
                }));
                let matched = assumed.len() - pins.len();
                let complete = matched == read.len();
                s.run
                    .budget
                    .charge(matched + usize::from(!complete), phase)?;
                if !complete {
                    continue;
                }
                replayed += 1;
                if !s.solve(&[encoded.gate], &assumed)? {
                    continue;
                }
                reused += 1;
                let values = s.values(&cone, &encoded)?;
                if !started {
                    standing = candidates.iter().map(|i| (*i, values[*i])).collect();
                    started = true;
                    kept.push(DiscoveryModel::new(&read, &values));
                    continue;
                }
                let before = varies.len();
                s.run.budget.charge(standing.len(), phase)?;
                standing.retain(|(i, v)| {
                    let same = values[*i] == *v;
                    if !same {
                        varies.push(*i);
                    }
                    same
                });
                if varies.len() > before {
                    kept.push(DiscoveryModel::new(&read, &values));
                }
            }
            if !started {
                if !s.solve(&[encoded.gate], &pins)? {
                    return Ok(None);
                }
                let values = s.values(&cone, &encoded)?;
                standing = candidates.iter().map(|i| (*i, values[*i])).collect();
                started = true;
                kept.push(DiscoveryModel::new(&read, &values));
            }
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
                let clause: Vec<Lit> = standing[..count]
                    .iter()
                    .map(|(i, v)| {
                        let l = encoded.encoding.vars[*i];
                        if *v { !l } else { l }
                    })
                    .collect();
                if directed {
                    for l in &clause {
                        s.run.cnf.solver.set_phase(*l);
                    }
                }
                s.run.cnf.clause(clause, s.run.budget)?;
                s.run.cnf.gate = None;
                rounds += 1;
                widest = widest.max(count);
                let found = s.solve(&[encoded.gate, differs], &pins)?;
                if found {
                    // Every standing target this model disagrees on varies.
                    s.run.budget.charge(standing.len(), phase)?;
                    let values = s.values(&cone, &encoded)?;
                    standing.retain(|(i, v)| {
                        let same = values[*i] == *v;
                        if !same {
                            varies.push(*i);
                        }
                        same
                    });
                    kept.push(DiscoveryModel::new(&read, &values));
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
            models: kept,
            replayed,
            reused,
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
        let (cone, assumed) = self.plan_question(path, &roots, literals, hypothesis)?;
        let candidates: Vec<usize> = targets
            .iter()
            .filter(|a| !self.input_relations.contains(&a.relation))
            .filter_map(|a| self.program.atom_index.get(a).copied())
            .collect();
        let search = self.symbolic_search_in(&path.inputs, "completion plan forcing", 1, |s| {
            let mut pins = path_pins(s, path)?;
            let encoded = s.encode(&cone, hypothesis.holds())?;
            pins.extend(interpretation_pins(s, &encoded, &assumed));
            pins.extend(guarded_pins(
                s,
                path,
                &encoded.encoding.vars,
                &self.program.atom_index,
            )?);
            if !s.solve(&[encoded.gate], &pins)? {
                return Ok(None);
            }
            let values = s.values(&cone, &encoded)?;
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
                    let values = s.values(&cone, &encoded)?;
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
    /// The program's producer index, shared by the engine's clones.
    /// Building it is program preparation with its own work
    /// allowance (`max_work`, no question pool), so a question's work and
    /// where it stops do not depend on whether an earlier question built it.
    /// No lock is held while building. Concurrent or reentrant callers can
    /// build in parallel; the first completed index published is reused.
    fn producer_index(&self) -> Result<Arc<crate::contracts::ProducerIndex>> {
        type Slot = Option<(Arc<GroundProgram>, Arc<crate::contracts::ProducerIndex>)>;
        let cached = |slot: &Slot| {
            slot.as_ref()
                .filter(|(program, _)| Arc::ptr_eq(program, &self.program))
                .map(|(_, index)| index.clone())
        };
        let lock = || self.producers.lock().unwrap_or_else(|e| e.into_inner());
        if let Some(index) = cached(&lock()) {
            return Ok(index);
        }
        let mut limits = self.limits.clone();
        limits.work_pool = None;
        let index = Arc::new(crate::contracts::ProducerIndex::new(
            &self.program,
            &mut Budget::new(&limits),
        )?);
        let mut slot = lock();
        if let Some(built) = cached(&slot) {
            return Ok(built);
        }
        *slot = Some((self.program.clone(), index.clone()));
        Ok(index)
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
    ) -> Result<(Cone, Vec<(Option<usize>, bool)>)> {
        if hypothesis != PlanHypothesis::Omitted && self.classification.is_none() {
            return Err(CheckError::InvalidRequest(
                "a plan question under H requires a hypothesis",
            ));
        }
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
        {
            self.program.validate_atom(a)?;
            if self.program.atom_index.contains_key(a) {
                roots.push(a.clone());
            }
        }
        // An ordinary proof certifies its step on its own cone; a choice
        // under H keeps H's equations for both checks.
        if let Some((c, _, h)) = self
            .classification
            .as_ref()
            .filter(|_| hypothesis != PlanHypothesis::Omitted)
        {
            if let Some(h) = c.atoms.get(*h) {
                roots.push(h.clone());
            }
        }
        let index = self.producer_index()?;
        let constant = |a: &GroundAtom| {
            self.program
                .atom_index
                .get(a)
                .is_some_and(|i| self.constants.contains_key(i))
        };
        let members = crate::contracts::ConeIndex::shared(&self.program, &index)
            .build_stopping(roots, constant, &mut budget)?
            .facts;
        budget.charge(
            self.cone.atoms.len() + self.cone.rules.len(),
            "completion plan scope",
        )?;
        let mut cone = self.cone.as_ref().clone();
        cone.rules.retain(|r| {
            members.contains(&cone.atoms[r.head]) && !self.constants.contains_key(&r.head)
        });
        if !self.constants.is_empty() {
            cone.retained
                .retain(|eq| !self.constants.contains_key(&eq.head));
            for (i, v) in self.constants.iter() {
                cone.fixed[*i] = Some(*v);
            }
        }
        let assumed = assumed
            .into_iter()
            .map(|(a, v)| (self.program.atom_index.get(a).copied(), v))
            .collect();
        Ok((cone, assumed))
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
    vars: &[Lit],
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
            Some(i) => vars[*i],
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
