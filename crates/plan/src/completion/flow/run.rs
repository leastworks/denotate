//! The reference interpreter for whole-program plans: one run on one
//! permitted input assignment.
use super::*;
use crate::{ExecutionError, Order};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Outcome {
    /// H computed true.
    Accepted,
    /// H computed or proved false.
    Rejected,
    /// The verification has no hypothesis.
    Complete,
}
#[derive(Debug)]
pub struct Execution {
    pub outcome: Outcome,
    /// Every fact the run settled, private arm values excluded.
    pub values: BTreeMap<AtomKey, bool>,
    /// Facts in the order they were settled, arm values included.
    pub trace: Vec<AtomKey>,
    /// Branches and joins taken, in order: the fact tested and its value.
    pub branches: Vec<(AtomKey, bool)>,
    /// The proof steps run, in order, for a validator with a checker.
    pub proofs: Vec<Proof>,
}
/// A proof step as it ran: its claim and the values of its prerequisites
/// (the path's outcomes and earlier choices under H) before the step.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Proof {
    pub fact: AtomKey,
    pub value: bool,
    pub hypothesis: bool,
    /// The proof relied on promised ordinary totality or designated Check 2.
    pub promised: bool,
    pub context: BTreeMap<AtomKey, bool>,
    /// Enclosing arms in this plan. Each pair names a join's step index (or
    /// the branch after the last step) and the selected arm. Together with
    /// the fact this identifies the proof site across runs in either order.
    region: Vec<(usize, bool)>,
}
struct Runner<'p> {
    order: Order,
    inputs: &'p BTreeSet<AtomKey>,
    work: crate::run::Work,
    values: BTreeMap<AtomKey, bool>,
    trace: Vec<AtomKey>,
    branches: Vec<(AtomKey, bool)>,
    proofs: Vec<Proof>,
    region: Vec<(usize, bool)>,
    /// The first choice under H set true while its rules gave false: valid
    /// only on a run H does not accept.
    unsupported: Option<AtomKey>,
}
impl Plan {
    /// The caller certifies that `inputs` is permitted. Steps run once their
    /// prerequisites are settled, in `order` among those ready. A rule step
    /// sees only its prerequisites and the inputs, which must decide the
    /// fact's definition with the computed value. A proof step whose
    /// definition the values before it decide otherwise is also
    /// `DefinitionMismatch`: an internal error of the planner. The one
    /// exception is a true choice under H on a run that is not accepted:
    /// there a designated choice needs only `d ⇒ B ∨ ¬H`. A proof's
    /// conditions need a checker; `proofs` lists them for a validator.
    pub fn execute(
        &self,
        inputs: &BTreeMap<AtomKey, bool>,
        order: Order,
        max_work: usize,
    ) -> std::result::Result<Execution, ExecutionError> {
        let mut r = Runner {
            order,
            inputs: &self.inputs,
            work: crate::run::Work { left: max_work },
            values: BTreeMap::new(),
            trace: vec![],
            branches: vec![],
            proofs: vec![],
            region: vec![],
            unsupported: None,
        };
        for k in &self.inputs {
            r.work.tick()?;
            let v = *inputs
                .get(k)
                .ok_or_else(|| ExecutionError::MissingInput(k.clone()))?;
            r.values.insert(k.clone(), v);
        }
        let mut block = &self.root;
        let outcome = loop {
            r.steps(&block.steps)?;
            match &block.end {
                End::Complete => {
                    break match &self.hypothesis {
                        None => Outcome::Complete,
                        Some(h) => {
                            if crate::run::read(&r.values, None, h)? {
                                Outcome::Accepted
                            } else {
                                Outcome::Rejected
                            }
                        }
                    };
                }
                End::Rejected => {
                    // The terminal records H = false.
                    if let Some(h) = &self.hypothesis {
                        match r.values.get(h) {
                            Some(true) => return Err(ExecutionError::InvalidPlan),
                            Some(false) => {}
                            None => r.set(h, false)?,
                        }
                    }
                    break Outcome::Rejected;
                }
                End::Branch {
                    on,
                    when_true,
                    when_false,
                } => {
                    r.work.tick()?;
                    let v = crate::run::read(&r.values, None, on)?;
                    r.branches.push((on.clone(), v));
                    r.region.push((block.steps.len(), v));
                    block = if v { when_true } else { when_false }
                        .as_deref()
                        .ok_or(ExecutionError::InfeasiblePath)?;
                }
            }
        };
        if let Some(fact) = r.unsupported.filter(|_| outcome == Outcome::Accepted) {
            return Err(ExecutionError::DefinitionMismatch(fact));
        }
        Ok(Execution {
            outcome,
            values: r.values,
            trace: r.trace,
            branches: r.branches,
            proofs: r.proofs,
        })
    }
}
fn prerequisites(s: &Step) -> &BTreeSet<AtomKey> {
    match s {
        Step::Compute { prerequisites, .. }
        | Step::Settle { prerequisites, .. }
        | Step::Join { prerequisites, .. } => prerequisites,
    }
}
impl<'p> Runner<'p> {
    fn steps(&mut self, steps: &'p [Step]) -> std::result::Result<(), ExecutionError> {
        let mut done = vec![false; steps.len()];
        for _ in 0..steps.len() {
            let mut ready = (0..steps.len()).filter(|i| {
                !done[*i]
                    && prerequisites(&steps[*i])
                        .iter()
                        .all(|k| self.values.contains_key(k))
            });
            let next = match self.order {
                Order::ReverseSemantic => ready.next_back(),
                Order::Semantic | Order::OutputPriority => ready.next(),
            }
            .ok_or(ExecutionError::InvalidPlan)?;
            done[next] = true;
            self.step(next, &steps[next])?;
        }
        Ok(())
    }
    fn step(&mut self, index: usize, step: &'p Step) -> std::result::Result<(), ExecutionError> {
        self.work.tick()?;
        match step {
            Step::Compute {
                fact,
                expression,
                prerequisites,
                definition,
                ..
            } => {
                let visible = self.visible(prerequisites)?;
                let v = crate::run::evaluate(expression, &visible, None, &mut self.work)?;
                if partial(definition, &visible, &mut self.work)? != Some(v) {
                    return Err(ExecutionError::DefinitionMismatch(fact.clone()));
                }
                self.set(fact, v)
            }
            Step::Settle {
                fact,
                value,
                hypothesis,
                promised,
                prerequisites,
                definition,
                ..
            } => {
                match partial(definition, &self.values, &mut self.work)? {
                    Some(false) if *hypothesis && *value => {
                        self.unsupported.get_or_insert_with(|| fact.clone());
                    }
                    Some(v) if v != *value => {
                        return Err(ExecutionError::DefinitionMismatch(fact.clone()));
                    }
                    _ => {}
                }
                let context = self
                    .visible(prerequisites)?
                    .into_iter()
                    .filter(|(k, _)| !self.inputs.contains(k))
                    .collect();
                self.proofs.push(Proof {
                    fact: fact.clone(),
                    value: *value,
                    hypothesis: *hypothesis,
                    promised: *promised,
                    context,
                    region: self.region.clone(),
                });
                self.set(fact, *value)
            }
            Step::Join {
                on,
                when_true,
                when_false,
                supplies,
                ..
            } => {
                let v = crate::run::read(&self.values, None, on)?;
                self.branches.push((on.clone(), v));
                let arm = if v { when_true } else { when_false }
                    .as_deref()
                    .ok_or(ExecutionError::InfeasiblePath)?;
                let before: BTreeSet<AtomKey> = self.values.keys().cloned().collect();
                self.region.push((index, v));
                self.steps(arm)?;
                self.region.pop();
                for k in supplies {
                    if !self.values.contains_key(k) {
                        return Err(ExecutionError::InvalidPlan);
                    }
                }
                self.values
                    .retain(|k, _| before.contains(k) || supplies.contains(k));
                Ok(())
            }
        }
    }
    fn set(&mut self, fact: &AtomKey, v: bool) -> std::result::Result<(), ExecutionError> {
        if self.values.insert(fact.clone(), v).is_some() {
            return Err(ExecutionError::InvalidPlan);
        }
        self.trace.push(fact.clone());
        Ok(())
    }
    /// The inputs and the prerequisites' values: all a step may read.
    fn visible(
        &mut self,
        prerequisites: &BTreeSet<AtomKey>,
    ) -> std::result::Result<BTreeMap<AtomKey, bool>, ExecutionError> {
        let mut out = BTreeMap::new();
        for k in self.inputs.iter().chain(prerequisites) {
            self.work.tick()?;
            let v = *self.values.get(k).ok_or(ExecutionError::InvalidPlan)?;
            out.insert(k.clone(), v);
        }
        Ok(out)
    }
}
/// Three-valued evaluation: `None` where an unset fact decides the value.
fn partial(
    e: &Expression,
    values: &BTreeMap<AtomKey, bool>,
    work: &mut crate::run::Work,
) -> std::result::Result<Option<bool>, ExecutionError> {
    let mut v: Vec<Option<bool>> = Vec::with_capacity(e.nodes.len());
    for (i, t) in e.nodes.iter().enumerate() {
        work.tick()?;
        let child = |c: &usize| (*c < i).then(|| v[*c]).ok_or(ExecutionError::InvalidPlan);
        let x = match t {
            Term::Constant(b) => Some(*b),
            Term::Read(k) => values.get(k).copied(),
            Term::Not(c) => child(c)?.map(|b| !b),
            Term::And(xs) => {
                let xs = xs
                    .iter()
                    .map(child)
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                if xs.contains(&Some(false)) {
                    Some(false)
                } else if xs.iter().all(Option::is_some) {
                    Some(true)
                } else {
                    None
                }
            }
            Term::Or(xs) => {
                let xs = xs
                    .iter()
                    .map(child)
                    .collect::<std::result::Result<Vec<_>, _>>()?;
                if xs.contains(&Some(true)) {
                    Some(true)
                } else if xs.iter().all(Option::is_some) {
                    Some(false)
                } else {
                    None
                }
            }
            Term::If {
                atom,
                when_true,
                when_false,
            } => match values.get(atom) {
                Some(true) => child(when_true)?,
                Some(false) => child(when_false)?,
                None => None,
            },
        };
        v.push(x);
    }
    v.get(e.root).copied().ok_or(ExecutionError::InvalidPlan)
}
