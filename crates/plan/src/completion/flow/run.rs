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
    /// Trace positions where a rule step computed true, including private join-arm steps.
    pub computed_true: Vec<usize>,
    /// Branches and joins taken, in order: the fact tested and its value.
    pub branches: Vec<(AtomKey, bool)>,
    /// The proof steps run, in order, for a validator with a checker.
    pub proofs: Vec<Proof>,
    /// The inputs rule steps consumed, in order. Each comes with the number
    /// of facts settled before it, so it precedes `trace[i]`, including the
    /// fact its own step settles. Proofs and the check of a step against its
    /// definition consume nothing.
    pub reads: Vec<(usize, AtomKey)>,
    /// Facts whose values on this run rest on a rule left out under H (asks
    /// 39a, 39b), in order, arm values included: computed with an escape or
    /// covered rule left out, or computed from such a value. On a run that
    /// rejects, a value may contradict its rules only through these.
    pub omissions: Vec<AtomKey>,
    /// The values still in scope at the terminal that depend on an omission.
    /// A private join-arm value and a later value of its fact are distinct.
    pub tainted_values: BTreeSet<AtomKey>,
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
    precedence: &'p BTreeSet<AtomKey>,
    events: &'p BTreeSet<AtomKey>,
    inputs: &'p BTreeSet<AtomKey>,
    work: crate::run::Work,
    values: BTreeMap<AtomKey, bool>,
    trace: Vec<AtomKey>,
    computed_true: Vec<usize>,
    branches: Vec<(AtomKey, bool)>,
    proofs: Vec<Proof>,
    reads: Vec<(usize, AtomKey)>,
    region: Vec<(usize, bool)>,
    /// Designated facts whose escapes the plan leaves out (ask 39a).
    escapes: &'p BTreeMap<AtomKey, BTreeSet<RuleKey>>,
    /// Facts whose values on this run rest on an omission, in order.
    omissions: Vec<AtomKey>,
    tainted: BTreeSet<AtomKey>,
    /// A proof whose definition contradicts it only through tainted values:
    /// an error unless the run rejects.
    held: Option<AtomKey>,
}
impl Plan {
    /// The caller certifies that `inputs` is permitted. Steps run once their
    /// prerequisites are settled, in `order` among those ready. A rule step
    /// sees only its prerequisites and the inputs, which must decide the
    /// fact's definition with the computed value. A proof step whose
    /// definition the values before it decide otherwise is also
    /// `DefinitionMismatch`: an internal error of the planner. A computation
    /// always decides its retained definition. A proof that contradicts its
    /// definition after rules were left out on this run (an escape, or a
    /// covered rule of a step run) is an error only if the run does not
    /// reject. A proof's
    /// conditions need a checker; `proofs` lists them for a validator.
    pub fn execute(
        &self,
        inputs: &BTreeMap<AtomKey, bool>,
        order: Order,
        max_work: usize,
    ) -> std::result::Result<Execution, ExecutionError> {
        let mut r = Runner {
            order,
            precedence: &self.precedence,
            events: &self.events,
            inputs: &self.inputs,
            work: crate::run::Work { left: max_work },
            values: BTreeMap::new(),
            trace: vec![],
            computed_true: vec![],
            branches: vec![],
            proofs: vec![],
            reads: vec![],
            region: vec![],
            escapes: &self.left_out,
            omissions: vec![],
            tainted: BTreeSet::new(),
            held: None,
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
        // A held mismatch stands unless the run rejects.
        if let (Some(fact), false) = (r.held.take(), outcome == Outcome::Rejected) {
            return Err(ExecutionError::DefinitionMismatch(fact));
        }
        Ok(Execution {
            outcome,
            values: r.values,
            trace: r.trace,
            computed_true: r.computed_true,
            branches: r.branches,
            proofs: r.proofs,
            reads: r.reads,
            omissions: r.omissions,
            tainted_values: r.tainted,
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
                covered,
                ..
            } => {
                let visible = self.visible(prerequisites)?;
                let mut consumed = vec![];
                let v = consume(
                    expression,
                    &visible,
                    self.inputs,
                    &mut self.work,
                    &mut consumed,
                )?;
                let at = self.trace.len();
                self.reads
                    .extend(consumed.into_iter().map(|k| (at, k.clone())));
                // A computation always decides its retained definition.
                if partial(definition, &visible, None, &mut self.work)? != Some(v) {
                    return Err(ExecutionError::DefinitionMismatch(fact.clone()));
                }
                // Hide affected prerequisites to check whether the remaining
                // inputs and prerequisites already decide the retained rules.
                if !covered.is_empty()
                    || self.escapes.contains_key(fact)
                    || (prerequisites.iter().any(|k| self.tainted.contains(k))
                        && partial(definition, &visible, Some(&self.tainted), &mut self.work)?
                            != Some(v))
                {
                    self.tainted.insert(fact.clone());
                    self.omissions.push(fact.clone());
                }
                self.set(fact, v)?;
                if v {
                    self.computed_true.push(at);
                }
                Ok(())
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
                if partial(definition, &self.values, None, &mut self.work)?
                    .is_some_and(|v| v != *value)
                {
                    self.mismatch(fact, definition, *value)?;
                }
                // Only computation, after the wait, gives these values.
                if self.precedence.contains(fact) || *value && self.events.contains(fact) {
                    return Err(ExecutionError::WaitSkipped(fact.clone()));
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
                self.tainted.retain(|k| self.values.contains_key(k));
                Ok(())
            }
        }
    }
    /// A proof whose definition the values so far decide otherwise: an
    /// error at once, unless the contrary decision rests on a tainted value
    /// (it disappears without them), in which case it stands unless the run
    /// rejects.
    fn mismatch(
        &mut self,
        fact: &AtomKey,
        definition: &Expression,
        value: bool,
    ) -> std::result::Result<(), ExecutionError> {
        if self.tainted.is_empty()
            || partial(
                definition,
                &self.values,
                Some(&self.tainted),
                &mut self.work,
            )?
            .is_some_and(|v| v != value)
        {
            return Err(ExecutionError::DefinitionMismatch(fact.clone()));
        }
        self.held.get_or_insert_with(|| fact.clone());
        Ok(())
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
/// A rule step's value as a run consumes it: `And` and `Or` stop at the
/// first operand, in order, that decides them, and an `If` reads only its
/// chosen branch. The inputs read are pushed to `consumed`, once each.
fn consume<'e>(
    e: &'e Expression,
    values: &BTreeMap<AtomKey, bool>,
    inputs: &BTreeSet<AtomKey>,
    work: &mut crate::run::Work,
    consumed: &mut Vec<&'e AtomKey>,
) -> std::result::Result<bool, ExecutionError> {
    struct Run<'a, 'e> {
        e: &'e Expression,
        values: &'a BTreeMap<AtomKey, bool>,
        inputs: &'a BTreeSet<AtomKey>,
        work: &'a mut crate::run::Work,
        consumed: &'a mut Vec<&'e AtomKey>,
        seen_inputs: BTreeSet<&'e AtomKey>,
        known: Vec<Option<bool>>,
    }
    impl<'e> Run<'_, 'e> {
        fn read(&mut self, k: &'e AtomKey) -> std::result::Result<bool, ExecutionError> {
            let v = crate::run::read(self.values, None, k)?;
            if self.inputs.contains(k) && self.seen_inputs.insert(k) {
                self.consumed.push(k);
            }
            Ok(v)
        }
        fn node(&mut self, i: usize, parent: usize) -> std::result::Result<bool, ExecutionError> {
            if i >= parent {
                return Err(ExecutionError::InvalidPlan);
            }
            self.work.tick()?;
            if let Some(v) = self.known[i] {
                return Ok(v);
            }
            let e = self.e;
            let v = match &e.nodes[i] {
                Term::Constant(v) => *v,
                Term::Read(k) => self.read(k)?,
                Term::Not(c) => !self.node(*c, i)?,
                Term::And(xs) => {
                    let mut all = true;
                    for c in xs {
                        if !self.node(*c, i)? {
                            all = false;
                            break;
                        }
                    }
                    all
                }
                Term::Or(xs) => {
                    let mut any = false;
                    for c in xs {
                        if self.node(*c, i)? {
                            any = true;
                            break;
                        }
                    }
                    any
                }
                Term::If {
                    atom,
                    when_true,
                    when_false,
                } => {
                    let arm = if self.read(atom)? {
                        when_true
                    } else {
                        when_false
                    };
                    self.node(*arm, i)?
                }
            };
            self.known[i] = Some(v);
            Ok(v)
        }
    }
    let n = e.nodes.len();
    if e.root >= n {
        return Err(ExecutionError::InvalidPlan);
    }
    let mut run = Run {
        e,
        values,
        inputs,
        work,
        consumed,
        seen_inputs: BTreeSet::new(),
        known: vec![None; n],
    };
    run.node(e.root, n)
}
/// Three-valued evaluation: `None` where an unset fact decides the value.
fn partial(
    e: &Expression,
    values: &BTreeMap<AtomKey, bool>,
    hidden: Option<&BTreeSet<AtomKey>>,
    work: &mut crate::run::Work,
) -> std::result::Result<Option<bool>, ExecutionError> {
    let read = |k: &AtomKey| {
        if hidden.is_some_and(|keys| keys.contains(k)) {
            None
        } else {
            values.get(k).copied()
        }
    };
    let mut v: Vec<Option<bool>> = Vec::with_capacity(e.nodes.len());
    for (i, t) in e.nodes.iter().enumerate() {
        work.tick()?;
        let child = |c: &usize| (*c < i).then(|| v[*c]).ok_or(ExecutionError::InvalidPlan);
        let x = match t {
            Term::Constant(b) => Some(*b),
            Term::Read(k) => read(k),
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
            } => match read(atom) {
                Some(true) => child(when_true)?,
                Some(false) => child(when_false)?,
                None => None,
            },
        };
        v.push(x);
    }
    v.get(e.root).copied().ok_or(ExecutionError::InvalidPlan)
}
