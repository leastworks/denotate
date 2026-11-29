use super::*;
use crate::{ExecutionError, Order};

#[derive(Debug, PartialEq, Eq)]
pub enum Outcome {
    Accepted { outputs: BTreeMap<AtomKey, bool> },
    Rejected,
}
#[derive(Debug)]
pub struct Execution {
    pub outcome: Outcome,
    /// Actual computations only. Rejected runs never enter the accepted region.
    pub trace: Vec<AtomKey>,
    /// Splits taken, in order: the input and its actual value.
    pub branches: Vec<(AtomKey, bool)>,
    /// Calls made, in order, with the results each published.
    pub tasks: Vec<crate::TaskEvent>,
}
impl Plan {
    /// Caller certifies W for the full observation. No runtime solver or contract
    /// validator is invoked. Message inputs are entry-available; missing != false.
    /// A plan declaring task results needs `execute_with_tasks`.
    pub fn execute_permitted(
        &self,
        inputs: &BTreeMap<AtomKey, bool>,
        order: Order,
        max_work: usize,
    ) -> std::result::Result<Execution, ExecutionError> {
        if !self.produced_inputs.is_empty() {
            return Err(ExecutionError::TaskCallbackRequired);
        }
        self.execute_with_tasks(inputs, order, max_work, &mut |_| {
            Err("this plan calls no task".into())
        })
    }
    /// As `execute_permitted`, calling pure deterministic callbacks for the
    /// plan's tasks. Only entry inputs are supplied; a task result at entry is
    /// an error. A call runs once its arguments are computed, at most once per
    /// path, and publishes all its results together. A task the path skips, or
    /// whose runtime guard is false, writes nothing: its results stay unset,
    /// and reading one is `AbsentValue` (`AbsentArgument` for a call's
    /// argument). The entry inputs with the returned results must extend to an
    /// observation satisfying W.
    pub fn execute_with_tasks(
        &self,
        inputs: &BTreeMap<AtomKey, bool>,
        order: Order,
        max_work: usize,
        callback: &mut dyn FnMut(
            &crate::Invocation,
        ) -> std::result::Result<BTreeMap<AtomKey, bool>, String>,
    ) -> std::result::Result<Execution, ExecutionError> {
        let mut work = crate::run::Work { left: max_work };
        for k in &self.produced_inputs {
            work.tick()?;
            if inputs.contains_key(k) {
                return Err(ExecutionError::ProducedInputAtEntry(k.clone()));
            }
        }
        let mut values = BTreeMap::new();
        for k in &self.inputs {
            work.tick()?;
            values.insert(
                k.clone(),
                *inputs
                    .get(k)
                    .ok_or_else(|| ExecutionError::MissingInput(k.clone()))?,
            );
        }
        let mut trace = Vec::new();
        let mut branches = Vec::new();
        let mut tasks = Vec::new();
        let mut executed = BTreeSet::new();
        // Results of skipped calls: settled, never written.
        let mut absent = BTreeSet::new();
        let mut run = |nodes: &BTreeMap<AtomKey, Node>,
                       values: &mut BTreeMap<AtomKey, bool>,
                       absent: &mut BTreeSet<AtomKey>,
                       work: &mut crate::run::Work,
                       trace: &mut Vec<AtomKey>,
                       branches: &mut Vec<(AtomKey, bool)>| {
            crate::run::execute_region(
                nodes,
                &self.outputs,
                values,
                order,
                work,
                trace,
                branches,
                callback,
                &mut tasks,
                &mut executed,
                Some(absent),
            )
        };
        let mut region = &self.root;
        let accepted = loop {
            run(
                &region.nodes,
                &mut values,
                &mut absent,
                &mut work,
                &mut trace,
                &mut branches,
            )?;
            match &region.next {
                Next::Split {
                    on,
                    then,
                    otherwise,
                } => {
                    work.tick()?;
                    let value = crate::run::read(&values, Some(&absent), on)?;
                    branches.push((on.clone(), value));
                    region = if value { then } else { otherwise };
                }
                Next::Leaf {
                    checks,
                    terminal,
                    accepted,
                } => {
                    let mut accept = true;
                    for c in checks {
                        if crate::run::evaluate(&c.definition, &values, Some(&absent), &mut work)?
                            != c.value
                        {
                            accept = false;
                            break;
                        }
                    }
                    work.tick()?;
                    accept &= match terminal {
                        Terminal::Accept => true,
                        Terminal::Reject => false,
                        Terminal::Test(h) => crate::run::read(&values, Some(&absent), h)?,
                    };
                    if !accept {
                        return Ok(Execution {
                            outcome: Outcome::Rejected,
                            trace,
                            branches,
                            tasks,
                        });
                    }
                    break accepted.as_deref().ok_or(ExecutionError::InvalidPlan)?;
                }
            }
        };
        let mut part = accepted;
        loop {
            run(
                &part.nodes,
                &mut values,
                &mut absent,
                &mut work,
                &mut trace,
                &mut branches,
            )?;
            match &part.next {
                AcceptedNext::Return => break,
                // An accepted message on an arm proved unreachable: W was violated.
                AcceptedNext::Unreachable => return Err(ExecutionError::InvalidPlan),
                AcceptedNext::Split {
                    on,
                    then,
                    otherwise,
                } => {
                    work.tick()?;
                    let value = crate::run::read(&values, Some(&absent), on)?;
                    branches.push((on.clone(), value));
                    part = if value { then } else { otherwise };
                }
            }
        }
        let mut outputs = BTreeMap::new();
        for k in self.outputs.keys() {
            work.tick()?;
            outputs.insert(
                k.clone(),
                *values.get(k).ok_or(ExecutionError::InvalidPlan)?,
            );
        }
        Ok(Execution {
            outcome: Outcome::Accepted { outputs },
            trace,
            branches,
            tasks,
        })
    }
}
