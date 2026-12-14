use super::*;

/// Scheduling policy is separate from the plan's dependency partial order.
#[derive(Debug, Clone, Copy)]
pub enum Order {
    Semantic,
    ReverseSemantic,
    OutputPriority,
}
#[derive(Debug, PartialEq, Eq)]
pub enum ExecutionError {
    MissingInput(AtomKey),
    ProducedInputAtEntry(AtomKey),
    /// A read of a value no writer published (its only writer was skipped).
    AbsentValue(AtomKey),
    /// A task ran without a value for an argument: its mandatory-input
    /// obligation does not hold for this input.
    AbsentArgument(denotate_ir::QualifiedKey, AtomKey),
    TaskCallbackRequired,
    TaskFailed(denotate_ir::QualifiedKey, String),
    InvalidTaskResults(denotate_ir::QualifiedKey),
    WorkLimit,
    InvalidPlan,
    InfeasiblePath,
    /// A value proved at planning contradicts its definition on the run's
    /// values: an internal planner error.
    DefinitionMismatch(AtomKey),
    /// A proof step settled a precedence fact, or a value that only
    /// computation after a wait may give: an internal planner error.
    WaitSkipped(AtomKey),
}
#[derive(Debug)]
pub struct Execution {
    pub outputs: BTreeMap<AtomKey, bool>,
    pub trace: Vec<AtomKey>,
    pub branches: Vec<(AtomKey, bool)>,
    pub tasks: Vec<TaskEvent>,
}
pub(crate) struct Work {
    pub(crate) left: usize,
}
impl Work {
    pub(crate) fn tick(&mut self) -> Result<(), ExecutionError> {
        self.left = self.left.checked_sub(1).ok_or(ExecutionError::WorkLimit)?;
        Ok(())
    }
}
impl Plan {
    /// Execute a complete input snapshot already validated against this plan's
    /// verification assumptions and input-domain/cardinality contracts. This is
    /// a low-level interpreter, NOT an input admission or run-and-log API.
    /// Every referenced input needs an explicit Boolean value; missing != absent.
    pub fn execute_permitted(
        &self,
        inputs: &BTreeMap<AtomKey, bool>,
        order: Order,
        max_work: usize,
    ) -> Result<Execution, ExecutionError> {
        if !self.produced_inputs.is_empty() {
            return Err(ExecutionError::TaskCallbackRequired);
        }
        self.execute_with_tasks(inputs, order, max_work, &mut |_| unreachable!())
    }
    /// Execute with pure callbacks. The completed observation (entry inputs plus
    /// task results, false for skipped calls) must satisfy W. No runtime contract
    /// validation or permission policy is implemented here.
    pub fn execute_with_tasks(
        &self,
        inputs: &BTreeMap<AtomKey, bool>,
        order: Order,
        max_work: usize,
        callback: &mut dyn FnMut(&Invocation) -> Result<BTreeMap<AtomKey, bool>, String>,
    ) -> Result<Execution, ExecutionError> {
        let mut work = Work { left: max_work };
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
        execute_region(
            &self.nodes,
            &self.outputs,
            &mut values,
            order,
            &mut work,
            &mut trace,
            &mut branches,
            callback,
            &mut tasks,
            &mut executed,
            None,
        )?;
        let outputs = self
            .outputs
            .keys()
            .map(|k| {
                Ok((
                    k.clone(),
                    *values.get(k).ok_or(ExecutionError::InvalidPlan)?,
                ))
            })
            .collect::<Result<_, _>>()?;
        Ok(Execution {
            outputs,
            trace,
            branches,
            tasks,
        })
    }
}

/// A published value; a skipped writer's result is absent, not false.
pub(crate) fn read(
    values: &BTreeMap<AtomKey, bool>,
    absent: Option<&BTreeSet<AtomKey>>,
    k: &AtomKey,
) -> Result<bool, ExecutionError> {
    match values.get(k) {
        Some(v) => Ok(*v),
        None if absent.is_some_and(|a| a.contains(k)) => {
            Err(ExecutionError::AbsentValue(k.clone()))
        }
        None => Err(ExecutionError::InvalidPlan),
    }
}

/// Evaluate only what the root needs: an `If` reads its atom and then only the
/// chosen branch, so a branch guarded by a writer's guard never reads the
/// writer's result when the guard is false.
pub(crate) fn evaluate(
    expr: &Expression,
    values: &BTreeMap<AtomKey, bool>,
    absent: Option<&BTreeSet<AtomKey>>,
    work: &mut Work,
) -> Result<bool, ExecutionError> {
    let n = expr.nodes.len();
    if expr.root >= n {
        return Err(ExecutionError::InvalidPlan);
    }
    // Children precede their parents: mark the needed nodes from the root down.
    let mut live = vec![false; n];
    live[expr.root] = true;
    for i in (0..n).rev() {
        if !live[i] {
            continue;
        }
        work.tick()?;
        let mut mark = |c: usize| {
            if c >= i {
                return Err(ExecutionError::InvalidPlan);
            }
            live[c] = true;
            Ok(())
        };
        match &expr.nodes[i] {
            Term::Constant(_) | Term::Read(_) => {}
            Term::Not(c) => mark(*c)?,
            Term::And(xs) | Term::Or(xs) => {
                for c in xs {
                    work.tick()?;
                    mark(*c)?;
                }
            }
            Term::If {
                atom,
                when_true,
                when_false,
            } => mark(if read(values, absent, atom)? {
                *when_true
            } else {
                *when_false
            })?,
        }
    }
    let mut computed = vec![false; n];
    for (i, node) in expr.nodes.iter().enumerate() {
        if !live[i] {
            continue;
        }
        work.tick()?;
        computed[i] = match node {
            Term::Constant(v) => *v,
            Term::Read(k) => read(values, absent, k)?,
            Term::Not(c) => !computed[*c],
            Term::And(xs) => xs.iter().all(|c| computed[*c]),
            Term::Or(xs) => xs.iter().any(|c| computed[*c]),
            Term::If {
                atom,
                when_true,
                when_false,
            } => {
                computed[if read(values, absent, atom)? {
                    *when_true
                } else {
                    *when_false
                }]
            }
        };
    }
    Ok(computed[expr.root])
}

fn priorities(
    nodes: &BTreeMap<AtomKey, Node>,
    outputs: &BTreeMap<AtomKey, u32>,
    work: &mut Work,
) -> Result<BTreeMap<AtomKey, u32>, ExecutionError> {
    let providers: BTreeMap<_, _> = nodes
        .iter()
        .flat_map(|(id, n)| n.outputs().into_iter().map(move |k| (k, id.clone())))
        .collect();
    let mut result = BTreeMap::new();
    let mut pending: Vec<_> = outputs.iter().map(|(k, p)| (k.clone(), *p)).collect();
    while let Some((k, p)) = pending.pop() {
        work.tick()?;
        if let Some(id) = providers.get(&k) {
            if result.get(id).is_none_or(|old| p < *old) {
                result.insert(id.clone(), p);
                pending.extend(nodes[id].inputs.iter().cloned().map(|k| (k, p)));
            }
        }
    }
    Ok(result)
}

pub(crate) fn execute_region(
    nodes: &BTreeMap<AtomKey, Node>,
    outputs: &BTreeMap<AtomKey, u32>,
    values: &mut BTreeMap<AtomKey, bool>,
    order: Order,
    work: &mut Work,
    trace: &mut Vec<AtomKey>,
    branches: &mut Vec<(AtomKey, bool)>,
    callback: &mut dyn FnMut(&Invocation) -> Result<BTreeMap<AtomKey, bool>, String>,
    tasks: &mut Vec<TaskEvent>,
    executed: &mut BTreeSet<denotate_ir::QualifiedKey>,
    // Completion plans: a skipped call writes nothing and its results join
    // this set (settled, absent). Stable plans (None) publish false instead.
    mut absent: Option<&mut BTreeSet<AtomKey>>,
) -> Result<(), ExecutionError> {
    let mut remaining: BTreeMap<_, _> = nodes.iter().collect();
    let priorities = priorities(nodes, outputs, work)?;

    while !remaining.is_empty() {
        let mut ready = Vec::new();
        for (id, n) in &remaining {
            work.tick()?;
            let mut available = true;
            for k in &n.inputs {
                work.tick()?;
                available &=
                    values.contains_key(k) || absent.as_deref().is_some_and(|a| a.contains(k));
            }
            if available {
                ready.push((*id).clone());
            }
        }
        match order {
            Order::Semantic => {}
            Order::ReverseSemantic => ready.reverse(),
            Order::OutputPriority => ready
                .sort_by_key(|id| (priorities.get(id).copied().unwrap_or(u32::MAX), id.clone())),
        }
        let id = ready
            .into_iter()
            .next()
            .ok_or(ExecutionError::InvalidPlan)?;
        let node = remaining.remove(&id).unwrap();
        match &node.operation {
            Operation::Call { call, inactive } => {
                work.tick()?;
                if !executed.insert(call.task.clone()) {
                    return Err(ExecutionError::InvalidPlan);
                }
                let active = !inactive
                    && match &call.when {
                        None => true,
                        Some(k) => read(values, absent.as_deref(), k)?,
                    };
                let result = if active {
                    let arguments = call
                        .arguments
                        .iter()
                        .map(|k| {
                            work.tick()?;
                            let v = match read(values, absent.as_deref(), k) {
                                Err(ExecutionError::AbsentValue(k)) => {
                                    Err(ExecutionError::AbsentArgument(call.task.clone(), k))
                                }
                                v => v,
                            }?;
                            Ok((k.clone(), v))
                        })
                        .collect::<Result<_, ExecutionError>>()?;
                    for _ in &call.results {
                        work.tick()?;
                    }
                    callback(&Invocation {
                        task: call.task.clone(),
                        arguments,
                        results: call.results.clone(),
                    })
                    .map_err(|e| ExecutionError::TaskFailed(call.task.clone(), e))?
                } else if let Some(absent) = absent.as_deref_mut() {
                    for k in &call.results {
                        work.tick()?;
                        absent.insert(k.clone());
                    }
                    BTreeMap::new()
                } else {
                    call.results.iter().map(|k| (k.clone(), false)).collect()
                };
                for _ in &result {
                    work.tick()?;
                }
                if active
                    && (result.len() != call.results.len()
                        || result.keys().any(|k| !call.results.contains(k)))
                {
                    return Err(ExecutionError::InvalidTaskResults(call.task.clone()));
                }
                values.extend(result.iter().map(|(k, v)| (k.clone(), *v)));
                tasks.push(TaskEvent {
                    task: call.task.clone(),
                    invoked: active,
                    results: result,
                });
            }
            Operation::Compute { output, expression } => {
                let value = evaluate(expression, values, absent.as_deref(), work)?;
                values.insert(output.clone(), value);
            }
            Operation::Split {
                on,
                outputs: joined,
                when_true,
                when_false,
            } => {
                let choice = read(values, absent.as_deref(), on)?;
                branches.push((on.clone(), choice));
                let arm = if choice { when_true } else { when_false };
                let arm = arm.as_ref().ok_or(ExecutionError::InfeasiblePath)?;
                let mut local = BTreeMap::new();
                for (k, v) in values.iter() {
                    work.tick()?;
                    local.insert(k.clone(), *v);
                }
                let targets = joined
                    .iter()
                    .map(|k| (k.clone(), priorities.get(&id).copied().unwrap_or(u32::MAX)))
                    .collect();
                execute_region(
                    &arm.nodes,
                    &targets,
                    &mut local,
                    order,
                    work,
                    trace,
                    branches,
                    callback,
                    tasks,
                    executed,
                    absent.as_deref_mut(),
                )?;
                for k in joined {
                    work.tick()?;
                    values.insert(k.clone(), *local.get(k).ok_or(ExecutionError::InvalidPlan)?);
                }
            }
            Operation::Fixpoint { outputs, rules } => {
                for k in outputs {
                    work.tick()?;
                    values.insert(k.clone(), false);
                }
                loop {
                    let mut changed = false;
                    for r in rules {
                        work.tick()?;
                        let mut holds = true;
                        for (k, positive) in &r.body {
                            work.tick()?;
                            holds &= read(values, absent.as_deref(), k)? == *positive;
                        }
                        if holds && !values[&r.head] {
                            values.insert(r.head.clone(), true);
                            changed = true;
                        }
                    }
                    if !changed {
                        break;
                    }
                }
            }
        }
        trace.push(id);
    }

    Ok(())
}
