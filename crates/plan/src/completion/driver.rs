//! The path driver. On each runtime path (input pins): sequence ready
//! expressions, substitute constants the checker proves on the path (under H for
//! classification and processing, keeping a runtime check where a definition is
//! not implied), split on an input when stuck, and end in a terminal.
//!
//! Atoms are dense indices assigned in key order, so iteration order and ties
//! match key order; path state is a pin array and bitsets. Keys appear only in
//! emitted nodes, checks and problems.
use super::*;
use crate::RuleKey;
use denotate_check::Inconclusive;
use q::PathStep;

type Step<T> = Result<std::result::Result<T, Problem>>;
/// An atom index.
type A = usize;

#[derive(Debug, Clone)]
struct Bits(Vec<u64>);
impl Bits {
    fn new(n: usize) -> Self {
        Self(vec![0; n.div_ceil(64)])
    }
    fn get(&self, a: A) -> bool {
        self.0[a / 64] & (1 << (a % 64)) != 0
    }
    fn set(&mut self, a: A) {
        self.0[a / 64] |= 1 << (a % 64);
    }
    fn count(&self) -> usize {
        self.0.iter().map(|w| w.count_ones() as usize).sum()
    }
}
#[derive(Debug, Clone)]
struct IRule {
    body: Vec<(A, bool)>,
    source: usize,
}
/// Index-level expression; keyed on emission.
#[derive(Debug, Clone)]
enum ITerm {
    Constant(bool),
    Read(A),
    Not(usize),
    And(Vec<usize>),
    Or(Vec<usize>),
    If {
        atom: A,
        then: usize,
        otherwise: usize,
    },
}
#[derive(Debug, Clone)]
struct IExpr {
    nodes: Vec<ITerm>,
    root: usize,
}
impl IExpr {
    fn constant(v: bool) -> Self {
        Self {
            nodes: vec![ITerm::Constant(v)],
            root: 0,
        }
    }
    fn reads(&self) -> impl Iterator<Item = A> + '_ {
        self.nodes.iter().filter_map(|n| match n {
            ITerm::Read(a) | ITerm::If { atom: a, .. } => Some(*a),
            _ => None,
        })
    }
}
/// An emitted computation: its expression and the rules it cites, or the call
/// of a task (keyed by its smallest result) with its runtime guard, if the path
/// has not decided it, and the representatives of the writers it waits for.
#[derive(Debug, Clone)]
struct Emitted {
    expression: IExpr,
    sources: Vec<usize>,
    call: Option<(usize, Option<A>, Vec<A>)>,
    /// Recorded facts this node runs after (`FactOrder`), besides its reads.
    after: Vec<A>,
}
/// A task descriptor as the planner hands it over, in key terms.
pub(super) struct TaskIn {
    pub key: denotate_ir::QualifiedKey,
    pub when: Option<AtomKey>,
    pub arguments: Vec<AtomKey>,
    pub results: Vec<AtomKey>,
    pub sources: Vec<RuleKey>,
    /// Indices in the reached task list of writers this call waits for.
    pub waits: Vec<usize>,
}
/// A task in driver terms. Its results are inputs of the relational model that
/// become available only through its call.
struct DTask {
    key: denotate_ir::QualifiedKey,
    when: Option<A>,
    arguments: Vec<A>,
    results: Vec<A>,
    sources: Vec<usize>,
    /// Writers (task indices) whose resolution this call waits for.
    waits: Vec<usize>,
}
type Out = BTreeMap<A, Emitted>;
/// One alternative of an expression (`Driver::conjunction`).
enum Conjunction {
    Constant(bool),
    Node(usize),
}
/// A candidate walk (`Driver::walk`).
struct Walk {
    candidates: BTreeSet<A>,
    seen: BTreeSet<A>,
    direct: BTreeMap<A, BTreeSet<(A, usize)>>,
    up: BTreeMap<A, Vec<A>>,
}
/// The checker's answer to a path's ambiguity question (`Driver::ask`).
enum Asked {
    Pair(Problem),
    None,
    Inconclusive,
}
/// What a stuck path does next (`Driver::choose`).
enum Choice {
    Refuse(Problem),
    Split(A),
    None,
}
/// The order of the recorded facts on an accepted path (`Driver::fact_order`).
struct FactOrder {
    /// The recorded facts each fact's node runs after: those its rules reach
    /// through facts the path does not record, on rules it leaves live.
    preds: BTreeMap<A, Vec<A>>,
    /// An input deciding a cycle of waits between facts whose values the
    /// path already holds, with the cycle: only the order is open, so the
    /// path splits on it.
    split: Option<(A, Vec<A>)>,
    /// An input deciding a cycle of waits between facts whose values are
    /// still open, with the cycle: the value planning goes first (its
    /// ambiguity questions included), and this split only if that finds none.
    fallback: Option<(A, Vec<A>)>,
}
/// What one pass of processing reached (`Driver::accept_pass`).
enum Pass {
    /// The path's plan: it returns, is unreachable, or forks.
    Done(Accepted),
    /// A join's arm settled its goal, with these nodes.
    Reached(BTreeMap<AtomKey, Node>),
    /// A join was planned: the path continues from this state after these
    /// nodes, with the same oracle answer.
    Joined(BTreeMap<AtomKey, Node>, State, PathStep),
    /// No accepted message reaches a join's arm.
    Infeasible,
    /// A join's arm would need a full fork.
    Fork,
}
/// A join's arm (`Driver::arm_to`).
enum Arm {
    Feasible(BTreeMap<AtomKey, Node>),
    Infeasible,
    Fails,
}
/// Whether nodes call a task, in nested joins too.
fn calls(nodes: &BTreeMap<AtomKey, Node>) -> bool {
    nodes.values().any(|n| match &n.operation {
        Operation::Call { .. } => true,
        Operation::Split {
            when_true,
            when_false,
            ..
        } => [when_true, when_false]
            .into_iter()
            .flatten()
            .any(|r| calls(&r.nodes)),
        _ => false,
    })
}
/// How a cycle of waits among a path's facts is resolved.
enum Cycle {
    /// Its members wait on each other on every message of the path.
    Fixed,
    /// Open values decide which waits apply; split on this input.
    Input(A),
    /// Open values decide which waits apply, and no input is readable.
    Open,
}
/// A strongly connected component of the stuck atoms (`Driver::stuck_components`).
struct Component {
    /// In key order.
    members: Vec<A>,
    /// Several members, or one reading itself.
    cyclic: bool,
    /// Positions of the other components its members read (all earlier).
    deps: Vec<usize>,
}
/// The topological pass of one settle round: path-simplified rules, the
/// number of unavailable body atoms per atom, and the readers of each atom.
struct Queue {
    rules: BTreeMap<A, Vec<IRule>>,
    missing: BTreeMap<A, usize>,
    readers: BTreeMap<A, Vec<A>>,
}
impl Queue {
    /// `a` became available: readers with nothing else missing are ready.
    fn release(&mut self, a: A, ready: &mut Vec<A>) {
        for r in self.readers.get(&a).into_iter().flatten() {
            let n = self.missing.get_mut(r).unwrap();
            *n -= 1;
            if *n == 0 {
                ready.push(*r);
            }
        }
    }
}
#[derive(Debug, Clone)]
pub(super) struct State {
    /// The runtime path: split pins and their W group consequences.
    pins: Vec<Option<bool>>,
    /// Values of pure atoms that follow structurally from the pins (facts,
    /// satisfied or dead rules), folded like pins on this path but not sent to
    /// the checker except as witnesses (`runtime`). Only pins and pure atoms
    /// feed it, never substituted constants.
    known: Vec<Option<bool>>,
    /// Values sequencing folds besides pins and path-known ones: the path's
    /// substituted constants (both phases) and atoms it computed as constants.
    /// Never fed to `known` or purity (pure atoms are split candidates and
    /// derived pins, so their values must not rest on substituted constants).
    fixed: Vec<Option<bool>>,
    available: Bits,
    /// Tasks whose call this path emitted (by task index): the only evidence
    /// that a writer ran. Values known from W, H, pins or folding are not.
    called: Bits,
    /// Classification constants substituted on this path. At the leaf, exactly
    /// this set is either shown implied or checked at runtime; their bodies are
    /// sequenced so the checks can be evaluated.
    substituted: BTreeMap<A, bool>,
    /// Derived atoms whose every path-live rule reads inputs and such atoms:
    /// every interpretation shares their value, so the plan may split on them
    /// and the checker may pin them.
    pure: Bits,
    /// Plan splits on this path (group-propagated pins do not count).
    depth: usize,
    /// Number of path-known values recorded so far (only grows).
    folded: usize,
    /// Stuck components (by smallest atom) whose ambiguity question was
    /// already asked on this path or an ancestor: a pair in a sub-region is a
    /// pair in the region, so the answer stands.
    asked: BTreeSet<A>,
    /// The checker found no pair anywhere in this path's input region for the
    /// current phase: no component below can be ambiguous in it.
    unambiguous: bool,
    /// The loop size and the number of pins at the last cut-off loop probe on
    /// this path: probe again only once the loop has shrunk to half and the
    /// path has new pins (the question reads only the pins, so the same pins
    /// would cut off again; at most log2 probes per path).
    loop_cutoff: Option<(usize, usize)>,
    /// The path is past acceptance: its reading rules are those of the
    /// processing scope, not only C(H)'s (`read_gate`).
    accepting: bool,
}
/// What the planner hands the driver, in key terms.
pub(super) struct Inputs<'e, 'o, 'w> {
    pub engine: &'e q::Engine,
    pub atoms: BTreeMap<AtomKey, GroundAtom>,
    pub rules: BTreeMap<AtomKey, Vec<Rule>>,
    pub inputs: BTreeSet<AtomKey>,
    pub hypothesis: Option<AtomKey>,
    pub class_targets: BTreeSet<AtomKey>,
    pub class_scope: BTreeSet<AtomKey>,
    pub output_scope: BTreeSet<AtomKey>,
    pub outputs: BTreeSet<AtomKey>,
    pub output_atoms: BTreeSet<GroundAtom>,
    /// W's at-most-one / exactly-one input groups, propagated by `pin`.
    pub groups: Vec<(bool, Vec<AtomKey>)>,
    pub options: &'o Options,
    pub work: Work<'w>,
    /// Tasks whose results the sequenced atoms read.
    pub tasks: Vec<TaskIn>,
    /// Every declared task result, reached or not: none is an entry input.
    pub owned: BTreeSet<AtomKey>,
    pub call_dependencies: BTreeSet<AtomKey>,
    /// The derived atoms of the requested outputs' cone: each one the path
    /// settles gets a node, ordered after the facts its rules read.
    pub record: BTreeSet<AtomKey>,
}
pub(super) struct Driver<'e, 'o, 'w> {
    engine: &'e q::Engine,
    keys: Vec<AtomKey>,
    ground: Vec<Option<GroundAtom>>,
    of_ground: BTreeMap<GroundAtom, A>,
    rules: Vec<Vec<IRule>>,
    sources: Vec<RuleKey>,
    input: Vec<bool>,
    inputs: Vec<A>,
    hypothesis: Option<A>,
    class_targets: Vec<A>,
    class_scope: Vec<A>,
    output_scope: Vec<A>,
    outputs: Vec<A>,
    output_atoms: BTreeSet<GroundAtom>,
    groups: Vec<(bool, Vec<A>)>,
    /// The W groups each atom belongs to.
    group_of: Vec<Vec<usize>>,
    /// Heads of rules reading each atom.
    readers: Vec<Vec<A>>,
    /// The rules reading each atom, as (head, position in its rules), so
    /// `read_gate` visits no sibling rule.
    reading: Vec<Vec<(A, usize)>>,
    tasks: Vec<DTask>,
    /// A pre-acceptance call observes real arguments, including on messages
    /// that reject. Keep H-only substitutions out of their entire derivations
    /// (as far as a path can still reach them: `live_call_dependencies`).
    call_dependencies: Bits,
    /// The same atoms, in index order.
    call_cone: Vec<A>,
    /// The task producing each atom, if any.
    produced: Vec<Option<usize>>,
    /// Every declared task result, including those of tasks outside the
    /// sequenced atoms: never available at entry, readable only once published.
    owned: Bits,
    /// Task results the plan returns or tests at a terminal (outputs, H,
    /// classification targets): their calls are never left under an open
    /// guard, since the value must exist on every path that returns it.
    returned: Bits,
    /// The checker's base scopes: C(H), and the output cones with C(H).
    class_base: Bits,
    output_base: Bits,
    /// Atoms the plan's interface reads (outputs, H) or a call reads (task
    /// arguments): they keep a node even when constant. A guard the call tests
    /// at runtime is never constant on the path.
    interface: Bits,
    options: &'o Options,
    pub work: Work<'w>,
    pub nodes: usize,
    pub calls: usize,
    pub splits: usize,
    /// Problems on paths already explored; siblings continue (at most 16 recorded).
    pub problems: Vec<Problem>,
    pub omitted_problems: usize,
    /// Paths that ended without a problem.
    pub resolved: usize,
    /// Inside a local split's arms: no nested local split.
    in_local: bool,
    /// Inside a local split's arm: atoms the arm computes are combined by key,
    /// so constants keep their nodes there (and only there).
    in_arm: bool,
    /// A confirmed ambiguity ended the build: unexplored arms are skipped.
    pub stopped: bool,
    /// Constants substituted before acceptance, by classification leaf path
    /// (experimental report).
    pub assumed: Vec<(PathFacts, PathFacts)>,
    /// In a classification settle round: the tasks the decision needs on this
    /// path (`certain_calls`). Only they may be called before acceptance.
    certain: Option<BTreeSet<usize>>,
    /// Derived atoms of the requested outputs' cone, also in index order.
    record: Bits,
    record_list: Vec<A>,
    /// The recorded predecessors on the accepted path being sequenced
    /// (`FactOrder::preds`); empty elsewhere.
    order: BTreeMap<A, Vec<A>>,
}
impl<'e, 'o, 'w> Driver<'e, 'o, 'w> {
    pub(super) fn new(i: Inputs<'e, 'o, 'w>) -> Self {
        let mut keys: BTreeSet<AtomKey> = i.atoms.keys().cloned().collect();
        for rs in i.rules.values() {
            for r in rs {
                keys.insert(r.head.clone());
                keys.extend(r.body.iter().map(|(a, _)| a.clone()));
            }
        }
        for set in [
            &i.inputs,
            &i.class_targets,
            &i.class_scope,
            &i.output_scope,
            &i.outputs,
        ] {
            keys.extend(set.iter().cloned());
        }
        keys.extend(i.hypothesis.iter().cloned());
        for (_, members) in &i.groups {
            keys.extend(members.iter().cloned());
        }
        for t in &i.tasks {
            keys.extend(t.when.iter().chain(&t.arguments).chain(&t.results).cloned());
        }
        keys.extend(i.record.iter().cloned());
        let keys: Vec<AtomKey> = keys.into_iter().collect();
        let of_key: BTreeMap<&AtomKey, A> = keys.iter().enumerate().map(|(n, k)| (k, n)).collect();
        let ground: Vec<_> = keys.iter().map(|k| i.atoms.get(k).cloned()).collect();
        let of_ground = ground
            .iter()
            .enumerate()
            .filter_map(|(n, g)| g.clone().map(|g| (g, n)))
            .collect();
        let mut rules = vec![vec![]; keys.len()];
        let mut sources = vec![];
        for (head, rs) in &i.rules {
            for r in rs {
                sources.push(r.source.clone());
                rules[of_key[head]].push(IRule {
                    body: r.body.iter().map(|(a, p)| (of_key[a], *p)).collect(),
                    source: sources.len() - 1,
                });
            }
        }
        let mut produced = vec![None; keys.len()];
        let tasks: Vec<DTask> = i
            .tasks
            .iter()
            .enumerate()
            .map(|(n, t)| {
                for r in &t.results {
                    produced[of_key[r]] = Some(n);
                }
                DTask {
                    key: t.key.clone(),
                    when: t.when.as_ref().map(|k| of_key[k]),
                    arguments: t.arguments.iter().map(|k| of_key[k]).collect(),
                    results: t.results.iter().map(|k| of_key[k]).collect(),
                    waits: t.waits.clone(),
                    sources: t
                        .sources
                        .iter()
                        .map(|k| {
                            sources.push(k.clone());
                            sources.len() - 1
                        })
                        .collect(),
                }
            })
            .collect();
        let index = |ks: &BTreeSet<AtomKey>| ks.iter().map(|k| of_key[k]).collect::<Vec<_>>();
        let mut input = vec![false; keys.len()];
        for k in &i.inputs {
            input[of_key[k]] = true;
        }
        let mut readers = vec![BTreeSet::new(); keys.len()];
        let mut reading = vec![BTreeSet::new(); keys.len()];
        for (head, rs) in &i.rules {
            for (n, r) in rs.iter().enumerate() {
                for (a, _) in &r.body {
                    readers[of_key[a]].insert(of_key[head]);
                    reading[of_key[a]].insert((of_key[head], n));
                }
            }
        }
        let groups: Vec<(bool, Vec<A>)> = i
            .groups
            .iter()
            .map(|(exact, ms)| (*exact, ms.iter().map(|m| of_key[m]).collect()))
            .collect();
        let mut group_of = vec![vec![]; keys.len()];
        for (g, (_, ms)) in groups.iter().enumerate() {
            for m in ms {
                group_of[*m].push(g);
            }
        }
        let bits = |ks: &BTreeSet<AtomKey>| {
            let mut b = Bits::new(keys.len());
            for k in ks {
                b.set(of_key[k]);
            }
            b
        };
        let mut owned = Bits::new(keys.len());
        for k in &i.owned {
            if let Some(&a) = of_key.get(k) {
                owned.set(a);
            }
        }
        let mut returned = bits(&i.outputs);
        for k in i.class_targets.iter().chain(&i.hypothesis) {
            returned.set(of_key[k]);
        }
        let class_base = bits(&i.class_scope);
        let output_base = bits(&i.output_scope);
        let mut interface = bits(&i.outputs);
        if let Some(h) = &i.hypothesis {
            interface.set(of_key[h]);
        }
        for t in &tasks {
            for &b in &t.arguments {
                interface.set(b);
            }
        }
        // A recorded fact keeps its node even when constant.
        let record = bits(&i.record);
        for k in &i.record {
            interface.set(of_key[k]);
        }
        Self {
            engine: i.engine,
            ground,
            of_ground,
            rules,
            sources,
            input,
            inputs: index(&i.inputs),
            hypothesis: i.hypothesis.as_ref().map(|h| of_key[h]),
            class_targets: index(&i.class_targets),
            class_scope: index(&i.class_scope),
            output_scope: index(&i.output_scope),
            outputs: index(&i.outputs),
            output_atoms: i.output_atoms,
            groups,
            group_of,
            readers: readers
                .into_iter()
                .map(|r| r.into_iter().collect())
                .collect(),
            reading: reading
                .into_iter()
                .map(|r| r.into_iter().collect())
                .collect(),
            tasks,
            call_dependencies: bits(&i.call_dependencies),
            call_cone: i.call_dependencies.iter().map(|k| of_key[k]).collect(),
            produced,
            owned,
            returned,
            class_base,
            output_base,
            interface,
            options: i.options,
            work: i.work,
            nodes: 0,
            calls: 0,
            splits: 0,
            problems: vec![],
            omitted_problems: 0,
            resolved: 0,
            in_local: false,
            in_arm: false,
            stopped: false,
            assumed: vec![],
            certain: None,
            record_list: index(&i.record),
            record,
            order: BTreeMap::new(),
            keys,
        }
    }
    pub(super) fn entry(&self) -> State {
        let n = self.keys.len();
        let mut available = Bits::new(n);
        for a in &self.inputs {
            // A task result is published by its call, never at entry.
            if self.produced[*a].is_none() && !self.owned.get(*a) {
                available.set(*a);
            }
        }
        State {
            pins: vec![None; n],
            known: vec![None; n],
            fixed: vec![None; n],
            available,
            called: Bits::new(self.tasks.len()),
            substituted: BTreeMap::new(),
            pure: Bits::new(n),
            depth: 0,
            folded: 0,
            asked: BTreeSet::new(),
            unambiguous: false,
            loop_cutoff: None,
            accepting: false,
        }
    }
    pub(super) fn calls_made(&self) -> usize {
        self.calls
    }
    fn key(&self, a: A) -> AtomKey {
        self.keys[a].clone()
    }
    fn path(&self, s: &State) -> PathFacts {
        s.pins
            .iter()
            .enumerate()
            .filter_map(|(a, v)| v.map(|v| (self.key(a), v)))
            .collect()
    }
    /// A pinned or path-known value.
    fn value(s: &State, a: A) -> Option<bool> {
        s.pins[a].or(s.known[a])
    }
    /// A value sequencing folds: pinned, path-known or fixed on the path.
    fn settled(s: &State, a: A) -> Option<bool> {
        Self::value(s, a).or(s.fixed[a])
    }
    /// The runtime path for a checker question with base scope `base`, plus
    /// witnesses: the checker extends derived pins outside the base through
    /// rules the path pins do not falsify, so a rule dead here only through a
    /// path-known value gets that value as a derived pin (a pure atom, so
    /// allowed), recursively for the witness. Input-only paths get none.
    fn runtime(&mut self, s: &State, base: &Bits) -> Result<q::RuntimePath> {
        let mut path: q::RuntimePath = s
            .pins
            .iter()
            .enumerate()
            .filter_map(|(a, v)| Some((self.ground[a].clone()?, (*v)?)))
            .collect();
        let mut pending: Vec<A> = (0..s.pins.len())
            .filter(|a| s.pins[*a].is_some() && !self.input[*a])
            .collect();
        let mut witness = BTreeMap::new();
        let mut seen = BTreeSet::new();
        while let Some(x) = pending.pop() {
            self.work.tick(1)?;
            if base.get(x) || self.input[x] || !seen.insert(x) {
                continue;
            }
            self.work
                .tick(self.rules[x].iter().map(|r| r.body.len() + 1).sum())?;
            for r in &self.rules[x] {
                let pinned = |b: A| s.pins[b].or(witness.get(&b).copied());
                if r.body
                    .iter()
                    .any(|(b, p)| pinned(*b).is_some_and(|v| v != *p))
                {
                    continue;
                }
                if let Some(&(b, _)) = r
                    .body
                    .iter()
                    .find(|(b, p)| s.known[*b].is_some_and(|v| v != *p))
                {
                    witness.insert(b, s.known[b].unwrap());
                    pending.push(b);
                    continue;
                }
                pending.extend(r.body.iter().map(|(b, _)| *b));
            }
        }
        for (b, v) in witness {
            let g = self.ground[b].clone().ok_or(CheckError::Internal(
                "a path-known witness has no ground atom",
            ))?;
            path.insert(g, v);
        }
        Ok(path)
    }
    /// The checker's base scope for a question: C(H) for classification (and
    /// for the empty-output reachability question), else the output cones with
    /// C(H).
    fn base(&self, outputs: Option<&BTreeSet<GroundAtom>>) -> Bits {
        match outputs {
            Some(o) if !o.is_empty() => self.output_base.clone(),
            _ => self.class_base.clone(),
        }
    }
    fn oracle(
        &mut self,
        s: &State,
        outputs: Option<&BTreeSet<GroundAtom>>,
        hypothesis: bool,
    ) -> Result<PathStep> {
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
        let base = self.base(outputs);
        let path = self.runtime(s, &base)?;
        // Constants an ancestor proved (classification's, substituted on this
        // path) hold on its sub-region in both phases: not re-proved.
        let known: Vec<GroundAtom> = s
            .substituted
            .keys()
            .filter_map(|a| self.ground[*a].clone())
            .collect();
        self.engine
            .planning_path_step_skipping(&path, outputs, hypothesis, &known)
    }
    /// The rules of `a` for sequencing on this path: a rule with a literal its
    /// settled values (pins, path-known, fixed) falsify is dead, and literals
    /// they satisfy are dropped.
    fn simplified(&mut self, a: A, s: &State) -> Result<Vec<IRule>> {
        self.simplified_by(a, s, Self::settled)
    }
    /// The rules of `a` folded by pins and path-known values only: what purity
    /// and path-known values are judged on.
    fn simplified_pure(&mut self, a: A, s: &State) -> Result<Vec<IRule>> {
        self.simplified_by(a, s, Self::value)
    }
    fn simplified_by(
        &mut self,
        a: A,
        s: &State,
        value: fn(&State, A) -> Option<bool>,
    ) -> Result<Vec<IRule>> {
        if let Some(t) = self.produced[a] {
            return self.call_rule(t, s);
        }
        let mut out = vec![];
        for r in &self.rules[a] {
            self.work.tick(r.body.len() + 1)?;
            if r.body
                .iter()
                .any(|(b, p)| value(s, *b).is_some_and(|v| v != *p))
            {
                continue;
            }
            out.push(IRule {
                body: r
                    .body
                    .iter()
                    .filter(|(b, _)| value(s, *b).is_none())
                    .copied()
                    .collect(),
                source: r.source,
            });
        }
        Ok(out)
    }
    /// What a task result waits for, as one dependency rule for the sequencing
    /// graph (never an expression: only the call publishes the result): the
    /// guard until it is computed or settled true, and the arguments not yet
    /// computed. None when the guard is settled false: the task is skipped here
    /// and its results stay unset.
    fn call_rule(&mut self, t: usize, s: &State) -> Result<Vec<IRule>> {
        let task = &self.tasks[t];
        self.work
            .tick(task.arguments.len() + task.waits.len() + 1)?;
        let guard = task.when.map(|w| (w, Self::settled(s, w)));
        if guard.is_some_and(|(_, v)| v == Some(false)) {
            return Ok(vec![]);
        }
        let mut body: Vec<(A, bool)> = guard
            .filter(|(_, v)| v.is_none())
            .map(|(w, _)| (w, true))
            .into_iter()
            .chain(
                task.arguments
                    .iter()
                    .filter(|b| !s.available.get(**b))
                    .map(|b| (*b, true)),
            )
            .collect();
        // A call the path runs for certain needs its writers resolved: their
        // representatives join the dependencies (and so the demand). Under an
        // open guard the call may be skipped, so its waits create no demand
        // and only order it after writers needed anyway (`settle`).
        if guard.is_none_or(|(_, v)| v == Some(true)) {
            for &w in &task.waits {
                if !self.resolved(s, w) {
                    body.push((self.representative(w), true));
                }
            }
        }
        // Not a rule of the program: no source is ever cited for it.
        Ok(vec![IRule {
            body,
            source: usize::MAX,
        }])
    }
    /// Whether task `t` may run here: outside a local split's arm (a call is
    /// not an expression to combine), its guard computed and not settled false,
    /// every argument computed and not known skipped. Guard values settled on the path are runtime
    /// values: classification never substitutes an H-implied constant into a
    /// call's dependencies, and processing runs only on accepted messages.
    /// A task with a returned result (`returned`) needs its guard settled
    /// true: the path then splits on the guard rather than leave the value
    /// unset where the guard is false.
    fn callable(&self, t: usize, s: &State) -> bool {
        let task = &self.tasks[t];
        let returns = task.results.iter().any(|r| self.returned.get(*r));
        !self.in_arm
            && task.when.is_none_or(|w| match Self::settled(s, w) {
                Some(v) => v,
                None => self.present(s, w) && !returns,
            })
            && task
                .arguments
                .iter()
                .all(|b| s.available.get(*b) && !self.skipped(s, *b))
            && task.waits.iter().all(|&w| self.resolved(s, w))
    }
    /// The tasks the accept/reject decision needs on this path, from `roots`
    /// (the classification targets and checked bodies, which the plan must
    /// compute). From each root that no message of the path can settle without
    /// task results (`call_bound`), the tasks it justifies; a root that is a
    /// task result, its task. A needed task's guard is needed too. Its
    /// arguments and waits are needed only where the call runs for certain
    /// (guard settled true, or none): under an open guard the path decides the
    /// guard first, so a skipped call never has its argument writers run
    /// before a rejection. Derived guards and arguments are analysed like the
    /// roots, until no new prerequisite appears. A result read behind another
    /// undecided premise is needed only where that premise holds: the path
    /// splits on it before calling.
    fn certain_calls(&mut self, s: &State, roots: &[A]) -> Result<BTreeSet<usize>> {
        let mut roots: BTreeSet<A> = roots.iter().copied().collect();
        let mut certain = BTreeSet::new();
        loop {
            let justified = self.call_bound(s, &roots.iter().copied().collect::<Vec<_>>())?;
            let mut needed: Vec<usize> = vec![];
            for &a in &roots {
                self.work.tick(1)?;
                if s.available.get(a) {
                    continue;
                }
                if let Some(t) = self.produced[a] {
                    needed.push(t);
                } else if let Some(ts) = justified.get(&a) {
                    needed.extend(ts.iter().copied());
                }
            }
            let mut more = BTreeSet::new();
            for t in needed {
                if !certain.insert(t) {
                    continue;
                }
                let task = &self.tasks[t];
                more.extend(task.when);
                if task.when.is_none_or(|w| Self::settled(s, w) == Some(true)) {
                    more.extend(task.arguments.iter().copied());
                    let waits = task.waits.clone();
                    more.extend(waits.into_iter().map(|w| self.representative(w)));
                }
            }
            let before = roots.len();
            roots.extend(more);
            if roots.len() == before {
                return Ok(certain);
            }
        }
    }
    /// The derived atoms below `roots` that no message of this path can settle
    /// without reading a task result, each with the tasks it justifies: tasks
    /// the atom needs wherever it is needed (and the task applies).
    ///
    /// In each live rule every premise is a task result, a bound atom, or
    /// literally the guard of a task the rule reads. Any other premise (an entry
    /// input, a value computed on the path, a derived atom that can settle
    /// without a result, even one that implies a guard) may decide the rule
    /// first. A rule with an empty body, or no live rule, settles the atom
    /// without a call.
    ///
    /// A task is justified where nothing but its own guard could settle the
    /// atom without its call. A literal may kill its rule without a call (a
    /// guard, or a bound atom that can settle the falsifying way), and a rule
    /// may hold without a call (only such literals): each bound atom carries
    /// the guards under which it can be false or true without a call. A task
    /// read in a rule is justified when every other literal of the rule can
    /// kill it only through the task's own guard, and every other rule of the
    /// atom can hold only through it. A helper keeps this across rule
    /// boundaries and negation; independent guarded alternatives, each needing
    /// its own result, still justify their own tasks.
    ///
    /// A least fixpoint over a worklist, without recursion: a cycle is never
    /// bound.
    fn call_bound(&mut self, s: &State, roots: &[A]) -> Result<BTreeMap<A, BTreeSet<usize>>> {
        /// A bound atom's tasks and the guards under which it settles without
        /// a call (none: it cannot).
        struct Summary {
            tasks: BTreeSet<usize>,
            free_false: Option<BTreeSet<A>>,
            free_true: Option<BTreeSet<A>>,
        }
        fn join(a: &mut Option<BTreeSet<A>>, b: &Option<BTreeSet<A>>) {
            if let (Some(a), Some(b)) = (a.as_mut(), b) {
                a.extend(b.iter().copied());
            }
        }
        // The derived atoms below the roots, their path-simplified rules and
        // readers.
        let mut rules: BTreeMap<A, Vec<IRule>> = BTreeMap::new();
        let mut readers: BTreeMap<A, Vec<A>> = BTreeMap::new();
        let mut pending: Vec<A> = roots.to_vec();
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if self.produced[a].is_some()
                || self.input[a]
                || s.available.get(a)
                || rules.contains_key(&a)
            {
                continue;
            }
            let rs = self.simplified(a, s)?;
            for r in &rs {
                for &(b, _) in &r.body {
                    readers.entry(b).or_default().push(a);
                    pending.push(b);
                }
            }
            rules.insert(a, rs);
        }
        let mut summaries: BTreeMap<A, Summary> = BTreeMap::new();
        let mut queue: Vec<A> = rules.keys().copied().collect();
        let mut queued: BTreeSet<A> = queue.iter().copied().collect();
        while let Some(a) = queue.pop() {
            queued.remove(&a);
            if summaries.contains_key(&a) {
                continue;
            }
            let rs = &rules[&a];
            // Per rule, per literal: the tasks it carries, the guards under
            // which it kills the rule without a call, and those under which it
            // holds without one.
            struct Literal {
                tasks: BTreeSet<usize>,
                kill: Option<BTreeSet<A>>,
                hold: Option<BTreeSet<A>>,
            }
            let mut analysed: Vec<Vec<Literal>> = vec![];
            let mut ok = !rs.is_empty();
            for r in rs {
                self.work.tick(r.body.len() + 1)?;
                if r.body.is_empty() {
                    ok = false;
                    break;
                }
                let mut literals = vec![];
                let mut carried = BTreeSet::new();
                let mut rest = vec![];
                for &(b, p) in &r.body {
                    // A previously scheduled result can decide this rule
                    // before a later call. Its ordinary read still has to
                    // respect the producing call's guard.
                    if let Some(t) = self.produced[b].filter(|_| !s.available.get(b)) {
                        carried.insert(t);
                        literals.push(Literal {
                            tasks: BTreeSet::from([t]),
                            kill: None,
                            hold: None,
                        });
                    } else if let Some(m) = summaries.get(&b) {
                        carried.extend(m.tasks.iter().copied());
                        let (kill, hold) = if p {
                            (m.free_false.clone(), m.free_true.clone())
                        } else {
                            (m.free_true.clone(), m.free_false.clone())
                        };
                        literals.push(Literal {
                            tasks: m.tasks.clone(),
                            kill,
                            hold,
                        });
                    } else {
                        rest.push((b, p));
                        literals.push(Literal {
                            tasks: BTreeSet::new(),
                            kill: Some(BTreeSet::from([b])),
                            hold: Some(BTreeSet::from([b])),
                        });
                    }
                }
                // Other premises must be the guards of tasks the rule reads.
                if !rest
                    .iter()
                    .all(|&(b, p)| p && carried.iter().any(|&t| self.tasks[t].when == Some(b)))
                    || literals
                        .iter()
                        .all(|l| l.tasks.is_empty() && l.hold.is_some())
                {
                    ok = false;
                    break;
                }
                analysed.push(literals);
            }
            if !ok {
                continue;
            }
            let within = |set: &Option<BTreeSet<A>>, guard: Option<A>| {
                set.as_ref()
                    .is_none_or(|gs| gs.iter().all(|g| Some(*g) == guard))
            };
            // A rule is killed by any of its literals, holds only by all.
            let kill: Vec<Option<BTreeSet<A>>> = analysed
                .iter()
                .map(|ls| {
                    let killing: Vec<&BTreeSet<A>> =
                        ls.iter().filter_map(|l| l.kill.as_ref()).collect();
                    (!killing.is_empty()).then(|| killing.into_iter().flatten().copied().collect())
                })
                .collect();
            let hold: Vec<Option<BTreeSet<A>>> = analysed
                .iter()
                .map(|ls| {
                    let mut h = Some(BTreeSet::new());
                    for l in ls {
                        if l.hold.is_none() {
                            h = None;
                            break;
                        }
                        join(&mut h, &l.hold);
                    }
                    h
                })
                .collect();
            let mut tasks = BTreeSet::new();
            for (n, ls) in analysed.iter().enumerate() {
                for (i, l) in ls.iter().enumerate() {
                    for &t in &l.tasks {
                        let guard = self.tasks[t].when;
                        let siblings = ls
                            .iter()
                            .enumerate()
                            .all(|(j, o)| j == i || within(&o.kill, guard));
                        let others = hold
                            .iter()
                            .enumerate()
                            .all(|(m, h)| m == n || within(h, guard));
                        if siblings && others {
                            tasks.insert(t);
                        }
                    }
                }
            }
            // False without a call: every rule killed; true: some rule holds.
            let free_false = if kill.iter().all(Option::is_some) {
                let mut all = Some(BTreeSet::new());
                for k in &kill {
                    join(&mut all, k);
                }
                all
            } else {
                None
            };
            let mut free_true: Option<BTreeSet<A>> = None;
            for h in hold.iter().flatten() {
                free_true
                    .get_or_insert_with(BTreeSet::new)
                    .extend(h.iter().copied());
            }
            summaries.insert(
                a,
                Summary {
                    tasks,
                    free_false,
                    free_true,
                },
            );
            for &r in readers.get(&a).into_iter().flatten() {
                if rules.contains_key(&r) && !summaries.contains_key(&r) && queued.insert(r) {
                    queue.push(r);
                }
            }
        }
        Ok(summaries.into_iter().map(|(a, m)| (a, m.tasks)).collect())
    }
    /// Whether writer `w` has resolved on this path: its call was emitted here
    /// or in an ancestor region (it then returns or tests its guard false
    /// before any node that waits for it), or the path settled its guard
    /// false (skipped on every message of the path).
    fn resolved(&self, s: &State, w: usize) -> bool {
        s.called.get(w)
            || self.tasks[w]
                .when
                .is_some_and(|g| Self::settled(s, g) == Some(false))
    }
    /// The node a call is keyed by: its smallest result. Every result is
    /// owned by the task and resolves with the whole bundle.
    fn representative(&self, t: usize) -> A {
        *self.tasks[t]
            .results
            .iter()
            .min()
            .expect("a task has results")
    }
    /// A task result whose call this path decided skipped (its guard settled
    /// false): unset however the call was scheduled. A call never takes it as
    /// an argument: the value does not exist.
    fn skipped(&self, s: &State, a: A) -> bool {
        self.produced[a]
            .and_then(|t| self.tasks[t].when)
            .is_some_and(|w| Self::settled(s, w) == Some(false))
    }
    /// Whether `a` has a value on this path: computed, and if a task result,
    /// published by a call whose guard the path settled true.
    fn present(&self, s: &State, a: A) -> bool {
        s.available.get(a)
            && self.produced[a].is_none_or(|t| {
                self.tasks[t]
                    .when
                    .is_none_or(|w| Self::settled(s, w) == Some(true))
            })
    }
    /// The guard of a result's task that the path has not decided: its call
    /// runs only where the guard is true at runtime, and elsewhere writes
    /// nothing.
    fn open_guard(&self, s: &State, r: A) -> Option<A> {
        let w = self.tasks[self.produced[r]?].when?;
        Self::settled(s, w).is_none().then_some(w)
    }
    /// Emit task `t`'s call: all its results become available together, as
    /// published values where the path decided the guard true, otherwise under
    /// the guard (`open_guard`): readers then test the guard before reading.
    fn call(&mut self, s: &mut State, t: usize, out: &mut Out) -> Result<Vec<A>> {
        room(self.nodes, self.options.max_nodes, "nodes")?;
        self.nodes += 1;
        let results = self.tasks[t].results.clone();
        self.work.tick(results.len() + self.tasks[t].waits.len())?;
        let first = *results.iter().min().expect("a task has results");
        let when = self.tasks[t]
            .when
            .filter(|w| Self::settled(s, *w) != Some(true));
        // Writers called on this path are prerequisites of the call node; one
        // the path skipped has no node to wait for.
        let waits: Vec<A> = self.tasks[t]
            .waits
            .iter()
            .filter(|w| s.called.get(**w))
            .map(|w| self.representative(*w))
            .collect();
        s.called.set(t);
        out.insert(
            first,
            Emitted {
                expression: IExpr::constant(true),
                sources: self.tasks[t].sources.clone(),
                call: Some((t, when, waits)),
                after: vec![],
            },
        );
        for &r in &results {
            s.available.set(r);
        }
        Ok(results)
    }
    /// Record a pure atom's path-known value when its rules fold to a constant
    /// (one satisfied, or none live). True if it became known.
    fn fold(&mut self, s: &mut State, a: A) -> Result<bool> {
        if !s.pure.get(a) || Self::value(s, a).is_some() {
            return Ok(false);
        }
        let rs = self.simplified_pure(a, s)?;
        let v = if rs.is_empty() {
            Some(false)
        } else if rs.iter().any(|r| r.body.is_empty()) {
            Some(true)
        } else {
            None
        };
        s.known[a] = v;
        s.folded += usize::from(v.is_some());
        Ok(v.is_some())
    }
    /// Fold forward from changed atoms through their pure readers.
    fn propagate(&mut self, s: &mut State, mut changed: Vec<A>) -> Result<()> {
        while let Some(x) = changed.pop() {
            for i in 0..self.readers[x].len() {
                let r = self.readers[x][i];
                self.work.tick(1)?;
                if self.fold(s, r)? {
                    changed.push(r);
                }
            }
        }
        Ok(())
    }
    /// Whether `a` can hold only where `g` does: every rule of `a` live on the
    /// path has `g`, or a premise that requires it, as a positive premise
    /// (`depth` bounds the search; a cycle is not followed). Under completion
    /// `a` is the disjunction of its live bodies, so with `g` false it is false.
    fn requires(&mut self, s: &State, a: A, g: A, depth: usize) -> Result<bool> {
        if a == g {
            return Ok(true);
        }
        if depth == 0 || self.input[a] {
            return Ok(false);
        }
        let rules = self.simplified(a, s)?;
        if rules.is_empty() {
            return Ok(false);
        }
        for r in rules {
            let mut found = false;
            for &(b, p) in &r.body {
                self.work.tick(1)?;
                if p && b != a && self.requires(s, b, g, depth - 1)? {
                    found = true;
                    break;
                }
            }
            if !found {
                return Ok(false);
            }
        }
        Ok(true)
    }
    /// An expression over available values: true if a live rule is
    /// unconditional; none if any live rule reads an unavailable atom. In each
    /// alternative, a read of a task result whose guard the path has not
    /// decided is placed under an `If` on that guard; with the guard false the
    /// result is absent, and an alternative still reading it leaves the atom to
    /// a split. Alternatives are guarded separately, so independent guards add
    /// up rather than multiply.
    fn expression(&mut self, rs: &[IRule], s: &State) -> Result<Option<IExpr>> {
        let mut bodies = vec![];
        let mut unavailable = false;
        for r in rs {
            self.work.tick(r.body.len() + 1)?;
            if r.body.is_empty() {
                return Ok(Some(IExpr::constant(true)));
            }
            unavailable |= r.body.iter().any(|(b, _)| !s.available.get(*b));
            bodies.push(r.body.clone());
        }
        if unavailable {
            return Ok(None);
        }
        bodies.sort();
        bodies.dedup();
        let mut nodes = vec![];
        let mut alternatives = vec![];
        for body in bodies {
            match self.conjunction(&body, s, &mut vec![], &mut nodes)? {
                None => return Ok(None),
                Some(Conjunction::Constant(true)) => return Ok(Some(IExpr::constant(true))),
                Some(Conjunction::Constant(false)) => {}
                Some(Conjunction::Node(n)) => alternatives.push(n),
            }
        }
        nodes.push(ITerm::Or(alternatives));
        self.work.tick(nodes.len())?;
        let root = nodes.len() - 1;
        Ok(Some(IExpr { nodes, root }))
    }
    /// One alternative under the guard values `assumed` on the way to it.
    fn conjunction(
        &mut self,
        body: &[(A, bool)],
        s: &State,
        assumed: &mut Vec<(A, bool)>,
        nodes: &mut Vec<ITerm>,
    ) -> Result<Option<Conjunction>> {
        self.work.tick(body.len() + 1)?;
        // A false conjunct kills the whole alternative, even when an earlier
        // literal would read an unset result on this arm: a literal on an
        // assumed guard, or a premise that requires a guard assumed false.
        if body
            .iter()
            .any(|(b, p)| assumed.iter().any(|(g, v)| b == g && p != v))
        {
            return Ok(Some(Conjunction::Constant(false)));
        }
        let mut body = body.to_vec();
        for (g, v) in assumed.clone() {
            if v {
                continue;
            }
            let mut kept = vec![];
            for (b, p) in body {
                if b != g && self.requires(s, b, g, 8)? {
                    if p {
                        return Ok(Some(Conjunction::Constant(false)));
                    }
                    // `!b` holds where the guard is false.
                    continue;
                }
                kept.push((b, p));
            }
            body = kept;
        }
        let body = &body[..];
        let mut rest = vec![];
        let mut open = None;
        for &(b, p) in body {
            if assumed.iter().any(|(g, _)| *g == b) {
                continue;
            }
            rest.push((b, p));
            if let Some(g) = self.open_guard(s, b) {
                match assumed.iter().find(|(a, _)| *a == g) {
                    // Absent under this branch: the reader needs a split.
                    Some((_, false)) => return Ok(None),
                    Some((_, true)) => {}
                    None => open = open.or(Some(g)),
                }
            } else if !self.present(s, b) {
                // A call scheduled in an ancestor can be known skipped here.
                return Ok(None);
            }
        }
        if rest.is_empty() {
            return Ok(Some(Conjunction::Constant(true)));
        }
        let Some(g) = open else {
            let mut terms = vec![];
            for (b, p) in rest {
                nodes.push(ITerm::Read(b));
                if !p {
                    nodes.push(ITerm::Not(nodes.len() - 1));
                }
                terms.push(nodes.len() - 1);
            }
            nodes.push(ITerm::And(terms));
            return Ok(Some(Conjunction::Node(nodes.len() - 1)));
        };
        let mut branch = |me: &mut Self, v: bool, nodes: &mut Vec<ITerm>| {
            assumed.push((g, v));
            let n = me.conjunction(&rest, s, assumed, nodes);
            assumed.pop();
            n
        };
        let Some(then) = branch(self, true, nodes)? else {
            return Ok(None);
        };
        let Some(otherwise) = branch(self, false, nodes)? else {
            return Ok(None);
        };
        if let (Conjunction::Constant(a), Conjunction::Constant(b)) = (&then, &otherwise)
            && a == b
        {
            return Ok(Some(then));
        }
        let node = |c: Conjunction, nodes: &mut Vec<ITerm>| match c {
            Conjunction::Node(n) => n,
            Conjunction::Constant(v) => {
                nodes.push(ITerm::Constant(v));
                nodes.len() - 1
            }
        };
        let then = node(then, nodes);
        let otherwise = node(otherwise, nodes);
        nodes.push(ITerm::If {
            atom: g,
            then,
            otherwise,
        });
        Ok(Some(Conjunction::Node(nodes.len() - 1)))
    }
    fn keyed(&self, e: &IExpr) -> Expression {
        Expression {
            nodes: e
                .nodes
                .iter()
                .map(|n| match n {
                    ITerm::Constant(v) => Term::Constant(*v),
                    ITerm::Read(a) => Term::Read(self.key(*a)),
                    ITerm::Not(i) => Term::Not(*i),
                    ITerm::And(xs) => Term::And(xs.clone()),
                    ITerm::Or(xs) => Term::Or(xs.clone()),
                    ITerm::If {
                        atom,
                        then,
                        otherwise,
                    } => Term::If {
                        atom: self.key(*atom),
                        when_true: *then,
                        when_false: *otherwise,
                    },
                })
                .collect(),
            root: e.root,
        }
    }
    fn nodes_of(&self, out: &Out) -> BTreeMap<AtomKey, Node> {
        out.iter()
            .map(|(a, e)| {
                let k = self.key(*a);
                let sources = e.sources.iter().map(|r| self.sources[*r].clone()).collect();
                if let Some((t, when, waits)) = &e.call {
                    let (t, when) = (*t, *when);
                    // A runtime guard only where the path left it open.
                    let task = &self.tasks[t];
                    let call = crate::Call {
                        task: task.key.clone(),
                        when: when.map(|w| self.key(w)),
                        arguments: task.arguments.iter().map(|b| self.key(*b)).collect(),
                        results: task.results.iter().map(|r| self.key(*r)).collect(),
                    };
                    let mut inputs = call.dependencies(false);
                    inputs.extend(waits.iter().map(|w| self.key(*w)));
                    let node = Node {
                        id: k.clone(),
                        inputs,
                        sources,
                        operation: Operation::Call {
                            call,
                            inactive: false,
                        },
                    };
                    return (k, node);
                }
                let expression = self.keyed(&e.expression);
                let mut inputs = dependencies(&expression);
                inputs.extend(e.after.iter().map(|b| self.key(*b)));
                let node = Node {
                    id: k.clone(),
                    inputs,
                    sources,
                    operation: Operation::Compute {
                        output: k.clone(),
                        expression,
                    },
                };
                (k, node)
            })
            .collect()
    }
    fn all_sources(&self, a: A) -> Vec<usize> {
        self.rules[a].iter().map(|r| r.source).collect()
    }
    fn emit(&mut self, out: &mut Out, a: A, expression: IExpr, sources: Vec<usize>) -> Result<()> {
        self.emit_after(out, a, expression, sources, vec![])
    }
    /// Emit a node that also runs after the selected steps `after`.
    fn emit_after(
        &mut self,
        out: &mut Out,
        a: A,
        expression: IExpr,
        sources: Vec<usize>,
        after: Vec<A>,
    ) -> Result<()> {
        room(self.nodes, self.options.max_nodes, "nodes")?;
        self.nodes += 1;
        out.insert(
            a,
            Emitted {
                expression,
                sources,
                call: None,
                after,
            },
        );
        Ok(())
    }
    /// The recorded facts `a`'s node runs after on this path.
    fn after(&self, a: A) -> &[A] {
        self.order.get(&a).map_or(&[], Vec::as_slice)
    }
    /// A recorded fact with a constant substituted after acceptance: its node
    /// is that constant, emitted once its predecessors have run.
    fn fixed_record(&self, s: &State, a: A) -> Option<bool> {
        s.fixed[a].filter(|_| self.record.get(a) && !s.available.get(a))
    }
    /// Unavailable atoms the targets still need on this path.
    fn needed(&mut self, s: &State, targets: &[A]) -> Result<BTreeSet<A>> {
        let mut pending: Vec<A> = targets
            .iter()
            .copied()
            .filter(|a| !s.available.get(*a))
            .collect();
        let mut needed = BTreeSet::new();
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if s.available.get(a) || !needed.insert(a) {
                continue;
            }
            if self.fixed_record(s, a).is_none() {
                for r in self.simplified(a, s)? {
                    pending.extend(r.body.iter().map(|(b, _)| *b));
                }
            }
            pending.extend(self.after(a).iter().copied());
        }
        Ok(needed)
    }
    /// Substitute every proved constant not yet computed on this path, before
    /// sequencing: no atom of the substituted set is then computed from its
    /// rules, so `planning_discharged` is asked about exactly what the plan uses.
    /// `call_unsafe` excludes constants that a call can read before acceptance.
    fn substitute(
        &mut self,
        s: &mut State,
        constants: &BTreeMap<A, bool>,
        mut processing: Option<&mut BTreeMap<A, bool>>,
        excluded: &Bits,
        out: &mut Out,
    ) -> Result<()> {
        for (&a, &v) in constants {
            // A task result is published only by its call.
            if s.available.get(a) || self.produced[a].is_some() || excluded.get(a) {
                continue;
            }
            s.fixed[a] = Some(v);
            // Readers fold the constant; a node only where the interface reads
            // it (or inside a local split's arm, whose atoms are combined). A
            // fact recorded after acceptance waits for its predecessors there
            // (`drain`).
            if !(self.record.get(a) && processing.is_some()) {
                if self.interface.get(a) || self.in_arm {
                    self.emit(out, a, IExpr::constant(v), self.all_sources(a))?;
                }
                s.available.set(a);
            }
            match processing.as_deref_mut() {
                Some(map) => map.insert(a, v),
                None => s.substituted.insert(a, v),
            };
        }
        Ok(())
    }
    /// Classification constants (proved under H) a call made during
    /// classification may still read on this path (`live_call_dependencies`),
    /// or every one under a scoped H, unless they are actual on every message of the path: forced without H
    /// in every interpretation of C(H), and every permitted message of the path
    /// has one (no classification no-meaning there). A call can run on a
    /// message that rejects, including one with no interpretation, where a
    /// forcing answer alone says nothing. Two more questions, only when some
    /// constants are read; a cutoff or a world without an interpretation keeps
    /// them excluded.
    fn call_unsafe(
        &mut self,
        s: &State,
        constants: &BTreeMap<A, bool>,
        scoped: bool,
    ) -> Result<Bits> {
        let mut excluded = self.live_call_dependencies(s)?;
        // Scoped H: every constant starts excluded; only one actual on every
        // message of the path is substituted outright.
        if scoped {
            for &a in constants.keys() {
                excluded.set(a);
            }
        }
        let read: Vec<A> = constants
            .keys()
            .copied()
            .filter(|a| excluded.get(*a) && !s.available.get(*a) && self.produced[*a].is_none())
            .collect();
        if read.is_empty() {
            return Ok(excluded);
        }
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
        let base = self.class_base.clone();
        let path = self.runtime(s, &base)?;
        // Nothing is skipped: the path's substituted constants hold under H only.
        let unconditional = match self.engine.planning_path_step(&path, None, false)? {
            PathStep::Forced { constants } => self.indexed(constants)?,
            PathStep::Empty | PathStep::Inconclusive(_) => BTreeMap::new(),
        };
        let allowed: Vec<A> = read
            .into_iter()
            .filter(|a| unconditional.get(a) == constants.get(a))
            .collect();
        if allowed.is_empty() {
            return Ok(excluded);
        }
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
        let options = q::CheckOptions {
            max_worlds: self.options.meaning.max_worlds,
            ..Default::default()
        };
        if !matches!(
            self.engine.planning_classification_total(&path, &options)?,
            q::Search::None
        ) {
            return Ok(excluded);
        }
        for a in allowed {
            excluded.0[a / 64] &= !(1 << (a % 64));
        }
        Ok(excluded)
    }
    /// The call dependencies a classification call can still read on this
    /// path: from the guard and arguments of every classification task whose
    /// guard may hold here, through rules the path's pins and path-known values
    /// leave live. A task whose guard cannot hold on the path is skipped on
    /// every message of it, and an atom reached only through dead rules
    /// cannot change what a call sees; H-dependent constants may be
    /// substituted for both.
    fn live_call_dependencies(&mut self, s: &State) -> Result<Bits> {
        let n = self.keys.len();
        // Atoms of the cone that may hold in some interpretation on the path:
        // a greatest fixpoint, so self-support keeps an atom (completion). An
        // atom true in an interpretation has a rule whose positive premises
        // are true there, so it is never removed.
        let cone = self.call_cone.clone();
        let mut may = Bits::new(n);
        for &a in &cone {
            if Self::value(s, a) != Some(false) {
                may.set(a);
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for &a in &cone {
                if !may.get(a) || self.input[a] || Self::value(s, a) == Some(true) {
                    continue;
                }
                let possible = self.simplified_pure(a, s)?.iter().any(|r| {
                    r.body.iter().all(|&(b, p)| {
                        if p {
                            !self.call_dependencies.get(b) || may.get(b)
                        } else {
                            Self::value(s, b) != Some(true)
                        }
                    })
                });
                if !possible {
                    may.0[a / 64] &= !(1 << (a % 64));
                    changed = true;
                }
            }
        }
        let mut live = Bits::new(n);
        let mut pending: Vec<A> = vec![];
        for t in &self.tasks {
            let reads: Vec<A> = t.when.iter().chain(&t.arguments).copied().collect();
            // Classification tasks only: their guard and arguments are in the cone.
            if reads.is_empty() || !reads.iter().all(|a| self.call_dependencies.get(*a)) {
                continue;
            }
            if t.when.is_some_and(|w| !may.get(w)) {
                continue;
            }
            pending.extend(reads);
        }
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if live.get(a) || !self.call_dependencies.get(a) {
                continue;
            }
            live.set(a);
            if self.input[a] {
                continue;
            }
            for r in self.simplified_pure(a, s)? {
                pending.extend(r.body.iter().map(|(b, _)| *b));
            }
        }
        Ok(live)
    }
    /// Sequence the targets (and, for classification, the bodies of the path's
    /// substituted constants, so their checks can be evaluated) by expressions.
    /// Returns the atoms still needed (empty when done).
    fn settle(
        &mut self,
        s: &mut State,
        targets: &[A],
        classification: bool,
        out: &mut Out,
    ) -> Result<Vec<A>> {
        // The call restriction belongs to this settle round: a nested settle
        // (a local split's arms) must not change the enclosing round's.
        let enclosing = self.certain.take();
        let result = self.settle_rounds(s, targets, classification, out);
        self.certain = enclosing;
        result
    }
    fn settle_rounds(
        &mut self,
        s: &mut State,
        targets: &[A],
        classification: bool,
        out: &mut Out,
    ) -> Result<Vec<A>> {
        // Stuck atoms whose component's local split emitted nothing in this
        // pass (not retried).
        let mut tried = BTreeSet::new();
        loop {
            let folded = s.folded;
            let mut all: Vec<A> = targets.to_vec();
            if classification {
                let bodies: Vec<A> = s.substituted.keys().copied().collect();
                for a in bodies {
                    for r in self.simplified(a, s)? {
                        all.extend(r.body.iter().map(|(b, _)| *b));
                    }
                }
            }
            // Incremental topological pass: rules simplified once, a count of
            // unavailable body atoms per atom, a queue of atoms with none.
            let needed = self.needed(s, &all)?;
            let needed_before = needed.len();
            let mut deferred_calls = false;
            self.certain = if classification && !self.tasks.is_empty() {
                let mut calls = self.certain_calls(s, &all)?;
                let justified = calls.len();
                calls.retain(|&t| self.callable(t, s));
                deferred_calls = calls.len() < justified;
                Some(calls)
            } else {
                None
            };
            if needed.is_empty() {
                return Ok(vec![]);
            }
            let mut rules = BTreeMap::new();
            let mut missing = BTreeMap::new();
            let mut readers: BTreeMap<A, Vec<A>> = BTreeMap::new();
            for &a in &needed {
                let rs = if self.fixed_record(s, a).is_some() {
                    vec![]
                } else {
                    self.simplified(a, s)?
                };
                let mut deps: BTreeSet<A> = rs
                    .iter()
                    .flat_map(|r| r.body.iter().map(|(b, _)| *b))
                    .filter(|b| !s.available.get(*b))
                    .collect();
                // A call under an open guard waits for the writers something
                // else needs (whose call the plan emits anyway); a writer only
                // it would demand stays unresolved, and the path splits on the
                // guard instead of calling the writer for a skipped reader.
                if let Some(t) = self.produced[a].filter(|_| self.open_guard(s, a).is_some()) {
                    for &w in &self.tasks[t].waits {
                        self.work.tick(1)?;
                        if !self.resolved(s, w)
                            && self.tasks[w].results.iter().any(|r| needed.contains(r))
                        {
                            deps.insert(self.representative(w));
                        }
                    }
                }
                // Recorded facts this node runs after.
                deps.extend(
                    self.after(a)
                        .iter()
                        .copied()
                        .filter(|b| !s.available.get(*b)),
                );
                for d in &deps {
                    readers.entry(*d).or_default().push(a);
                }
                missing.insert(a, deps.len());
                rules.insert(a, rs);
            }
            let mut ready: Vec<A> = missing
                .iter()
                .filter(|(_, n)| **n == 0)
                .map(|(a, _)| *a)
                .collect();
            let mut queue = Queue {
                rules,
                missing,
                readers,
            };
            self.drain(s, &mut queue, &mut ready, out)?;
            let stuck: Vec<A> = needed
                .into_iter()
                .filter(|a| !s.available.get(*a))
                .collect();
            if stuck.is_empty() {
                // Checked bodies may have grown the target set: recompute.
                if classification && !s.substituted.is_empty() {
                    continue;
                }
                return Ok(vec![]);
            }
            // Reassess calls that had missing prerequisites at the start of
            // the round. A newly published argument can already decide
            // rejection. Independent calls can share the original round.
            if deferred_calls && stuck.len() < needed_before {
                continue;
            }
            // No local splits here (inside an arm, a cut test or the root's plain
            // pass): only a fold may change the rules.
            if self.in_local {
                if s.folded != folded {
                    continue;
                }
                return Ok(stuck);
            }
            // One round of local splits, one per strongly connected component
            // of the stuck atoms, dependencies first. What a split computes
            // feeds the ready queue, so its readers sequence before the next
            // component is tried; the closure is rebuilt once per round, not
            // once per split, and a large cycle is tried once, not per atom.
            // Only leaf cycles are tried: a component downstream of an open
            // cycle (directly or through acyclic readers) mostly needs that
            // cycle's values in an arm, so it waits for them (a later round, or
            // a global split) and stays open, neither tried nor refused.
            let mut progress = false;
            let components = self.stuck_components(&stuck, &queue)?;
            // Whether each visited component still has an open member. Only
            // components after it (none upstream of it) split later in the
            // round, so this is final for the round.
            let mut still_open = vec![false; components.len()];
            for (n, component) in components.iter().enumerate() {
                self.work
                    .tick(component.deps.len() + 2 * component.members.len())?;
                let open: Vec<A> = component
                    .members
                    .iter()
                    .copied()
                    .filter(|a| !s.available.get(*a))
                    .collect();
                // An open dependency is a cycle, a task result its call has
                // not published, or reads one through stuck readers: a reader
                // whose premises are all available was drained.
                let leaf = component.cyclic && !component.deps.iter().any(|&d| still_open[d]);
                // Members are marked tried only when the split emitted nothing:
                // a component it partly settles is retried on its remainder,
                // relabeled by the next round (which the progress starts).
                if leaf && !open.is_empty() && !open.iter().all(|a| tried.contains(a)) {
                    let emitted = self.local_split(s, &open, out)?;
                    if emitted.is_empty() {
                        tried.extend(open);
                    }
                    progress |= !emitted.is_empty();
                    for a in emitted {
                        queue.release(a, &mut ready);
                    }
                    self.drain(s, &mut queue, &mut ready, out)?;
                }
                still_open[n] = component.members.iter().any(|a| !s.available.get(*a));
            }
            // A value folded this round may kill rules the round's queue
            // simplified earlier: another round re-simplifies them (and may
            // retry local splits on the smaller rules).
            if s.folded != folded {
                tried.clear();
                continue;
            }
            if !progress {
                return Ok(stuck);
            }
        }
    }
    /// The stuck atoms' strongly connected components over their unavailable
    /// body atoms, dependencies first, members in key order.
    fn stuck_components(&mut self, stuck: &[A], q: &Queue) -> Result<Vec<Component>> {
        let index: BTreeMap<A, usize> = stuck.iter().enumerate().map(|(i, a)| (*a, i)).collect();
        let mut edges = vec![vec![]; stuck.len()];
        for (i, a) in stuck.iter().enumerate() {
            for r in &q.rules[a] {
                self.work.tick(r.body.len() + 1)?;
                edges[i].extend(r.body.iter().filter_map(|(b, _)| index.get(b).copied()));
            }
        }
        let component = components(&edges);
        // Kosaraju numbers components readers first: dependencies have the
        // highest numbers, so the last number comes first.
        let count = component.iter().max().map_or(0, |m| m + 1);
        let position = |i: usize| count - 1 - component[i];
        let mut out: Vec<Component> = (0..count)
            .map(|_| Component {
                members: vec![],
                cyclic: false,
                deps: vec![],
            })
            .collect();
        for (i, a) in stuck.iter().enumerate() {
            let c = &mut out[position(i)];
            c.members.push(*a);
            self.work.tick(edges[i].len() + 1)?;
            for &w in &edges[i] {
                if position(w) == position(i) {
                    // A member reading a member (or itself) is on a cycle.
                    c.cyclic = true;
                } else {
                    c.deps.push(position(w));
                }
            }
        }
        for c in &mut out {
            c.cyclic |= c.members.len() > 1;
            c.deps.sort_unstable();
            c.deps.dedup();
        }
        Ok(out)
    }
    /// Emit every ready atom whose rules give an expression, releasing its
    /// readers.
    fn drain(
        &mut self,
        s: &mut State,
        q: &mut Queue,
        ready: &mut Vec<A>,
        out: &mut Out,
    ) -> Result<()> {
        while let Some(a) = ready.pop() {
            self.work.tick(1)?;
            if s.available.get(a) {
                continue;
            }
            if let Some(t) = self.produced[a] {
                // Ready means the guard and arguments are computed; the call
                // also needs the guard known true. Otherwise the result waits
                // (a split on the guard, or a fold, may still decide it).
                // Before acceptance, only a call the decision needs on this
                // path (`certain_calls`); otherwise the path splits first.
                let needed_here = self.certain.as_ref().is_none_or(|c| c.contains(&t));
                if needed_here && self.callable(t, s) {
                    for r in self.call(s, t, out)? {
                        q.release(r, ready);
                    }
                }
                continue;
            }
            let after = self.after(a).to_vec();
            if after.iter().any(|b| !s.available.get(*b)) {
                continue;
            }
            // The rules at emission time: values the round folded since it
            // simplified them (facts, constants) drop out of the expression.
            let (rs, e) = match self.fixed_record(s, a) {
                Some(v) => (vec![], IExpr::constant(v)),
                None => {
                    let rs = self.simplified(a, s)?;
                    let Some(e) = self.expression(&rs, s)? else {
                        continue;
                    };
                    (rs, e)
                }
            };
            // Pure: every live rule (not only the expression the plan uses)
            // reads inputs and pure atoms, so the atom's live definition is
            // acyclic on this path down to inputs; judged without fixed values.
            let pure_rules = self.simplified_pure(a, s)?;
            let pure = self.reads_pure(&pure_rules, s);
            let constant = constant_of(&e);
            if let Some(v) = constant {
                // Readers simplified earlier this round still read `a`: a new
                // fixed value counts as a fold, so the round runs again.
                if s.fixed[a].is_none() {
                    s.folded += 1;
                }
                s.fixed[a] = Some(v);
            }
            // A constant needs no node unless the interface reads it or an arm
            // computes it (arms' atoms are combined by key).
            if constant.is_none() || self.interface.get(a) || self.in_arm {
                let sources = if self.fixed_record(s, a).is_some() {
                    self.all_sources(a)
                } else {
                    rs.iter().map(|r| r.source).collect()
                };
                self.emit_after(out, a, e, sources, after)?;
            }
            s.available.set(a);
            if pure {
                s.pure.set(a);
                if self.fold(s, a)? {
                    self.propagate(s, vec![a])?;
                }
            }
            q.release(a, ready);
        }
        Ok(())
    }
    /// Unsequenced atoms of `scope` on an odd loop (then no interpretation need
    /// extend the computed values).
    fn odd_remainder(&mut self, s: &State, scope: &[A]) -> Result<Vec<A>> {
        let rest: Vec<A> = scope
            .iter()
            .copied()
            .filter(|a| !s.available.get(*a) && !self.rules[*a].is_empty())
            .collect();
        let index: BTreeMap<A, usize> = rest.iter().enumerate().map(|(i, a)| (*a, i)).collect();
        // Parity-doubled graph: (atom, parity) -> (body atom, parity ^ negative).
        let n = rest.len() * 2;
        let mut edges = vec![vec![]; n];
        for (i, a) in rest.iter().enumerate() {
            for r in self.simplified(*a, s)? {
                for (b, p) in &r.body {
                    if let Some(j) = index.get(b) {
                        let flip = usize::from(!p);
                        for parity in 0..2 {
                            edges[2 * i + parity].push(2 * j + (parity ^ flip));
                        }
                    }
                }
            }
        }
        self.work
            .tick(n + edges.iter().map(Vec::len).sum::<usize>())?;
        let component = components(&edges);
        Ok(rest
            .iter()
            .enumerate()
            .filter(|(i, _)| component[2 * i] == component[2 * i + 1])
            .map(|(_, a)| *a)
            .collect())
    }
    /// Pin `on`, propagating W's input groups: a member set true sets its
    /// siblings false; an exactly-one group with one member left sets it true.
    fn pin(&mut self, s: &State, on: A, value: bool) -> Result<State> {
        let mut child = s.clone();
        child.pins[on] = Some(value);
        let mut pinned = vec![on];
        loop {
            let mut changed = false;
            for (exact, members) in &self.groups {
                self.work.tick(members.len())?;
                if members.iter().any(|m| child.pins[*m] == Some(true)) {
                    for m in members {
                        if child.pins[*m].is_none() {
                            child.pins[*m] = Some(false);
                            pinned.push(*m);
                            changed = true;
                        }
                    }
                } else if *exact {
                    let open: Vec<A> = members
                        .iter()
                        .copied()
                        .filter(|m| child.pins[*m].is_none())
                        .collect();
                    if open.len() == 1 {
                        child.pins[open[0]] = Some(true);
                        pinned.push(open[0]);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        // Pure atoms computed on the parent path fold under the new pins.
        self.propagate(&mut child, pinned)?;
        Ok(child)
    }
    /// The candidate with the highest structural score over the stuck atoms
    /// (rules killed in `seen` plus atoms sequenced, both arms); the first on
    /// ties; none if no candidate scores.
    fn best(
        &mut self,
        s: &State,
        stuck: &[A],
        seen: &BTreeSet<A>,
        candidates: Vec<A>,
    ) -> Result<Option<A>> {
        let mut best: Option<(usize, A)> = None;
        for c in candidates {
            let mut score = 0;
            for value in [true, false] {
                let mut child = self.pin(s, c, value)?;
                for &a in seen {
                    let before = self.simplified(a, s)?.len();
                    score += before - self.simplified(a, &child)?.len();
                }
                let mut scratch = BTreeMap::new();
                let before = child.available.count();
                // Structural only: no constants, no checker call, and no local
                // splits (each would re-walk the stuck closure per candidate).
                let saved = (self.nodes, self.in_local);
                self.in_local = true;
                let result = self.settle(&mut child, stuck, false, &mut scratch);
                (self.nodes, self.in_local) = saved;
                result?;
                score += child.available.count() - before;
            }
            if score > 0 && best.as_ref().is_none_or(|(b, _)| score > *b) {
                best = Some((score, c));
            }
        }
        Ok(best.map(|(_, c)| c))
    }
    /// Split candidates for the stuck atoms, best first and capped, with the
    /// atoms of their closure. Candidates are the unpinned inputs and the pure
    /// atoms without a path-known value read by the rules the stuck atoms still
    /// need, also below those pure atoms (so W-grouped inputs under a pure
    /// selector appear). Pre-score: the stuck rules reached, through the pure
    /// atoms, by the candidate and the open members of its W groups (pinning a
    /// member true sets them false); ties in index (key) order. At most
    /// `GROUP_SHARE` members per group in a first pass, so one large group
    /// cannot fill the window.
    fn candidates(&mut self, s: &State, stuck: &[A]) -> Result<(Vec<A>, BTreeSet<A>)> {
        let w = self.walk(s, stuck)?;
        let ranked = self.rank(s, &w, None)?;
        Ok((ranked, w.seen))
    }
    /// An input the plan can read here: an entry input, or a task result its
    /// call already published on this path, with the guard settled true (a
    /// result under an open guard may be absent).
    fn readable_input(&self, s: &State, b: A) -> bool {
        self.input[b]
            && if self.produced[b].is_some() {
                self.present(s, b)
            } else {
                // A result of a task outside the sequenced atoms never runs.
                !self.owned.get(b) && (!self.options.gated_splits || self.read_gate(s, b).is_some())
            }
    }
    /// The gate of a rule this phase of the path can still execute that reads
    /// free variable `b`: its derived premises, every one already published
    /// with the rule's polarity. The head belongs to the phase's scope (C(H)
    /// before acceptance: a rule only an accepted output reads authorizes no
    /// classification split) and is computed or still open, not folded.
    /// Other free variables of the rule are read at the same site.
    fn read_gate(&self, s: &State, b: A) -> Option<Vec<A>> {
        let scope = if s.accepting {
            &self.output_base
        } else {
            &self.class_base
        };
        self.reading[b]
            .iter()
            .filter(|&&(h, _)| {
                scope.get(h) && (s.available.get(h) || Self::settled(s, h).is_none())
            })
            .map(|&(h, n)| &self.rules[h][n])
            .find(|r| {
                r.body.iter().all(|&(c, p)| {
                    self.input[c] || (s.available.get(c) && Self::settled(s, c) == Some(p))
                })
            })
            .map(|r| {
                r.body
                    .iter()
                    .map(|&(c, _)| c)
                    .filter(|&c| !self.input[c])
                    .collect()
            })
    }
    /// The candidate walk of `candidates`: candidates, the closure walked, and
    /// the stuck rules and pure readers for the pre-score.
    fn walk(&mut self, s: &State, stuck: &[A]) -> Result<Walk> {
        let mut candidates = BTreeSet::new();
        let mut seen = BTreeSet::new();
        // Stuck rules reading an atom directly, and the pure readers of an atom.
        let mut direct: BTreeMap<A, BTreeSet<(A, usize)>> = BTreeMap::new();
        let mut up: BTreeMap<A, Vec<A>> = BTreeMap::new();
        let mut through = BTreeSet::new();
        let mut pending: Vec<A> = stuck.to_vec();
        let mut below: Vec<A> = vec![];
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if !seen.insert(a) {
                continue;
            }
            for (n, r) in self.simplified(a, s)?.into_iter().enumerate() {
                for (b, _) in r.body {
                    if Self::value(s, b).is_some() {
                        continue;
                    }
                    if self.readable_input(s, b) || s.pure.get(b) {
                        candidates.insert(b);
                        direct.entry(b).or_default().insert((a, n));
                        if s.pure.get(b) {
                            below.push(b);
                        }
                    } else if !s.available.get(b) || self.open_guard(s, b).is_some() {
                        pending.push(b);
                    }
                    // A task result the plan cannot read here may still be
                    // decided by a W group through a readable member's pin.
                    if self.owned.get(b) && !self.readable_input(s, b) {
                        for &g in &self.group_of[b] {
                            for &m in &self.groups[g].1 {
                                self.work.tick(1)?;
                                if m != b
                                    && Self::value(s, m).is_none()
                                    && self.readable_input(s, m)
                                {
                                    candidates.insert(m);
                                    direct.entry(m).or_default().insert((a, n));
                                }
                            }
                        }
                    }
                }
            }
        }
        while let Some(p) = below.pop() {
            self.work.tick(1)?;
            if !through.insert(p) {
                continue;
            }
            for r in self.simplified(p, s)? {
                for (b, _) in r.body {
                    if Self::value(s, b).is_some() || !(self.readable_input(s, b) || s.pure.get(b))
                    {
                        continue;
                    }
                    candidates.insert(b);
                    up.entry(b).or_default().push(p);
                    if s.pure.get(b) {
                        below.push(b);
                    }
                }
            }
        }
        Ok(Walk {
            candidates,
            seen,
            direct,
            up,
        })
    }
    /// `w`'s candidates (restricted to `only` when set), best first and capped.
    fn rank(&mut self, s: &State, w: &Walk, only: Option<&BTreeSet<A>>) -> Result<Vec<A>> {
        const GROUP_SHARE: usize = 8;
        let (direct, up) = (&w.direct, &w.up);
        let mut memo: BTreeMap<A, BTreeSet<(A, usize)>> = BTreeMap::new();
        let mut scored = vec![];
        for &c in &w.candidates {
            if only.is_some_and(|o| !o.contains(&c)) {
                continue;
            }
            let mut reach = self.reach(c, direct, up, &mut memo)?;
            for g in self.group_of[c].clone() {
                for m in self.groups[g].1.clone() {
                    if m != c && s.pins[m].is_none() {
                        reach.extend(self.reach(m, direct, up, &mut memo)?);
                    }
                }
            }
            scored.push((std::cmp::Reverse(reach.len()), c));
        }
        scored.sort();
        let cap = self.options.max_split_candidates;
        let mut taken = BTreeSet::new();
        let mut share: BTreeMap<usize, usize> = BTreeMap::new();
        for &(_, c) in &scored {
            if taken.len() >= cap {
                break;
            }
            if let Some(&g) = self.group_of[c].first() {
                let n = share.entry(g).or_default();
                if *n >= GROUP_SHARE {
                    continue;
                }
                *n += 1;
            }
            taken.insert(c);
        }
        for &(_, c) in &scored {
            if taken.len() >= cap {
                break;
            }
            taken.insert(c);
        }
        let ranked = scored
            .into_iter()
            .map(|(_, c)| c)
            .filter(|c| taken.contains(c))
            .collect();
        Ok(ranked)
    }
    /// Stuck rules reached from `x`: those reading it, and those reached from
    /// its pure readers.
    fn reach(
        &mut self,
        x: A,
        direct: &BTreeMap<A, BTreeSet<(A, usize)>>,
        up: &BTreeMap<A, Vec<A>>,
        memo: &mut BTreeMap<A, BTreeSet<(A, usize)>>,
    ) -> Result<BTreeSet<(A, usize)>> {
        // Post-order over the pure readers, iteratively: the pure graph can be
        // as deep as the program, and has cycles where a local split settled
        // atoms together.
        let mut order = vec![];
        let mut seen = BTreeSet::new();
        let mut stack = vec![(x, false)];
        while let Some((a, done)) = stack.pop() {
            self.work.tick(1)?;
            if memo.contains_key(&a) {
                continue;
            }
            if done {
                order.push(a);
                continue;
            }
            if !seen.insert(a) {
                continue;
            }
            stack.push((a, true));
            for &p in up.get(&a).into_iter().flatten() {
                if !memo.contains_key(&p) {
                    stack.push((p, false));
                }
            }
        }
        for a in order {
            let mut r = direct.get(&a).cloned().unwrap_or_default();
            for p in up.get(&a).into_iter().flatten() {
                self.work.tick(1)?;
                // Atoms a local split settled together are pure together and
                // read each other: a reader still in progress on such a cycle
                // adds nothing (a pre-score, not a proof).
                if let Some(m) = memo.get(p) {
                    r.extend(m.iter().copied());
                }
            }
            memo.insert(a, r);
        }
        Ok(memo[&x].clone())
    }
    /// A local split: if pinning a candidate lets atoms of the stuck component
    /// `xs` sequence in both arms (structurally, no constants), compute what
    /// both arms computed in place as `if c then e1 else e2`; each arm's
    /// expression is exact for the messages in that arm, so the combination is
    /// exact for all. No plan branch, so independent guarded cycles (one per
    /// element, say) stay linear. The arms sequence only the component's
    /// closure: guarded cycles are usually local (one element's), so this stays
    /// cheap. Returns the emitted atoms.
    fn local_split(&mut self, s: &mut State, xs: &[A], out: &mut Out) -> Result<Vec<A>> {
        if self.in_local {
            return Ok(vec![]);
        }
        let (candidates, closure) = self.candidates(s, xs)?;
        // Each candidate settles the component's unavailable closure in its
        // arms (the stuck atoms below it included; the walk's closure is that
        // set): where it is large only a few candidates are tried (best
        // first), so a small component over thousands of open atoms, or a
        // giant cycle a single pin rarely settles, costs little.
        let tries = (self.options.local_split_work / closure.len().max(1)).max(1);
        for c in candidates.into_iter().take(tries) {
            let saved = self.nodes;
            self.in_local = true;
            self.in_arm = true;
            let mut arms = vec![];
            for value in [true, false] {
                let result = self.pin(s, c, value).and_then(|mut child| {
                    let mut scratch = BTreeMap::new();
                    self.settle(&mut child, xs, false, &mut scratch)
                        .map(|_| scratch)
                });
                match result {
                    // Only atoms both arms compute are emitted: if the first
                    // arm leaves the component open, the second cannot help.
                    Ok(scratch) if value && !xs.iter().any(|x| scratch.contains_key(x)) => {
                        break;
                    }
                    Ok(scratch) => arms.push(scratch),
                    Err(e) => {
                        self.in_local = false;
                        self.in_arm = false;
                        self.nodes = saved;
                        return Err(e);
                    }
                }
            }
            self.in_local = false;
            self.in_arm = false;
            self.nodes = saved;
            if arms.len() == 2 {
                let emitted = self.combine(s, c, &arms[0], &arms[1], out)?;
                if !emitted.is_empty() {
                    return Ok(emitted);
                }
            }
        }
        Ok(vec![])
    }
    /// `a`'s expression in `arm`, appended to `nodes`, with reads of atoms not
    /// available on the path inlined from the arm (acyclic, so this ends);
    /// none if such a read is not computed in the arm. Returns the root.
    fn inline(
        &mut self,
        arm: &Out,
        a: A,
        s: &State,
        nodes: &mut Vec<ITerm>,
        memo: &mut BTreeMap<A, usize>,
    ) -> Result<Option<usize>> {
        // Post-order over the arm-local reads, iteratively (an arm can be as
        // deep as its component).
        let mut order = vec![];
        let mut seen = BTreeSet::new();
        let mut stack = vec![(a, false)];
        while let Some((x, done)) = stack.pop() {
            if memo.contains_key(&x) {
                continue;
            }
            if done {
                order.push(x);
                continue;
            }
            if !seen.insert(x) {
                continue;
            }
            let Some(emitted) = arm.get(&x) else {
                return Ok(None);
            };
            stack.push((x, true));
            for n in &emitted.expression.nodes {
                self.work.tick(1)?;
                match n {
                    ITerm::Read(b) if !s.available.get(*b) => {
                        if !memo.contains_key(b) {
                            stack.push((*b, false));
                        }
                    }
                    ITerm::If { atom, .. } if !s.available.get(*atom) => return Ok(None),
                    _ => {}
                }
            }
        }
        for x in order {
            let e = &arm[&x].expression;
            let mut map = vec![0; e.nodes.len()];
            for (k, n) in e.nodes.iter().enumerate() {
                self.work.tick(1)?;
                let term = match n {
                    ITerm::Read(b) if !s.available.get(*b) => {
                        map[k] = memo[b];
                        continue;
                    }
                    ITerm::Constant(v) => ITerm::Constant(*v),
                    ITerm::Read(b) => ITerm::Read(*b),
                    ITerm::Not(i) => ITerm::Not(map[*i]),
                    ITerm::And(xs) => ITerm::And(xs.iter().map(|i| map[*i]).collect()),
                    ITerm::Or(xs) => ITerm::Or(xs.iter().map(|i| map[*i]).collect()),
                    ITerm::If {
                        atom,
                        then,
                        otherwise,
                    } => ITerm::If {
                        atom: *atom,
                        then: map[*then],
                        otherwise: map[*otherwise],
                    },
                };
                nodes.push(term);
                map[k] = nodes.len() - 1;
            }
            memo.insert(x, map[e.root]);
        }
        Ok(memo.get(&a).copied())
    }
    /// Emit, as `if c then .. else ..`, every atom both arms computed whose
    /// combined expression reads only available values; returns them.
    fn combine(&mut self, s: &mut State, c: A, t: &Out, f: &Out, out: &mut Out) -> Result<Vec<A>> {
        let mut done = vec![];
        loop {
            let mut progress = false;
            for &a in t.keys() {
                self.work.tick(1)?;
                if s.available.get(a) {
                    continue;
                }
                if !f.contains_key(&a) {
                    continue;
                }
                // Each arm's expression, with reads of atoms not yet available
                // inlined from the same arm: the arms may compute a pair in
                // opposite orders (x :- c, !y; y :- !c, !x), so the plain
                // conditionals would read each other.
                let mut nodes = vec![];
                let then = self.inline(t, a, s, &mut nodes, &mut BTreeMap::new())?;
                let otherwise = self.inline(f, a, s, &mut nodes, &mut BTreeMap::new())?;
                let (Some(then), Some(otherwise)) = (then, otherwise) else {
                    continue;
                };
                nodes.push(ITerm::If {
                    atom: c,
                    then,
                    otherwise,
                });
                let root = nodes.len() - 1;
                let e = IExpr { nodes, root };
                let after = self.after(a).to_vec();
                if !e
                    .reads()
                    .chain(after.iter().copied())
                    .all(|b| s.available.get(b))
                {
                    continue;
                }
                self.emit_after(out, a, e, self.all_sources(a), after)?;
                s.available.set(a);
                done.push(a);
                progress = true;
            }
            if !progress {
                break;
            }
        }
        // Purity after emission, as a greatest fixpoint over the atoms emitted
        // together: each arm computed them structurally (acyclic per arm), so
        // atoms settled together (x :- c, !y; y :- !c, !x) qualify, while one
        // reading an unsettled or substituted atom does not.
        let mut rules = BTreeMap::new();
        for &a in &done {
            rules.insert(a, self.simplified_pure(a, s)?);
        }
        let mut together: BTreeSet<A> = done.iter().copied().collect();
        loop {
            let drop: Vec<A> = together
                .iter()
                .copied()
                .filter(|a| {
                    rules[a]
                        .iter()
                        .flat_map(|r| r.body.iter())
                        .any(|(b, _)| !(self.input[*b] || s.pure.get(*b) || together.contains(b)))
                })
                .collect();
            if drop.is_empty() {
                break;
            }
            for a in drop {
                together.remove(&a);
            }
        }
        for &a in &together {
            s.pure.set(a);
        }
        for a in together {
            if self.fold(s, a)? {
                self.propagate(s, vec![a])?;
            }
        }
        Ok(done)
    }
    /// Every body atom of these (path-simplified) rules is an input or pure.
    fn reads_pure(&self, rules: &[IRule], s: &State) -> bool {
        rules
            .iter()
            .flat_map(|r| r.body.iter())
            .all(|(b, _)| self.input[*b] || s.pure.get(*b))
    }
    /// Keep a path's problem and let its siblings continue.
    pub(super) fn record(&mut self, p: Problem) {
        // A confirmed ambiguity decides the build: never dropped by the cap.
        if self.problems.len() < 16 || matches!(p, Problem::Ambiguous { .. }) {
            self.problems.push(p);
        } else {
            self.omitted_problems += 1;
        }
    }
    fn unresolved(&mut self, phase: &'static str, s: &State, atoms: Vec<A>) -> Step<()> {
        let mut dependencies = vec![];
        for &a in &atoms {
            for r in self.simplified(a, s)? {
                dependencies.extend(r.body.iter().map(|(b, p)| (self.key(a), self.key(*b), *p)));
            }
        }
        Ok(Err(Problem::Unresolved {
            phase,
            path: self.path(s),
            atoms: atoms.iter().map(|a| self.key(*a)).collect(),
            dependencies,
        }))
    }
    /// A positive loop the stuck atoms may close: the greatest set of stuck
    /// atoms each with no rule already satisfied on the path and at least one
    /// rule, not falsified, with a positive literal on a member. Pins,
    /// path-known values and the path's substituted constants are folded; every
    /// other literal (an open input, a value not yet known, another stuck atom)
    /// may go either way: some observation in the region may close the loop.
    /// Such a loop can support itself all true, and forcing did not fix it: the
    /// shape of a self-admission ambiguity. Only a trigger for the checker's
    /// question (a capped probe). Members in index order; empty if none.
    fn closed_loop(&mut self, s: &State, stuck: &[A]) -> Result<Vec<A>> {
        let value = |b: A| Self::settled(s, b);
        let in_stuck: BTreeSet<A> = stuck.iter().copied().collect();
        // Per atom: none if a rule is satisfied; else the stuck atoms its live
        // rules read positively.
        let mut open: BTreeMap<A, Vec<A>> = BTreeMap::new();
        for &a in stuck {
            self.work
                .tick(self.rules[a].iter().map(|r| r.body.len() + 1).sum())?;
            let mut bodies = vec![];
            let mut satisfied = false;
            for r in &self.rules[a] {
                if r.body
                    .iter()
                    .any(|(b, p)| value(*b).is_some_and(|v| v != *p))
                {
                    continue;
                }
                let rest: Vec<_> = r
                    .body
                    .iter()
                    .filter(|(b, _)| value(*b).is_none())
                    .copied()
                    .collect();
                if rest.is_empty() {
                    satisfied = true;
                    break;
                }
                bodies.extend(
                    rest.into_iter()
                        .filter(|(b, p)| *p && in_stuck.contains(b))
                        .map(|(b, _)| b),
                );
            }
            if !satisfied {
                open.insert(a, bodies);
            }
        }
        let mut pool: BTreeSet<A> = open.keys().copied().collect();
        loop {
            self.work.tick(pool.len() + 1)?;
            let drop: Vec<A> = pool
                .iter()
                .copied()
                .filter(|a| !open[a].iter().any(|b| pool.contains(b)))
                .collect();
            if drop.is_empty() {
                return Ok(pool.into_iter().collect());
            }
            for a in drop {
                pool.remove(&a);
            }
        }
    }
    /// Whether pinning `c` cuts the bottom component `comp` in an arm: the arm
    /// sequences a member, or `comp` is no longer one strongly connected
    /// component. A rule killed elsewhere, or one that leaves the cycle whole,
    /// is no cut.
    fn cuts(&mut self, s: &State, comp: &[A], c: A) -> Result<bool> {
        for value in [true, false] {
            let mut child = self.pin(s, c, value)?;
            let mut scratch = BTreeMap::new();
            let saved = (self.nodes, self.in_local);
            self.in_local = true;
            let result = self.settle(&mut child, comp, false, &mut scratch);
            (self.nodes, self.in_local) = saved;
            result?;
            if comp.iter().any(|a| child.available.get(*a)) {
                return Ok(true);
            }
            let index: BTreeMap<A, usize> = comp.iter().enumerate().map(|(i, a)| (*a, i)).collect();
            let mut edges = vec![vec![]; comp.len()];
            for (i, &a) in comp.iter().enumerate() {
                for r in self.simplified(a, &child)? {
                    edges[i].extend(r.body.iter().filter_map(|(b, _)| index.get(b).copied()));
                }
            }
            self.work
                .tick(edges.iter().map(Vec::len).sum::<usize>() + comp.len())?;
            let component = components(&edges);
            if component.iter().any(|k| *k != component[0]) {
                return Ok(true);
            }
        }
        Ok(false)
    }
    /// The next step of a stuck path, component by component, dependencies
    /// first. A bottom stuck component (no stuck dependency outside it) that no
    /// candidate of its own cuts (`cuts`) cannot be settled by splitting
    /// elsewhere: the first such component not yet asked about makes the path
    /// ask the checker for a pair on its input region (a pair refuses the
    /// build; none means no component below is ambiguous in this phase).
    /// Otherwise the split is for the first bottom component a candidate cuts,
    /// chosen among its cutting candidates by the score over all stuck atoms
    /// (so a cut shared across components counts), so a path settles one
    /// component at a time instead of wandering across independent ones. With
    /// no cuttable bottom component, the split over all stuck atoms.
    fn choose(
        &mut self,
        phase: &'static str,
        s: &mut State,
        stuck: &[A],
        outputs: Option<&BTreeSet<GroundAtom>>,
    ) -> Result<Choice> {
        // A positive loop the region may close asks first, as a capped probe
        // (cheap when a pair is near; a cutoff costs little on valid programs).
        // One question per step: an inconclusive probe is not followed by a
        // second question on the same path.
        let asked_here = match self.probe_loop(phase, s, stuck, outputs)? {
            Some(Asked::Pair(p)) => return Ok(Choice::Refuse(p)),
            Some(_) => true,
            None => false,
        };
        let depth_left = s.depth < self.options.max_split_depth;
        let mut q = Queue {
            rules: BTreeMap::new(),
            missing: BTreeMap::new(),
            readers: BTreeMap::new(),
        };
        for &a in stuck {
            q.rules.insert(a, self.simplified(a, s)?);
        }
        let components = self.stuck_components(stuck, &q)?;
        let whole = self.walk(s, stuck)?;
        let mut cuttable: Option<Vec<A>> = None;
        let mut uncut: Option<Vec<A>> = None;
        // Bottom components only: they read no other stuck component.
        for comp in components
            .iter()
            .filter(|c| c.deps.is_empty())
            .map(|c| &c.members)
        {
            let mut cutting = vec![];
            if depth_left {
                let own = self.walk(s, comp)?.candidates;
                for c in self.rank(s, &whole, Some(&own))? {
                    if self.cuts(s, comp, c)? {
                        cutting.push(c);
                        // Any cut will do except for the component split on.
                        if cuttable.is_some() {
                            break;
                        }
                    }
                }
            }
            if cutting.is_empty() {
                if uncut.is_none() && !s.unambiguous && !s.asked.contains(&comp[0]) {
                    uncut = Some(comp.clone());
                }
            } else if cuttable.is_none() {
                cuttable = Some(cutting);
            }
            if uncut.is_some() && cuttable.is_some() {
                break;
            }
        }
        if let Some(comp) = uncut.filter(|_| !asked_here) {
            s.asked.insert(comp[0]);
            if let Asked::Pair(p) = self.ask(phase, s, outputs, None)? {
                return Ok(Choice::Refuse(p));
            }
        }
        let on = match cuttable {
            Some(cutting) => match self.best(s, stuck, &whole.seen, cutting.clone())? {
                Some(on) => Some(on),
                None => cutting.first().copied(),
            },
            None if depth_left => {
                let ranked = self.rank(s, &whole, None)?;
                self.best(s, stuck, &whole.seen, ranked)?
            }
            None => None,
        };
        Ok(on.map_or(Choice::None, Choice::Split))
    }
    /// The capped loop probe (`closed_loop`) on this path, if due: none when not
    /// asked.
    fn probe_loop(
        &mut self,
        phase: &'static str,
        s: &mut State,
        stuck: &[A],
        outputs: Option<&BTreeSet<GroundAtom>>,
    ) -> Result<Option<Asked>> {
        if s.unambiguous {
            return Ok(None);
        }
        let pool = self.closed_loop(s, stuck)?;
        // The question reads only input pins.
        let pinned = s
            .pins
            .iter()
            .enumerate()
            .filter(|(a, p)| self.input[*a] && p.is_some())
            .count();
        let due = s
            .loop_cutoff
            .is_none_or(|(n, p)| pool.len() * 2 <= n && pinned > p);
        if pool.is_empty() || !due {
            return Ok(None);
        }
        let cap = (
            self.options.probe_conflicts,
            self.options.probe_propagations,
        );
        let answer = self.ask(phase, s, outputs, Some(cap))?;
        if matches!(answer, Asked::Inconclusive) {
            s.loop_cutoff = Some((pool.len(), pinned));
        }
        Ok(Some(answer))
    }
    /// The checker's pair question on this path's region (capped for a probe).
    /// A confirmed pair ends the build; with no pair at all, nothing below is
    /// asked again in this phase.
    fn ask(
        &mut self,
        phase: &'static str,
        s: &mut State,
        outputs: Option<&BTreeSet<GroundAtom>>,
        cap: Option<(u64, u64)>,
    ) -> Result<Asked> {
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
        // The question reads only input pins: no witnesses needed.
        let path: q::RuntimePath = s
            .pins
            .iter()
            .enumerate()
            .filter(|(a, _)| self.input[*a])
            .filter_map(|(a, v)| Some((self.ground[a].clone()?, (*v)?)))
            .collect();
        match self.engine.planning_ambiguity(&path, outputs, cap)? {
            q::PathAmbiguity::Pair { differing } => {
                self.stopped = true;
                // The checker lists the compared atoms (decisions or outputs)
                // first.
                let differing = differing
                    .iter()
                    .filter_map(|g| self.of_ground.get(g).map(|a| self.key(*a)))
                    .collect();
                Ok(Asked::Pair(Problem::Ambiguous {
                    phase,
                    path: self.path(s),
                    differing,
                }))
            }
            q::PathAmbiguity::None => {
                s.unambiguous = true;
                Ok(Asked::None)
            }
            q::PathAmbiguity::Inconclusive(_) => Ok(Asked::Inconclusive),
        }
    }
    /// Entering processing from a classification leaf: classification's
    /// ambiguity answers cover the decisions, not the outputs.
    fn processing(mut s: State) -> State {
        s.asked.clear();
        s.unambiguous = false;
        s.loop_cutoff = None;
        s.accepting = true;
        s
    }
    fn rejected() -> Region {
        Region {
            nodes: BTreeMap::new(),
            next: Next::Leaf {
                checks: vec![],
                terminal: Terminal::Reject,
                accepted: None,
            },
        }
    }
    fn inconclusive<T>(&self, s: &State, cause: Inconclusive) -> Step<T> {
        Ok(Err(Problem::PathInconclusive {
            path: self.path(s),
            cause,
        }))
    }
    pub(super) fn classify(&mut self, mut s: State) -> Step<Region> {
        // Recorded facts keep their source order here too (`fact_order`).
        self.order.clear();
        let mut out = BTreeMap::new();
        let Some(h) = self.hypothesis else {
            // No H: every permitted message is accepted.
            let accepted = match self.accept(Self::processing(s))? {
                Ok(a) => a,
                Err(p) => return Ok(Err(p)),
            };
            return Ok(Ok(Region {
                nodes: BTreeMap::new(),
                next: Next::Leaf {
                    checks: vec![],
                    terminal: Terminal::Accept,
                    accepted: Some(Box::new(accepted)),
                },
            }));
        };
        // At the root, before forcing (the root's dearest question): sequence
        // plainly, and probe a positive loop the stuck atoms may close. A
        // pair refuses at once. A complete structural classification needs no
        // forcing: the leaf tests the computed H (a region with no
        // H-interpretation then rejects on its own, and the accepted region's
        // questions find it unreachable).
        if s.depth == 0 {
            let saved = self.nodes;
            let mut pre = s.clone();
            let mut early = BTreeMap::new();
            let targets = self.class_targets.clone();
            // Plain sequencing only: local splits can cost far more than the
            // probe on a large stuck set, and the loop is only a trigger (the
            // question is the root region's either way).
            let local = std::mem::replace(&mut self.in_local, true);
            let stuck = self.fact_order(&pre, &targets).and_then(|order| {
                self.order = order.preds;
                self.settle(&mut pre, &targets, true, &mut early)
            });
            self.in_local = local;
            let stuck = stuck?;
            if stuck.is_empty() {
                let scope = self.class_scope.clone();
                if self.odd_remainder(&pre, &scope)?.is_empty() {
                    // Reject outright when no message has an H-interpretation:
                    // H folded false, or one solve (not the forcing pass).
                    let empty = Self::settled(&pre, h) == Some(false) || {
                        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
                        self.calls += 1;
                        let path = self.runtime(&pre, &self.class_base.clone())?;
                        match self.engine.planning_nonempty(&path, None, true)? {
                            PathStep::Empty => true,
                            PathStep::Forced { .. } => false,
                            PathStep::Inconclusive(cause) => {
                                self.nodes = saved;
                                return self.inconclusive(&pre, cause);
                            }
                        }
                    };
                    if empty {
                        self.nodes = saved;
                        self.resolved += 1;
                        return Ok(Ok(Self::rejected()));
                    }
                    let nodes = self.nodes_of(&early);
                    let accepted = match self.accept(Self::processing(pre))? {
                        Ok(a) => a,
                        Err(p) => return Ok(Err(p)),
                    };
                    return Ok(Ok(Region {
                        nodes,
                        next: Next::Leaf {
                            checks: vec![],
                            terminal: Terminal::Test(self.key(h)),
                            accepted: Some(Box::new(accepted)),
                        },
                    }));
                }
                // An odd remainder: the forcing question decides (an empty
                // region rejects rather than staying unresolved).
            } else if let Some(Asked::Pair(p)) =
                self.probe_loop("classification", &mut pre, &stuck, None)?
            {
                return Ok(Err(p));
            }
            // Keep the probe's answer for the path; drop the early nodes.
            s.unambiguous = pre.unambiguous;
            s.loop_cutoff = pre.loop_cutoff;
            self.nodes = saved;
        }
        let constants = match self.oracle(&s, None, true)? {
            PathStep::Empty => {
                self.resolved += 1;
                return Ok(Ok(Self::rejected()));
            }
            PathStep::Inconclusive(cause) => return self.inconclusive(&s, cause),
            PathStep::Forced { constants } => self.indexed(constants)?,
        };
        let scope = self.options.hypothesis_settles.clone();
        let excluded = self.call_unsafe(&s, &constants, scope.is_some())?;
        // Scoped H (experimental): a value proved only under H may explore a
        // listed relation, never conclude anything else, and only once no
        // observation separates the remaining messages (second attempt).
        let mut provisional = Bits::new(self.keys.len());
        if let Some(listed) = &scope {
            for &a in constants.keys() {
                if excluded.get(a) && listed.contains(&self.keys[a].relation) {
                    provisional.set(a);
                }
            }
        }
        let entry = (s.clone(), out.clone(), self.nodes);
        let targets = self.class_targets.clone();
        let mut second = false;
        let (on, stuck) = loop {
            let mut allowed = excluded.clone();
            if second {
                for a in 0..self.keys.len() {
                    if provisional.get(a) {
                        allowed.0[a / 64] &= !(1 << (a % 64));
                    }
                }
            }
            self.substitute(&mut s, &constants, None, &allowed, &mut out)?;
            self.order.clear();
            let order = self.fact_order(&s, &targets)?;
            self.order = order.preds;
            let stuck = self.settle(&mut s, &targets, true, &mut out)?;
            if stuck.is_empty() {
                return self.classified(s, out, h);
            }
            // A cycle of waits between settled facts splits on the input
            // deciding it; one with open values only once the value planning
            // finds none.
            let on = match order.split {
                Some((on, _)) => Some(on),
                None => match self.choose("classification", &mut s, &stuck, None)? {
                    Choice::Refuse(p) => return Ok(Err(p)),
                    Choice::Split(on) => Some(on),
                    Choice::None => order.fallback.map(|(on, _)| on),
                },
            };
            if on.is_none() && !second && (0..self.keys.len()).any(|a| provisional.get(a)) {
                // No observation helps. The listed provisional values, with
                // those the path already holds, may explore only if every
                // message of the path has an interpretation without H in
                // which they hold together; otherwise split on an input of
                // an uncovered message, or keep them out.
                match self.compatible(&s, &constants, &provisional)? {
                    Ok(()) => {
                        let (unambiguous, cutoff, asked) =
                            (s.unambiguous, s.loop_cutoff, s.asked.clone());
                        (s, out, self.nodes) = entry.clone();
                        (s.unambiguous, s.loop_cutoff, s.asked) = (unambiguous, cutoff, asked);
                        second = true;
                        continue;
                    }
                    Err(discriminator) => break (discriminator, stuck),
                }
            }
            break (on, stuck);
        };
        let Some(on) = on else {
            return Ok(self
                .unresolved("classification", &s, stuck)?
                .map(|()| unreachable!()));
        };
        room(self.splits, self.options.max_splits, "splits")?;
        self.splits += 1;
        let arm = |this: &mut Self, value: bool| -> Result<Region> {
            if this.stopped {
                return Ok(Self::rejected());
            }
            let mut child = this.pin(&s, on, value)?;
            child.depth += 1;
            Ok(match this.classify(child)? {
                Ok(r) => r,
                Err(p) => {
                    this.record(p);
                    Self::rejected()
                }
            })
        };
        let then = arm(self, true)?;
        let otherwise = arm(self, false)?;
        Ok(Ok(Region {
            nodes: self.nodes_of(&out),
            next: Next::Split {
                on: self.key(on),
                then: Box::new(then),
                otherwise: Box::new(otherwise),
            },
        }))
    }
    /// The joint viability of provisional values (first P1): every observation
    /// that can reach this path has an interpretation of C(H), without H, in
    /// which the path's substituted values and the `provisional` constants
    /// hold together. `Err` when not certified: an unpinned readable input of
    /// the uncovered observation to split on, preferring one connected to the
    /// provisional atoms through any equation (readers included), or none.
    fn compatible(
        &mut self,
        s: &State,
        constants: &BTreeMap<A, bool>,
        provisional: &Bits,
    ) -> Result<std::result::Result<(), Option<A>>> {
        let mut literals: Vec<(GroundAtom, bool)> = vec![];
        let mut atoms = vec![];
        let chosen = s
            .substituted
            .iter()
            .chain(constants.iter().filter(|(a, _)| provisional.get(**a)));
        for (&a, &v) in chosen {
            self.work.tick(1)?;
            if let Some(g) = self.ground[a].clone() {
                literals.push((g, v));
                atoms.push(a);
            }
        }
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
        let base = self.class_base.clone();
        let path = self.runtime(s, &base)?;
        let options = q::CheckOptions {
            max_worlds: self.options.meaning.max_worlds,
            ..Default::default()
        };
        let world = match self
            .engine
            .planning_classification_compatible(&path, &literals, &options)?
        {
            q::Search::None => return Ok(Ok(())),
            q::Search::Exists(world) if s.depth < self.options.max_split_depth => world,
            _ => return Ok(Err(None)),
        };
        // Inputs connected to the provisional atoms, nearest first.
        let mut seen = BTreeSet::new();
        let mut order = vec![];
        let mut queue: std::collections::VecDeque<A> = atoms.into_iter().collect();
        while let Some(x) = queue.pop_front() {
            self.work.tick(1)?;
            if !seen.insert(x) {
                continue;
            }
            if self.input[x] {
                order.push(x);
                continue;
            }
            for r in &self.rules[x] {
                queue.extend(r.body.iter().map(|(b, _)| *b));
            }
            queue.extend(self.readers[x].iter().copied());
        }
        Ok(Err(order.into_iter().find(|&a| {
            s.pins[a].is_none()
                && self.readable_input(s, a)
                && self.ground[a]
                    .as_ref()
                    .is_some_and(|g| world.present.contains(g) || world.absent.contains(g))
        })))
    }
    /// A classification leaf: every target sequenced on this path. The
    /// substituted constants are implied, or each definition is checked;
    /// then the leaf tests H and continues into its accepted region.
    fn classified(&mut self, s: State, out: Out, h: A) -> Step<Region> {
        let scope = self.class_scope.clone();
        let odd = self.odd_remainder(&s, &scope)?;
        if !odd.is_empty() {
            return Ok(self
                .unresolved("classification", &s, odd)?
                .map(|()| unreachable!()));
        }
        // Exactly the substituted set: implied, or every definition checked.
        let substituted = s.substituted.clone();
        let path = self.path(&s);
        let keyed: Vec<(AtomKey, bool)> = substituted
            .iter()
            .map(|(a, v)| (self.key(*a), *v))
            .collect();
        self.assumed.push((path, keyed));
        let checked = !substituted.is_empty()
            && match self.discharged(&s, None, true, &substituted)? {
                q::Discharge::Implied => false,
                q::Discharge::NotImplied => true,
                q::Discharge::Inconclusive(cause) => return self.inconclusive(&s, cause),
            };
        let mut checks = vec![];
        for (a, v) in substituted.into_iter().filter(|_| checked) {
            let rs = self.simplified(a, &s)?;
            match self.expression(&rs, &s)? {
                Some(definition) => checks.push(Check {
                    atom: self.key(a),
                    value: v,
                    definition: self.keyed(&definition),
                }),
                None => {
                    return Ok(self
                        .unresolved("classification", &s, vec![a])?
                        .map(|()| unreachable!()));
                }
            }
        }
        let nodes = self.nodes_of(&out);
        let accepted = match self.accept(Self::processing(s))? {
            Ok(a) => a,
            Err(p) => return Ok(Err(p)),
        };
        Ok(Ok(Region {
            nodes,
            next: Next::Leaf {
                checks,
                terminal: Terminal::Test(self.key(h)),
                accepted: Some(Box::new(accepted)),
            },
        }))
    }
    /// Proved constants by index. H itself is never substituted: it is computed
    /// from its definition and tested.
    fn indexed(&mut self, constants: Vec<(GroundAtom, bool)>) -> Result<BTreeMap<A, bool>> {
        let mut out = BTreeMap::new();
        for (g, v) in constants {
            self.work.tick(1)?;
            if let Some(&a) = self.of_ground.get(&g) {
                if !self.input[a] && self.hypothesis != Some(a) {
                    out.insert(a, v);
                }
            }
        }
        Ok(out)
    }
    fn discharged(
        &mut self,
        s: &State,
        outputs: Option<&BTreeSet<GroundAtom>>,
        hypothesis: bool,
        substituted: &BTreeMap<A, bool>,
    ) -> Result<q::Discharge> {
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
        let base = self.base(outputs);
        let path = self.runtime(s, &base)?;
        // Substituted atoms come from the checker, so each has a ground atom.
        let constants: Vec<_> = substituted
            .iter()
            .map(|(a, v)| (self.ground[*a].clone().expect("a proved constant"), *v))
            .collect();
        self.engine
            .planning_discharged(&path, outputs, hypothesis, &constants)
    }
    /// Processing for an accepted leaf's path; checks from classification stay
    /// in force, and only constants with implied definitions are substituted.
    /// A join settles part of the path in two arms; the path continues after
    /// it.
    fn accept(&mut self, mut s: State) -> Step<Accepted> {
        let mut before = BTreeMap::new();
        let mut step = None;
        loop {
            match self.accept_pass(s, None, step.take())? {
                Err(p) => return Ok(Err(p)),
                Ok(Pass::Done(mut a)) => {
                    a.nodes.extend(before);
                    return Ok(Ok(a));
                }
                Ok(Pass::Joined(nodes, next, answer)) => {
                    before.extend(nodes);
                    (s, step) = (next, Some(answer));
                }
                Ok(_) => unreachable!("only a join's arm has a goal"),
            }
        }
    }
    /// A join's arm: the path pinned by the arm, settling `goal` only.
    fn arm_to(&mut self, mut s: State, goal: &[A]) -> Result<Arm> {
        let mut before = BTreeMap::new();
        let mut step = None;
        loop {
            match self.accept_pass(s, Some(goal), step.take())? {
                Ok(Pass::Reached(nodes)) => {
                    before.extend(nodes);
                    return Ok(Arm::Feasible(before));
                }
                Ok(Pass::Joined(nodes, next, answer)) => {
                    before.extend(nodes);
                    (s, step) = (next, Some(answer));
                }
                Ok(Pass::Infeasible) => return Ok(Arm::Infeasible),
                Ok(Pass::Fork) => return Ok(Arm::Fails),
                Ok(Pass::Done(_)) => unreachable!("an arm's pass has a goal"),
                // The full fork meets the problem again and records it; a
                // confirmed ambiguity stops the build before that.
                Err(p) => {
                    if self.stopped {
                        self.record(p);
                    }
                    return Ok(Arm::Fails);
                }
            }
        }
    }
    /// One pass of processing on the path `s`, toward the requested outputs
    /// and tasks, or only `goal` for a join's arm. After a join the path is
    /// unchanged, and so is the oracle's `answer` for it.
    fn accept_pass(
        &mut self,
        mut s: State,
        goal: Option<&[A]>,
        answer: Option<PathStep>,
    ) -> Step<Pass> {
        let outputs = self.output_atoms.clone();
        let hypothesis = self.hypothesis.is_some();
        let answer = match answer {
            Some(answer) => answer,
            None => self.oracle(&s, Some(&outputs), hypothesis)?,
        };
        let reuse = answer.clone();
        let constants = match answer {
            PathStep::Empty => {
                // Reachable by an accepted message at all?
                let reach = if hypothesis {
                    self.oracle(&s, None, true)?
                } else {
                    self.oracle(&s, Some(&BTreeSet::new()), false)?
                };
                return Ok(match reach {
                    PathStep::Empty if goal.is_some() => Ok(Pass::Infeasible),
                    PathStep::Empty => {
                        self.resolved += 1;
                        Ok(Pass::Done(Accepted {
                            nodes: BTreeMap::new(),
                            next: AcceptedNext::Unreachable,
                        }))
                    }
                    PathStep::Inconclusive(cause) => return self.inconclusive(&s, cause),
                    PathStep::Forced { .. } => Err(Problem::MeaningFailure {
                        path: self.path(&s),
                    }),
                });
            }
            PathStep::Inconclusive(cause) => return self.inconclusive(&s, cause),
            PathStep::Forced { constants } => self.indexed(constants)?,
        };
        // Every applicable task runs: each task this path has not resolved
        // (called here or before acceptance, or skipped) is a target, by its
        // representative result. Resolution, not a value, discharges it.
        let base_targets = match goal {
            Some(goal) => goal.to_vec(),
            None => {
                let mut targets = self.outputs.clone();
                for t in 0..self.tasks.len() {
                    if !self.resolved(&s, t) {
                        targets.push(self.representative(t));
                    }
                }
                targets
            }
        };
        // A cycle of waits between recorded facts, split on an input that
        // decides it (after what the region can sequence anyway).
        let mut order_split = None;
        let mut order_fallback = None;
        // With the proved constants first; if their substitution is not implied
        // (nothing may reject after acceptance), again without them.
        let entry = (s.clone(), self.nodes);
        let mut stuck = vec![];
        let mut out = BTreeMap::new();
        // An arm's pin usually settles its goal without the proved
        // constants, and then needs no proof that substituting them is exact.
        // The last pass never substitutes: a stuck path splits from it.
        let passes: &[bool] = if goal.is_some() {
            &[false, true, false]
        } else {
            &[true, false]
        };
        for (pass, &substitute) in passes.iter().enumerate() {
            let last = pass + 1 == passes.len();
            (s, self.nodes) = entry.clone();
            out.clear();
            let mut substituted = BTreeMap::new();
            if substitute {
                if constants.is_empty() {
                    continue;
                }
                let none = Bits::new(self.keys.len());
                self.substitute(&mut s, &constants, Some(&mut substituted), &none, &mut out)?;
            }
            // The facts of the output cone this path settles are recorded:
            // the computed ones, and every substituted constant.
            let mut targets = base_targets.clone();
            if !self.record_list.is_empty() {
                // An arm records only what its goal needs.
                if goal.is_none() {
                    targets.extend(
                        self.record_list
                            .iter()
                            .copied()
                            .filter(|a| self.fixed_record(&s, *a).is_some()),
                    );
                }
                self.order.clear();
                let order = self.fact_order(&s, &targets)?;
                self.order = order.preds;
                // The first pass's answer stands: the constants it substituted
                // can be what settles a cycle's values.
                order_split = order_split.or(order.split);
                order_fallback = order_fallback.or(order.fallback);
            }
            stuck = self.settle(&mut s, &targets, false, &mut out)?;
            // A task the path skipped has resolved: its unset results are not
            // stuck.
            stuck.retain(|a| self.produced[*a].is_none_or(|t| !self.resolved(&s, t)));
            if !stuck.is_empty() {
                if !last {
                    continue;
                }
                break;
            }
            if goal.is_some() {
                if !substituted.is_empty() {
                    match self.discharged(&s, Some(&outputs), hypothesis, &substituted)? {
                        q::Discharge::Implied => {}
                        q::Discharge::NotImplied => continue,
                        q::Discharge::Inconclusive(cause) => return self.inconclusive(&s, cause),
                    }
                }
                return Ok(Ok(Pass::Reached(self.nodes_of(&out))));
            }
            let scope = self.output_scope.clone();
            let odd = self.odd_remainder(&s, &scope)?;
            if !odd.is_empty() {
                if substitute {
                    continue;
                }
                return Ok(self
                    .unresolved("processing", &s, odd)?
                    .map(|()| unreachable!()));
            }
            if !substituted.is_empty() {
                match self.discharged(&s, Some(&outputs), hypothesis, &substituted)? {
                    q::Discharge::Implied => {}
                    q::Discharge::NotImplied => continue,
                    q::Discharge::Inconclusive(cause) => return self.inconclusive(&s, cause),
                }
            }
            // Every returned Boolean needs a value on this path, whatever the
            // calls that wrote it (a skipped call leaves its result unset).
            let unset: Vec<A> = self
                .outputs
                .iter()
                .copied()
                .filter(|a| !self.present(&s, *a))
                .collect();
            if !unset.is_empty() {
                return Ok(self
                    .unresolved("processing", &s, unset)?
                    .map(|()| unreachable!()));
            }
            self.resolved += 1;
            return Ok(Ok(Pass::Done(Accepted {
                nodes: self.nodes_of(&out),
                next: AcceptedNext::Return,
            })));
        }
        // A cycle of waits joins on the input deciding it when both arms can
        // finish the cycle, also while its values are open and the value
        // planning would split. Otherwise the path forks: on the value
        // planning's input, or on the cycle's.
        let (join, fork) = match order_split {
            Some((on, cycle)) => (Some((on, cycle)), Some(on)),
            None => match self.choose("processing", &mut s, &stuck, Some(&outputs))? {
                Choice::Refuse(p) => return Ok(Err(p)),
                Choice::Split(on) => (order_fallback, Some(on)),
                Choice::None => (order_fallback.clone(), order_fallback.map(|(on, _)| on)),
            },
        };
        let Some(on) = fork else {
            return Ok(self
                .unresolved("processing", &s, stuck)?
                .map(|()| unreachable!()));
        };
        if let Some((by, cycle)) = join {
            if let Some(nodes) = self.join(&s, by, &cycle)? {
                let mut next = s;
                for k in nodes.values().flat_map(Node::outputs) {
                    let a = self.keys.binary_search(&k).expect("a planned atom");
                    next.available.set(a);
                }
                let mut all = self.nodes_of(&out);
                all.extend(nodes);
                return Ok(Ok(Pass::Joined(all, next, reuse)));
            }
        }
        if goal.is_some() {
            return Ok(Ok(Pass::Fork));
        }
        room(self.splits, self.options.max_splits, "splits")?;
        self.splits += 1;
        let arm = |this: &mut Self, value: bool| -> Result<Accepted> {
            if this.stopped {
                return Ok(Accepted {
                    nodes: BTreeMap::new(),
                    next: AcceptedNext::Unreachable,
                });
            }
            let mut child = this.pin(&s, on, value)?;
            child.depth += 1;
            Ok(match this.accept(child)? {
                Ok(a) => a,
                Err(p) => {
                    this.record(p);
                    Accepted {
                        nodes: BTreeMap::new(),
                        next: AcceptedNext::Unreachable,
                    }
                }
            })
        };
        let then = arm(self, true)?;
        let otherwise = arm(self, false)?;
        Ok(Ok(Pass::Done(Accepted {
            nodes: self.nodes_of(&out),
            next: AcceptedNext::Split {
                on: self.key(on),
                then: Box::new(then),
                otherwise: Box::new(otherwise),
            },
        })))
    }
    /// A join on `on` settling `cycle`, as the nodes the path adds: each
    /// feasible arm settles the cycle in its own order, and the join supplies
    /// the facts every feasible arm computes (its outputs; their values may
    /// differ). With one arm proved infeasible, that arm's work is inlined.
    /// None when an arm cannot finish the cycle (it needs a full fork, meets
    /// a problem or calls a task): the path forks instead.
    fn join(&mut self, s: &State, on: A, cycle: &[A]) -> Result<Option<BTreeMap<AtomKey, Node>>> {
        room(self.splits, self.options.max_splits, "splits")?;
        let restore = (self.nodes, self.splits);
        self.splits += 1;
        let mut arms = vec![];
        for value in [true, false] {
            let arm = if self.stopped {
                Arm::Fails
            } else {
                let mut child = self.pin(s, on, value)?;
                child.depth += 1;
                self.arm_to(child, cycle)?
            };
            arms.push(match arm {
                Arm::Feasible(nodes) if !calls(&nodes) => Some(nodes),
                Arm::Infeasible => None,
                _ => {
                    (self.nodes, self.splits) = restore;
                    return Ok(None);
                }
            });
        }
        let mut supplied: Option<BTreeSet<AtomKey>> = None;
        for arm in arms.iter().flatten() {
            let outputs: BTreeSet<AtomKey> = arm.values().flat_map(Node::outputs).collect();
            supplied = Some(match supplied {
                None => outputs,
                Some(s) => {
                    // A recorded fact can carry code. If only one arm emitted
                    // it, forgetting it here could run that code again when
                    // the continuation needs the fact. Keep the paths separate.
                    if s.symmetric_difference(&outputs).any(|k| {
                        self.record
                            .get(self.keys.binary_search(k).expect("a planned atom"))
                    }) {
                        (self.nodes, self.splits) = restore;
                        return Ok(None);
                    }
                    s.intersection(&outputs).cloned().collect()
                }
            });
        }
        let complete = supplied
            .as_ref()
            .is_some_and(|j| cycle.iter().all(|a| j.contains(&self.keys[*a])));
        if !complete {
            (self.nodes, self.splits) = restore;
            return Ok(None);
        }
        let joined = supplied.unwrap();
        if arms.iter().any(Option::is_none) {
            // The surviving arm's pin is implied on this path.
            self.splits -= 1; // Only the enclosing split disappears.
            return Ok(arms.into_iter().flatten().next());
        }
        let mut inputs = BTreeSet::from([self.key(on)]);
        // A free variable's gate precedes the join in the partial order too.
        if self.options.gated_splits && self.input[on] && self.produced[on].is_none() {
            inputs.extend(
                self.read_gate(s, on)
                    .into_iter()
                    .flatten()
                    .map(|c| self.key(c)),
            );
        }
        let mut sources = BTreeSet::new();
        for arm in arms.iter().flatten() {
            inputs.extend(crate::search::external(arm, &joined));
            sources.extend(arm.values().flat_map(|n| n.sources.iter().cloned()));
        }
        let region = |nodes: Option<BTreeMap<AtomKey, Node>>| {
            nodes.map(|nodes| Box::new(crate::Region { nodes }))
        };
        let when_false = region(arms.pop().unwrap());
        let when_true = region(arms.pop().unwrap());
        let id = joined.first().unwrap().clone();
        room(self.nodes, self.options.max_nodes, "nodes")?;
        self.nodes += 1;
        Ok(Some(BTreeMap::from([(
            id.clone(),
            Node {
                id,
                inputs,
                sources,
                operation: Operation::Split {
                    on: self.key(on),
                    outputs: joined,
                    when_true,
                    when_false,
                },
            },
        )])))
    }
}
impl Driver<'_, '_, '_> {
    /// Values the path's settled values (pins, path-known values and its
    /// constants) give the derived atoms of the processing scope,
    /// three-valued: true with a satisfied rule, false with every rule dead,
    /// otherwise open. A rule an open value leaves possible orders its head
    /// after its premises; one dead on every message of the path does not.
    fn order_values(&mut self, s: &State) -> Result<Vec<Option<bool>>> {
        let mut v: Vec<Option<bool>> = (0..self.keys.len()).map(|a| Self::settled(s, a)).collect();
        let mut pending: Vec<A> = self
            .output_scope
            .iter()
            .copied()
            .filter(|&a| !self.input[a])
            .collect();
        while let Some(a) = pending.pop() {
            self.work.tick(1)?;
            if v[a].is_some() || self.input[a] {
                continue;
            }
            let mut value = Some(false);
            for r in &self.rules[a] {
                self.work.tick(r.body.len() + 1)?;
                if r.body.iter().any(|(b, p)| v[*b].is_some_and(|x| x != *p)) {
                    continue;
                }
                if r.body.iter().all(|(b, p)| v[*b] == Some(*p)) {
                    value = Some(true);
                    break;
                }
                value = None;
            }
            if value.is_some() {
                v[a] = value;
                pending.extend(self.readers[a].iter().copied().filter(|&r| !self.input[r]));
            }
        }
        Ok(v)
    }
    /// For each fact in `facts` not yet computed on the path, the facts of
    /// `facts` its live rules read (either polarity), reaching through derived
    /// atoms outside `facts` (the path never computes them: their value is not
    /// needed or not determined).
    fn fact_preds(
        &mut self,
        v: &[Option<bool>],
        facts: &Bits,
        s: &State,
    ) -> Result<BTreeMap<A, BTreeSet<A>>> {
        let live = |r: &IRule| !r.body.iter().any(|(b, p)| v[*b].is_some_and(|x| x != *p));
        // Atoms passed through, with their reach (Kosaraju over them).
        let through: Vec<A> = self
            .output_scope
            .iter()
            .copied()
            .filter(|&a| !self.input[a] && !facts.get(a))
            .collect();
        let index: BTreeMap<A, usize> = through.iter().enumerate().map(|(i, a)| (*a, i)).collect();
        let mut edges = vec![vec![]; through.len()];
        let mut direct = vec![BTreeSet::new(); through.len()];
        for (i, &a) in through.iter().enumerate() {
            for r in self.rules[a].iter().filter(|r| live(r)) {
                self.work.tick(r.body.len() + 1)?;
                for &(b, _) in &r.body {
                    if facts.get(b) {
                        direct[i].insert(b);
                    } else if let Some(&j) = index.get(&b) {
                        edges[i].push(j);
                    }
                }
            }
        }
        let component = components(&edges);
        let count = component.iter().max().map_or(0, |m| m + 1);
        let mut members = vec![vec![]; count];
        for (i, &c) in component.iter().enumerate() {
            members[c].push(i);
        }
        // Dependencies first: Kosaraju numbers them highest.
        let mut reach: Vec<BTreeSet<A>> = vec![BTreeSet::new(); count];
        for c in (0..count).rev() {
            let mut set = BTreeSet::new();
            for &i in &members[c] {
                set.extend(direct[i].iter().copied());
                for &j in &edges[i] {
                    if component[j] != c {
                        set.extend(reach[component[j]].iter().copied());
                    }
                }
            }
            self.work.tick(set.len() + 1)?;
            reach[c] = set;
        }
        let mut preds = BTreeMap::new();
        for a in 0..self.keys.len() {
            if !facts.get(a) || s.available.get(a) {
                continue;
            }
            let mut p = BTreeSet::new();
            for r in self.rules[a].iter().filter(|r| live(r)) {
                self.work.tick(r.body.len() + 1)?;
                for &(b, _) in &r.body {
                    if facts.get(b) {
                        p.insert(b);
                    } else if let Some(&j) = index.get(&b) {
                        p.extend(reach[component[j]].iter().copied());
                    }
                }
            }
            p.remove(&a);
            preds.insert(a, p);
        }
        Ok(preds)
    }
    /// Cycles of waits among the facts the path has not computed yet, those
    /// that others wait for first: a split settles the upstream cycle before
    /// the cycles reading it.
    fn wait_cycles(preds: &BTreeMap<A, BTreeSet<A>>) -> Vec<Vec<A>> {
        let open: Vec<A> = preds.keys().copied().collect();
        let at: BTreeMap<A, usize> = open.iter().enumerate().map(|(i, a)| (*a, i)).collect();
        let waits: Vec<Vec<usize>> = open
            .iter()
            .map(|a| preds[a].iter().filter_map(|b| at.get(b).copied()).collect())
            .collect();
        let component = components(&waits);
        let mut groups = BTreeMap::<usize, Vec<A>>::new();
        for (i, &c) in component.iter().enumerate() {
            groups.entry(c).or_default().push(open[i]);
        }
        // Kosaraju numbers the waited-for components highest.
        groups.into_values().rev().filter(|g| g.len() > 1).collect()
    }
    /// The order of the recorded facts on this path: the output cone's facts
    /// it computes or holds as constants (`facts`), each after the facts its
    /// live rules read. A cycle of waits that open values decide keeps its
    /// waits, and the path splits on an input below them once sequencing
    /// stops (unresolved without one); a cycle whose waits apply on every
    /// message of the path is settled together, unordered within.
    fn fact_order(&mut self, s: &State, targets: &[A]) -> Result<FactOrder> {
        let needed = self.needed(s, targets)?;
        let mut facts = Bits::new(self.keys.len());
        for &a in &self.record_list {
            if s.available.get(a) || needed.contains(&a) || Self::settled(s, a).is_some() {
                facts.set(a);
            }
        }
        let v = self.order_values(s)?;
        let mut preds = self.fact_preds(&v, &facts, s)?;
        let mut split = None;
        let mut fallback = None;
        let deep = s.depth >= self.options.max_split_depth;
        for cycle in Self::wait_cycles(&preds) {
            // One split at a time: other cycles are revisited in its arms.
            if split.is_some() {
                continue;
            }
            // Values the path's settled values determine: a member's node
            // then reads no other member's result.
            let settled = cycle.iter().all(|a| v[*a].is_some());
            match self.decide_cycle(s, &v, &facts, &cycle)? {
                // Out of splits: the waits stay, and the path is unresolved.
                Cycle::Input(_) if deep => {}
                Cycle::Input(c) if settled => split = Some((c, cycle.clone())),
                Cycle::Input(c) => fallback = fallback.or(Some((c, cycle.clone()))),
                // Open values decide which waits apply, and no input is
                // readable here: the waits stay, and the path is unresolved
                // unless another split settles them.
                Cycle::Open => {}
                // Members waiting on each other on every message of the
                // path still read each other's open values: the waits stay.
                Cycle::Fixed if !settled => {}
                // With settled values: settled together, unordered within.
                // Each member waits for what any member waits for outside,
                // and a reader of any member waits for all of them.
                Cycle::Fixed => {
                    let inside: BTreeSet<A> = cycle.iter().copied().collect();
                    let outside: BTreeSet<A> = cycle
                        .iter()
                        .flat_map(|a| preds[a].iter().copied())
                        .filter(|b| !inside.contains(b))
                        .collect();
                    for (a, p) in preds.iter_mut() {
                        if inside.contains(a) {
                            *p = outside.clone();
                        } else if p.iter().any(|b| inside.contains(b)) {
                            p.extend(inside.iter().copied());
                        }
                    }
                }
            }
        }
        Ok(FactOrder {
            preds: preds
                .into_iter()
                .filter(|(_, p)| !p.is_empty())
                .map(|(a, p)| (a, p.into_iter().collect()))
                .collect(),
            split,
            fallback,
        })
    }
    /// Which waits of `cycle` apply on this path. When its members wait on
    /// each other in a cycle through waits that apply on every message of
    /// the path, no order among them exists to keep (`Fixed`). Otherwise an
    /// input decides them: among the open readable inputs below the cycle's
    /// live rules, the one whose pins leave the cycle broken in the most
    /// arms, then remove the most waits inside it, then decide the most open
    /// atoms on the way; first in key order on ties. When no single input
    /// does any of these (an open value several inputs decide together), the
    /// first one in key order: its arms search again. With no readable
    /// input, `Open`.
    fn decide_cycle(
        &mut self,
        s: &State,
        v: &[Option<bool>],
        facts: &Bits,
        cycle: &[A],
    ) -> Result<Cycle> {
        if self.fixed_cycle(v, facts, cycle)? {
            return Ok(Cycle::Fixed);
        }
        let mut carried = vec![];
        let mut candidates = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut pending = cycle.to_vec();
        while let Some(a) = pending.pop() {
            if !seen.insert(a) {
                continue;
            }
            if v[a].is_none() {
                carried.push(a);
            }
            for r in &self.rules[a] {
                self.work.tick(r.body.len() + 1)?;
                if r.body.iter().any(|(b, p)| v[*b].is_some_and(|x| x != *p)) {
                    continue;
                }
                for &(b, _) in &r.body {
                    if self.input[b] {
                        if v[b].is_none() && self.readable_input(s, b) {
                            candidates.insert(b);
                        }
                    } else {
                        pending.push(b);
                    }
                }
            }
        }
        let Some(&first) = candidates.first() else {
            return Ok(Cycle::Open);
        };
        let inside: BTreeSet<A> = cycle.iter().copied().collect();
        let waits = |preds: &BTreeMap<A, BTreeSet<A>>| -> usize {
            cycle
                .iter()
                .map(|a| preds.get(a).map_or(0, |p| p.intersection(&inside).count()))
                .sum()
        };
        let before = {
            let p = self.fact_preds(v, facts, s)?;
            waits(&p)
        };
        let mut best: Option<((usize, usize, usize), A)> = None;
        for c in candidates
            .into_iter()
            .take(self.options.max_split_candidates.max(1))
        {
            let mut score = (0, 0, 0);
            for value in [true, false] {
                let child = self.pin(s, c, value)?;
                let cv = self.order_values(&child)?;
                score.2 += carried.iter().filter(|a| cv[**a].is_some()).count();
                let cp = self.fact_preds(&cv, facts, &child)?;
                score.1 += before - waits(&cp).min(before);
                let broken = Self::wait_cycles(&cp)
                    .iter()
                    .all(|g| !g.iter().any(|a| inside.contains(a)) || g.len() < 2);
                if broken {
                    score.0 += 1;
                }
            }
            if score != (0, 0, 0) && best.is_none_or(|(b, _)| score > b) {
                best = Some((score, c));
            }
        }
        Ok(Cycle::Input(best.map_or(first, |(_, c)| c)))
    }
    /// Whether the members of `cycle` wait on each other in one cycle
    /// through waits that apply on every message of the path: a live rule
    /// reads the fact (or reaches it through atoms the path does not record)
    /// with every other premise on the way holding already.
    fn fixed_cycle(&mut self, v: &[Option<bool>], facts: &Bits, cycle: &[A]) -> Result<bool> {
        let at: BTreeMap<A, usize> = cycle.iter().enumerate().map(|(i, a)| (*a, i)).collect();
        let mut waits = vec![vec![]; cycle.len()];
        for (i, &a) in cycle.iter().enumerate() {
            let mut seen = BTreeSet::new();
            let mut pending = vec![a];
            while let Some(c) = pending.pop() {
                if !seen.insert(c) {
                    continue;
                }
                for r in &self.rules[c] {
                    self.work.tick(r.body.len() + 1)?;
                    if r.body.iter().any(|(b, p)| v[*b].is_some_and(|x| x != *p)) {
                        continue;
                    }
                    for (n, &(b, _)) in r.body.iter().enumerate() {
                        let others = r
                            .body
                            .iter()
                            .enumerate()
                            .all(|(m, (d, q))| m == n || v[*d] == Some(*q));
                        if !others || self.input[b] {
                            continue;
                        }
                        if facts.get(b) {
                            waits[i].extend(at.get(&b).copied());
                        } else {
                            pending.push(b);
                        }
                    }
                }
            }
        }
        let component = components(&waits);
        Ok(component.iter().all(|c| *c == component[0]))
    }
}
/// Strongly connected component per node (Kosaraju, iterative).
fn components(edges: &[Vec<usize>]) -> Vec<usize> {
    let n = edges.len();
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    for start in 0..n {
        if seen[start] {
            continue;
        }
        let mut stack = vec![(start, 0)];
        seen[start] = true;
        while let Some((v, i)) = stack.pop() {
            if i < edges[v].len() {
                stack.push((v, i + 1));
                let w = edges[v][i];
                if !seen[w] {
                    seen[w] = true;
                    stack.push((w, 0));
                }
            } else {
                order.push(v);
            }
        }
    }
    let mut reverse = vec![vec![]; n];
    for (v, ws) in edges.iter().enumerate() {
        for w in ws {
            reverse[*w].push(v);
        }
    }
    let mut component = vec![usize::MAX; n];
    let mut next = 0;
    for &start in order.iter().rev() {
        if component[start] != usize::MAX {
            continue;
        }
        let mut stack = vec![start];
        component[start] = next;
        while let Some(v) = stack.pop() {
            for w in &reverse[v] {
                if component[*w] == usize::MAX {
                    component[*w] = next;
                    stack.push(*w);
                }
            }
        }
        next += 1;
    }
    component
}
/// The value of an expression with no reads: a constant, or no alternative.
fn constant_of(e: &IExpr) -> Option<bool> {
    match &e.nodes[e.root] {
        ITerm::Constant(v) => Some(*v),
        ITerm::Or(xs) if xs.is_empty() => Some(false),
        ITerm::And(xs) if xs.is_empty() => Some(true),
        _ => None,
    }
}
