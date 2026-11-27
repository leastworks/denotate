//! The path driver. On each runtime path (input pins): sequence ready
//! expressions, substitute constants the checker proves on the path (under H for
//! classification and processing, keeping a runtime check where a definition is
//! not implied), split on an input when stuck, and end in a terminal.
use super::*;
use q::PathStep;

type Step<T> = Result<std::result::Result<T, Problem>>;

#[derive(Debug, Clone)]
pub(super) struct State {
    pins: BTreeMap<AtomKey, bool>,
    available: BTreeSet<AtomKey>,
    /// Classification constants substituted on this path. At the leaf, exactly
    /// this set is either shown implied or checked at runtime; their bodies are
    /// sequenced so the checks can be evaluated.
    substituted: BTreeMap<AtomKey, bool>,
    /// Derived atoms computed from their rules alone, down to inputs (no
    /// substituted constant below them): every interpretation shares their
    /// value, so the plan may split on them and the checker may pin them.
    pure: BTreeSet<AtomKey>,
    /// Plan splits on this path (group-propagated pins do not count).
    depth: usize,
}
impl State {
    pub(super) fn entry(inputs: &BTreeSet<AtomKey>) -> Self {
        Self {
            pins: BTreeMap::new(),
            available: inputs.clone(),
            substituted: BTreeMap::new(),
            pure: BTreeSet::new(),
            depth: 0,
        }
    }
    fn path(&self) -> PathFacts {
        self.pins.iter().map(|(k, v)| (k.clone(), *v)).collect()
    }
    fn pinned(&self, on: &AtomKey, value: bool) -> Self {
        let mut s = self.clone();
        s.pins.insert(on.clone(), value);
        s
    }
}
pub(super) struct Driver<'e, 'o, 'w> {
    pub engine: &'e q::Engine,
    pub atoms: BTreeMap<AtomKey, GroundAtom>,
    pub keys_of: BTreeMap<GroundAtom, AtomKey>,
    pub rules: BTreeMap<AtomKey, Vec<Rule>>,
    pub inputs: BTreeSet<AtomKey>,
    pub hypothesis: Option<AtomKey>,
    pub class_targets: BTreeSet<AtomKey>,
    pub class_scope: BTreeSet<AtomKey>,
    pub output_scope: BTreeSet<AtomKey>,
    pub outputs: BTreeSet<AtomKey>,
    pub output_atoms: BTreeSet<GroundAtom>,
    pub options: &'o Options,
    pub work: Work<'w>,
    pub nodes: usize,
    pub calls: usize,
    pub splits: usize,
    /// W's at-most-one / exactly-one input groups, propagated by `pin`.
    pub groups: Vec<(bool, Vec<AtomKey>)>,
    /// Problems on paths already explored; siblings continue (at most 16 recorded).
    pub problems: Vec<Problem>,
    pub omitted_problems: usize,
    /// Paths that ended without a problem.
    pub resolved: usize,
    /// Inside a local split's arms: no nested local split.
    pub in_local: bool,
}
impl Driver<'_, '_, '_> {
    fn runtime(&self, s: &State) -> q::RuntimePath {
        s.pins
            .iter()
            .map(|(k, v)| (self.atoms[k].clone(), *v))
            .collect()
    }
    fn oracle(
        &mut self,
        s: &State,
        outputs: Option<&BTreeSet<GroundAtom>>,
        hypothesis: bool,
    ) -> Result<PathStep> {
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
        let path = self.runtime(s);
        self.engine.planning_path_step(&path, outputs, hypothesis)
    }
    /// The rules of `k` on this path: a rule with a literal its pins falsify is
    /// dead, and literals they satisfy are dropped.
    fn simplified(&mut self, k: &AtomKey, s: &State) -> Result<Vec<Rule>> {
        let mut out = vec![];
        for r in self.rules.get(k).into_iter().flatten() {
            self.work.tick(r.body.len() + 1)?;
            if r.body
                .iter()
                .any(|(a, p)| s.pins.get(a).is_some_and(|v| v != p))
            {
                continue;
            }
            let mut r = r.clone();
            r.body.retain(|(a, _)| !s.pins.contains_key(a));
            out.push(r);
        }
        Ok(out)
    }
    fn emit(&mut self, nodes: &mut BTreeMap<AtomKey, Node>, node: Node) -> Result<()> {
        room(self.nodes, self.options.max_nodes, "nodes")?;
        self.nodes += 1;
        nodes.insert(node.id.clone(), node);
        Ok(())
    }
    /// Unavailable atoms the targets still need on this path.
    fn needed(&mut self, s: &State, targets: &BTreeSet<AtomKey>) -> Result<BTreeSet<AtomKey>> {
        let mut pending: Vec<_> = targets
            .iter()
            .filter(|k| !s.available.contains(*k))
            .cloned()
            .collect();
        let mut needed = BTreeSet::new();
        while let Some(k) = pending.pop() {
            self.work.tick(1)?;
            if s.available.contains(&k) || !needed.insert(k.clone()) {
                continue;
            }
            for r in self.simplified(&k, s)? {
                pending.extend(r.body.iter().map(|(a, _)| a.clone()));
            }
        }
        Ok(needed)
    }
    /// Substitute every proved constant not yet computed on this path, before
    /// sequencing: no atom of the substituted set is then computed from its
    /// rules, so `planning_discharged` is asked about exactly what the plan uses.
    fn substitute(
        &mut self,
        s: &mut State,
        constants: &BTreeMap<AtomKey, bool>,
        mut processing: Option<&mut BTreeMap<AtomKey, bool>>,
        nodes: &mut BTreeMap<AtomKey, Node>,
    ) -> Result<()> {
        for (k, v) in constants {
            if s.available.contains(k) {
                continue;
            }
            let rs = self.rules.get(k).cloned().unwrap_or_default();
            self.emit(nodes, constant_node(k, *v, &rs))?;
            s.available.insert(k.clone());
            match processing.as_deref_mut() {
                Some(map) => map.insert(k.clone(), *v),
                None => s.substituted.insert(k.clone(), *v),
            };
        }
        Ok(())
    }
    /// Sequence the targets (and, for classification, the bodies of the path's
    /// substituted constants, so their checks can be evaluated) by expressions.
    /// Returns the atoms still needed (empty when done).
    fn settle(
        &mut self,
        s: &mut State,
        targets: &BTreeSet<AtomKey>,
        classification: bool,
        nodes: &mut BTreeMap<AtomKey, Node>,
    ) -> Result<Vec<AtomKey>> {
        // Stuck atoms whose local split failed in this pass (not retried).
        let mut tried = BTreeSet::new();
        loop {
            let mut all = targets.clone();
            let bodies: Vec<_> = if classification {
                s.substituted.keys().cloned().collect()
            } else {
                vec![]
            };
            for k in bodies {
                for r in self.simplified(&k, s)? {
                    all.extend(r.body.iter().map(|(a, _)| a.clone()));
                }
            }
            // Incremental topological pass: rules simplified once, a count of
            // unavailable body atoms per atom, a queue of atoms with none.
            let needed = self.needed(s, &all)?;
            if needed.is_empty() {
                return Ok(vec![]);
            }
            let mut rules = BTreeMap::new();
            let mut missing = BTreeMap::new();
            let mut readers: BTreeMap<AtomKey, Vec<AtomKey>> = BTreeMap::new();
            for k in &needed {
                let rs = self.simplified(k, s)?;
                let deps: BTreeSet<_> = rs
                    .iter()
                    .flat_map(|r| r.body.iter().map(|(a, _)| a.clone()))
                    .filter(|a| !s.available.contains(a))
                    .collect();
                for d in &deps {
                    readers.entry(d.clone()).or_default().push(k.clone());
                }
                missing.insert(k.clone(), deps.len());
                rules.insert(k.clone(), rs);
            }
            let mut ready: Vec<_> = missing
                .iter()
                .filter(|(_, n)| **n == 0)
                .map(|(k, _)| k.clone())
                .collect();
            while let Some(k) = ready.pop() {
                self.work.tick(1)?;
                if s.available.contains(&k) {
                    continue;
                }
                let rs = &rules[&k];
                let Some(e) = crate::search::expression(rs, &s.available, &mut self.work)? else {
                    continue;
                };
                // Pure: every live rule (not only the expression the plan
                // uses) reads inputs and pure atoms, so the atom's live
                // definition is acyclic on this path down to inputs.
                if self.reads_pure(rs, s) {
                    s.pure.insert(k.clone());
                }
                let rs = rs.clone();
                self.emit(nodes, compute_node(&k, e, &rs))?;
                s.available.insert(k.clone());
                for r in readers.get(&k).into_iter().flatten() {
                    let n = missing.get_mut(r).unwrap();
                    *n -= 1;
                    if *n == 0 {
                        ready.push(r.clone());
                    }
                }
            }
            let needed: BTreeSet<_> = needed
                .into_iter()
                .filter(|k| !s.available.contains(k))
                .collect();
            if needed.is_empty() {
                // Checked bodies may have grown the target set: recompute.
                if classification && !s.substituted.is_empty() {
                    continue;
                }
                return Ok(vec![]);
            }
            let needed: Vec<_> = needed.into_iter().collect();
            if self.local_split(s, &needed, &mut tried, nodes)? {
                continue;
            }
            return Ok(needed);
        }
    }
    /// Unsequenced atoms of `scope` on an odd loop (then no interpretation need
    /// extend the computed values).
    fn odd_remainder(&mut self, s: &State, scope: &BTreeSet<AtomKey>) -> Result<Vec<AtomKey>> {
        let rest: Vec<_> = scope
            .iter()
            .filter(|k| !s.available.contains(*k) && self.rules.contains_key(*k))
            .cloned()
            .collect();
        let index: BTreeMap<_, _> = rest
            .iter()
            .enumerate()
            .map(|(i, k)| (k.clone(), i))
            .collect();
        // Parity-doubled graph: (atom, parity) -> (body atom, parity ^ negative).
        let n = rest.len() * 2;
        let mut edges = vec![vec![]; n];
        for (i, k) in rest.iter().enumerate() {
            for r in self.simplified(k, s)? {
                for (a, p) in &r.body {
                    if let Some(j) = index.get(a) {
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
            .map(|(_, k)| k.clone())
            .collect())
    }
    fn dependencies(
        &mut self,
        s: &State,
        atoms: &[AtomKey],
    ) -> Result<Vec<(AtomKey, AtomKey, bool)>> {
        let mut out = vec![];
        for k in atoms {
            for r in self.simplified(k, s)? {
                out.extend(r.body.iter().map(|(a, p)| (k.clone(), a.clone(), *p)));
            }
        }
        Ok(out)
    }
    /// An unpinned input whose value lets stuck atoms sequence in at least one
    /// arm; the most such atoms over both arms, then the first in key order.
    /// Pin `on`, propagating W's input groups: a member set true sets its
    /// siblings false; an exactly-one group with one member left sets it true.
    fn pin(&mut self, s: &State, on: &AtomKey, value: bool) -> Result<State> {
        let mut child = s.pinned(on, value);
        loop {
            let mut changed = false;
            for (exact, members) in &self.groups {
                self.work.tick(members.len())?;
                if members.iter().any(|m| child.pins.get(m) == Some(&true)) {
                    for m in members {
                        if !child.pins.contains_key(m) {
                            child.pins.insert(m.clone(), false);
                            changed = true;
                        }
                    }
                } else if *exact {
                    let open: Vec<_> = members
                        .iter()
                        .filter(|m| !child.pins.contains_key(*m))
                        .collect();
                    if open.len() == 1 && members.iter().all(|m| child.pins.get(m) != Some(&true)) {
                        child.pins.insert(open[0].clone(), true);
                        changed = true;
                    }
                }
            }
            if !changed {
                return Ok(child);
            }
        }
    }
    /// An unpinned input, or a pure computed atom, whose value cuts the stuck
    /// atoms' rules or lets them sequence in at least one arm; the most rules
    /// killed plus atoms sequenced over both arms, then the first in key order.
    fn split_input(&mut self, s: &State, stuck: &[AtomKey]) -> Result<Option<AtomKey>> {
        if s.depth >= self.options.max_split_depth {
            return Ok(None);
        }
        let (candidates, seen) = self.candidates(s, stuck)?;
        let stuck: BTreeSet<_> = stuck.iter().cloned().collect();
        let mut best: Option<(usize, AtomKey)> = None;
        for i in candidates
            .into_iter()
            .take(self.options.max_split_candidates)
        {
            let mut score = 0;
            for value in [true, false] {
                let mut child = self.pin(s, &i, value)?;
                for k in &seen {
                    let before = self.simplified(k, s)?.len();
                    score += before - self.simplified(k, &child)?.len();
                }
                let mut scratch = BTreeMap::new();
                let before = child.available.len();
                // Structural only: no constants, no checker call.
                let saved = self.nodes;
                self.settle(&mut child, &stuck, false, &mut scratch)?;
                self.nodes = saved;
                score += child.available.len() - before;
            }
            if score > 0 && best.as_ref().is_none_or(|(b, _)| score > *b) {
                best = Some((score, i));
            }
        }
        Ok(best.map(|(_, i)| i))
    }
    /// Unpinned inputs and pure computed atoms in the rules the stuck atoms
    /// still need, with the atoms of that closure.
    fn candidates(
        &mut self,
        s: &State,
        stuck: &[AtomKey],
    ) -> Result<(BTreeSet<AtomKey>, BTreeSet<AtomKey>)> {
        let mut candidates = BTreeSet::new();
        let mut seen = BTreeSet::new();
        let mut pending: Vec<_> = stuck.to_vec();
        while let Some(k) = pending.pop() {
            self.work.tick(1)?;
            if !seen.insert(k.clone()) {
                continue;
            }
            for r in self.simplified(&k, s)? {
                for (a, _) in &r.body {
                    if s.pins.contains_key(a) {
                        continue;
                    }
                    if self.inputs.contains(a) || s.pure.contains(a) {
                        candidates.insert(a.clone());
                    } else if !s.available.contains(a) {
                        pending.push(a.clone());
                    }
                }
            }
        }
        Ok((candidates, seen))
    }
    /// A local split: if pinning a candidate lets stuck atoms sequence in both
    /// arms (structurally, no constants), compute them in place as
    /// `if c then e1 else e2`; each arm's expression is exact for the messages
    /// in that arm, so the combination is exact for all. No plan branch, so
    /// independent guarded cycles (one per element, say) stay linear.
    fn local_split(
        &mut self,
        s: &mut State,
        stuck: &[AtomKey],
        tried: &mut BTreeSet<AtomKey>,
        nodes: &mut BTreeMap<AtomKey, Node>,
    ) -> Result<bool> {
        if self.in_local {
            return Ok(false);
        }
        // Per stuck atom, with arms that sequence only its own closure: guarded
        // cycles are usually local (one element's), so this stays cheap.
        for x in stuck {
            if !tried.insert(x.clone()) {
                continue;
            }
            let (candidates, _) = self.candidates(s, std::slice::from_ref(x))?;
            let targets = BTreeSet::from([x.clone()]);
            for c in candidates
                .into_iter()
                .take(self.options.max_split_candidates)
            {
                let saved = self.nodes;
                self.in_local = true;
                let mut arms = vec![];
                for value in [true, false] {
                    let result = self.pin(s, &c, value).and_then(|mut child| {
                        let mut scratch = BTreeMap::new();
                        self.settle(&mut child, &targets, false, &mut scratch)
                            .map(|_| scratch)
                    });
                    match result {
                        // Only atoms both arms compute are emitted: if the first
                        // arm leaves x open, the second cannot help.
                        Ok(scratch) if value && !scratch.contains_key(x) => break,
                        Ok(scratch) => arms.push(scratch),
                        Err(e) => {
                            self.in_local = false;
                            self.nodes = saved;
                            return Err(e);
                        }
                    }
                }
                self.in_local = false;
                self.nodes = saved;
                if arms.len() == 2 && self.combine(s, &c, &arms[0], &arms[1], nodes)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
    /// Emit, as `if c then .. else ..`, every atom both arms computed whose
    /// combined expression reads only available values. True if any.
    fn combine(
        &mut self,
        s: &mut State,
        c: &AtomKey,
        t: &BTreeMap<AtomKey, Node>,
        f: &BTreeMap<AtomKey, Node>,
        nodes: &mut BTreeMap<AtomKey, Node>,
    ) -> Result<bool> {
        let mut emitted = false;
        let mut done = vec![];
        loop {
            let mut progress = false;
            for (k, tn) in t {
                self.work.tick(1)?;
                if s.available.contains(k) {
                    continue;
                }
                let Some(fn_) = f.get(k) else { continue };
                let (
                    Operation::Compute { expression: te, .. },
                    Operation::Compute { expression: fe, .. },
                ) = (&tn.operation, &fn_.operation)
                else {
                    continue;
                };
                let e = conditional(c, te, fe);
                if !dependencies(&e).iter().all(|d| s.available.contains(d)) {
                    continue;
                }
                let rs = self.rules.get(k).cloned().unwrap_or_default();
                self.emit(nodes, compute_node(k, e, &rs))?;
                s.available.insert(k.clone());
                done.push(k.clone());
                progress = true;
                emitted = true;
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
        for k in &done {
            rules.insert(k.clone(), self.simplified(k, s)?);
        }
        let mut together: BTreeSet<AtomKey> = done.into_iter().collect();
        loop {
            let drop: Vec<_> = together
                .iter()
                .filter(|k| {
                    rules[*k].iter().flat_map(|r| r.body.iter()).any(|(a, _)| {
                        !(self.inputs.contains(a) || s.pure.contains(a) || together.contains(a))
                    })
                })
                .cloned()
                .collect();
            if drop.is_empty() {
                break;
            }
            for k in drop {
                together.remove(&k);
            }
        }
        s.pure.extend(together);
        Ok(emitted)
    }
    /// Every body atom of these (path-simplified) rules is an input or pure.
    fn reads_pure(&self, rules: &[Rule], s: &State) -> bool {
        rules
            .iter()
            .flat_map(|r| r.body.iter())
            .all(|(a, _)| self.inputs.contains(a) || s.pure.contains(a))
    }
    /// Keep a path's problem and let its siblings continue.
    pub(super) fn record(&mut self, p: Problem) {
        if self.problems.len() < 16 {
            self.problems.push(p);
        } else {
            self.omitted_problems += 1;
        }
    }
    fn unresolved(&mut self, phase: &'static str, s: &State, atoms: Vec<AtomKey>) -> Step<()> {
        let dependencies = self.dependencies(s, &atoms)?;
        Ok(Err(Problem::Unresolved {
            phase,
            path: s.path(),
            atoms,
            dependencies,
        }))
    }
    pub(super) fn classify(&mut self, mut s: State) -> Step<Region> {
        let mut nodes = BTreeMap::new();
        let Some(h) = self.hypothesis.clone() else {
            // No H: every permitted message is accepted.
            let accepted = match self.accept(s)? {
                Ok(a) => a,
                Err(p) => return Ok(Err(p)),
            };
            return Ok(Ok(Region {
                nodes,
                next: Next::Leaf {
                    checks: vec![],
                    terminal: Terminal::Accept,
                    accepted: Some(Box::new(accepted)),
                },
            }));
        };
        let constants = match self.oracle(&s, None, true)? {
            PathStep::Empty => {
                self.resolved += 1;
                return Ok(Ok(Region {
                    nodes,
                    next: Next::Leaf {
                        checks: vec![],
                        terminal: Terminal::Reject,
                        accepted: None,
                    },
                }));
            }
            PathStep::Inconclusive(cause) => {
                return Ok(Err(Problem::PathInconclusive {
                    path: s.path(),
                    cause,
                }));
            }
            PathStep::Forced { constants } => self.keyed(constants)?,
        };
        self.substitute(&mut s, &constants, None, &mut nodes)?;
        let targets = self.class_targets.clone();
        let stuck = self.settle(&mut s, &targets, true, &mut nodes)?;
        if stuck.is_empty() {
            let scope = self.class_scope.clone();
            let odd = self.odd_remainder(&s, &scope)?;
            if !odd.is_empty() {
                return Ok(self
                    .unresolved("classification", &s, odd)?
                    .map(|()| unreachable!()));
            }
            // Exactly the substituted set: implied, or every definition checked.
            let substituted = s.substituted.clone();
            let checked = !substituted.is_empty()
                && match self.discharged(&s, None, true, &substituted)? {
                    q::Discharge::Implied => false,
                    q::Discharge::NotImplied => true,
                    q::Discharge::Inconclusive(cause) => {
                        return Ok(Err(Problem::PathInconclusive {
                            path: s.path(),
                            cause,
                        }));
                    }
                };
            let mut checks = vec![];
            for (k, v) in substituted.into_iter().filter(|_| checked) {
                let rs = self.simplified(&k, &s)?;
                match crate::search::expression(&rs, &s.available, &mut self.work)? {
                    Some(definition) => checks.push(Check {
                        atom: k,
                        value: v,
                        definition,
                    }),
                    None => {
                        return Ok(self
                            .unresolved("classification", &s, vec![k])?
                            .map(|()| unreachable!()));
                    }
                }
            }
            let accepted = match self.accept(s)? {
                Ok(a) => a,
                Err(p) => return Ok(Err(p)),
            };
            return Ok(Ok(Region {
                nodes,
                next: Next::Leaf {
                    checks,
                    terminal: Terminal::Test(h),
                    accepted: Some(Box::new(accepted)),
                },
            }));
        }
        let Some(on) = self.split_input(&s, &stuck)? else {
            return Ok(self
                .unresolved("classification", &s, stuck)?
                .map(|()| unreachable!()));
        };
        room(self.splits, self.options.max_splits, "splits")?;
        self.splits += 1;
        let arm = |this: &mut Self, value: bool| -> Result<Region> {
            let mut child = this.pin(&s, &on, value)?;
            child.depth += 1;
            Ok(match this.classify(child)? {
                Ok(r) => r,
                Err(p) => {
                    this.record(p);
                    Region {
                        nodes: BTreeMap::new(),
                        next: Next::Leaf {
                            checks: vec![],
                            terminal: Terminal::Reject,
                            accepted: None,
                        },
                    }
                }
            })
        };
        let then = arm(self, true)?;
        let otherwise = arm(self, false)?;
        Ok(Ok(Region {
            nodes,
            next: Next::Split {
                on,
                then: Box::new(then),
                otherwise: Box::new(otherwise),
            },
        }))
    }
    /// Proved constants by key. H itself is never substituted: it is computed
    /// from its definition and tested.
    fn keyed(&mut self, constants: Vec<(GroundAtom, bool)>) -> Result<BTreeMap<AtomKey, bool>> {
        let mut out = BTreeMap::new();
        for (a, v) in constants {
            self.work.tick(1)?;
            if let Some(k) = self.keys_of.get(&a) {
                if !self.inputs.contains(k) && self.hypothesis.as_ref() != Some(k) {
                    out.insert(k.clone(), v);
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
        substituted: &BTreeMap<AtomKey, bool>,
    ) -> Result<q::Discharge> {
        room(self.calls, self.options.max_oracle_calls, "oracle calls")?;
        self.calls += 1;
        let path = self.runtime(s);
        let constants: Vec<_> = substituted
            .iter()
            .map(|(k, v)| (self.atoms[k].clone(), *v))
            .collect();
        self.engine
            .planning_discharged(&path, outputs, hypothesis, &constants)
    }
    /// Processing for an accepted leaf's path; checks from classification stay
    /// in force, and only constants with implied definitions are substituted.
    fn accept(&mut self, mut s: State) -> Step<Accepted> {
        let mut nodes = BTreeMap::new();
        let outputs = self.output_atoms.clone();
        let hypothesis = self.hypothesis.is_some();
        let constants = match self.oracle(&s, Some(&outputs), hypothesis)? {
            PathStep::Empty => {
                // Reachable by an accepted message at all?
                let reach = if hypothesis {
                    self.oracle(&s, None, true)?
                } else {
                    self.oracle(&s, Some(&BTreeSet::new()), false)?
                };
                if matches!(reach, PathStep::Empty) {
                    self.resolved += 1;
                }
                return Ok(match reach {
                    PathStep::Empty => Ok(Accepted {
                        nodes,
                        next: AcceptedNext::Unreachable,
                    }),
                    PathStep::Inconclusive(cause) => Err(Problem::PathInconclusive {
                        path: s.path(),
                        cause,
                    }),
                    PathStep::Forced { .. } => Err(Problem::MeaningFailure { path: s.path() }),
                });
            }
            PathStep::Inconclusive(cause) => {
                return Ok(Err(Problem::PathInconclusive {
                    path: s.path(),
                    cause,
                }));
            }
            PathStep::Forced { constants } => self.keyed(constants)?,
        };
        let targets = self.outputs.clone();
        // With the proved constants first; if their substitution is not implied
        // (nothing may reject after acceptance), again without them.
        let entry = (s.clone(), nodes.clone(), self.nodes);
        let mut stuck = vec![];
        for substitute in [true, false] {
            (s, nodes, self.nodes) = entry.clone();
            let mut substituted = BTreeMap::new();
            if substitute {
                if constants.is_empty() {
                    continue;
                }
                self.substitute(&mut s, &constants, Some(&mut substituted), &mut nodes)?;
            }
            stuck = self.settle(&mut s, &targets, false, &mut nodes)?;
            if !stuck.is_empty() {
                if substitute {
                    continue;
                }
                break;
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
                    q::Discharge::Inconclusive(cause) => {
                        return Ok(Err(Problem::PathInconclusive {
                            path: s.path(),
                            cause,
                        }));
                    }
                }
            }
            self.resolved += 1;
            return Ok(Ok(Accepted {
                nodes,
                next: AcceptedNext::Return,
            }));
        }
        let Some(on) = self.split_input(&s, &stuck)? else {
            return Ok(self
                .unresolved("processing", &s, stuck)?
                .map(|()| unreachable!()));
        };
        room(self.splits, self.options.max_splits, "splits")?;
        self.splits += 1;
        let arm = |this: &mut Self, value: bool| -> Result<Accepted> {
            let mut child = this.pin(&s, &on, value)?;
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
        Ok(Ok(Accepted {
            nodes,
            next: AcceptedNext::Split {
                on,
                then: Box::new(then),
                otherwise: Box::new(otherwise),
            },
        }))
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

/// `if c then t else f` as one expression; both arms are evaluated.
fn conditional(c: &AtomKey, t: &Expression, f: &Expression) -> Expression {
    let mut nodes = t.nodes.clone();
    let off = nodes.len();
    for n in &f.nodes {
        nodes.push(match n {
            Term::Constant(v) => Term::Constant(*v),
            Term::Read(k) => Term::Read(k.clone()),
            Term::Not(i) => Term::Not(i + off),
            Term::And(xs) => Term::And(xs.iter().map(|i| i + off).collect()),
            Term::Or(xs) => Term::Or(xs.iter().map(|i| i + off).collect()),
            Term::If {
                atom,
                when_true,
                when_false,
            } => Term::If {
                atom: atom.clone(),
                when_true: when_true + off,
                when_false: when_false + off,
            },
        });
    }
    nodes.push(Term::If {
        atom: c.clone(),
        when_true: t.root,
        when_false: f.root + off,
    });
    let root = nodes.len() - 1;
    Expression { nodes, root }
}
