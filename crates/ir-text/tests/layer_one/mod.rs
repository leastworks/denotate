#![allow(dead_code)]
//! Shared layer-1 harness for completion plans (plan 010). Each permitted
//! assignment runs in both orders. The verdict agrees with the checker on H's
//! cone, with no-meaning and ambiguity refused before export. Every proof step
//! is checked against its pre-step context, every settled value agrees with
//! its fact's rules where the run's values decide them (a true choice under
//! H on a rejected run needs only `d ⇒ B ∨ ¬H`), and an accepted or
//! hypothesis-free complete run extends to a whole-program interpretation.
use denotate_check::{AtomKey, GroundAtom, Limits, completion_query::*};
use denotate_ir_text::*;
use denotate_plan::{
    Options, Order,
    completion::{Block, Build, End, Execution, Outcome, Plan, Planner, Step},
};
use std::collections::{BTreeMap, BTreeSet};

pub fn loaded(text: &str) -> LoadedProgram {
    let s = SourceFile::new("file:///layer-one.den", 1, text);
    load(
        &ProgramMembership::single("layer-one", [s.uri.clone()]),
        &[s],
    )
    .unwrap()
}
pub fn ground(p: &LoadedProgram, relation: &str, args: &[&str]) -> GroundAtom {
    GroundAtom::new(
        p.corpus
            .relations()
            .find(|r| r.name == relation)
            .unwrap()
            .id,
        args.iter()
            .map(|n| p.corpus.constants().find(|c| c.name == *n).unwrap().id),
    )
}
pub fn key(p: &LoadedProgram, relation: &str, args: &[&str]) -> AtomKey {
    AtomKey::from_atom(&p.keys, &ground(p, relation, args)).unwrap()
}
pub fn label(k: &AtomKey) -> String {
    let rel = denotate_plan::atom_json(k)["relation"]["named"]["name"]
        .as_str()
        .unwrap_or("?")
        .to_owned();
    let args: Vec<String> = k
        .arguments
        .iter()
        .map(|c| {
            serde_json::from_str::<(String, String)>(&c.name)
                .map(|(_, n)| n)
                .unwrap_or_else(|_| c.name.to_string())
        })
        .collect();
    if args.is_empty() {
        rel
    } else {
        format!("{rel}({})", args.join(","))
    }
}

pub fn prepared(p: &LoadedProgram) -> Engine {
    let Preparation::Ready(engine) = Engine::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        QueryLimits::default(),
    )
    .unwrap() else {
        panic!("not prepared")
    };
    engine
}
/// Every complete observation of a tiny program (no input assumptions).
pub fn observations(engine: &Engine) -> Vec<BTreeMap<GroundAtom, bool>> {
    let inputs: Vec<GroundAtom> = engine.original_program().input_atoms().cloned().collect();
    assert!(inputs.len() <= 12, "too many inputs to enumerate");
    (0..(1u32 << inputs.len()))
        .map(|bits| {
            inputs
                .iter()
                .enumerate()
                .map(|(i, a)| (a.clone(), bits & (1 << i) != 0))
                .collect()
        })
        .collect()
}

pub fn build(p: &LoadedProgram, options: &Options) -> Build {
    Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build(options)
    .unwrap()
}
pub fn ready(p: &LoadedProgram, options: &Options) -> Plan {
    match build(p, options) {
        Build::Ready(plan) => plan,
        other => panic!("not ready: {other:#?}"),
    }
}

/// The program's atoms and original rules, by key.
pub struct Program {
    pub atoms: BTreeMap<AtomKey, GroundAtom>,
    pub rules: BTreeMap<AtomKey, Vec<Vec<(AtomKey, bool)>>>,
}
impl Program {
    pub fn new(p: &LoadedProgram, e: &Engine) -> Self {
        let g = e.original_program();
        let k = |a: &GroundAtom| AtomKey::from_atom(&p.keys, a).unwrap();
        let mut atoms = BTreeMap::new();
        let mut rules = BTreeMap::<AtomKey, Vec<_>>::new();
        for a in g.input_atoms() {
            atoms.insert(k(a), a.clone());
        }
        let v = p.corpus.verifications().next().unwrap();
        if let Some(h) = v.options.hypothesis {
            let h = GroundAtom::new(h, []);
            atoms.insert(k(&h), h);
        }
        for r in g.rules() {
            atoms.insert(k(&r.head.atom), r.head.atom.clone());
            let mut body = vec![];
            for l in &r.body {
                atoms.insert(k(&l.term.atom), l.term.atom.clone());
                body.push((
                    k(&l.term.atom),
                    l.polarity == denotate_check::Polarity::Positive,
                ));
            }
            rules.entry(k(&r.head.atom)).or_default().push(body);
        }
        Self { atoms, rules }
    }
    /// The fact's original rules on these values: `None` if an unset fact
    /// decides them.
    pub fn definition(&self, fact: &AtomKey, values: &BTreeMap<AtomKey, bool>) -> Option<bool> {
        let mut undecided = false;
        for body in self.rules.get(fact).into_iter().flatten() {
            let mut holds = Some(true);
            for (b, p) in body {
                match values.get(b) {
                    Some(v) if v != p => {
                        holds = Some(false);
                        break;
                    }
                    Some(_) => {}
                    None => holds = None,
                }
            }
            match holds {
                Some(true) => return Some(true),
                None => undecided = true,
                Some(false) => {}
            }
        }
        (!undecided).then_some(false)
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Verdict {
    Accepted,
    Rejected,
}
/// Runs the plan on one permitted assignment in both orders and validates
/// the run. Returns the semantic-order run.
pub fn validate(
    e: &Engine,
    program: &Program,
    plan: &Plan,
    observation: &BTreeMap<GroundAtom, bool>,
) -> std::result::Result<(Verdict, Execution), String> {
    let path = PlanPath {
        inputs: observation.clone(),
        ..Default::default()
    };
    let run = |w: &BTreeMap<GroundAtom, bool>, order| {
        let inputs = plan
            .inputs()
            .iter()
            .map(|k| (k.clone(), w[&program.atoms[k]]))
            .collect();
        plan.execute(&inputs, order, 1 << 20)
            .map_err(|e| format!("{e:?}"))
    };
    let first = run(observation, Order::Semantic)?;
    let second = run(observation, Order::ReverseSemantic)?;
    if first.values != second.values || first.outcome != second.outcome {
        return Err("the two orders disagree".into());
    }
    // The checker's verdict on H's cone: no meaning and ambiguity must have
    // blocked export.
    let expected = match plan.hypothesis() {
        None => Verdict::Accepted,
        Some(h) => {
            let h = program.atoms[h].clone();
            if !decided(
                "classification existence",
                e.plan_exists(&path, &[h.clone()], &[], PlanHypothesis::Omitted)
                    .unwrap(),
            )? {
                return Err("exported over classification no-meaning".into());
            }
            match e
                .planning_ambiguity(observation, None, None, &Default::default())
                .unwrap()
            {
                PathAmbiguity::None => {}
                PathAmbiguity::Pair { differing, .. } => {
                    return Err(format!("exported over an ambiguity in {differing:?}"));
                }
                PathAmbiguity::Inconclusive(c) => {
                    return Err(format!(
                        "ambiguity query cut off: {} {}",
                        c.phase, c.resource
                    ));
                }
            }
            if decided(
                "acceptance",
                e.plan_exists(&path, &[h], &[], PlanHypothesis::Holds)
                    .unwrap(),
            )? {
                Verdict::Accepted
            } else {
                Verdict::Rejected
            }
        }
    };
    let verdict = match first.outcome {
        Outcome::Accepted | Outcome::Complete => Verdict::Accepted,
        Outcome::Rejected => Verdict::Rejected,
    };
    if verdict != expected {
        return Err(format!("verdict {verdict:?}, checker {expected:?}"));
    }
    // The designated choices under H this run took (its active arms): in
    // a question that leaves H open, each needs only `d ⇒ B ∨ ¬H`.
    let chosen: BTreeSet<&AtomKey> = first
        .proofs
        .iter()
        .filter(|p| p.hypothesis)
        .map(|p| &p.fact)
        .collect();
    // Each proof step on this run, against the facts it relied on before it.
    for proof in first
        .proofs
        .iter()
        .chain(second.proofs.iter().filter(|p| !first.proofs.contains(p)))
    {
        let fact = program.atoms[&proof.fact].clone();
        let context: Vec<(GroundAtom, bool)> = proof
            .context
            .iter()
            .map(|(k, v)| (program.atoms[k].clone(), *v))
            .collect();
        // The proof's own scope: an ordinary proof on its cone, check 1 with
        // H holding, check 2 with H's equations and its truth open. Earlier
        // choices in the context, and a proposed one, are relaxed.
        let relaxed: Vec<GroundAtom> = proof
            .context
            .keys()
            .filter(|k| chosen.contains(k))
            .chain(proof.hypothesis.then_some(&proof.fact))
            .map(|k| program.atoms[k].clone())
            .collect();
        let sat = |on: &PlanPath, value: Option<bool>, hypothesis: PlanHypothesis| {
            let mut literals = context.clone();
            literals.extend(value.map(|v| (fact.clone(), v)));
            let on = PlanPath {
                chosen: relaxed.clone(),
                ..on.clone()
            };
            match e
                .plan_exists(&on, std::slice::from_ref(&fact), &literals, hypothesis)
                .unwrap()
            {
                Search::Exists(_) => Ok(true),
                Search::None => Ok(false),
                other => Err(format!("inconclusive proof check: {other:?}")),
            }
        };
        let label = label(&proof.fact);
        let valid = if proof.hypothesis {
            // An H witness on a different assignment must execute the same
            // proof site. These exhaustive controls have small input domains.
            let mut witnessed = sat(&path, None, PlanHypothesis::Holds)?;
            if !witnessed {
                for w in observations(e) {
                    let other = PlanPath {
                        inputs: w,
                        ..Default::default()
                    };
                    if sat(&other, None, PlanHypothesis::Holds)?
                        && run(&other.inputs, Order::Semantic)?.proofs.contains(proof)
                    {
                        witnessed = true;
                        break;
                    }
                }
            }
            // Check 2 is replayed only where it was proved; a promised
            // choice rests on the designation.
            witnessed
                && !sat(&path, Some(!proof.value), PlanHypothesis::Holds)?
                && (proof.promised || sat(&path, Some(proof.value), PlanHypothesis::Unconstrained)?)
        } else {
            sat(&path, None, PlanHypothesis::Omitted)?
                && !sat(&path, Some(!proof.value), PlanHypothesis::Omitted)?
        };
        if !valid {
            return Err(format!("unjustified proof {label} = {}", proof.value));
        }
    }
    for (fact, value) in &first.values {
        if program
            .atoms
            .get(fact)
            .is_some_and(|a| e.original_program().input_atoms().any(|i| i == a))
        {
            continue;
        }
        let definition = program.definition(fact, &first.values);
        // A true choice under H may lack support on a run H rejects.
        let relaxed = *value && verdict == Verdict::Rejected && chosen.contains(fact);
        if definition.is_some_and(|v| v != *value) && !relaxed {
            return Err(format!("{} = {value} contradicts its rules", label(fact)));
        }
    }
    if verdict == Verdict::Accepted {
        let missing: Vec<_> = plan
            .facts()
            .iter()
            .filter(|f| !first.values.contains_key(*f))
            .collect();
        if !missing.is_empty() {
            return Err(format!("accepted run leaves {} facts unset", missing.len()));
        }
        let literals: Vec<(GroundAtom, bool)> = first
            .values
            .iter()
            .filter(|(k, _)| plan.facts().contains(*k))
            .map(|(k, v)| (program.atoms[k].clone(), *v))
            .collect();
        let scope: Vec<GroundAtom> = literals.iter().map(|(a, _)| a.clone()).collect();
        if !decided(
            "whole-program interpretation",
            e.plan_exists(&path, &scope, &literals, PlanHypothesis::Omitted)
                .unwrap(),
        )? {
            return Err("the run's values have no whole-program interpretation".into());
        }
    }
    Ok((verdict, first))
}
/// A checker answer that must be decided: a cutoff fails the test with the
/// query and its reason.
pub fn decided<T>(query: &str, answer: Search<T>) -> std::result::Result<bool, String> {
    match answer {
        Search::Exists(_) => Ok(true),
        Search::None => Ok(false),
        Search::Inconclusive(c) => Err(format!("{query} cut off: {} {}", c.phase, c.resource)),
        Search::NotAnalysed => Err(format!("{query} not analysed")),
    }
}
/// A decided answer in a test assertion: a cutoff panics with its reason
/// instead of reading as "none".
pub trait Decided {
    fn decided(&self) -> bool;
}
impl<T> Decided for Search<T> {
    fn decided(&self) -> bool {
        match self {
            Search::Exists(_) => true,
            Search::None => false,
            Search::Inconclusive(c) => panic!("checker cut off: {} {}", c.phase, c.resource),
            Search::NotAnalysed => panic!("checker question not analysed"),
        }
    }
}
/// Every permitted assignment of a small program.
pub fn permitted(e: &Engine) -> Vec<BTreeMap<GroundAtom, bool>> {
    observations(e)
        .into_iter()
        .filter(|o| {
            let path = PlanPath {
                inputs: o.clone(),
                ..Default::default()
            };
            decided("reachability", e.plan_reachable(&path).unwrap())
                .unwrap_or_else(|m| panic!("{m} at {o:?}"))
        })
        .collect()
}
pub fn validate_all(p: &LoadedProgram, plan: &Plan) -> usize {
    let e = prepared(p);
    let program = Program::new(p, &e);
    let worlds = permitted(&e);
    for w in &worlds {
        if let Err(m) = validate(&e, &program, plan, w) {
            panic!("{m} on {w:?}\n{}", outline(plan.root()));
        }
    }
    worlds.len()
}
/// The plan's tree, one step per line, for failure messages.
pub fn outline(b: &Block) -> String {
    fn steps(s: &[Step], depth: usize, out: &mut String) {
        let pad = "  ".repeat(depth);
        for s in s {
            match s {
                Step::Compute { fact, .. } => {
                    out.push_str(&format!("{pad}compute {}\n", label(fact)))
                }
                Step::Settle {
                    fact,
                    value,
                    hypothesis,
                    ..
                } => out.push_str(&format!(
                    "{pad}settle {} = {value}{}\n",
                    label(fact),
                    if *hypothesis { " under H" } else { "" }
                )),
                Step::Join {
                    on,
                    when_true,
                    when_false,
                    ..
                } => {
                    out.push_str(&format!("{pad}join on {}\n", label(on)));
                    for (n, a) in [("then", when_true), ("else", when_false)] {
                        out.push_str(&format!("{pad}  {n}:\n"));
                        steps(a.as_deref().unwrap_or_default(), depth + 2, out);
                    }
                }
            }
        }
    }
    fn block(b: &Block, depth: usize, out: &mut String) {
        steps(&b.steps, depth, out);
        let pad = "  ".repeat(depth);
        match &b.end {
            End::Complete => out.push_str(&format!("{pad}complete\n")),
            End::Rejected => out.push_str(&format!("{pad}rejected\n")),
            End::Branch {
                on,
                when_true,
                when_false,
            } => {
                out.push_str(&format!("{pad}branch on {}\n", label(on)));
                for (n, a) in [("then", when_true), ("else", when_false)] {
                    out.push_str(&format!("{pad}{n}:\n"));
                    if let Some(a) = a {
                        block(a, depth + 1, out);
                    }
                }
            }
        }
    }
    let mut out = String::new();
    block(b, 0, &mut out);
    out
}
pub fn steps_of(b: &Block) -> Vec<&Step> {
    fn walk<'a>(steps: &'a [Step], out: &mut Vec<&'a Step>) {
        for s in steps {
            out.push(s);
            if let Step::Join {
                when_true,
                when_false,
                ..
            } = s
            {
                for a in [when_true, when_false].into_iter().flatten() {
                    walk(a, out);
                }
            }
        }
    }
    let mut out = vec![];
    walk(&b.steps, &mut out);
    if let End::Branch {
        when_true,
        when_false,
        ..
    } = &b.end
    {
        for a in [when_true, when_false].into_iter().flatten() {
            out.extend(steps_of(a));
        }
    }
    out
}

/// Branch and join facts are derived and settled before they are tested.
pub fn branches_on_derived(plan: &Plan) {
    fn block(b: &Block, inputs: &BTreeSet<AtomKey>) {
        for s in steps_of(b) {
            if let Step::Join {
                on, prerequisites, ..
            } = s
            {
                assert!(!inputs.contains(on) && prerequisites.contains(on));
            }
        }
        if let End::Branch {
            on,
            when_true,
            when_false,
        } = &b.end
        {
            assert!(!inputs.contains(on));
            for a in [when_true, when_false].into_iter().flatten() {
                block(a, inputs);
            }
        }
    }
    block(plan.root(), plan.inputs());
}
