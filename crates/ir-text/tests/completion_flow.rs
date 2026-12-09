//! Plan 010 controls: one whole-program plan per verification, branching only
//! on settled derived facts. Each permitted assignment runs in both orders;
//! the verdict agrees with the checker on H's cone, every settled value agrees
//! with its fact's original rules where the run's values decide them, and an
//! accepted or hypothesis-free complete run extends to a whole-program
//! interpretation.
mod layer_one;
use denotate_check::Limits;
use denotate_check::{AtomKey, GroundAtom, completion_query::*};
use denotate_ir_text::LoadedProgram;
use denotate_plan::{
    ExecutionError, Expression, Options, Order, Term,
    completion::{
        Planner,
        flow::{Block, Blocked, Build, End, Outcome, Plan, Problem, Step},
    },
};
use layer_one::{ground, key, loaded, observations, prepared};
use std::collections::{BTreeMap, BTreeSet};

fn build(p: &LoadedProgram, options: &Options) -> Build {
    Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        p.corpus.verifications().next().unwrap().id,
        &Limits::default(),
        Default::default(),
    )
    .unwrap()
    .build_flow(options)
    .unwrap()
}
fn ready(p: &LoadedProgram, options: &Options) -> Plan {
    match build(p, options) {
        Build::Ready(plan) => plan,
        other => panic!("not ready: {other:#?}"),
    }
}

/// The program's atoms and original rules, by key.
struct Program {
    atoms: BTreeMap<AtomKey, GroundAtom>,
    rules: BTreeMap<AtomKey, Vec<Vec<(AtomKey, bool)>>>,
}
impl Program {
    fn new(p: &LoadedProgram, e: &Engine) -> Self {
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
    fn definition(&self, fact: &AtomKey, values: &BTreeMap<AtomKey, bool>) -> Option<bool> {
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
enum Verdict {
    Accepted,
    Rejected,
}
/// Runs the plan on one permitted assignment in both orders and validates
/// the run. Returns the semantic-order run.
fn validate(
    e: &Engine,
    program: &Program,
    plan: &Plan,
    observation: &BTreeMap<GroundAtom, bool>,
) -> Result<(Verdict, denotate_plan::completion::flow::Execution), String> {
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
            if !e
                .plan_exists(&path, &[h.clone()], &[], false)
                .unwrap()
                .exists()
            {
                return Err("exported over classification no-meaning".into());
            }
            if let PathAmbiguity::Pair { differing } =
                e.planning_ambiguity(observation, None, None).unwrap()
            {
                return Err(format!("exported over an ambiguity in {differing:?}"));
            }
            if e.plan_exists(&path, &[h], &[], true).unwrap().exists() {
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
        let sat = |on: &PlanPath, value: Option<bool>, hypothesis: bool| {
            let mut literals = context.clone();
            literals.extend(value.map(|v| (fact.clone(), v)));
            match e
                .plan_exists(on, std::slice::from_ref(&fact), &literals, hypothesis)
                .unwrap()
            {
                Search::Exists(_) => Ok(true),
                Search::None => Ok(false),
                other => Err(format!("inconclusive proof check: {other:?}")),
            }
        };
        let label = layer_one::label(&proof.fact);
        let valid = if proof.hypothesis {
            // An H witness on a different assignment must execute the same
            // proof site. These exhaustive controls have small input domains.
            let mut witnessed = sat(&path, None, true)?;
            if !witnessed {
                for w in observations(e) {
                    let other = PlanPath {
                        inputs: w,
                        ..Default::default()
                    };
                    if sat(&other, None, true)?
                        && run(&other.inputs, Order::Semantic)?.proofs.contains(proof)
                    {
                        witnessed = true;
                        break;
                    }
                }
            }
            witnessed
                && !sat(&path, Some(!proof.value), true)?
                && sat(&path, Some(proof.value), false)?
        } else {
            sat(&path, None, false)? && !sat(&path, Some(!proof.value), false)?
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
        if program
            .definition(fact, &first.values)
            .is_some_and(|v| v != *value)
        {
            return Err(format!(
                "{} = {value} contradicts its rules",
                layer_one::label(fact)
            ));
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
        if !e
            .plan_exists(&path, &scope, &literals, false)
            .unwrap()
            .exists()
        {
            return Err("the run's values have no whole-program interpretation".into());
        }
    }
    Ok((verdict, first))
}
/// Every permitted assignment of a small program.
fn permitted(e: &Engine) -> Vec<BTreeMap<GroundAtom, bool>> {
    observations(e)
        .into_iter()
        .filter(|o| {
            e.plan_reachable(&PlanPath {
                inputs: o.clone(),
                ..Default::default()
            })
            .unwrap()
            .exists()
        })
        .collect()
}
fn validate_all(p: &LoadedProgram, plan: &Plan) -> usize {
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
fn outline(b: &Block) -> String {
    fn steps(s: &[Step], depth: usize, out: &mut String) {
        let pad = "  ".repeat(depth);
        for s in s {
            match s {
                Step::Compute { fact, .. } => {
                    out.push_str(&format!("{pad}compute {}\n", layer_one::label(fact)))
                }
                Step::Settle {
                    fact,
                    value,
                    hypothesis,
                    ..
                } => out.push_str(&format!(
                    "{pad}settle {} = {value}{}\n",
                    layer_one::label(fact),
                    if *hypothesis { " under H" } else { "" }
                )),
                Step::Join {
                    on,
                    when_true,
                    when_false,
                    ..
                } => {
                    out.push_str(&format!("{pad}join on {}\n", layer_one::label(on)));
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
                out.push_str(&format!("{pad}branch on {}\n", layer_one::label(on)));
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
fn steps_of(b: &Block) -> Vec<&Step> {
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

const CYCLE: &str = "
    input x(); input y();
    relation gate(); gate() :- x();
    relation extra(); extra() :- y();
    relation p(); relation q(); relation r();
    p() :- gate(), !q();
    q() :- !gate(), !p(), extra();
    r() :- p(); r() :- q();
    verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_cycle_is_closed_by_a_split_and_a_join() {
    let p = loaded(CYCLE);
    let plan = ready(&p, &Options::default());
    let root = plan.root();
    assert_eq!(root.end, End::Complete, "{root:#?}");
    let join = root
        .steps
        .iter()
        .find_map(|s| match s {
            Step::Join {
                on,
                when_true,
                when_false,
                supplies,
                ..
            } => Some((on, when_true, when_false, supplies)),
            _ => None,
        })
        .expect("a join");
    assert_eq!(join.0, &key(&p, "gate", &[]));
    assert_eq!(
        join.3,
        &BTreeSet::from([key(&p, "p", &[]), key(&p, "q", &[])])
    );
    // The prerequisite `extra` is needed on the false arm only.
    let reads_extra = |arm: &Option<Vec<Step>>| {
        arm.iter().flatten().any(|s| match s {
            Step::Compute { prerequisites, .. } => prerequisites.contains(&key(&p, "extra", &[])),
            _ => false,
        })
    };
    assert!(!reads_extra(join.1) && reads_extra(join.2), "{join:#?}");
    // `r` is planned once, after the join.
    let r = key(&p, "r", &[]);
    let rs: Vec<_> = steps_of(root)
        .into_iter()
        .filter(|s| matches!(s, Step::Compute { fact, .. } if *fact == r))
        .collect();
    assert_eq!(rs.len(), 1);
    assert_eq!(validate_all(&p, &plan), 4);
    assert_eq!(plan.to_json()["version"], 8);
}

#[test]
fn a_self_supporting_fact_blocks_the_plan_with_its_rule() {
    let p = loaded(
        "input x(); relation p(); p() :- p();
         relation r(); r() :- x();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    match build(&p, &Options::default()) {
        Build::Problems(problems) => {
            let [
                Problem::Blocked {
                    path,
                    facts,
                    rules,
                    reason,
                },
            ] = problems.as_slice()
            else {
                panic!("{problems:#?}")
            };
            assert!(path.is_empty());
            assert_eq!(facts, &vec![key(&p, "p", &[])]);
            assert_eq!(rules.len(), 1);
            assert_eq!(*reason, Blocked::NoSplit);
        }
        other => panic!("{other:#?}"),
    }
}

/// H means the code is 200. The marker has an unconditional producer; the review
/// flag has no solution off 200.
const REVIEW: &str = "
    input code_200();
    relation accepted(); accepted() :- code_200();
    relation needs_review(); needs_review() :- !code_200(), !needs_review();
    relation marker(); marker(); marker() :- needs_review();
    verification v { semantics: completion; hypothesis: accepted; decisions: []; assumptions: []; obligations: []; }";

#[test]
fn a_rejected_run_needs_no_solution_for_an_unused_equation() {
    let p = loaded(REVIEW);
    let plan = ready(&p, &Options::default());
    assert_eq!(validate_all(&p, &plan), 2);
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    let off = BTreeMap::from([(ground(&p, "code_200", &[]), false)]);
    let (verdict, run) = validate(&e, &program, &plan, &off).unwrap();
    assert_eq!(verdict, Verdict::Rejected);
    assert_eq!(run.values.get(&key(&p, "marker", &[])), Some(&true));
    assert!(!run.values.contains_key(&key(&p, "needs_review", &[])));
    // Recording the marker false must fail validation.
    let marker = key(&p, "marker", &[]);
    let mut root = plan.root().clone();
    fn falsify(b: &mut Block, k: &AtomKey) {
        for s in &mut b.steps {
            if let Step::Compute {
                fact, expression, ..
            } = s
            {
                if fact == k {
                    *expression = Expression {
                        nodes: vec![Term::Constant(false)],
                        root: 0,
                    };
                }
            }
        }
        if let End::Branch {
            when_true,
            when_false,
            ..
        } = &mut b.end
        {
            for a in [when_true, when_false].into_iter().flatten() {
                falsify(a, k);
            }
        }
    }
    falsify(&mut root, &marker);
    let broken = plan.with_root(root);
    assert!(validate(&e, &program, &broken, &off).is_err());
}

#[test]
fn a_deleted_wait_is_detected() {
    let p = loaded(
        "input x(); relation a(); a() :- x(); relation b(); b() :- a();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    validate_all(&p, &plan);
    let a = key(&p, "a", &[]);
    let mut root = plan.root().clone();
    let mut deleted = false;
    for s in &mut root.steps {
        if let Step::Compute { prerequisites, .. } = s {
            deleted |= prerequisites.remove(&a);
        }
    }
    assert!(deleted);
    let broken = plan.with_root(root);
    let inputs = BTreeMap::from([(key(&p, "x", &[]), true)]);
    assert_eq!(
        broken
            .execute(&inputs, Order::ReverseSemantic, 1 << 20)
            .unwrap_err(),
        ExecutionError::InvalidPlan
    );
}

/// A field expectation: an active giving block establishes it, and while H is
/// false it may stay true without one (the escape rule). Terms read a carried
/// value once its field is expected.
const FIELDS: &str = "
    sort Block; sort Element; sort Outcome; sort Value; sort Term;
    relation block_gives(block: Block, element: Element, outcome: Outcome);
    relation block_holds(block: Block);
    relation expected(element: Element, outcome: Outcome);
    relation classified();
    expected(E, O) :- block_gives(B, E, O), block_holds(B);
    expected(E, O) :- block_gives(_, E, O), expected(E, O), !classified();
    const kind, f: Element;
    const kind_100, kind_200, other_kind, seven, ten, other_f: Value;
    const processing: Outcome;
    const always, for_funding: Block;
    const auth, funding, field_is_seven: Term;
    relation candidate(element: Element, value: Value);
    candidate(kind, kind_100); candidate(kind, kind_200); candidate(kind, other_kind);
    candidate(f, seven); candidate(f, ten); candidate(f, other_f);
    input message_value(element: Element, value: Value) within candidate
        at_most_one(group_by: element);
    relation element_value(element: Element, value: Value);
    relation term_holds(term: Term);
    element_value(E, V) :- expected(E, processing), message_value(E, V);
    block_holds(always);
    block_gives(always, kind, processing);
    block_holds(for_funding) :- term_holds(funding);
    block_gives(for_funding, f, processing);
    term_holds(auth) :- element_value(kind, kind_100);
    term_holds(funding) :- element_value(kind, kind_200), element_value(f, ten);
    term_holds(field_is_seven) :- element_value(f, seven);
    classified() :- term_holds(auth);
    classified() :- term_holds(funding);
    verification checks { semantics: completion; hypothesis: classified;
        decisions: [expected, term_holds]; assumptions: []; obligations: []; }";
const ESCAPE: &str = "expected(E, O) :- block_gives(_, E, O), expected(E, O), !classified();";

/// Advice: a mode on the 200 route, giving f itself or not.
fn with_advice(gives_field: bool) -> String {
    let funding = "term_holds(funding) :- element_value(kind, kind_200), element_value(f, ten);";
    assert_eq!(FIELDS.matches(funding).count(), 1);
    let mut src = FIELDS.replace(
        funding,
        "const mode: Element; const advice_mode: Value; const advice: Term;
        candidate(mode, advice_mode); block_gives(always, mode, processing);
        term_holds(funding) :- element_value(kind, kind_200), !element_value(mode, advice_mode), element_value(f, ten);
        term_holds(advice) :- element_value(kind, kind_200), element_value(mode, advice_mode);
        classified() :- term_holds(advice);",
    );
    if gives_field {
        src.push_str(
            "const for_advice: Block;
            block_holds(for_advice) :- term_holds(advice);
            block_gives(for_advice, f, processing);",
        );
    }
    src
}
fn expectations(p: &LoadedProgram) -> Options {
    Options {
        hypothesis_settles: Some(BTreeSet::from([
            key(p, "expected", &["f", "processing"]).relation
        ])),
        ..Default::default()
    }
}

#[test]
fn an_expected_field_is_settled_under_h_before_its_value_is_read() {
    for (src, accepted, total) in [
        (FIELDS.to_owned(), 5, 16),
        (with_advice(false), 13, 32),
        (with_advice(true), 13, 32),
    ] {
        let p = loaded(&src);
        let plan = ready(&p, &expectations(&p));
        let e = prepared(&p);
        let program = Program::new(&p, &e);
        let worlds = permitted(&e);
        assert_eq!(worlds.len(), total);
        let expected_f = key(&p, "expected", &["f", "processing"]);
        let seven = key(&p, "element_value", &["f", "seven"]);
        let ten = key(&p, "element_value", &["f", "ten"]);
        let unread = key(&p, "term_holds", &["field_is_seven"]);
        let mut count = 0;
        for w in &worlds {
            let (verdict, run) = validate(&e, &program, &plan, w)
                .unwrap_or_else(|m| panic!("{m} on {w:?}\n{}", outline(plan.root())));
            let at = |k: &AtomKey| run.trace.iter().position(|t| t == k);
            // A carried value is read only after its expectation is settled.
            for read in [&seven, &ten] {
                if let Some(i) = at(read) {
                    assert!(at(&expected_f).is_some_and(|g| g < i), "{w:?}");
                }
            }
            if verdict == Verdict::Accepted {
                count += 1;
                assert!(run.values.contains_key(&unread));
            }
        }
        assert_eq!(count, accepted, "{src}");
    }
}

#[test]
fn without_the_escape_rule_the_expectation_cannot_be_chosen() {
    let p = loaded(&FIELDS.replace(ESCAPE, ""));
    match build(&p, &expectations(&p)) {
        Build::Problems(problems) => assert!(
            problems
                .iter()
                .all(|p| matches!(p, Problem::Blocked { .. })),
            "{problems:#?}"
        ),
        Build::Ready(plan) => panic!("{}", outline(plan.root())),
        other => panic!("{other:#?}"),
    }
}

/// Branch and join facts are derived and settled before they are tested.
fn branches_on_derived(plan: &Plan) {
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

#[test]
fn an_admission_is_chosen_only_where_eligibility_allows_it() {
    let p = loaded(
        "input eligible(); input review_result();
         relation eligible_slot(); eligible_slot() :- eligible();
         relation admission(); admission() :- admission();
         relation review_applies(); review_applies() :- admission();
         relation conflict(); conflict() :- admission(), !eligible_slot(), !conflict();
         relation accepted();
         accepted() :- admission(), review_applies(), review_result(), !conflict();
         relation receipt(); receipt() :- review_result();
         verification v { semantics: completion; hypothesis: accepted;
                          decisions: []; assumptions: []; obligations: []; }",
    );
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([key(&p, "admission", &[]).relation])),
        ..Options::default()
    };
    let plan = ready(&p, &options);
    branches_on_derived(&plan);
    assert_eq!(validate_all(&p, &plan), 4);
    let End::Branch { on, .. } = &plan.root().end else {
        panic!("{:#?}", plan.root())
    };
    assert_eq!(on, &key(&p, "eligible_slot", &[]));
    for answer in [false, true] {
        let inputs = BTreeMap::from([
            (key(&p, "eligible", &[]), false),
            (key(&p, "review_result", &[]), answer),
        ]);
        let run = plan.execute(&inputs, Order::Semantic, 1 << 20).unwrap();
        assert_eq!(run.outcome, Outcome::Rejected);
        assert_eq!(run.values[&key(&p, "accepted", &[])], false);
    }
}

/// Received scalars read through workspace terms; the Funding leaf excludes
/// the seven term, so 200/7 evaluates it on a rejecting run.
const WORKSPACE: &str = "
    sort Element; const kind, f: Element;
    sort Value; const kind_100, kind_200, other_kind, seven, ten, other_f: Value;
    sort Outcome; const processing: Outcome;
    sort Block; const always, for_funding: Block;
    sort Term; const auth, funding, field_is_seven: Term;
    sort Statement; const kind_is_100, kind_is_200, f_is_10, f_is_7: Statement;
    relation candidate(element: Element, value: Value);
    candidate(kind, kind_100); candidate(kind, kind_200); candidate(kind, other_kind);
    candidate(f, seven); candidate(f, ten); candidate(f, other_f);
    input message_value(element: Element, value: Value) within candidate;
    relation repeated_element(element: Element);
    relation scalar_message_value(element: Element, value: Value);
    scalar_message_value(E, V) :- message_value(E, V), !repeated_element(E);
    assumption one_message_value: at_most_one(scalar_message_value, group_by: element);
    relation block_holds(block: Block);
    relation block_gives(block: Block, element: Element, outcome: Outcome);
    relation expected(element: Element, outcome: Outcome);
    expected(E, O) :- block_gives(B, E, O), block_holds(B);
    relation readable(element: Element);
    readable(E) :- expected(E, processing);
    relation element_value(element: Element, value: Value);
    element_value(E, V) :- message_value(E, V), readable(E);
    relation element_present(element: Element);
    element_present(E) :- element_value(E, _);
    relation message_satisfies(statement: Statement);
    message_satisfies(kind_is_100) :- element_value(kind, kind_100);
    message_satisfies(kind_is_200) :- element_value(kind, kind_200);
    message_satisfies(f_is_10) :- element_value(f, ten);
    message_satisfies(f_is_7) :- element_value(f, seven);
    relation term_holds(term: Term);
    term_holds(auth) :- message_satisfies(kind_is_100);
    term_holds(funding) :- message_satisfies(kind_is_200), message_satisfies(f_is_10);
    term_holds(field_is_seven) :- message_satisfies(f_is_7);
    block_holds(always); block_gives(always, kind, processing);
    block_holds(for_funding) :- term_holds(funding);
    block_gives(for_funding, f, processing);
    relation leaf_classified();
    leaf_classified() :- term_holds(auth);
    leaf_classified() :- term_holds(funding), !term_holds(field_is_seven);
    expected(f, processing) :- expected(f, processing), !leaf_classified();
    verification checks { semantics: completion; hypothesis: leaf_classified;
        decisions: []; assumptions: [one_message_value]; obligations: []; }";

#[test]
fn the_seven_term_waits_for_its_expectation_on_a_rejecting_run() {
    let p = loaded(WORKSPACE);
    let plan = ready(&p, &expectations(&p));
    branches_on_derived(&plan);
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    let worlds = permitted(&e);
    assert_eq!(worlds.len(), 16);
    let expected_f = key(&p, "expected", &["f", "processing"]);
    let seven = key(&p, "term_holds", &["field_is_seven"]);
    let value = |e: &str, v: &str| ground(&p, "message_value", &[e, v]);
    let mut accepted = 0;
    let mut seven_before_rejection = 0;
    for w in &worlds {
        let (verdict, run) = validate(&e, &program, &plan, w)
            .unwrap_or_else(|m| panic!("{m} on {w:?}\n{}", outline(plan.root())));
        let at = |k: &AtomKey| run.trace.iter().position(|t| t == k);
        if let Some(i) = at(&seven) {
            assert!(at(&expected_f).is_some_and(|g| g < i), "{w:?}");
        }
        accepted += usize::from(verdict == Verdict::Accepted);
        if w[&value("kind", "kind_200")] && w[&value("f", "seven")] {
            assert_eq!(verdict, Verdict::Rejected);
            seven_before_rejection += usize::from(run.values.get(&seven) == Some(&true));
        }
    }
    assert_eq!(accepted, 5);
    assert_eq!(seven_before_rejection, 1);
}

#[test]
fn an_accepted_interpretation_without_a_whole_program_extension_blocks_export() {
    let p = loaded(
        "relation h(); h() :- h();
         relation downstream(); downstream() :- h(), !downstream();
         verification v { semantics: completion; hypothesis: h;
                          decisions: []; assumptions: []; obligations: []; }",
    );
    let h = key(&p, "h", &[]);
    match build(&p, &Options::default()) {
        Build::Problems(problems) => assert!(
            problems
                .iter()
                .any(|p| matches!(p, Problem::Blocked { facts, .. } if facts.contains(&h))),
            "{problems:#?}"
        ),
        Build::Ready(plan) => panic!("{}", outline(plan.root())),
        other => panic!("{other:#?}"),
    }
}
#[test]
fn a_runtime_or_waits_for_the_literal_that_eliminated_a_sibling() {
    let p = loaded(
        "input raw(); relation always(); always();
         relation head(); head() :- !always(); head() :- raw();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    let (head, always) = (key(&p, "head", &[]), key(&p, "always", &[]));
    let prerequisites = |b: &Block| {
        steps_of(b).into_iter().find_map(|s| match s {
            Step::Compute {
                fact,
                prerequisites,
                ..
            } if *fact == head => Some(prerequisites.clone()),
            _ => None,
        })
    };
    assert!(prerequisites(plan.root()).unwrap().contains(&always));
    assert_eq!(validate_all(&p, &plan), 2);
    let mut root = plan.root().clone();
    for s in &mut root.steps {
        if let Step::Compute {
            fact,
            prerequisites,
            ..
        } = s
        {
            if *fact == head {
                prerequisites.remove(&always);
            }
        }
    }
    // With `raw` true the second rule settles `head` alone; with it false
    // only `always` decides the first.
    let broken = plan.with_root(root);
    let inputs = BTreeMap::from([(key(&p, "raw", &[]), false)]);
    for order in [Order::Semantic, Order::ReverseSemantic] {
        assert!(
            broken.execute(&inputs, order, 1 << 20).is_err(),
            "{order:?}"
        );
    }
}

#[test]
fn a_proof_is_validated_before_its_own_value() {
    let p = loaded(
        "input code_200();
         relation accepted(); accepted() :- code_200();
         relation optional(); optional() :- !code_200(), optional();
         verification v { semantics: completion; hypothesis: accepted;
                          decisions: []; assumptions: []; obligations: []; }",
    );
    let plan = ready(&p, &Options::default());
    assert_eq!(validate_all(&p, &plan), 2);
    let optional = key(&p, "optional", &[]);
    // Forge a proof of `optional = true` on the rejecting arm.
    let forged = steps_of(plan.root())
        .into_iter()
        .find_map(|s| match s {
            Step::Settle { fact, .. } if *fact == optional => Some(s.clone()),
            _ => None,
        })
        .expect("optional is proved on the accepting arm");
    let Step::Settle {
        fact,
        definition,
        sources,
        ..
    } = forged
    else {
        unreachable!()
    };
    let forged = Step::Settle {
        fact,
        value: true,
        hypothesis: false,
        prerequisites: BTreeSet::from([key(&p, "accepted", &[])]),
        definition,
        sources,
    };
    let mut root = plan.root().clone();
    let End::Branch { when_false, .. } = &mut root.end else {
        panic!("{}", outline(plan.root()))
    };
    let rejecting = when_false.as_mut().unwrap();
    assert_eq!(rejecting.end, End::Rejected);
    rejecting.steps.push(forged);
    let broken = plan.with_root(root);
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    let off = BTreeMap::from([(ground(&p, "code_200", &[]), false)]);
    let error = validate(&e, &program, &broken, &off).unwrap_err();
    assert!(error.contains("unjustified proof"), "{error}");
}

#[test]
fn a_proven_rejection_ends_the_arm_without_further_proofs() {
    let loops: String = (0..16)
        .map(|i| format!("relation l{i}(); l{i}() :- l{i}();\n"))
        .collect();
    let p = loaded(&format!(
        "relation h();
         {loops}
         verification v {{ semantics: completion; hypothesis: h;
                          decisions: []; assumptions: []; obligations: []; }}"
    ));
    let options = Options {
        max_oracle_calls: 4,
        ..Options::default()
    };
    let plan = ready(&p, &options);
    assert_eq!(plan.root().end, End::Rejected);
    assert_eq!(validate_all(&p, &plan), 1);
}

#[test]
fn totality_keeps_an_input_literal_of_the_query() {
    let p = loaded(
        "input flag(); relation r(); r() :- flag();
         verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let total = |literals: &[(GroundAtom, bool)]| match e
        .plan_total(&PlanPath::default(), &[], literals, &Default::default())
        .unwrap()
    {
        Search::None => true,
        Search::Exists(_) => false,
        other => panic!("{other:?}"),
    };
    let (flag, r) = (ground(&p, "flag", &[]), ground(&p, "r", &[]));
    assert!(total(&[]));
    for v in [false, true] {
        assert!(!total(&[(flag.clone(), v)]), "flag = {v}");
        assert!(!total(&[(r.clone(), v)]), "r = {v}");
    }
}

#[test]
fn an_unconditionally_true_hypothesis_is_proved_on_its_own_cone() {
    let p = loaded("input flag(); relation h(); h() :- h(); h() :- !h();
        relation result(); result() :- h(), flag();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let h = ground(&p, "h", &[]);
    let e = prepared(&p);
    for (sign, expected) in [(true, true), (false, false)] {
        let answer = e
            .plan_exists(
                &PlanPath::default(),
                &[h.clone()],
                &[(h.clone(), sign)],
                false,
            )
            .unwrap();
        assert_eq!(answer.exists(), expected, "{answer:?}");
    }
    let plan = ready(&p, &Options::default());
    assert_eq!(validate_all(&p, &plan), 2);
    assert!(steps_of(plan.root()).iter().any(|step| matches!(step,
        Step::Compute { fact, prerequisites, .. } if *fact == key(&p, "result", &[]) && prerequisites.contains(&key(&p, "h", &[]))
    )));
}
#[test]
fn forcing_keeps_the_definitions_of_its_targets() {
    let p = loaded(
        "input raw(); relation observed(); observed() :- raw();
        verification v { semantics: completion; decisions: []; assumptions: []; obligations: []; }",
    );
    let e = prepared(&p);
    let obs = ground(&p, "observed", &[]);
    let result = e
        .plan_forced(&PlanPath::default(), &[], &[], false, &[obs])
        .unwrap();
    assert!(
        matches!(result,PathForced::Forced(ref l) if l.is_empty()),
        "{result:?}"
    );
}
#[test]
fn an_h_proof_needs_an_h_model_on_its_path() {
    let p=loaded("input code(); input bit(); relation kind(); kind() :- code();
        relation h(); h() :- kind();
        relation optional(); optional() :- kind(), bit(); optional() :- !kind(), optional();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let optional = key(&p, "optional", &[]);
    let k = key(&p, "kind", &[]);
    let plan = ready(
        &p,
        &Options {
            hypothesis_settles: Some(BTreeSet::from([optional.relation.clone()])),
            ..Default::default()
        },
    );
    validate_all(&p, &plan);
    let def = steps_of(plan.root())
        .iter()
        .find_map(|s| match s {
            Step::Compute {
                fact,
                definition,
                sources,
                ..
            }
            | Step::Settle {
                fact,
                definition,
                sources,
                ..
            } if fact == &optional => Some((definition.clone(), sources.clone())),
            _ => None,
        })
        .unwrap();
    fn forge(b: &mut Block, s: &Step) -> bool {
        if matches!(b.end, End::Rejected) {
            b.steps.push(s.clone());
            return true;
        }
        if let End::Branch {
            when_true,
            when_false,
            ..
        } = &mut b.end
        {
            return [when_true, when_false]
                .into_iter()
                .flatten()
                .any(|b| forge(b, s));
        }
        false
    }
    let e = prepared(&p);
    let program = Program::new(&p, &e);
    // Both forgeries sit on the same rejected arm. Omitting its guard from
    // the stated prerequisites cannot supply a witness on another arm.
    for prerequisites in [BTreeSet::from([k]), BTreeSet::new()] {
        let mut root = plan.root().clone();
        assert!(
            forge(
                &mut root,
                &Step::Settle {
                    fact: optional.clone(),
                    value: true,
                    hypothesis: true,
                    definition: def.0.clone(),
                    sources: def.1.clone(),
                    prerequisites,
                }
            ),
            "{}",
            outline(plan.root())
        );
        let broken = plan.with_root(root);
        for w in permitted(&e)
            .iter()
            .filter(|w| !w[&ground(&p, "code", &[])])
        {
            let error = validate(&e, &program, &broken, w).unwrap_err();
            assert!(error.contains("unjustified proof"), "{error}");
        }
    }
}

#[test]
fn a_discarded_candidate_cannot_justify_another_choice() {
    let p=loaded("input raw(); relation h(); h();
        relation a(); a() :- a();
        relation other(); other() :- !a(), !other(); other() :- a(), raw();
        verification v { semantics: completion; hypothesis: h; decisions: []; assumptions: []; obligations: []; }");
    let a = key(&p, "a", &[]);
    let options = Options {
        hypothesis_settles: Some(BTreeSet::from([
            a.relation.clone(),
            key(&p, "other", &[]).relation,
        ])),
        ..Default::default()
    };
    let e = prepared(&p);
    assert!(
        e.plan_exists(
            &PlanPath::default(),
            &[ground(&p, "a", &[])],
            &[(ground(&p, "a", &[]), false)],
            true
        )
        .unwrap()
        .exists()
    );
    match build(&p, &options) {
        Build::Problems(problems) => {
            assert!(
                matches!(problems.as_slice(), [Problem::Blocked {
                reason: Blocked::NoSplit, facts, ..
            }] if facts.contains(&a)),
                "{problems:?}"
            );
        }
        Build::Ready(plan) => {
            assert_eq!(validate_all(&p, &plan), 2);
        }
        other => panic!("unexpected build result: {other:?}"),
    }
}
