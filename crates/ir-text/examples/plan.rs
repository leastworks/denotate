//! Experimental plan export. Source IO and origin rendering remain in the frontend.
#[path = "plan/completion.rs"]
mod completion;
#[path = "support/sat_policy.rs"]
mod sat_policy;
use denotate_check::{Limits, stable_query::QueryLimits};
use denotate_ir_text::{LoadedProgram, filesystem, index, load};
use denotate_plan::{Build, Options, Planner, Problem};
use serde_json::{Value, json};
use std::{path::PathBuf, process::ExitCode};

const USAGE: &str = "just plan-den ROOT --verification NAME --output RELATION [--output RELATION ...]\n\
  --engine sat (optional; planning always uses SAT)\n\
  --max-atoms N --max-rules N --max-dependencies N --max-work N --timeout-ms N\n\
  --sat-max-solves N --sat-max-refinements N --sat-max-polls N\n\
  --sat-max-conflicts N --sat-max-propagations N --sat-max-worlds N --sat-max-tuples N\n\
  --completion-size-lfp (extra diagnostic pass, off by default)\n\
  --max-nodes N --max-oracle-calls N --max-available N\n\
  --max-split-depth N --max-splits N --max-split-candidates N --max-support-trials N\n\
  --local-split-work N --compact (one-line JSON)\n\
SAT defaults: shared cooperative 120000 ms after loading; 5M atoms, 7M rules, 50M dependencies, 2B work. Explicit flags override.\n\
Exports a conditional plan for permitted inputs, not executable code or input validation.\n\
A completion plan (v7) records the facts leading to each output and preserves their rule dependencies during accepted processing.";
#[derive(Clone)]
struct Args {
    root: PathBuf,
    verification: String,
    outputs: Vec<String>,
    limits: Limits,
    options: Options,
    queries: QueryLimits,
    /// One-line JSON: indentation dominates the size of a deep plan tree.
    compact: bool,
}
fn parse(args: impl IntoIterator<Item = String>) -> Result<Args, String> {
    let mut args = args.into_iter();
    let root = args.next().ok_or(USAGE)?.into();
    let mut result = Args {
        root,
        verification: String::new(),
        outputs: vec![],
        limits: Limits::default(),
        options: Options::default(),
        queries: QueryLimits::default(),
        compact: false,
    };
    let mut explicit = std::collections::BTreeSet::new();
    while let Some(arg) = args.next() {
        explicit.insert(arg.clone());
        if arg == "--compact" {
            result.compact = true;
            continue;
        }
        if arg == "--completion-size-lfp" {
            result.limits.completion_sizes =
                Some(denotate_check::CompletionSizes::with_least_analysis());
            continue;
        }
        let value = args
            .next()
            .ok_or_else(|| format!("Missing value for {arg}\n{USAGE}"))?;
        match arg.as_str() {
            "--engine" if value == "sat" => {}
            "--verification" => {
                if !result.verification.is_empty() {
                    return Err("Select one verification".into());
                }
                result.verification = value;
            }
            "--output" => result.outputs.push(value),
            "--max-atoms" => result.limits.max_atoms = number(&value)?,
            "--max-rules" => result.limits.max_rules = number(&value)?,
            "--max-dependencies" => result.limits.max_dependencies = number(&value)?,
            "--max-work" => result.limits.max_work = number(&value)?,
            "--timeout-ms" => {
                result.limits.timeout =
                    std::time::Duration::from_millis(value.parse().map_err(|_| "Invalid timeout")?)
            }
            "--sat-max-worlds" => result.options.meaning.max_worlds = number(&value)?,
            "--sat-max-tuples" => result.options.meaning.max_tuples = number(&value)?,
            "--sat-max-solves" => result.queries.max_solves = number(&value)?,
            "--sat-max-refinements" => result.queries.max_refinements = number(&value)?,
            "--sat-max-polls" => result.queries.max_solver_polls = number(&value)?,
            "--sat-max-conflicts" => {
                result.queries.max_conflicts = value.parse().map_err(|_| "Invalid conflicts")?
            }
            "--sat-max-propagations" => {
                result.queries.max_propagations =
                    value.parse().map_err(|_| "Invalid propagations")?
            }
            "--max-nodes" => result.options.max_nodes = number(&value)?,
            "--max-oracle-calls" => result.options.max_oracle_calls = number(&value)?,
            "--max-split-depth" => result.options.max_split_depth = number(&value)?,
            "--max-splits" => result.options.max_splits = number(&value)?,
            "--local-split-work" => result.options.local_split_work = number(&value)?,
            "--max-split-candidates" => result.options.max_split_candidates = number(&value)?,
            "--max-support-trials" => result.options.max_support_trials = number(&value)?,
            "--max-available" => result.options.oracle.max_available = number(&value)?,
            _ => return Err(format!("Unknown option {arg}\n{USAGE}")),
        }
    }
    if result.verification.is_empty() || result.outputs.is_empty() {
        return Err(USAGE.into());
    }
    sat_policy::apply(&mut result.limits, &mut result.queries, &explicit);
    sat_policy::checks(&mut result.options.meaning, &explicit);
    Ok(result)
}
fn number(raw: &str) -> Result<usize, String> {
    raw.parse()
        .map_err(|_| format!("Expected non-negative integer: {raw}"))
}
fn matches(
    p: &LoadedProgram,
    id: impl Into<denotate_ir::OccurrenceId>,
    name: &str,
    wanted: &index::Name,
) -> bool {
    !wanted.generated
        && wanted.text == name
        && wanted
            .namespace
            .as_ref()
            .is_none_or(|ns| p.corpus.namespace(id) == Some(ns))
}
fn export(p: &LoadedProgram, args: &Args) -> Result<(u8, Value), String> {
    let mut args = args.clone();
    sat_policy::start(&mut args.limits);
    let sink = if args
        .limits
        .completion_sizes
        .as_ref()
        .is_some_and(|s| s.least_analysis_enabled())
    {
        denotate_check::CompletionSizes::with_least_analysis()
    } else {
        denotate_check::CompletionSizes::default()
    };
    args.limits.completion_sizes = Some(sink.clone());
    let started = std::time::Instant::now();
    let mut result = export_inner(p, &args)?;
    result.1["runElapsedMs"] = json!(started.elapsed().as_secs_f64() * 1000.0);
    if sink.snapshot().preparation_work.is_some() {
        result.1["completionSizes"] =
            denotate_presentation::completion_sizes(&p.keys, &sink.snapshot())
                .map_err(|e| e.to_string())?;
    }
    Ok(result)
}
fn export_inner(p: &LoadedProgram, args: &Args) -> Result<(u8, Value), String> {
    let wanted = index::parse_name(&args.verification)?;
    let vs: Vec<_> = p
        .corpus
        .verifications()
        .filter(|v| matches(p, v.id, &v.name, &wanted))
        .collect();
    let [v] = vs.as_slice() else {
        return Err("Unknown or ambiguous verification; use its qualified name".into());
    };
    let mut outputs = Vec::new();
    for raw in &args.outputs {
        let wanted = index::parse_name(raw)?;
        let rs: Vec<_> = p
            .corpus
            .relations()
            .filter(|r| matches(p, r.id, &r.name, &wanted))
            .collect();
        let [r] = rs.as_slice() else {
            return Err(format!(
                "Unknown or ambiguous output {raw}; use its qualified name"
            ));
        };
        outputs.extend(
            denotate_plan::relation_outputs(&p.corpus, &p.domains, &args.limits, r.id, 0)
                .map_err(|e| e.to_string())?,
        );
        if outputs.len() > args.limits.max_atoms {
            return Err("Output expansion exceeds max-atoms".into());
        }
    }
    if v.options.semantics == denotate_ir::Semantics::Completion {
        return completion::export(p, args, v.id, &outputs);
    }
    let mut planner = Planner::prepare(
        &p.corpus,
        &p.domains,
        &p.keys,
        v.id,
        &args.limits,
        args.queries.clone(),
    )
    .map_err(|e| e.to_string())?;
    let built = planner
        .build(&outputs, &args.options)
        .map_err(|e| e.to_string())?;
    let result: Result<(u8, Value), String> = match built {
        Build::Ready(plan) => {
            let mut output = plan.to_json();
            // Source metadata is separate from plan identity. Keep embedded loc
            // descriptors even when upstream documents cannot be opened here.
            let mut source_index = denotate_ir_text::origins::SourceIndex::new(&p.sources);
            attach_origins(p, &mut source_index, plan.nodes(), &mut output["nodes"])?;
            qualify_constants(p, &mut output);
            Ok((0, output))
        }
        Build::NoPermittedWorlds => Ok((2, json!({"state":"no-permitted-worlds"}))),
        Build::Inconclusive(e) => Ok((2, json!({"state":"inconclusive","reason":e.to_string()}))),
        Build::OracleInconclusive(e) => Ok((
            2,
            json!({"state":"inconclusive","phase":e.phase,"resource":e.resource}),
        )),
        Build::Problem(problem) => Ok((2, problem_json(p, problem))),
    };
    let (code, mut result) = result?;
    result["meaningScope"] = denotate_plan::scope_json(planner.scope());
    Ok((code, result))
}
fn attach_origins(
    p: &LoadedProgram,
    source_index: &mut denotate_ir_text::origins::SourceIndex<'_>,
    nodes: &std::collections::BTreeMap<denotate_check::AtomKey, denotate_plan::Node>,
    json_nodes: &mut Value,
) -> Result<(), String> {
    let mut metadata = Vec::new();
    for node in nodes.values() {
        let mut origins = std::collections::BTreeSet::new();
        for key in &node.sources {
            let id = p
                .keys
                .bindings()
                .resolve(&denotate_ir::OccurrenceKey::Rule(key.clone()))
                .map_err(|e| e.to_string())?;
            for origin in p.provenance.origins(id) {
                origins.insert(source_index.descriptor(origin).map_err(|e| e.to_string())?);
            }
            if let Some(upstream) = p
                .embedded
                .associations
                .get(&denotate_ir_text::origins::OriginTarget::Occurrence(id))
            {
                origins.extend(upstream.iter().cloned());
            }
        }
        metadata.push(json!(
            origins
                .into_iter()
                .map(|o| json!({
                    "uri": o.source.uri, "view": o.source.view, "hash": o.source.hash,
                    "start": {"line": o.start.line, "column": o.start.column},
                    "end": {"line": o.end.line, "column": o.end.column}
                }))
                .collect::<Vec<_>>()
        ));
    }
    for (node, origins) in json_nodes.as_array_mut().unwrap().iter_mut().zip(metadata) {
        node["origins"] = origins;
    }

    for (n, j) in nodes.values().zip(json_nodes.as_array_mut().unwrap()) {
        if let denotate_plan::Operation::Split {
            when_true,
            when_false,
            ..
        } = &n.operation
        {
            for (arm, name) in [(when_true, "then"), (when_false, "else")] {
                if let Some(r) = arm {
                    attach_origins(p, source_index, &r.nodes, &mut j["operation"][name])?;
                }
            }
        }
    }
    Ok(())
}
// The .den loader owns this encoding. Generic API callers' opaque constant keys
// must not be guessed/decoded by denotate-plan.
fn qualify_constants(p: &LoadedProgram, value: &mut Value) {
    let names = p
        .corpus
        .constants()
        .map(|c| {
            let key = p.keys.constant(c.id).unwrap();
            let (namespace, name): (String, String) =
                serde_json::from_str(&key.name).expect(".den constant key");
            (
                key.name.to_string(),
                json!({"namespace":namespace,"name":name}),
            )
        })
        .collect::<std::collections::BTreeMap<_, _>>();
    fn visit(v: &mut Value, names: &std::collections::BTreeMap<String, Value>) {
        match v {
            Value::Object(o) => {
                if o.contains_key("sort") {
                    if let Some(name) = o
                        .get("name")
                        .and_then(Value::as_str)
                        .and_then(|s| names.get(s))
                        .cloned()
                    {
                        o.insert("name".into(), name);
                    }
                }
                for v in o.values_mut() {
                    visit(v, names);
                }
            }
            Value::Array(xs) => {
                for x in xs {
                    visit(x, names);
                }
            }
            _ => {}
        }
    }
    visit(value, &names);
}
fn problem_json(p: &LoadedProgram, problem: Problem) -> Value {
    use denotate_check::stable_query::{Existence, Uniqueness};
    let mut result = json!({"state":"unresolved"});
    match problem {
        Problem::Meaning(m) => {
            let world = match m.existence {
                Existence::NoMeaning(w) => {
                    result["reason"] = json!("no-meaning");
                    Some(w)
                }
                _ => match m.uniqueness {
                    Uniqueness::Multiple { observation, .. } => {
                        result["reason"] = json!("multiple-meanings");
                        Some(observation)
                    }
                    _ => None,
                },
            };
            if let Some(w) = world {
                let tuple = |a: &denotate_check::GroundAtom| {
                    denotate_plan::atom_json(
                        &denotate_check::AtomKey::from_atom(&p.keys, a).unwrap(),
                    )
                };
                result["world"] = json!({
                    "present": w.present.iter().map(tuple).collect::<Vec<_>>(),
                    "absent": w.absent.iter().map(tuple).collect::<Vec<_>>()
                });
            }
        }
        Problem::Unresolved {
            atoms,
            path,
            dependencies,
            world,
            ..
        } => {
            result["path"] = json!(
                path.iter()
                    .map(|(a, v)| json!({"atom":denotate_plan::atom_json(a),"value":v}))
                    .collect::<Vec<_>>()
            );
            result["dependencies"]=json!(dependencies.iter().map(|(a,b,p)|json!({"consumer":denotate_plan::atom_json(a),"provider":denotate_plan::atom_json(b),"positive":p})).collect::<Vec<_>>());
            if let Some(w) = world {
                result["world"] = json!({"present":w.true_inputs().map(|a|denotate_plan::atom_json(&denotate_check::AtomKey::from_atom(&p.keys,a).unwrap())).collect::<Vec<_>>(),"otherInputs":"absent"});
            }
            result["reason"] = json!("bounded-strategies-unresolved");
            result["atoms"] = json!(
                atoms
                    .iter()
                    .map(denotate_plan::atom_json)
                    .collect::<Vec<_>>()
            );
        }
    }
    qualify_constants(p, &mut result);
    result
}
fn main() -> ExitCode {
    if std::env::args().any(|a| a == "--help") {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    let result = (|| {
        let args = parse(std::env::args().skip(1))?;
        let (membership, sources) =
            filesystem::discover(&args.root).map_err(|e| format!("{e:?}"))?;
        let program = load(&membership, &sources).map_err(|e| format!("{e:?}"))?;
        export(&program, &args).map(|r| (r, args.compact))
    })();
    match result {
        Ok(((code, output), compact)) => {
            let text = if compact {
                serde_json::to_string(&output)
            } else {
                serde_json::to_string_pretty(&output)
            };
            println!("{}", text.unwrap());
            ExitCode::from(code)
        }
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use denotate_ir_text::{ProgramMembership, SourceFile};
    fn program(text: &str) -> LoadedProgram {
        let s = SourceFile::new("file:///plan.den", 1, text);
        load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap()
    }
    fn args() -> Args {
        parse(["root", "--verification", "checks", "--output", "out"].map(str::to_owned)).unwrap()
    }
    #[test]
    fn compact_is_a_flag_without_a_value() {
        assert!(!args().compact);
        let a = parse(
            [
                "root",
                "--verification",
                "checks",
                "--compact",
                "--output",
                "out",
            ]
            .map(str::to_owned),
        )
        .unwrap();
        assert!(a.compact && a.outputs == ["out"]);
    }
    #[test]
    fn export_contains_dependency_plan_and_source_origins() {
        let p = program(
            "input i(); relation out(); out() :- !i(); verification checks { assumptions: []; obligations: []; }",
        );
        let (code, json) = export(&p, &args()).unwrap();
        assert_eq!(code, 0);
        assert_eq!(json["size"]["nodes"], 1);
        assert_eq!(json["inputs"].as_array().unwrap().len(), 1);
        assert_eq!(json["nodes"][0]["origins"][0]["uri"], "file:///plan.den");
    }
    #[test]
    fn missing_meaning_and_limits_have_no_plan_and_nonzero_exit() {
        let p = program(
            "relation out(); out() :- !out(); verification checks { assumptions: []; obligations: []; }",
        );
        let (code, j) = export(&p, &args()).unwrap();
        assert_eq!(code, 2);
        assert_eq!(j["reason"], "no-meaning");
        assert!(j.get("nodes").is_none());
        let p = program(
            "relation out(); out(); verification checks { assumptions: []; obligations: []; }",
        );
        let mut a = args();
        a.options.max_nodes = 0;
        let (code, j) = export(&p, &a).unwrap();
        assert_eq!(code, 2);
        assert_eq!(j["state"], "inconclusive");
    }
    #[test]
    fn explicit_selection_and_resolved_domain_output_expansion() {
        assert!(parse(["root".into()]).is_err());
        let p = program(
            "sort S; const a,b:S; domain S=[b]; relation out(x:S); out(b); verification checks { assumptions: []; obligations: []; }",
        );
        let (_, j) = export(&p, &args()).unwrap();
        assert_eq!(j["outputs"].as_array().unwrap().len(), 1);
        let b = p.corpus.constants().find(|c| c.name == "b").unwrap();
        assert_eq!(
            j["outputs"][0]["atom"]["arguments"][0]["name"],
            json!({"namespace":"","name":b.name})
        );
    }

    #[test]
    fn runnable_example_plan_matches_independent_models_in_every_world() {
        use denotate_check::{
            AtomKey, GroundProgram,
            test_support::rewrites::{stable_models, subsets},
        };
        use std::collections::{BTreeMap, BTreeSet};
        let p = program(include_str!("../../../fixtures/execution-plan/program.den"));
        let v = p.corpus.verifications().next().unwrap();
        let r = p.corpus.relations().find(|r| r.name == "result").unwrap();
        let mut planner = Planner::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            v.id,
            &Limits::default(),
            QueryLimits::default(),
        )
        .unwrap();
        let outputs = planner.relation_outputs(r.id, 0).unwrap();
        let Build::Ready(plan) = planner.build(&outputs, &Options::default()).unwrap() else {
            panic!("expected complete plan")
        };
        let graph = GroundProgram::prepare(&p.corpus, &p.domains, &Limits::default()).unwrap();
        let atoms = graph.atoms().cloned().collect::<Vec<_>>();
        let inputs = graph.input_atoms().cloned().collect::<BTreeSet<_>>();
        let rules = graph.rules().cloned().collect::<Vec<_>>();
        for world in subsets(&inputs.iter().cloned().collect::<Vec<_>>()) {
            let models = stable_models(&atoms, &inputs, &rules, &world);
            assert_eq!(models.len(), 1);
            let values = inputs
                .iter()
                .map(|a| (AtomKey::from_atom(&p.keys, a).unwrap(), world.contains(a)))
                .collect::<BTreeMap<_, _>>();
            let actual = plan
                .execute_permitted(&values, denotate_plan::Order::Semantic, 100_000)
                .unwrap();
            for output in &outputs {
                assert_eq!(
                    actual.outputs[&AtomKey::from_atom(&p.keys, &output.atom).unwrap()],
                    models.first().unwrap().contains(&output.atom)
                );
            }
        }
    }
    #[test]
    fn branch_export_has_join_bindings_nested_origins_and_new_limit_flags() {
        let p = program(include_str!(
            "../../../fixtures/execution-plan-branches/program.den"
        ));
        let mut a = args();
        a.outputs = vec!["result".into()];
        let (code, j) = export(&p, &a).unwrap();
        assert_eq!(code, 0);
        assert_eq!(j["version"], 4);
        assert_eq!(j["size"]["branches"], 1);
        assert_eq!(j["size"]["joins"], 1);
        let split = j["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|n| n["operation"]["kind"] == "split")
            .unwrap();
        for arm in ["then", "else"] {
            for node in split["operation"][arm].as_array().unwrap() {
                assert!(!node["origins"].as_array().unwrap().is_empty());
            }
        }
        assert_eq!(
            split["operation"]["join"]["outputs"]
                .as_array()
                .unwrap()
                .len(),
            2
        );
        let a = parse(
            [
                "root",
                "--verification",
                "checks",
                "--output",
                "result",
                "--max-split-depth",
                "0",
                "--max-splits",
                "2",
                "--max-split-candidates",
                "10",
                "--max-support-trials",
                "0",
            ]
            .map(str::to_owned),
        )
        .unwrap();
        let (code, j) = export(&p, &a).unwrap();
        assert_eq!(code, 2);
        assert_eq!(j["state"], "inconclusive");
        assert!(j.get("nodes").is_none());
    }
    #[test]
    fn reviewer_example_exports_a_direct_read_without_unrelated_support() {
        let p = program(include_str!("../../../fixtures/execution-plan/program.den"));
        let mut a = args();
        a.outputs = vec!["result".into()];
        let (_, j) = export(&p, &a).unwrap();
        let left = j["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|n| n["id"]["relation"]["named"]["name"] == "left")
            .unwrap();
        assert_eq!(left["inputs"].as_array().unwrap().len(), 1);
        assert_eq!(
            left["operation"]["expression"]["nodes"]
                .as_array()
                .unwrap()
                .len(),
            1
        );
        assert_eq!(
            left["operation"]["expression"]["nodes"][0]["read"]["relation"]["named"]["name"],
            "selected"
        );
    }
    #[test]
    fn qualified_constant_names_are_structured_and_preserve_quoted_names() {
        let p = program(
            "sort S; namespace vals {const 'odd value': S;} relation out(x:S); out(vals::'odd value'); verification checks {assumptions: []; obligations: [];}",
        );
        let (_, j) = export(&p, &args()).unwrap();
        assert_eq!(
            j["outputs"][0]["atom"]["arguments"][0]["name"],
            json!({"namespace":"vals","name":"odd value"})
        );
    }
    #[test]
    fn ambiguous_output_cone_is_not_hidden_by_downstream_filters() {
        let p = program(
            "input p(); relation a(); relation b(); relation reject(); a() :- !b(); b() :- !a(); reject() :- a(), !p(), !reject(); reject() :- b(), p(), !reject(); verification checks {assumptions: []; obligations: [];}",
        );
        let mut a = args();
        a.outputs = vec!["a".into()];
        let (code, j) = export(&p, &a).unwrap();
        assert_eq!(code, 2);
        assert_eq!(j["state"], "unresolved");
        assert_eq!(j["reason"], "multiple-meanings");
        assert_eq!(j["meaningScope"]["kind"], "output-cones");
        assert_eq!(j["meaningScope"]["outsideAnalysed"], false);
        assert!(j["world"].is_object());
        assert!(j.get("nodes").is_none());
    }
    #[test]
    fn output_scope_exports_boundary_for_success_and_cutoffs() {
        let p = program(
            "input x(); relation out(); out():-x(); relation bad(); bad():-out(),!bad(); verification checks{assumptions:[];obligations:[];}",
        );
        let (code, j) = export(&p, &args()).unwrap();
        assert_eq!(code, 0, "{j}");
        assert_eq!(
            j["meaningScope"]["coneSize"],
            json!({"atoms":2,"ruleInstances":1})
        );
        assert_eq!(j["meaningScope"]["outsideAnalysed"], false);
        assert!(
            j["contract"]
                .as_str()
                .unwrap()
                .contains("outside not analysed")
        );
        let mut a = args();
        a.limits.max_work = 0;
        let (code, j) = export(&p, &a).unwrap();
        assert_eq!(code, 2);
        assert_eq!(j["state"], "inconclusive");
        assert!(j["meaningScope"]["coneSize"].is_null());
        assert_eq!(j["meaningScope"]["outsideAnalysed"], false);
    }
    #[test]
    fn outside_assumptions_still_restrict_the_plans_input_contract() {
        let p = program(
            "input x();relation guard();guard():-x();relation out();out():-!x();assumption yes:at_least_one(guard,group_by:());verification checks{assumptions:[yes];obligations:[];}",
        );
        let (code, j) = export(&p, &args()).unwrap();
        assert_eq!(code, 0, "{j}");
        assert_eq!(
            j["nodes"][0]["operation"]["expression"]["nodes"][0],
            json!({"constant":false})
        );
        let p = program(
            "input x();relation guard();guard():-x();relation out();out():-x();assumption yes:at_least_one(guard,group_by:());assumption no:empty(guard);verification checks{assumptions:[yes,no];obligations:[];}",
        );
        let (code, j) = export(&p, &args()).unwrap();
        assert_eq!(code, 2);
        assert_eq!(j["state"], "no-permitted-worlds");
        assert_eq!(j["meaningScope"]["outsideAnalysed"], false);
    }
    #[test]
    fn explicit_atom_roots_exclude_sibling_tuples_and_include_legal_absences() {
        use denotate_check::{AtomKey, GroundAtom};
        let p = program(
            "sort S;const a,b,c:S;relation out(s:S);out(a);out(b):-!out(b);verification checks{assumptions:[];obligations:[];}",
        );
        let r = p.corpus.relations().find(|r| r.name == "out").unwrap().id;
        let v = p.corpus.verifications().next().unwrap().id;
        let mut planner = Planner::prepare(
            &p.corpus,
            &p.domains,
            &p.keys,
            v,
            &Limits::default(),
            QueryLimits::default(),
        )
        .unwrap();
        for (name, expected) in [
            ("a", Some(true)),
            ("b", None),
            ("c", Some(false)),
            ("a", Some(true)),
        ] {
            let c = p.corpus.constants().find(|c| c.name == name).unwrap().id;
            let a = GroundAtom::new(r, [c]);
            let result = planner
                .build(
                    &[denotate_plan::Output {
                        atom: a.clone(),
                        priority: 0,
                    }],
                    &Options::default(),
                )
                .unwrap();
            if let Some(expected) = expected {
                let Build::Ready(plan) = result else {
                    panic!("{result:?}")
                };
                let run = plan
                    .execute_permitted(&Default::default(), denotate_plan::Order::Semantic, 1000)
                    .unwrap();
                assert_eq!(
                    run.outputs[&AtomKey::from_atom(&p.keys, &a).unwrap()],
                    expected
                );
            } else {
                assert!(matches!(result, Build::Problem(Problem::Meaning(_))));
            }
        }
        // Relation expansion intentionally selects all three tuples, including b.
        let (code, j) = export(&p, &args()).unwrap();
        assert_eq!(code, 2);
        assert_eq!(j["reason"], "no-meaning");
    }
    #[test]
    fn scheduling_branch_queries_do_not_see_an_outside_paradox() {
        let p = program(&format!(
            "{} relation outside(); outside():-!outside();",
            include_str!("../../../fixtures/execution-plan-branches/program.den")
        ));
        let mut a = args();
        a.outputs = vec!["result".into()];
        let (code, j) = export(&p, &a).unwrap();
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["size"]["branches"], 1);
        let split = j["nodes"]
            .as_array()
            .unwrap()
            .iter()
            .find(|n| n["operation"]["kind"] == "split")
            .unwrap();
        assert!(split["operation"]["then"].is_array());
        assert!(split["operation"]["else"].is_array());
        assert_eq!(j["meaningScope"]["outsideAnalysed"], false);
    }
}

#[cfg(test)]
mod completion_tests {
    use super::*;
    use denotate_ir_text::{ProgramMembership, SourceFile};
    fn run(text: &str) -> (u8, Value) {
        let s = SourceFile::new("file:///completion.den", 1, text);
        let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        export(
            &p,
            &parse(["root", "--verification", "checks", "--output", "out"].map(str::to_owned))
                .unwrap(),
        )
        .unwrap()
    }
    const V: &str = "verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";
    #[test]
    fn completion_exports_real_reject_control_and_both_regions_origins() {
        let (code, j) = run(&format!(
            "input raw();relation h();h():-raw();relation out();out():-raw();{V}"
        ));
        assert_eq!(code, 0);
        assert_eq!(j["version"], 7);
        // The leaf tests h on its actual value; its accepted region follows.
        let leaf = &j["plan"]["next"];
        assert_eq!(leaf["terminal"]["kind"], "classify");
        for nodes in [&j["plan"]["nodes"], &leaf["accepted"]["nodes"]] {
            assert_eq!(nodes[0]["origins"][0]["uri"], "file:///completion.den");
        }
    }
    #[test]
    fn reject_only_is_success_and_unresolved_or_invalid_meaning_is_not() {
        let (code, j) = run(&format!("relation h();relation out();out():-!out();{V}"));
        assert_eq!(code, 0);
        assert_eq!(j["plan"]["next"]["terminal"]["kind"], "reject");
        // No classification interpretation at all: invalid input, rejected (024.38).
        let (code, j) = run(&format!("relation h();h():-!h();relation out();out();{V}"));
        assert_eq!(code, 0);
        assert_eq!(j["plan"]["next"]["terminal"]["kind"], "reject");
        // A decision that varies under H with nothing to split on: refused as
        // ambiguous, naming the decision.
        let (code, j) = run(
            "relation p();p():-p();relation q();q():-q();relation h();h():-p();h():-q();relation out();out();verification checks{semantics:completion;hypothesis:h;decisions:[p];assumptions:[];obligations:[];}",
        );
        assert_eq!(code, 2);
        assert_eq!(j["code"], "plan-multiple-meanings");
        assert_eq!(j["phase"], "classification");
        assert_eq!(j["differing"][0]["relation"]["named"]["name"], "p", "{j}");
        assert!(j.get("plan").is_none());
    }
    #[test]
    fn no_hypothesis_completion_runs_without_descriptors() {
        let (code, j) = run(
            "input raw();relation out();out():-raw();verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
        );
        assert_eq!(code, 0);
        assert!(j["hypothesis"].is_null());
        assert_eq!(j["plan"]["next"]["terminal"]["kind"], "accept");
    }
    /// The exported JSON alone drives this executor: it runs every order of
    /// each region's ready nodes, joins included, and calls code at the facts
    /// a, b and inspect, found by name, where they are true. Only the
    /// endpoints are requested. On the forward route B reads A's write; on the
    /// other, A reads B's.
    #[test]
    fn exported_fact_order_drives_an_independent_executor() {
        let text = "input admissible();input forward();input a_out();input b_out();
            relation accepted();accepted():-admissible();
            relation a_first();a_first():-forward();
            relation a();relation b();
            relation passed_a();passed_a():-a();passed_a():-!a();
            relation passed_b();passed_b():-b();passed_b():-!b();
            a():-a_first();a():-!a_first(),passed_b();
            b():-!a_first();b():-a_first(),passed_a();
            relation got_a();got_a():-a(),a_out();relation got_b();got_b():-b(),b_out();
            relation inspect();inspect():-passed_a(),passed_b();
            verification checks{semantics:completion;hypothesis:accepted;decisions:[];assumptions:[];obligations:[];}";
        let s = SourceFile::new("file:///steps.den", 1, text);
        let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        let args = parse(
            [
                "root",
                "--verification",
                "checks",
                "--output",
                "inspect",
                "--output",
                "got_a",
                "--output",
                "got_b",
            ]
            .map(str::to_owned),
        )
        .unwrap();
        let (code, j) = export(&p, &args).unwrap();
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["version"], 7);
        // The route's two orders are one join, not a fork of the rest.
        assert_eq!(j["size"]["joins"], 1, "{j}");
        assert_eq!(j["size"]["schedulingSplits"], 0, "{j}");
        let name = |a: &Value| a["relation"]["named"]["name"].as_str().unwrap().to_owned();
        let names = |v: &Value| v.as_array().unwrap().iter().map(name).collect::<Vec<_>>();
        assert!(j.get("steps").is_none());
        assert_eq!(
            names(&j["inputs"]),
            ["a_out", "admissible", "b_out", "forward"]
        );
        type Values = std::collections::BTreeMap<String, bool>;
        fn evaluate(e: &Value, values: &Values) -> Option<bool> {
            let name = |a: &Value| a["relation"]["named"]["name"].as_str().unwrap().to_owned();
            let mut parts: Vec<Option<bool>> = vec![];
            for t in e["nodes"].as_array().unwrap() {
                let ix = |v: &Value| v.as_u64().unwrap() as usize;
                let group = |xs: &Value, decisive: bool, parts: &[Option<bool>]| {
                    let xs: Vec<_> = xs
                        .as_array()
                        .unwrap()
                        .iter()
                        .map(|x| parts[ix(x)])
                        .collect();
                    if xs.contains(&Some(decisive)) {
                        Some(decisive)
                    } else if xs.iter().all(Option::is_some) {
                        Some(!decisive)
                    } else {
                        None
                    }
                };
                let v = if let Some(c) = t.get("constant") {
                    c.as_bool()
                } else if let Some(a) = t.get("read") {
                    values.get(&name(a)).copied()
                } else if let Some(i) = t.get("not") {
                    parts[ix(i)].map(|b| !b)
                } else if let Some(xs) = t.get("and") {
                    group(xs, false, &parts)
                } else if let Some(xs) = t.get("or") {
                    group(xs, true, &parts)
                } else {
                    values
                        .get(&name(&t["if"]))
                        .and_then(|c| parts[ix(&t[if *c { "then" } else { "else" }])])
                };
                parts.push(v);
            }
            parts[e["root"].as_u64().unwrap() as usize]
        }
        // Every run of an accepted part: all orders of its ready nodes, then
        // its split or return. Returns the call sequences.
        fn accepted(
            a: &Value,
            values: Values,
            calls: Vec<String>,
            forward: bool,
            out: &mut Vec<Vec<String>>,
        ) {
            let name = |a: &Value| a["relation"]["named"]["name"].as_str().unwrap().to_owned();
            let nodes: Vec<&Value> = a["nodes"].as_array().unwrap().iter().collect();
            for (values, calls) in run(&nodes, values, calls, forward) {
                match a["next"]["kind"].as_str().unwrap() {
                    "return" => out.push(calls),
                    "split" => {
                        let arm = if values[&name(&a["next"]["on"])] {
                            "then"
                        } else {
                            "else"
                        };
                        accepted(&a["next"][arm], values, calls, forward, out);
                    }
                    other => panic!("{other}"),
                }
            }
        }
        // Every order of these nodes' ready ones. A join runs the arm its
        // input selects (every order), then supplies only its listed facts;
        // what the code at a fact writes (`*_out`) is the runtime's.
        fn run(
            nodes: &[&Value],
            values: Values,
            calls: Vec<String>,
            forward: bool,
        ) -> Vec<(Values, Vec<String>)> {
            let name = |a: &Value| a["relation"]["named"]["name"].as_str().unwrap().to_owned();
            if nodes.is_empty() {
                return vec![(values, calls)];
            }
            let mut out = vec![];
            for (i, n) in nodes.iter().enumerate() {
                let ready = n["inputs"].as_array().unwrap().iter().all(|i| {
                    let i = name(i);
                    values.contains_key(&i) || i.ends_with("_out")
                });
                if !ready {
                    continue;
                }
                let rest: Vec<&Value> = nodes
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, n)| *n)
                    .collect();
                let op = &n["operation"];
                let next = if op["kind"] == "split" {
                    let arm = if values[&name(&op["on"])] {
                        "then"
                    } else {
                        "else"
                    };
                    let arm: Vec<&Value> = op[arm].as_array().unwrap().iter().collect();
                    run(&arm, values.clone(), calls.clone(), forward)
                        .into_iter()
                        .map(|(local, calls)| {
                            let mut joined = values.clone();
                            for (k, v) in local {
                                let listed = op["join"]["outputs"]
                                    .as_array()
                                    .unwrap()
                                    .iter()
                                    .any(|o| name(o) == k);
                                if listed || k.ends_with("_out") {
                                    joined.insert(k, v);
                                }
                            }
                            (joined, calls)
                        })
                        .collect()
                } else {
                    let (mut values, mut calls) = (values.clone(), calls.clone());
                    let id = name(&n["id"]);
                    let v = evaluate(&op["expression"], &values)
                        .unwrap_or_else(|| panic!("{id} needed an unpublished input"));
                    values.insert(id.clone(), v);
                    if v && ["a", "b", "inspect"].contains(&id.as_str()) {
                        match id.as_str() {
                            // The later writer reads the earlier one's output.
                            "a" => assert_eq!(calls.contains(&"b".to_owned()), !forward),
                            "b" => assert_eq!(calls.contains(&"a".to_owned()), forward),
                            _ => assert_eq!(calls.len(), 2),
                        }
                        if id != "inspect" {
                            values.insert(format!("{id}_out"), true);
                        }
                        calls.push(id);
                    }
                    vec![(values, calls)]
                };
                for (values, calls) in next {
                    out.extend(run(&rest, values, calls, forward));
                }
            }
            assert!(!out.is_empty(), "no ready node");
            out
        }
        let mut schedules = std::collections::BTreeSet::new();
        for admissible in [false, true] {
            for forward in [false, true] {
                let mut values = Values::from([
                    ("admissible".into(), admissible),
                    ("forward".into(), forward),
                ]);
                let root = &j["plan"];
                assert_eq!(root["next"]["kind"], "leaf");
                for n in root["nodes"].as_array().unwrap() {
                    let v = evaluate(&n["operation"]["expression"], &values).unwrap();
                    values.insert(name(&n["id"]), v);
                }
                if !values["accepted"] {
                    assert!(!admissible);
                    continue;
                }
                let mut out = vec![];
                accepted(&root["next"]["accepted"], values, vec![], forward, &mut out);
                assert!(!out.is_empty());
                for calls in out {
                    assert_eq!(calls.len(), 3);
                    schedules.insert((forward, calls));
                }
            }
        }
        let expected = |order: [&str; 3]| order.map(str::to_owned).to_vec();
        assert_eq!(
            schedules,
            std::collections::BTreeSet::from([
                (false, expected(["b", "a", "inspect"])),
                (true, expected(["a", "b", "inspect"])),
            ])
        );
    }
}
