//! Experimental plan export. Source IO and origin rendering remain in the frontend.
#[path = "plan/completion.rs"]
mod completion;
#[path = "support/completion_flags.rs"]
mod completion_flags;
#[path = "support/sat_policy.rs"]
mod sat_policy;
use denotate_check::{Limits, stable_query::QueryLimits};
use denotate_ir_text::{LoadedProgram, filesystem, index, load};
use denotate_plan::{Build, Options, Planner, Problem};
use serde_json::{Value, json};
use std::{path::PathBuf, process::ExitCode};

const USAGE: &str = "just plan-den ROOT --verification NAME [--output RELATION ...] [--hypothesis-settles RELATION ...] [--sweep-questions N|none] [--discovery-width N] [--discovery-patience N|none] [--discovery-directed-phase] [--ranking-probes N] [--no-ranking-peel] [--no-trial-cache] [--no-join-every-split] [--no-branch-complete-arms] [--no-join-parent-proofs] [--no-batch-proof-checks] [--no-locked-owner-first] [--no-owner-classes] [--no-absence-classes] [--one-sided-after-hypothesis] [--no-batch-forcing] [--no-hypothesis-before-downstream] [--no-owner-after-turns] [--no-escape-under-hypothesis] [--no-covered-under-hypothesis] [--no-converge-before-split] [--no-cycle-under-hypothesis] [--no-implied-premises] [--no-converge-once-per-frontier] [--no-implied-shape-memory] [--implied-max-open N] [--no-cycle-probes] [--no-grouped-existence] [--no-batch-frontier-forcing] [--no-reuse-cycle-and-probes] [--no-retained-witnesses] [--first-peel] [--validate-lowering]\n\
  --engine sat (optional; planning always uses SAT)\n\
  --max-atoms N --max-rules N --max-dependencies N --max-work N --timeout-ms N\n\
  --sat-max-solves N --sat-max-refinements N --sat-max-polls N\n\
  --sat-max-conflicts N --sat-max-propagations N --sat-max-worlds N --sat-max-tuples N\n\
  --completion-size-lfp (extra diagnostic pass, off by default)\n\
  --max-nodes N --max-oracle-calls N --max-available N\n\
  --max-split-depth N --max-splits N --max-split-candidates N --max-support-trials N\n\
  --compact (one-line JSON)\n\
SAT defaults: shared cooperative 120000 ms after loading (a completion plan has no deadline unless --timeout-ms is passed, and then the deadline only stops the build; its counted allowances do not depend on it); 5M atoms, 7M rules, 50M dependencies, 2B work. Explicit flags override.\n\
Exports a conditional plan for permitted inputs, not executable code or input validation.\n\
A stable plan needs at least one --output. A completion plan (v10) takes none: it settles every derived fact of the program on each path that a proven rejection does not end. --hypothesis-settles (completion only, repeatable) names a relation whose facts may be settled directly under the hypothesis. --sweep-questions N|none (completion only, an experiment; default 16) sets the checker questions a sweep of proofs asks before a split by rules alone gets a turn; none settles first. --discovery-width N (completion only; default 256) sets the targets per difference clause of the shared ordinary discovery, and --discovery-patience N|none (default none) the consecutive rounds without a confirmed chunk after which it yields its conclusions so far; none never yields. --discovery-directed-phase (completion only, an experiment) sets the solver's saved phases before each difference round so that it tries to flip the whole chunk. Completed discoveries agree; a cutoff can leave different targets unanswered. --question-work N|none (completion only; default 1000000000) is the checker work one question may use across all its searches; --classification-probe N (solves; 0 skips) and --classification-probe-work N (default 100000000) bound the root classification probes together; --ranking-probe-work N (default 20000000) bounds each ranking probe. --ranking-probes N (completion only; default 8) probes the first N shortlisted split candidates with one forcing question per arm over the heaviest frontier facts; 0 ranks by rules alone. --no-ranking-peel (completion only) keeps the probes when a rules-only trial settles at least 90% of the open facts on one arm; by default such a split is taken without them. --no-trial-cache (completion only, for measurement) recomputes every rules-only trial instead of reusing the effect of an input set shared by several trials; the scores are the same. --no-join-every-split (completion only, for comparisons) joins the arms of a split only when both settle facts of a stuck cycle, as before; by default every split whose two arms are feasible and do not reject is joined, and the facts one arm settled wait for the selector to be split on again. Each of these is on by default; for comparisons, --no-branch-complete-arms joins a split with a complete arm, --no-join-parent-proofs owes every fact one arm settled instead of offering it for a proof on the parent path, --no-batch-proof-checks asks every proof's original-witness and totality checks on its own scope instead of once over the union first, --no-locked-owner-first leaves a locked frontier's owner to the late demand, --no-owner-classes branches on owners one at a time instead of by class, --no-absence-classes takes a locked optional field's first owner instead of comparing absence with its values, --no-batch-forcing asks a join's parent forcing questions one scope at a time, --no-owner-after-turns branches on a locked frontier's owner before the downstream turn and the fallback under H, and --no-escape-under-hypothesis keeps a designated fact's rules that read the hypothesis negatively and the fact itself positively in its definition, --no-covered-under-hypothesis keeps the rules of a frontier fact that are covered under the hypothesis on its path, --no-converge-before-split leaves the wait cycles' proofs to the downstream turn, --no-cycle-under-hypothesis keeps the choice under the hypothesis and rule coverage to the frontier at the fallback, --no-implied-premises asks no formula proofs, --no-converge-once-per-frontier asks the wait cycles' proofs, coverage and formula proofs at every new state instead of once per distinct frontier, --no-implied-shape-memory asks a formula proof again within a branch although the fact's rules have the same shape, --no-cycle-probes probes the frontier's facts; the cheaper questions of ask 45 have --no-grouped-existence, --no-batch-frontier-forcing, --no-reuse-cycle-and-probes and --no-retained-witnesses, each giving the answers of the plain questions. --first-peel (an experiment, off by default) stops the rules-only trials at the first candidate in listing order that qualifies as a peel and takes it, which can change the split taken. --implied-max-open N (default 3) bounds the open premises of a rule in a formula proof; facts over it are skipped and reported. --one-sided-after-hypothesis (off by default) lets a turn whose splits all settle nothing by rules on one arm give the downstream turn and the fallback under H their turn first; a choice under H whose check 2 holds only after such a split is then made too early. With it, --no-hypothesis-before-downstream gives the downstream turn its turn before the fallback under H. --max-splits N bounds the two-arm splits of a build: by default 128 for a stable plan and no bound for a completion plan, whose counted allowances bound it; an explicit value applies to both, 0 included. A completion path stopped by --max-splits or --max-split-depth (default 64) is reported inconclusive (plan-split-limit), not blocked. --validate-lowering (completion only) verifies the lowering's two promises instead of trusting them: ordinary totality (every input reaching a path has an interpretation of a settled component's scope) and check 2 for each designated choice under the hypothesis. Forcing and check 1 are proved in both modes. The first confirmed violation of either stops the build with its input, path, earlier choices and literal; a cutoff leaves the candidate unverified.";
#[derive(Clone)]
struct Args {
    root: PathBuf,
    verification: String,
    outputs: Vec<String>,
    /// Completion: relations whose facts may be settled under H.
    settles: Vec<String>,
    /// Completion: the checker's search flags, as `check-den` reads them.
    completion: completion_flags::CompletionFlags,
    /// Whether any completion search flag was passed.
    searches: bool,
    /// `--sweep-questions` or a `--discovery-*` flag was given (completion
    /// only).
    sweeps: bool,
    limits: Limits,
    /// The limits, query limits and flags before the CLI's time-scaled
    /// policy: a completion plan derives fixed counted allowances from them.
    unscaled: (Limits, QueryLimits, std::collections::BTreeSet<String>),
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
        settles: vec![],
        completion: Default::default(),
        searches: false,
        sweeps: false,
        limits: Limits::default(),
        unscaled: Default::default(),
        // Asks 41 to 44 on, as measured; each has its --no- switch.
        options: Options {
            converge_before_split: true,
            cycle_under_hypothesis: true,
            implied_premises: true,
            converge_once_per_frontier: true,
            implied_shape_memory: true,
            cycle_probes: true,
            grouped_existence: true,
            batch_frontier_forcing: true,
            reuse_cycle_and_probes: true,
            retained_witnesses: true,
            ..Options::default()
        },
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
        if arg == "--validate-lowering" {
            result.options.validate_lowering = true;
            result.sweeps = true;
            continue;
        }
        if arg == "--discovery-directed-phase" {
            result.options.discovery_directed_phase = true;
            result.sweeps = true;
            continue;
        }
        if arg == "--first-peel" {
            result.options.first_peel = true;
            result.sweeps = true;
            continue;
        }
        if arg == "--one-sided-after-hypothesis" {
            result.options.one_sided_after_hypothesis = true;
            continue;
        }
        if arg == "--no-ranking-peel" {
            result.options.ranking_peel = false;
            result.sweeps = true;
            continue;
        }
        let switch = match arg.as_str() {
            "--no-branch-complete-arms" => Some(&mut result.options.branch_complete_arms),
            "--no-join-parent-proofs" => Some(&mut result.options.join_parent_proofs),
            "--no-batch-proof-checks" => Some(&mut result.options.batch_proof_checks),
            "--no-locked-owner-first" => Some(&mut result.options.locked_owner_first),
            "--no-owner-classes" => Some(&mut result.options.owner_classes),
            "--no-absence-classes" => Some(&mut result.options.absence_classes),
            "--no-batch-forcing" => Some(&mut result.options.batch_forcing),
            "--no-hypothesis-before-downstream" => {
                Some(&mut result.options.hypothesis_before_downstream)
            }
            "--no-owner-after-turns" => Some(&mut result.options.owner_after_turns),
            "--no-escape-under-hypothesis" => Some(&mut result.options.escape_under_hypothesis),
            "--no-covered-under-hypothesis" => Some(&mut result.options.covered_under_hypothesis),
            "--no-converge-before-split" => Some(&mut result.options.converge_before_split),
            "--no-cycle-under-hypothesis" => Some(&mut result.options.cycle_under_hypothesis),
            "--no-implied-premises" => Some(&mut result.options.implied_premises),
            "--no-converge-once-per-frontier" => {
                Some(&mut result.options.converge_once_per_frontier)
            }
            "--no-implied-shape-memory" => Some(&mut result.options.implied_shape_memory),
            "--no-cycle-probes" => Some(&mut result.options.cycle_probes),
            "--no-grouped-existence" => Some(&mut result.options.grouped_existence),
            "--no-batch-frontier-forcing" => Some(&mut result.options.batch_frontier_forcing),
            "--no-reuse-cycle-and-probes" => Some(&mut result.options.reuse_cycle_and_probes),
            "--no-retained-witnesses" => Some(&mut result.options.retained_witnesses),
            _ => None,
        };
        if let Some(switch) = switch {
            *switch = false;
            result.sweeps = true;
            continue;
        }
        if arg == "--no-join-every-split" {
            result.options.join_every_split = false;
            result.sweeps = true;
            continue;
        }
        if arg == "--no-trial-cache" {
            result.options.trial_cache = false;
            result.sweeps = true;
            continue;
        }
        if arg == "--completion-size-lfp" {
            result.limits.completion_sizes =
                Some(denotate_check::CompletionSizes::with_least_analysis());
            continue;
        }
        let mut flag_value = || {
            args.next()
                .ok_or_else(|| format!("Missing value for {arg}\n{USAGE}"))
        };
        if completion_flags::apply(
            &arg,
            &mut flag_value,
            &mut result.completion,
            &mut result.limits,
        )? {
            result.searches = true;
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
            "--hypothesis-settles" => result.settles.push(value),
            "--sweep-questions" => {
                result.options.sweep_questions = match value.as_str() {
                    "none" => None,
                    n => Some(number(n)?),
                };
                result.sweeps = true;
            }
            "--discovery-width" => {
                result.options.discovery_width = number(&value)?;
                result.sweeps = true;
            }
            "--implied-max-open" => {
                result.options.implied_max_open = number(&value)?;
            }
            "--question-work" => {
                result.options.question_work = match value.as_str() {
                    "none" => None,
                    n => Some(number(n)?),
                };
                result.sweeps = true;
            }
            "--classification-probe" => {
                result.options.classification_probe = Some(number(&value)?);
                result.sweeps = true;
            }
            "--classification-probe-work" => {
                result.options.classification_probe_work = number(&value)?;
                result.sweeps = true;
            }
            "--ranking-probe-work" => {
                result.options.ranking_probe_work = number(&value)?;
                result.sweeps = true;
            }
            "--ranking-probes" => {
                result.options.ranking_probes = number(&value)?;
                result.sweeps = true;
            }
            "--discovery-patience" => {
                result.options.discovery_patience = match value.as_str() {
                    "none" => None,
                    n => Some(number(n)?),
                };
                result.sweeps = true;
            }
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
            "--max-oracle-calls" => result.options.max_oracle_calls = Some(number(&value)?),
            "--max-split-depth" => result.options.max_split_depth = number(&value)?,
            "--max-splits" => result.options.max_splits = Some(number(&value)?),
            "--max-split-candidates" => result.options.max_split_candidates = number(&value)?,
            "--max-support-trials" => result.options.max_support_trials = number(&value)?,
            "--max-available" => result.options.oracle.max_available = number(&value)?,
            _ => return Err(format!("Unknown option {arg}\n{USAGE}")),
        }
    }
    if result.verification.is_empty() {
        return Err(USAGE.into());
    }
    result.unscaled = (
        result.limits.clone(),
        result.queries.clone(),
        explicit.clone(),
    );
    completion_flags::validate(&result.completion, &result.limits, &explicit)?;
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
    let relation = |raw: &str| -> Result<denotate_ir::RelationId, String> {
        let wanted = index::parse_name(raw)?;
        let rs: Vec<_> = p
            .corpus
            .relations()
            .filter(|r| matches(p, r.id, &r.name, &wanted))
            .collect();
        match rs.as_slice() {
            [r] => Ok(r.id),
            _ => Err(format!(
                "Unknown or ambiguous relation {raw}; use its qualified name"
            )),
        }
    };
    if v.options.semantics == denotate_ir::Semantics::Completion {
        if !args.outputs.is_empty() {
            return Err("A completion plan covers the whole program; omit --output".into());
        }
        let mut args = args.clone();
        let flags = &args.completion;
        args.options.completion_search = denotate_check::completion_query::CheckOptions {
            prune: flags.prune,
            force: flags.force,
            split_depth: flags.split_depth,
            split_branches: flags.split_branches,
            ..Default::default()
        };
        if !args.settles.is_empty() {
            let mut settles = std::collections::BTreeSet::new();
            for raw in &args.settles {
                let r = relation(raw)?;
                settles.insert(p.keys.relation(r).map_err(|e| e.to_string())?.clone());
            }
            args.options.hypothesis_settles = Some(settles);
        }
        return completion::export(p, &args, v.id);
    }
    // One deadline across this verification's preparation and queries.
    let mut args = args.clone();
    sat_policy::start(&mut args.limits);
    if !args.settles.is_empty() || args.searches || args.sweeps {
        return Err(
            "--hypothesis-settles, --sweep-questions, --discovery-*, --ranking-probes, --validate-lowering and --completion-* search flags apply to completion verifications"
                .into(),
        );
    }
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
    if outputs.is_empty() {
        return Err("A stable plan needs at least one --output".into());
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
        metadata.push(origins_json(p, source_index, &node.sources)?);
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
/// The source locations of these rules, embedded upstream ones included.
fn origins_json(
    p: &LoadedProgram,
    source_index: &mut denotate_ir_text::origins::SourceIndex<'_>,
    rules: &std::collections::BTreeSet<denotate_ir::RuleKey>,
) -> Result<Value, String> {
    let mut origins = std::collections::BTreeSet::new();
    for key in rules {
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
    Ok(json!(
        origins
            .into_iter()
            .map(|o| json!({
                "uri": o.source.uri, "view": o.source.view, "hash": o.source.hash,
                "start": {"line": o.start.line, "column": o.start.column},
                "end": {"line": o.end.line, "column": o.end.column}
            }))
            .collect::<Vec<_>>()
    ))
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
        println!(
            "{USAGE}\nCompletion search flags, as in check-den:\n{}",
            completion_flags::HELP
        );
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
    fn a_completion_timeout_only_stops_the_build() {
        let parsed = |extra: &[&str]| {
            let mut a: Vec<String> = ["root", "--verification", "checks"]
                .map(str::to_owned)
                .into();
            a.extend(extra.iter().map(|s| s.to_string()));
            completion::limits(&parse(a).unwrap())
        };
        let counted = |(l, q): &(Limits, denotate_check::completion_query::QueryLimits)| {
            (
                l.max_work,
                l.search_guards
                    .as_ref()
                    .map(|g| (g.work, g.solves, g.polls)),
                (
                    q.max_solves,
                    q.max_solver_polls,
                    q.max_conflicts,
                    q.max_propagations,
                ),
            )
        };
        let omitted = parsed(&[]);
        let short = parsed(&["--timeout-ms", "20000"]);
        let long = parsed(&["--timeout-ms", "600000"]);
        // No deadline unless asked for, and none started by the CLI.
        assert_eq!(omitted.0.timeout, std::time::Duration::MAX);
        assert_eq!(short.0.timeout, std::time::Duration::from_secs(20));
        assert!(
            [&omitted, &short, &long]
                .iter()
                .all(|l| l.0.run_deadline.is_none())
        );
        // The same counted allowances whatever the timeout.
        assert_eq!(counted(&omitted), counted(&short));
        assert_eq!(counted(&omitted), counted(&long));
        // Explicit caps still win.
        let capped = parsed(&[
            "--timeout-ms",
            "600000",
            "--max-work",
            "17",
            "--sat-max-solves",
            "3",
        ]);
        assert_eq!((capped.0.max_work, capped.1.max_solves), (17, 3));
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
        run_with(text, &[])
    }
    fn run_with(text: &str, extra: &[&str]) -> (u8, Value) {
        let s = SourceFile::new("file:///completion.den", 1, text);
        let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        let mut a = vec!["root", "--verification", "checks"];
        a.extend(extra);
        export(&p, &parse(a.into_iter().map(str::to_owned)).unwrap()).unwrap()
    }
    /// Questions of one kind the build asked, from its closing event.
    fn asked(j: &Value, question: &str) -> usize {
        let done = j["events"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|e| e["what"].as_str())
            .find(|w| w.starts_with("done:") || w.starts_with("stopped:"))
            .unwrap_or_else(|| panic!("{j}"));
        done.split(&format!("\"{question}\": "))
            .nth(1)
            .map_or(0, |n| {
                n.split(|c: char| !c.is_ascii_digit())
                    .next()
                    .unwrap()
                    .parse()
                    .unwrap()
            })
    }
    const V: &str = "verification checks{semantics:completion;hypothesis:h;decisions:[];assumptions:[];obligations:[];}";
    fn name(a: &Value) -> String {
        a["relation"]["named"]["name"].as_str().unwrap().to_owned()
    }
    #[test]
    fn completion_exports_one_tree_with_step_origins() {
        let (code, j) = run(&format!(
            "input raw();relation h();h():-raw();relation out();out():-raw();{V}"
        ));
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["version"], 10);
        assert_eq!(j["plan"]["end"]["kind"], "complete");
        let steps = j["plan"]["steps"].as_array().unwrap();
        assert_eq!(steps.len(), 2);
        for s in steps {
            assert_eq!(s["kind"], "compute");
            assert_eq!(s["origins"][0]["uri"], "file:///completion.den");
        }
    }
    #[test]
    fn a_ready_plan_can_report_an_input_only_cycle() {
        // The root graph has an input-reading self-loop. Its equation forces
        // p true for either value of x, so ordinary proof can settle it.
        let (code, j) = run(
            "input x(); relation p(); p() :- p(); p() :- !p(); p() :- x();
             verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
        );
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["plan"]["end"]["kind"], "complete");
        let warnings = j["warnings"].as_array().unwrap();
        assert_eq!(warnings.len(), 1);
        let w = &warnings[0];
        assert_eq!(w["code"], "plan-input-only-cycle");
        assert_eq!(w["cycleFacts"], 1);
        assert_eq!(w["inputCount"], 1);
        assert_eq!(name(&w["inputs"][0]), "x");
        assert_eq!(w["origins"][0]["uri"], "file:///completion.den");
    }
    #[test]
    fn timing_lints_name_the_alias_and_the_unguarded_read() {
        let (code, j) = run(
            "input go(); input raw() result; input late() result;
             relation ready() precedence; ready() :- go(); ready() :- !go();
             relation blocked(); blocked() :- !ready();
             relation call() event; call() :- !blocked();
             relation value(); value() :- call(), raw();
             relation seen(); seen() :- go(), late();
             verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
        );
        assert_eq!(code, 0, "{j}");
        let warnings = j["warnings"].as_array().unwrap();
        let codes: Vec<&str> = warnings
            .iter()
            .map(|w| w["code"].as_str().unwrap())
            .collect();
        assert_eq!(codes, ["plan-hidden-wait", "plan-unguarded-read"], "{j}");
        assert_eq!(name(&warnings[0]["event"]), "call");
        assert_eq!(name(&warnings[0]["alias"]), "blocked");
        assert_eq!(warnings[0]["origins"].as_array().unwrap().len(), 2);
        assert_eq!(name(&warnings[1]["input"]), "late");
    }
    #[test]
    fn a_proven_rejection_is_success_and_no_meaning_or_ambiguity_is_not() {
        // H has no producer: every run rejects, and the open loop stays open.
        let (code, j) = run(&format!("relation h();relation out();out():-!out();{V}"));
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["plan"]["end"]["kind"], "rejected");
        // No classification interpretation at all blocks export.
        let (code, j) = run(&format!("relation h();h():-!h();relation out();out();{V}"));
        assert_eq!(code, 2);
        assert_eq!(j["problems"][0]["code"], "plan-meaning-failure", "{j}");
        assert_eq!(j["problems"][0]["phase"], "classification");
        assert!(j.get("plan").is_none());
        // A decision that varies under H is refused, naming the decision.
        let (code, j) = run(
            "relation p();p():-p();relation q();q():-q();relation h();h():-p();h():-q();relation out();out();verification checks{semantics:completion;hypothesis:h;decisions:[p];assumptions:[];obligations:[];}",
        );
        assert_eq!(code, 2);
        assert_eq!(j["problems"][0]["code"], "plan-multiple-meanings", "{j}");
        assert_eq!(name(&j["problems"][0]["differing"][0]), "p", "{j}");
    }
    /// Asks 41 to 44 off: controls of the order before Batch 8.
    const BATCH_7: [&str; 4] = [
        "--no-converge-before-split",
        "--no-cycle-under-hypothesis",
        "--no-implied-premises",
        "--no-cycle-probes",
    ];
    #[test]
    fn a_split_limit_is_an_inconclusive_limit_stop_and_completion_has_no_default() {
        let none: [&str; 0] = [];
        let base = ["root", "--verification", "checks"].map(str::to_owned);
        let parsed = parse(base.clone()).unwrap();
        assert_eq!(parsed.options.max_splits, None);
        assert_eq!(parsed.options.stable_splits(), 128);
        let zero = parse(
            base.into_iter()
                .chain(["--max-splits", "0"].map(str::to_owned)),
        )
        .unwrap();
        assert_eq!(zero.options.max_splits, Some(0));
        // H = p: the g = false arm rejects, so the split branches.
        let fork = "input x();relation g();g():-x();relation p();relation q();
             p():-g(),!q();q():-!g(),!p();
             verification checks{semantics:completion;hypothesis:p;decisions:[];assumptions:[];obligations:[];}";
        let (code, j) = run_with(fork, &none);
        assert_eq!((code, j["state"].as_str()), (0, Some("ready")), "{j}");
        for (flag, resource) in [
            ("--max-splits", "splits"),
            ("--max-split-depth", "split-depth"),
        ] {
            let args: Vec<&str> = [flag, "0"].into_iter().chain(BATCH_7).collect();
            let (code, j) = run_with(fork, &args);
            assert_eq!(code, 2);
            assert_eq!(j["state"], "inconclusive", "{j}");
            let stop = &j["problems"][0];
            assert_eq!(stop["code"], "plan-split-limit", "{j}");
            assert_eq!(stop["state"], "inconclusive");
            assert_eq!(stop["resource"], resource);
            assert_eq!(stop["bound"], 0);
            assert_eq!(stop["path"].as_array().unwrap().len(), 0, "{j}");
        }
    }
    #[test]
    fn a_blocked_path_names_its_facts_rules_and_reason() {
        let (code, j) = run(
            "input x();relation gate();gate():-x();relation p();p():-!gate();p():-gate(),p();
             verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
        );
        assert_eq!(code, 2);
        let blocked = &j["problems"][0];
        assert_eq!(blocked["code"], "plan-value-unresolved", "{j}");
        assert_eq!(blocked["reason"], "no-split");
        assert_eq!(name(&blocked["path"][0]["atom"]), "gate");
        assert_eq!(blocked["path"][0]["value"], true);
        assert_eq!(name(&blocked["facts"][0]), "p");
        assert_eq!(blocked["rules"].as_array().unwrap().len(), 1, "{j}");
        assert_eq!(
            blocked["rules"][0]["origins"][0]["uri"],
            "file:///completion.den"
        );
        // Trusted, forcing only says no constant was found; validation
        // explains it with a totality question.
        assert_eq!(blocked["unsettled"][0]["reason"], "not-forced", "{j}");
        let (_, j) = run_with(
            "input x();relation gate();gate():-x();relation p();p():-!gate();p():-gate(),p();
             verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
            &["--validate-lowering"],
        );
        assert_eq!(
            j["problems"][0]["unsettled"][0]["reason"], "both-values",
            "{j}"
        );
        assert_eq!(asked(&j, "plan_total (explanation)"), 1, "{j}");
    }

    #[test]
    fn a_forcing_cutoff_leaves_the_fact_open_in_both_modes() {
        let program = "relation a();a():-a();a():-!a();
            verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}";
        for mode in [vec![], vec!["--validate-lowering"]] {
            let (code, ready) = run_with(program, &mode);
            assert_eq!(code, 0, "{ready}");
            let mut limited = mode;
            limited.extend(["--sat-max-solves", "1"]);
            let (code, j) = run_with(program, &limited);
            assert_eq!(code, 2, "{j}");
            let open = &j["problems"][0]["unsettled"][0];
            assert_eq!(name(&open["facts"][0]), "a", "{j}");
            assert_eq!(open["reason"], "inconclusive", "{j}");
            assert_eq!(open["phase"], "completion plan forcing", "{j}");
            assert_eq!(open["resource"], "solves", "{j}");
            assert_eq!(asked(&j, "plan_total"), 0, "{j}");
        }
    }
    #[test]
    fn regular_runs_trust_ordinary_totality_and_validation_checks_it() {
        // a is forced true by its own cone (a :- a; a :- !a), a valid
        // lowering: the same ready plan in both modes, no local totality
        // question by default.
        let valid = format!("relation h();h():-a();relation a();a():-a();a():-!a();{V}");
        let (code, j) = run(&valid);
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["lowering"]["mode"], "trusted", "{j}");
        assert_eq!(asked(&j, "plan_total"), 0, "{j}");
        let settle = j["plan"]["steps"]
            .as_array()
            .unwrap()
            .iter()
            .find(|s| s["kind"] == "settle" && name(&s["fact"]) == "a")
            .unwrap_or_else(|| panic!("{j}"));
        assert_eq!(settle["promised"], true, "{j}");
        let (code, checked) = run_with(&valid, &["--validate-lowering"]);
        assert_eq!(code, 0, "{checked}");
        assert_eq!(checked["lowering"]["mode"], "validated", "{checked}");
        assert_eq!(asked(&checked, "plan_total"), 1, "{checked}");
        // A false promise: b has no value off raw, so its forced value is
        // vacuous there. Validation stops with the witness before installing.
        let broken =
            format!("input raw();relation h();h();relation b();b():-!raw();b():-raw(),!b();{V}");
        let (code, j) = run_with(&broken, &["--validate-lowering"]);
        assert_eq!(code, 2, "{j}");
        let violation = &j["problems"][0];
        assert_eq!(violation["code"], "plan-lowering-violation", "{j}");
        assert_eq!(violation["promise"], "ordinary totality", "{j}");
        assert_eq!(name(&violation["literals"][0]["atom"]), "b", "{j}");
        assert!(
            violation["world"]["present"]
                .as_array()
                .unwrap()
                .iter()
                .any(|a| name(a) == "raw"),
            "{j}"
        );
        assert!(violation["choices"].as_array().unwrap().is_empty(), "{j}");
        // Trusted, the same program still cannot export: the accepted run's
        // computed values break b's equation there, and on that input the
        // whole program has no model, so it is reported as no meaning.
        let (code, j) = run(&broken);
        assert_eq!(code, 2, "{j}");
        assert_eq!(j["problems"][0]["code"], "plan-meaning-failure", "{j}");
        assert_eq!(j["problems"][0]["phase"], "processing", "{j}");
        // Explicitly requested designated validation still asks check 2.
        let designated = format!(
            "input enabled();relation expected();expected():-enabled(),expected();relation h();h():-expected();{V}"
        );
        let (_, j) = run_with(
            &designated,
            &["--hypothesis-settles", "expected", "--validate-lowering"],
        );
        assert_eq!(asked(&j, "plan_total (check 2)"), 1, "{j}");
        let (_, j) = run_with(&designated, &["--hypothesis-settles", "expected"]);
        assert_eq!(asked(&j, "plan_total (check 2)"), 0, "{j}");
    }
    #[test]
    fn no_hypothesis_completion_settles_every_fact() {
        let (code, j) = run(
            "input raw();relation out();out():-raw();verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
        );
        assert_eq!(code, 0);
        assert!(j["hypothesis"].is_null());
        assert_eq!(j["plan"]["end"]["kind"], "complete");
    }
    #[test]
    fn a_stop_reports_its_own_path_and_keeps_a_found_block() {
        let run = |text: &str, cap: usize| {
            let s = SourceFile::new("file:///stop.den", 1, text);
            let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
            let cap = cap.to_string();
            let a = [
                "root",
                "--verification",
                "checks",
                "--max-oracle-calls",
                &cap,
            ];
            export(
                &p,
                &parse(a.into_iter().chain(BATCH_7).map(str::to_owned)).unwrap(),
            )
            .unwrap()
            .1
        };
        let stop = |j: &Value| -> Option<String> {
            j["events"]
                .as_array()?
                .iter()
                .filter_map(|e| e["what"].as_str())
                .find(|w| w.starts_with("stopped:"))
                .map(str::to_owned)
        };
        // The stop event's path is the stopped question's path.
        let gated = format!(
            "input x();relation ga();ga():-x();relation a();relation b();a():-ga(),!b();b():-!ga(),!a();relation h();h():-a();h():-b();{V}"
        );
        let mut on_arm = 0;
        for cap in 1..16 {
            let j = run(&gated, cap);
            let Some(event) = stop(&j) else { continue };
            let undecided = j["problems"]
                .as_array()
                .unwrap()
                .iter()
                .find(|p| p["state"] == "inconclusive")
                .unwrap_or_else(|| panic!("{j}"));
            let outcomes: Vec<String> = undecided["path"]
                .as_array()
                .unwrap()
                .iter()
                .map(|o| format!("{} = {}", name(&o["atom"]), o["value"]))
                .collect();
            let at = format!(" at [{}]: ", outcomes.join(", "));
            assert!(event.contains(&at), "cap {cap}: {at} in {event}");
            on_arm += usize::from(!outcomes.is_empty());
        }
        assert!(on_arm > 0, "some cap stops on an arm");
        // A block found before the diagnosis is cut off is still reported.
        let unread = format!("relation h();h();relation d();d():-d();{V}");
        let mut cut = 0;
        for cap in 1..16 {
            let j = run(&unread, cap);
            let Some(event) = stop(&j) else { continue };
            if !event.contains("plan_processing") {
                continue;
            }
            cut += 1;
            let blocked = j["problems"]
                .as_array()
                .unwrap()
                .iter()
                .find(|p| p["reason"] == "no-split")
                .unwrap_or_else(|| panic!("cap {cap}: {j}"));
            assert_eq!(name(&blocked["facts"][0]), "d", "{j}");
            assert_eq!(blocked["diagnosis"]["resource"], "oracle calls", "{j}");
        }
        assert!(cut > 0, "some cap stops the blocked diagnosis");
    }
    #[test]
    fn lowering_diagnostics_name_their_evidence() {
        let run = |text: String, extra: &[&str]| {
            let s = SourceFile::new("file:///lowering.den", 1, text.as_str());
            let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
            let mut a = vec!["root", "--verification", "checks"];
            a.extend(extra);
            a.extend(BATCH_7);
            export(&p, &parse(a.into_iter().map(str::to_owned)).unwrap()).unwrap()
        };
        let world_lacks = |w: &Value, input: &str| {
            w["absent"]
                .as_array()
                .unwrap()
                .iter()
                .any(|a| name(a) == input)
        };
        let enabled = "input enabled();relation expected();expected():-enabled(),expected();";
        // Trusted: the computed trace breaks expected's rule on enabled =
        // false. That is not no-meaning: expected = h = false is a model.
        let (code, j) = run(
            format!("{enabled}relation h();h():-expected();{V}"),
            &["--hypothesis-settles", "expected"],
        );
        let problem = &j["problems"][0];
        assert_eq!(code, 2, "{j}");
        assert_eq!(problem["code"], "plan-trace-violation", "{j}");
        assert_eq!(problem["reason"], "computed-values-break-equations", "{j}");
        assert_eq!(name(&problem["facts"][0]), "expected", "{j}");
        assert!(world_lacks(&problem["world"], "enabled"), "{j}");
        // Validated: the first confirmed counterexample stops the build, with
        // its literal and input.
        let both = format!(
            "{enabled}relation other();other():-other();relation h();h():-expected(),other();{V}"
        );
        let (_, j) = run(
            both,
            &[
                "--hypothesis-settles",
                "expected",
                "--hypothesis-settles",
                "other",
                "--validate-lowering",
            ],
        );
        let violation = &j["problems"][0];
        assert_eq!(violation["code"], "plan-lowering-violation", "{j}");
        assert_eq!(violation["promise"], "check 2", "{j}");
        assert_eq!(name(&violation["literals"][0]["atom"]), "expected", "{j}");
        assert_eq!(violation["literals"][0]["value"], true, "{j}");
        assert!(world_lacks(&violation["world"], "enabled"), "{j}");
        assert_eq!(j["problems"].as_array().unwrap().len(), 1, "{j}");
        // A cut-off check 2 names its limit.
        let (_, j) = run(
            format!("{enabled}relation h();h():-expected();{V}"),
            &[
                "--hypothesis-settles",
                "expected",
                "--validate-lowering",
                "--sat-max-worlds",
                "0",
            ],
        );
        let refusal = &j["problems"][0]["unsettled"][0]["refusals"][0];
        assert_eq!(refusal["outcome"], "inconclusive", "{j}");
        assert_eq!(name(&refusal["fact"]), "expected", "{j}");
        assert!(refusal["resource"].is_string(), "{j}");
        // bad reads b, so b's self-loop is upstream of a's cycle and is chosen
        // first; a's check 2 then finds the witness, with b among the choices.
        let (_, j) = run(
            format!(
                "input h(); input x(); relation g(); g() :- x();
                 relation a(); relation b(); relation bad();
                 a() :- h(); a() :- a(), g(); a() :- a(), !g(); a() :- bad();
                 b() :- h(); b() :- b(); bad() :- !h(), a(), b(), !bad(); {V}"
            ),
            &[
                "--hypothesis-settles",
                "a",
                "--hypothesis-settles",
                "b",
                "--validate-lowering",
                "--sat-max-worlds",
                "1",
                "--max-splits",
                "0",
            ],
        );
        let violation = &j["problems"][0];
        assert_eq!(violation["code"], "plan-lowering-violation", "{j}");
        assert_eq!(name(&violation["literals"][0]["atom"]), "a", "{j}");
        assert_eq!(name(&violation["choices"][0]["atom"]), "b", "{j}");
        assert!(world_lacks(&violation["world"], "h"), "{j}");
        // With nothing computed to split on, the choice is made at the root,
        // where the counterexample disproves the promise: validation stops
        // with a readable event and no split.
        let (code, j) = run(
            format!("{enabled}relation h();h():-expected();{V}"),
            &["--hypothesis-settles", "expected", "--validate-lowering"],
        );
        assert_eq!(code, 2, "{j}");
        let events: Vec<&str> = j["events"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|e| e["what"].as_str())
            .collect();
        let event = events
            .iter()
            .find(|w| w.starts_with("lowering violation: check 2"))
            .unwrap_or_else(|| panic!("{j}"));
        assert!(
            event.contains("expected = true") && event.contains("false [\"enabled\"]"),
            "{event}"
        );
        assert!(!events.iter().any(|w| w.starts_with("split on")), "{j}");
        // A computed gate is split on first (choices are a last resort), and
        // the choice is made on the arm where its promise holds.
        let (code, j) = run(
            format!(
                "input enabled();relation gate();gate():-enabled();relation expected();expected():-gate(),expected();relation h();h():-expected();{V}"
            ),
            &["--hypothesis-settles", "expected", "--validate-lowering"],
        );
        assert_eq!(code, 0, "{j}");
        let events: Vec<&str> = j["events"]
            .as_array()
            .unwrap()
            .iter()
            .filter_map(|e| e["what"].as_str())
            .collect();
        let split = events.iter().position(|w| w.starts_with("split on gate"));
        let check = events.iter().position(|w| w.starts_with("check 1 at"));
        assert!(split.is_some() && split < check, "{j}");
    }
    #[test]
    fn hypothesis_settles_names_designated_relations_for_completion_only() {
        let text = format!("relation p();p():-p();relation h();h():-p();{V}");
        let s = SourceFile::new("file:///completion.den", 1, text.as_str());
        let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        let with = |extra: &[&str]| {
            let mut a = vec!["root", "--verification", "checks"];
            a.extend(extra);
            export(&p, &parse(a.into_iter().map(str::to_owned)).unwrap())
        };
        let (code, j) = with(&[]).unwrap();
        assert_eq!(
            (code, j["problems"][0]["reason"].as_str()),
            (2, Some("no-split")),
            "{j}"
        );
        let (code, j) = with(&["--hypothesis-settles", "p"]).unwrap();
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["plan"]["steps"][0]["under"], "hypothesis", "{j}");
        assert!(with(&["--hypothesis-settles", "missing"]).is_err());
        let s = SourceFile::new(
            "file:///stable.den",
            1,
            "input raw();relation out();out():-raw();verification checks{decisions:[];assumptions:[];obligations:[];}",
        );
        let stable = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        let args = parse(
            [
                "root",
                "--verification",
                "checks",
                "--output",
                "out",
                "--hypothesis-settles",
                "out",
            ]
            .map(str::to_owned),
        )
        .unwrap();
        assert!(export(&stable, &args).unwrap_err().contains("completion"));
    }
    #[test]
    fn completion_limits_and_search_flags_agree_with_the_rust_api() {
        let args = |extra: &[&str]| {
            let mut a = vec!["root", "--verification", "checks"];
            a.extend(extra);
            parse(a.into_iter().map(str::to_owned))
        };
        // The default oracle allowance is the planner's own: 4,096 for
        // completion, 256 for stable, as in the Rust API.
        let default = args(&[]).unwrap();
        assert_eq!(default.options.max_oracle_calls, None);
        assert_eq!(default.options.completion_oracle_calls(), 4096);
        assert_eq!(default.options.stable_oracle_calls(), 256);
        assert_eq!(default.options.sweep_questions, Some(16));
        assert_eq!(
            args(&["--sweep-questions", "none"])
                .unwrap()
                .options
                .sweep_questions,
            None
        );
        assert_eq!(
            args(&["--sweep-questions", "4"])
                .unwrap()
                .options
                .sweep_questions,
            Some(4)
        );
        assert!(args(&["--sweep-questions", "x"]).is_err());
        assert_eq!(
            (
                default.options.discovery_width,
                default.options.discovery_patience
            ),
            (256, None)
        );
        assert_eq!(
            args(&["--discovery-patience", "none"])
                .unwrap()
                .options
                .discovery_patience,
            None
        );
        assert_eq!(default.options.ranking_probes, 8);
        assert_eq!(
            args(&["--ranking-probes", "0"])
                .unwrap()
                .options
                .ranking_probes,
            0
        );
        assert!(!default.options.discovery_directed_phase);
        assert!(default.options.ranking_peel && default.options.trial_cache);
        let off = args(&["--no-ranking-peel", "--no-trial-cache"]).unwrap();
        assert!(!off.options.ranking_peel && !off.options.trial_cache);
        assert!(default.options.join_every_split);
        assert!(
            !args(&["--no-join-every-split"])
                .unwrap()
                .options
                .join_every_split
        );
        let o = &args(&[
            "--no-branch-complete-arms",
            "--no-join-parent-proofs",
            "--no-batch-proof-checks",
            "--no-locked-owner-first",
            "--no-owner-classes",
            "--no-absence-classes",
            "--no-batch-forcing",
            "--no-hypothesis-before-downstream",
            "--no-owner-after-turns",
            "--no-escape-under-hypothesis",
            "--no-covered-under-hypothesis",
            "--no-converge-before-split",
            "--no-cycle-under-hypothesis",
            "--no-implied-premises",
            "--no-converge-once-per-frontier",
            "--no-implied-shape-memory",
            "--no-cycle-probes",
            "--no-grouped-existence",
            "--no-batch-frontier-forcing",
            "--no-reuse-cycle-and-probes",
            "--no-retained-witnesses",
        ])
        .unwrap()
        .options;
        assert!(
            !o.branch_complete_arms
                && !o.join_parent_proofs
                && !o.batch_proof_checks
                && !o.locked_owner_first
                && !o.owner_classes
                && !o.absence_classes
                && !o.batch_forcing
                && !o.hypothesis_before_downstream
                && !o.owner_after_turns
                && !o.escape_under_hypothesis
                && !o.covered_under_hypothesis
                && !o.converge_before_split
                && !o.cycle_under_hypothesis
                && !o.implied_premises
                && !o.converge_once_per_frontier
                && !o.implied_shape_memory
                && !o.cycle_probes
                && !o.grouped_existence
                && !o.batch_frontier_forcing
                && !o.reuse_cycle_and_probes
                && !o.retained_witnesses
        );
        let d = &default.options;
        assert!(
            d.branch_complete_arms
                && d.join_parent_proofs
                && d.batch_proof_checks
                && d.locked_owner_first
                && d.owner_classes
                && d.absence_classes
                && d.batch_forcing
                && d.hypothesis_before_downstream
                && d.owner_after_turns
                && d.escape_under_hypothesis
                && d.covered_under_hypothesis
                && d.converge_before_split
                && d.cycle_under_hypothesis
                && d.implied_premises
                && d.converge_once_per_frontier
                && d.implied_shape_memory
                && d.cycle_probes
                && d.grouped_existence
                && d.batch_frontier_forcing
                && d.reuse_cycle_and_probes
                && d.retained_witnesses
                && d.implied_max_open == 3
        );
        assert!(!d.first_peel);
        assert!(args(&["--first-peel"]).unwrap().options.first_peel);
        assert!(
            !d.one_sided_after_hypothesis
                && args(&["--one-sided-after-hypothesis"])
                    .unwrap()
                    .options
                    .one_sided_after_hypothesis
        );
        assert!(
            args(&["--discovery-directed-phase"])
                .unwrap()
                .options
                .discovery_directed_phase
        );
        let custom = args(&["--discovery-width", "2000", "--discovery-patience", "200"]).unwrap();
        assert_eq!(
            (
                custom.options.discovery_width,
                custom.options.discovery_patience
            ),
            (2000, Some(200))
        );
        assert!(!default.options.validate_lowering);
        assert!(
            args(&["--validate-lowering"])
                .unwrap()
                .options
                .validate_lowering
        );
        let explicit = args(&["--max-oracle-calls", "7"]).unwrap();
        assert_eq!(explicit.options.completion_oracle_calls(), 7);
        assert_eq!(explicit.options.stable_oracle_calls(), 7);
        // check-den's flags, defaults and validation.
        let searched = args(&[
            "--completion-prune",
            "--completion-split-depth",
            "8",
            "--completion-force",
        ])
        .unwrap();
        assert!(searched.completion.prune && searched.completion.force);
        assert_eq!(
            (
                searched.completion.split_depth,
                searched.completion.split_branches
            ),
            (8, 512)
        );
        assert!(
            args(&["--completion-force"])
                .err()
                .unwrap()
                .contains("split-depth")
        );
        assert!(
            args(&["--completion-probe-work", "1"])
                .err()
                .unwrap()
                .contains("explore")
        );
        // They reach the planner's options for a completion verification.
        let text = format!("input raw();relation h();h():-raw();{V}");
        let s = SourceFile::new("file:///completion.den", 1, text.as_str());
        let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        let (code, j) = export(&p, &searched).unwrap();
        assert_eq!(code, 0, "{j}");
    }
    #[test]
    fn completion_refuses_an_output_whose_relation_has_no_tuples() {
        let s = SourceFile::new(
            "file:///completion.den",
            1,
            "sort S;relation out(x:S);verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
        );
        let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        let args =
            parse(["root", "--verification", "checks", "--output", "out"].map(str::to_owned))
                .unwrap();
        assert!(export(&p, &args).unwrap_err().contains("omit --output"));
    }
    #[test]
    fn completion_takes_no_outputs_and_stable_requires_them() {
        let s = SourceFile::new(
            "file:///completion.den",
            1,
            "input raw();relation out();out():-raw();verification checks{semantics:completion;decisions:[];assumptions:[];obligations:[];}",
        );
        let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        let args =
            parse(["root", "--verification", "checks", "--output", "out"].map(str::to_owned))
                .unwrap();
        assert!(export(&p, &args).unwrap_err().contains("omit --output"));
    }
    /// The exported JSON alone drives this executor: it runs every order of
    /// ready steps (a step is ready once its prerequisites are set and sees
    /// only those and the inputs), joins and branches included, and records the
    /// order in which a, b and inspect are settled. On the forward route b
    /// reads a's result; on the other, a reads b's.
    #[test]
    fn exported_prerequisites_drive_an_independent_executor() {
        let text = "input admissible();input forward();input a_ok();input b_ok();
            relation accepted();accepted():-admissible();
            relation a_first();a_first():-forward();
            relation a();relation b();
            relation a_done();a_done():-a(),a_ok();
            relation b_done();b_done():-b(),b_ok();
            a():-a_first();a():-!a_first(),b_done();
            b():-!a_first();b():-a_first(),a_done();
            relation inspect();inspect():-a_done(),b_done();
            verification checks{semantics:completion;hypothesis:accepted;decisions:[];assumptions:[];obligations:[];}";
        let s = SourceFile::new("file:///steps.den", 1, text);
        let p = load(&ProgramMembership::single("plan", [s.uri.clone()]), &[s]).unwrap();
        let args = parse(["root", "--verification", "checks"].map(str::to_owned)).unwrap();
        let (code, j) = export(&p, &args).unwrap();
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["version"], 10);
        type Values = std::collections::BTreeMap<String, bool>;
        fn evaluate(e: &Value, values: &Values) -> Option<bool> {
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
        // Every order of these steps' ready ones. A step sees only the inputs
        // and its prerequisites. A join runs its arm (every order), then
        // supplies only its listed facts.
        fn run(
            steps: &[&Value],
            values: Values,
            inputs: &Values,
            seen: Vec<String>,
        ) -> Vec<(Values, Vec<String>)> {
            if steps.is_empty() {
                return vec![(values, seen)];
            }
            let mut out = vec![];
            for (i, s) in steps.iter().enumerate() {
                let pre: Vec<String> = s["prerequisites"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .map(name)
                    .collect();
                if !pre.iter().all(|k| values.contains_key(k)) {
                    continue;
                }
                let rest: Vec<&Value> = steps
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, s)| *s)
                    .collect();
                let next = match s["kind"].as_str().unwrap() {
                    "join" => {
                        let arm = if values[&name(&s["on"])] {
                            "then"
                        } else {
                            "else"
                        };
                        let arm: Vec<&Value> = s[arm].as_array().unwrap().iter().collect();
                        run(&arm, values.clone(), inputs, seen.clone())
                            .into_iter()
                            .map(|(local, seen)| {
                                let mut joined = values.clone();
                                for k in s["supplies"].as_array().unwrap().iter().map(name) {
                                    joined.insert(k.clone(), local[&k]);
                                }
                                (joined, seen)
                            })
                            .collect()
                    }
                    kind => {
                        let fact = name(&s["fact"]);
                        let v = if kind == "settle" {
                            s["value"].as_bool().unwrap()
                        } else {
                            let mut visible = inputs.clone();
                            for k in &pre {
                                visible.insert(k.clone(), values[k]);
                            }
                            evaluate(&s["expression"], &visible).unwrap_or_else(|| {
                                panic!("{fact} read a value it does not wait for")
                            })
                        };
                        let (mut values, mut seen) = (values.clone(), seen.clone());
                        values.insert(fact.clone(), v);
                        if ["a", "b", "inspect"].contains(&fact.as_str()) {
                            seen.push(fact);
                        }
                        vec![(values, seen)]
                    }
                };
                for (values, seen) in next {
                    out.extend(run(&rest, values, inputs, seen));
                }
            }
            assert!(!out.is_empty(), "no ready step");
            out
        }
        fn block(
            b: &Value,
            values: Values,
            inputs: &Values,
            seen: Vec<String>,
            out: &mut Vec<(Values, Vec<String>)>,
        ) {
            let steps: Vec<&Value> = b["steps"].as_array().unwrap().iter().collect();
            for (values, seen) in run(&steps, values, inputs, seen) {
                match b["end"]["kind"].as_str().unwrap() {
                    "branch" => {
                        let arm = if values[&name(&b["end"]["on"])] {
                            "then"
                        } else {
                            "else"
                        };
                        block(&b["end"][arm], values, inputs, seen, out);
                    }
                    _ => out.push((values, seen)),
                }
            }
        }
        let mut schedules = std::collections::BTreeSet::new();
        for bits in 0..16 {
            let [admissible, forward, a_ok, b_ok] = [1, 2, 4, 8].map(|b| bits & b != 0);
            {
                let inputs = Values::from([
                    ("admissible".into(), admissible),
                    ("forward".into(), forward),
                    ("a_ok".into(), a_ok),
                    ("b_ok".into(), b_ok),
                ]);
                let mut out = vec![];
                block(&j["plan"], inputs.clone(), &inputs, vec![], &mut out);
                assert!(!out.is_empty());
                for (values, seen) in out {
                    assert_eq!(values["accepted"], admissible);
                    schedules.insert((forward, seen));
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
