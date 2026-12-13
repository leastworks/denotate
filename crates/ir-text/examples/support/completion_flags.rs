//! Completion search flags shared by `check-den` and `plan-den`: one
//! spelling, one default and one validation for both commands.
use denotate_check::Limits;
use std::collections::BTreeSet;

#[derive(Debug, Clone)]
pub struct CompletionFlags {
    pub prune: bool,
    pub force: bool,
    pub split_depth: usize,
    pub split_branches: usize,
}
impl Default for CompletionFlags {
    fn default() -> Self {
        Self {
            prune: false,
            force: false,
            split_depth: 0,
            split_branches: 512,
        }
    }
}
pub const HELP: &str = "  --completion-explore (no implicit scheduling slices; invocation timeout and explicit limits still apply)\n  --completion-probe-work N (exploration unsplit probe, default 256000000; 0 skips)\n  --completion-force (opt-in branch constants; requires splits; default off; answers SAT from cached models with a sampled 1% re-solve)\n  --completion-cache-shadow (forcing solves every query; the cache only compares)\n  --completion-full-shortlist (trial every shortlisted split candidate; default stops at the first that cuts in every child)\n  --completion-retire-lift-gates (opt-in: release each cube-lifting gate after use; bounds solve assumptions in long cover loops)\n  --completion-prune (opt-in common-equations pruning; default off)\n  --paranoid (recheck every SAT model against the original rules: a guard against Denotate's own encoding bugs; on in debug builds, off in release)\n  --completion-split-depth N (opt-in input/formula partition depth; default 0/off)\n  --completion-split-branches N (maximum partition leaves per question; default 512)\n";

/// Applies `option` if it is a completion search flag; `Ok(false)` if not.
pub fn apply(
    option: &str,
    value: &mut dyn FnMut() -> Result<String, String>,
    flags: &mut CompletionFlags,
    limits: &mut Limits,
) -> Result<bool, String> {
    let number = |v: String| {
        v.parse::<usize>()
            .map_err(|_| format!("{option} requires a nonnegative integer"))
    };
    match option {
        "--completion-prune" => flags.prune = true,
        "--completion-force" => flags.force = true,
        "--completion-explore" => limits.completion_exploration = true,
        "--completion-cache-shadow" => limits.completion_cache_enforce = false,
        "--completion-full-shortlist" => limits.completion_full_shortlist = true,
        "--completion-retire-lift-gates" => limits.completion_retire_lift_gates = true,
        "--paranoid" => limits.completion_paranoid = true,
        "--completion-probe-work" => limits.completion_probe_work = number(value()?)?,
        "--completion-split-depth" => flags.split_depth = number(value()?)?,
        "--completion-split-branches" => flags.split_branches = number(value()?)?,
        _ => return Ok(false),
    }
    Ok(true)
}
/// The combinations both commands refuse.
pub fn validate(
    flags: &CompletionFlags,
    limits: &Limits,
    seen: &BTreeSet<String>,
) -> Result<(), String> {
    if flags.force && flags.split_depth == 0 {
        return Err("--completion-force requires a positive --completion-split-depth".into());
    }
    if seen.contains("--completion-probe-work") && !limits.completion_exploration {
        return Err("--completion-probe-work requires --completion-explore".into());
    }
    Ok(())
}
