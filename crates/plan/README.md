# Plain Boolean execution plans

`denotate-plan` is the experimental driver above the checker's stable-query oracle.
It builds a dependency partial order for **explicit output atoms, under one named
verification**, then exports or interprets it. It does not change checking, the
default BDD path, or editor behavior.

```sh
just plan-den ROOT --verification checks --output result
just plan-den fixtures/execution-plan --verification checks --output result
just plan-den fixtures/execution-plan-branches --verification checks --output result
```

Repeat `--output` for more relations. Names follow `.den` name syntax; qualify an
ambiguous name. Output relations expand over the program's resolved domains,
including tuples with no producer. The Rust API also accepts individual atoms and
output priority classes. The command writes JSON, exits 0 only for a complete plan,
and 2 for invalid input, a planning problem, an empty context or exhaustion. It
exports plans; it does not execute a user program.

## Construction and guarantee

`Planner::prepare` retains immutable program, domain and verification inputs.
Grounding, domain/assumption validation and SAT preparation happen at the first
`build`, when the explicit output atoms are known. `relation_outputs` expands the
supplied finite domains before that build. The engine uses the original grounded
upstream union of those atoms, including dependencies removed by later propagation
or subsumption. Every permitted world must have **existence and uniqueness in this
output cone**. Outside rules are not analysed: an unrelated paradox cannot block
a plan, and downstream filters cannot hide ambiguity inside the cone. All selected
assumptions and the full input contract still define W. Successful obligation checks
are not a prerequisite, and building a plan does not prove the obligations.

The underlying checker prepares a verification-local view using input pins proved
by W, and can establish meaning through a bounded one-level partition on an
exactly-one input group. This can eliminate a syntactic cycle from the upfront
meaning check. These input facts are valid only under the plan's selected contract;
original programs and assumptions are not rewritten. The meaning partition is
separate from availability-aware execution scheduling and does not itself emit
plan branches.

Only the requested output cone becomes plan work. Input values are available at
entry, but are not assumed true. Fixed values become constants; ordinary rules
become Boolean expressions once their premises are available. Pure positive SCCs
with settled external premises become least-fixpoint kernels. For remaining cycles,
the bounded SAT expression oracle synthesizes an expression over available values
in the target's transitive producer cone. It then tries removing support values,
keeping a reduction only after another equivalence proof. This is bounded greedy
reduction, not minimum-expression synthesis. Expressions can contain runtime
conditionals without creating scheduling branches.

If extraction cannot finish, the driver ranks available guards by how many internal
cycle edges their two values remove (balanced removal first, then total removal,
then semantic key). It tries the first candidate, validates both paths under the
verification, specializes rules and recomputes ground SCCs. An unknown feasibility
answer never discards a path. A conclusively infeasible arm is omitted and the
surviving work inlined. Otherwise each arm supplies the same declared result
bindings, followed by one shared continuation. Values at a join may differ; only
availability is shared. The parent continues under its original context, without
inheriting either arm's pins or private temporary values. Splits can nest.
There is no global BDD construction or admission rewrite pass.

The correctness argument is induction over availability: input and fixed values
agree with the unique stable model of the output cone; a rule expression preserves that agreement;
a positive component computes its least model under the already-agreeing external
values; an extracted expression has a checked equivalence over those values.
A split reads an already-agreeing value; its feasible arms partition the parent
context, and specialization preserves the original rules' meaning on each arm.
Induction applies within each arm. Each joined binding therefore agrees with the
unique cone model on whichever arm ran, which justifies the shared continuation without
assuming any joined value true. Thus each newly available value agrees too.
Independent ready nodes commute, so changing their schedule preserves the requested
outputs.

The plan has implicit entry (inputs) and exit (outputs). Nodes use semantic atom
keys and declare value dependencies. Direct source rule keys retain provenance;
the `.den` command adds source spans and embedded `loc(...)` descriptors separately.
An extracted expression's sources identify its defining rules, not every rule used
in its SAT proof. A constant with no producer refers to its declaration through its
output key. JSON version 4 explicitly reports `meaningScope` (original cone sizes,
existence-and-uniqueness requirement, and `outsideAnalysed: false`) and nests `then`/`else` regions under a `split` and declares
its `join.outputs`. Node IDs are local to a region: a complete address includes its
semantic branch path. Size reports count branches and joins separately, including
both arms; depth includes the longest arm. The `.den` command renders constant
names as `{namespace, name}`; the generic API preserves opaque frontend keys.
The export is experimental and has no import compatibility promise.

`Plan::execute_permitted` is a bounded reference interpreter. The caller must first
validate its complete input snapshot against domain/cardinality restrictions and
the selected assumptions. **It does not perform input admission.** Every input it
reads must have an explicit Boolean value; missing is an error, not absence. No
runtime permission, strict/run-and-log policy or contract validation is implied by
this low-level API. The CLI does not expose unchecked interpretation.

The interpreter runs computations once and kernels to their least fixpoint.
Semantic-key, reverse-key and output-priority policies choose only among ready
nodes. Priority propagates to output providers and cannot change their meaning.
Tests compare all three schedules with independent stable models on tiny worlds.
Only the selected arm runs, in its own value scope. The execution result also
records the guards and choices of branches taken.

## Bounds and remaining work

The Rust API's checker limits bound preparation and each meaning/oracle operation.
The `plan-den` CLI uses the SAT exploration profile: a shared cooperative 120-second
deadline after loading, 5M atoms, 7M rules, 50M dependencies and 2B work. Explicit
flags override these; `--engine sat` is accepted but optional because planning uses
SAT. Completion size output includes join work and stage timing; its extra LFP
comparison requires `--completion-size-lfp`. See `just plan-den --help`.
Preparation keeps its own checker deadlines and is excluded from the driver's
elapsed construction time. Construction separately charges its graph/expression
work to `Limits::max_work`
and checks cancellation/deadline between operations; a solver operation has its
own cooperative timeout and can finish after the driver deadline, which is then
reported as inconclusive. `Options` caps plan nodes (100,000) and oracle calls (256),
with the existing per-call `OracleLimits`. Additional defaults are 64 nested splits
(also the hard safety ceiling), 128 attempted splits (stable plans; a completion plan
has no default split count, see below), 256 candidate guard/component pairs
per ranking step and 64 support-removal trials per build. Both arms' construction
counts against the shared node/work/call allowances, even if later pruned. The node
cap counts operations; reported size additionally counts their implicit joins.
Optional support trials use the oracle-call allowance too. The interpreter charges
branch-scope copying and requires an explicit work cap.

The CLI exposes atom/rule/work/time, plan-node/oracle-call and available-value caps,
plus `--max-split-depth`, `--max-splits`, `--max-split-candidates` and
`--max-support-trials`; the Rust API exposes all checker and oracle settings.

Repeated builds with the same output atom set reuse the scoped engine's query
cache. Reordering outputs or changing priorities does not change that scope. A new
output set drops the old engine before preparing a replacement; failures cannot
publish its stale scope. `Planner::scope()` is available after successful scope
preparation for the latest build attempt, and complete plans retain `Plan::scope()`.
Edits need a fresh planner. There is no session integration or reusable plan cache. Semantic
keys identify nodes, not sufficient cache invalidation inputs.

Joins currently share only the continuation of sibling arms that supply the same
chosen component's bindings. The driver does not memoize or merge unrelated branch
states, or backtrack to a lower-ranked split after failure. A downstream rule may
eliminate an upstream alternative in whole-program models,
but that is not a proof of unique output-cone meaning. Such a cone is refused with
its ambiguity witness. Full grounding and retained evidence still cover the program;
this scope change makes no preparation-memory claim.

Local BDD strategies, slots/writers and sharing the partition with meaning
checks are subsequent increments. No failed bounded strategy establishes that no
static order exists. `Build::Problem` preserves semantic counterexamples, or the
remaining atoms, signed dependencies, path pins, an example stable world and the
oracle answer. The world illustrates the unresolved context, not an impossibility
proof. Exhaustion reports its phase/resource and is explicitly inconclusive; it
does not yet include that residual report. Partial construction never exposes a
`Plan`.

This is a ground-level foundation, not yet a corpus-scale performance claim. The
driver indexes the prepared graph, scans worklists for ready values, and can retry
rules after progress; each branch specializes the output cone again. The interpreter
and depth exporter also use simple ready scans. Lifted units, incremental worklists and shared branch partitions need their
own measurements and validation.


## Pure tasks and produced inputs (Rust API)

`Planner::build_with_tasks(outputs, tasks, options)` accepts explicit `Task`
descriptors. Each has a lowerer-owned qualified key, optional Boolean applicability
atom, ordered Boolean argument atoms, a nonempty set of result input atoms, and
source rule keys for provenance. Multiple tasks cannot produce the same input atom.
No names are inferred, no relation equations are added, and there is no new `.den`
syntax. The example exports a plan and executes both orders:

```sh
just plan-task-example
```

A result is an input to the relational model, but not an executable entry input.
The driver follows both original rule dependencies and the arguments/applicability
of reachable tasks when preparing its scope. This is a transitive closure: an
argument can itself need another task. An unused task's dependencies do not expand
scope. Full grounding, the full input universe and all selected assumptions remain.
Task descriptor edits invalidate the prepared engine even if output roots match.
Scope includes original arguments even if a task later proves inactive; this is a
conservative prerequisite, not a path-minimal meaning check.

Calls run once their applicability and arguments are available. They publish all
results together. False applicability skips the callback and publishes false for
every result; under a proven false path, arguments need not be available. This is
an explicit inactive-call convention for the Boolean encoding, not a conversion of
unavailable values to absence. Results never become entry bindings, constant
computations, synthesized expressions or positive-kernel outputs. Other relational
values can still be computed without a call when their equivalence proof allows it.
Positive relational recursion remains supported; one-shot tasks cannot be iterated
as a least fixpoint.

For this foundation, a scheduling split with tasks keeps the rest of that region's
requested work in each arm. It does not share a task continuation after the join.
Already executed tasks' bindings are inherited; tasks executed in an arm cannot be
forgotten and run again later for a second result. This is conservative, may duplicate
plan structure, and keeps task-state merging out of this increment. Plain plans
retain their existing sibling joins. Callback purity means all ready-node orders
agree on results; callback order is observable only in the execution trace.

`execute_with_tasks` receives entry inputs and a callback. The callback sees only
its task key, ordered argument values and declared result keys. It returns exactly
one Boolean value per result; missing or extra keys are errors. Task failures abort
this reference interpreter. Supplying a task-produced atom at entry is an error,
and `execute_permitted` refuses task configurations without a callback. The task
events distinguish invocations from skips. JSON v4 includes `call` operations and
separate `inputs` / `producedInputs`; call keys and source rule keys survive export.

**Conditional guarantee:** the completed observation (entry inputs plus actual
callback results, false for skipped calls) must satisfy the input contract and W.
Unlike the plain interpreter, this observation is not available at entry. This API
requires pure deterministic callbacks whose results respect that contract; it does
not validate that promise or claim permission to execute. Callbacks must not be
passed counterfactual precomputed results to bypass scheduling. Since a pure call
is demanded only when a required value needs it, unused task results need only
admit a permitted completion. No production execution, strict/run-and-log policy,
writer-conflict handling, mandatory/optional slot arguments or trace-before-use is
implemented yet. Those remain the next task/slot increment.

Descriptor traversal and extra scope closure use existing work/cancellation limits.
Task nodes, split arms and interpreter bookkeeping use the existing allowances.
An arbitrary host callback cannot be preempted by the interpreter's operation cap;
its resource control belongs to the host. No new performance claim or limits policy
is introduced.

## Completion plans

`denotate_plan::completion::Planner` builds one plan for the whole program under a
completion verification ([plan 010 design](../../docs/decisions.md)). It emits JSON
**v10**; the stable planner and its export keep their contract.

```sh
just plan-den fixtures/execution-plan-completion --verification checks
just plan-completion-example
```

A completion plan takes no `--output`: it settles every derived fact of the program
on each path that a proven rejection does not end. `Options::hypothesis_settles`
names the relations whose facts may be settled directly under the hypothesis H; in
`plan-den`, repeat `--hypothesis-settles RELATION`. Designating a relation is the
lowering's promise that each such choice leaves every run of its path an
interpretation (check 2). A lowering can express the permitted values with an
authored escape rule such as `d :- guard, d, !H`. Where the guard holds and H
is false, this rule permits d to stay true without support from another rule.
The planner omits the escape's self-edge when identifying cycles. For a
designated d the escape is left out of evaluation (`escape_under_hypothesis`,
see below): d follows its other rules before H is known. Otherwise rule
evaluation uses the entire body: when a live escape leaves d undecided, a
split on a computed H can let the false arm reject with d open, and on the
true arm the escape is dead and the remaining rules decide d.
For ordinary settlement the lowering also promises
that every input reaching the step has an interpretation of the component's
scope consistent with the path and earlier choices (ordinary totality).
Both promises are trusted by default. `Options::validate_lowering`
(`--validate-lowering`) checks them before installation. The first confirmed
violation of either stops validation with the input, path, earlier choices and
proposed literal; a cutoff leaves the candidate unverified. A choice made on a
join's arm stays in force on the runs that took that arm, so later checks and
replay see it. Validation is meant for small programs that test a lowering;
corpus runs trust it. `Options::max_nodes` bounds every
step of the exported tree, arm steps and branch ends included.

**The frontier.** Proof, choice and split work goes to the frontier: the open
cycles (several facts, or a live self-loop) that depend on no other open cycle.
Independent cycles are on it together. Value cycles have priority. When those
are exhausted, cycles through live precedence waits supply the frontier.
Ordinary proofs use each member's original value component. Waits contribute
their readers to ranking and can be settled only by computation. Split candidates are the computed premises
of the frontier's live rules, ordered by the number of those rules that read them,
before the candidate cap applies. Other open facts wait for their rules once the
frontier is cut. Before a path blocks they get one turn: first the splits only
they read, then their proofs. The turn ends at its first progress.
Proofs start from one discovery over every component of the turn. A fact shown
to vary there varies in its own component, so each component's forcing question
targets only the remaining facts. If discovery covered exactly the component's
scope, its proved agreements can be installed directly. In validation mode
installation still requires a successful ordinary totality check. A discovery
keeps its reference model and each model that showed a fact to vary. The
path's next discovery, after a fix or in an arm below, offers them back. Each
useful offer covering the current read atoms is tried as a SAT assumption on
each of those atoms. A successful replay supplies a witness from the current
question. Agreement still requires an UNSAT difference query. Replays consume
the solve allowance and can change how many targets are answered before a cutoff.
As an experiment, `discovery_directed_phase` sets the solver's saved phases
before each difference round to the values that differ from the reference, so
the solver tries to flip several targets in one model. It is off by default.
Completed discoveries agree. A cutoff can leave different targets unanswered.

**A join at every split.** When both arms of a taken split are feasible and
neither rejects, they are joined. A fact settled on both arms is supplied by the
join: each arm keeps its own steps, and the continuation reads `if x then a else
b`. A fact settled on one arm only is offered once for an ordinary proof on the
parent path, before the split, in its own component's scope; if it is not
proved, it is owed by the selector `x`. Owed facts are not proof targets and `x`
is not a split candidate while it owes them; the rest is planned once from the
joined state. When no other work makes progress, `x` is branched on again as an
ordinary split; it never joins again on that continuation. An owed fact is
released as soon as one of its owners has a real outcome. A supply whose value
rests on a proof or choice private to one arm is not joined: the split branches,
and the reason is reported. Each attempted join reports the facts settled on
both arms and on one, the proof targets, scopes, proofs and owed facts, and the
questions it asked with their time. `join_every_split = false` joins only when
both arms settle facts of a stuck cycle, as before, for comparisons.

A split one of whose feasible arms is complete branches instead (the arm is a
leaf with nothing to share; `branch_complete_arms`). The parent proof pass can
be turned off (`join_parent_proofs`), owing every one-sided fact. A proof
pass, at a join or in an ordinary sweep, asks its original-witness and
validation totality checks once over the union of the forced scopes: a model
of the union restricts to a model of each scope, and union totality on an input
gives each scope a model there. An empty union, a union gap or a cutoff sends
each scope to its own question, so a violation is reported only on an
individual gap (`batch_proof_checks`). A join's parent pass also batches its
forcing questions (`batch_forcing`): in one encoding where each scope's
equations hold only while it is selected, a model of every scope gives the
reference values, and the batch asks whether some selected scope has a model
of its own in which a proposed value differs. Union agreement alone would
not do: a value can vary in its own scope while every model of the union
agrees, even when the union is total. An empty union, retained equations or
a cutoff send unresolved scopes to their own questions. A scope whose
targets have all been witnessed at both values is already answered.
Ordinary sweeps and choices under H keep their own questions. A frontier is
locked when an open frontier fact is owed, its owner is still computed, and
no other eligible computed premise of the frontier's live rules can be split
on. A locked frontier branches on the owner owing the most owed frontier
facts, ties in join order, before a paused turn, a downstream peel or a choice
under H (`locked_owner_first`). When that owner tests a value of an exclusive
input, the owners testing that input's values are tried by rules alone and
compared on the frontier's facts. A family of value facts may be left out
when every member's live definition requires its corresponding positive value
test and the remaining rule bodies agree across the family. Their common
guards, the hypothesis, events and precedence facts stay in the comparison. A class covering
every outcome still possible is released together, with no branch; otherwise
the branch is at a class boundary, a single owner first (`owner_classes`). On
an optional input absence, every member false, is one more trial; it has no
owner to branch on. The field's presence, one live rule per possible value
with an equal guard, is left out like the value facts. Values that form one
class are released together even when absence differs, and presence then
decides absence once it is computed (`absence_classes`). When every split of
a turn settles nothing by rules on one of its arms, the downstream turn and
the fallback under H come first; the best of those splits is taken if neither
progresses (`one_sided_after_hypothesis`, off by default: a choice under H
whose check 2 holds only after such a split would be made too early). With it,
the fallback under H comes before the downstream turn, whose splits cannot cut
the waiting turn's knot (`hypothesis_before_downstream`). A locked frontier's
owner branch, with its classes, comes after the downstream turn and the
fallback under H, in place of the plain late demand (`owner_after_turns`).

**Escapes left out under H.** A designated fact's rule that reads the
hypothesis negatively and the fact itself positively is left out of its
definition (`escape_under_hypothesis`). On an accepted run it is dead, and on
any run it can only support a value the other rules already give, so a
computation from the other rules satisfies the whole equation. A settle step
keeps such rules in its definition: a value chosen under H may rest on one on
a run that rejects. The export lists them under `leftOut`.

**Covered rules left out under H.** At the fallback under H, for an open
frontier fact whose live rules each have one premise left, a rule whose
premise is open is asked against the fact's decided rules: is there an H-model
on the path with that premise true and every decided rule false? If not, the
rule is covered: it is left out on this path and below, the fact follows its
other rules, and the compute step lists it under `covered`
(`covered_under_hypothesis`). Each fact's questions are asked over its own
cone and H's, never over another fact's: a component with no interpretation
elsewhere would make every rule look covered. A newly covered rule restarts
scheduling, and covered rules leave the open graph, the frontier and split
ranking, so a cut that breaks a cycle counts even while its fact stays open.
The trace check compares the whole authored equation on accepted runs. A
complete leaf is also checked for wrong rejections if the program omits an
escape or the path has covered a rule. The branch outcomes and computed
H = false select the inputs to check. If H can be true in its original
classification cone on any such input, `RejectionViolation` blocks export.
A free-input H gives the verdict directly. A run that rejects may carry values that
contradict rules left out under H, of either kind, but only through tainted
values: those computed with an escape or covered rule left out, or computed
from such a value when the other prerequisites and inputs do not decide the
retained rules. `Execution::omissions` records the history across executed
arms. `Execution::tainted_values` identifies the affected values still visible
at the terminal, including those supplied by joins. A computation still decides its
retained definition on every run; a proof's mismatch is held until the run's
outcome only if it disappears without the tainted values.
`Engine::plan_exists_batch` answers many existence questions on one path
over one encoding, each question's literals as assumptions.

**Converging on the wait cycles (asks 41 to 44).** The wait cycles are every
cyclic component of the live wait graph (precedence facts included, escape
self-edges and dead or covered rules absent); in practice one large SCC. On a
real path, once rules and the frontier's own work settle nothing, four steps
come before the split choice, and any progress returns to propagation:
ordinary proofs over the value components that meet the wait cycles, batched
as ask 33's (`converge_before_split`); one designated choice under H over the
wait cycles as well as the frontier, then 39(b)'s coverage for every
wait-cycle fact, remembered per branch by rule shape (`cycle_under_hypothesis`);
and formula proofs (`implied_premises`). A formula proof computes a wait-cycle
fact whose partial rules each have computed operands and at most
`implied_max_open` open premises (more is skipped and reported): when no run of
the path, in the fact's own scope without H, has a rule's operands at their
literals with an open premise against its literal, the fact is the OR of its
rules over their operands. A positive witness of the scope is required (on the
original equations too when precedence was substituted, and totality when
validating), operands must be values the local interpretation shares (no
proved, joined or omitted values on their way), and an erased premise may not
guard a declared result. The compute step lists the implied premises per rule
(`implied`), the fact's whole equation is compared on accepted runs, and the
leaf's rejected inputs are checked against H. Ranking probes target the wait
cycles' facts by their readers there (`cycle_probes`). Two memos keep the pass
from repeating itself (`converge_once_per_frontier`, `implied_shape_memory`).
The cycles' proofs, coverage and formula proofs are asked once per distinct
frontier: a state whose frontier facts equal those of the last full pass on its
path (a peel's other arm, say) makes only the choice under H. A deferred pass
runs in full before a block or a split limit. A pass that makes progress,
pauses or hits a question limit cannot defer the next frontier. Within a
branch context, a conclusive refusal of a formula proof is reused while the
fact's live rules keep their shape. A cutoff during the proof, including its
witness or totality checks, leaves it eligible for retry. The library
keeps these off by default; `plan-den` turns them on, each with a `--no-`
switch, and `--implied-max-open N` sets the bound.

**Cheaper questions (ask 45).** Each has an off switch and gives the answers
of the plain question. `grouped_existence`: coverage and formula-proof
questions of up to 64 facts share one union encoding
(`Engine::plan_exists_groups`); a union model answers a fact's question, and a
"no run" there is asked again in the fact's own scope. `batch_frontier_forcing`:
the frontier's forcing is batched as ask 33's. `reuse_cycle_and_probes`: the
wait cycles are computed once per unchanged state, and a ranking probe's
answer is reused for the same selector, value, outcomes, choices, carried
choices and targets, its gain counted with the current weights.
`retained_witnesses`: input assignments known to reach the path (from acceptance
answers and from discovery models found on it, `Engine::discovery_values`)
are retained per path, filtered at each split by the parent's own computation of
the selector and dropped at a choice under H; two of them computing a B2
candidate differently show it varies, and one with H = v answers "can H be
v". The end-of-build event "cheaper questions" counts what each saved. The run
and correspondence walks are iterative, so long chains of computations do not
exhaust the stack. An experiment, `first_peel` (`--first-peel`, off by
default), stops the rules-only trials at the first candidate in listing order
that qualifies as a peel and takes it: fewer trials, possibly a different
split.

**Rejected terminals.** At a rejected terminal where H is already settled on
the path, no permitted input reaching it may have H settled true by the plan
(a constant, its computation, or an input H); otherwise the build reports
`ContradictoryRejection` with that input instead of exporting.

**Constants reach computed facts.** A split outcome or a fix can make a fact
that was already computed constant on its path. Its computed readers are then
rechecked through their saved computations, to a fixed point. A reader whose
computation folds to one value is constant there, in three values: one false
conjunct decides an AND, and a join's conditional decides when both arms agree.
It keeps its step and formula and adds no step: that computation already gives
the value on every run of the path. Rules then see the constant, so a rule it
eliminates no longer holds its head back or keeps a wait cycle live. A join's
computation also depends on its selector, so a later constant there reaches it.
After a join, a value every feasible arm made the same constant stays constant.
Split trials propagate in the same way, are credited for the open facts it
settles and restore what they refined.

**Precedence relations.** Facts of relations declared `precedence` order steps
only. Before scheduling, one checker question certifies that each has one value
in every interpretation of its own cone on every permitted input. Facts constant
by their rules alone are settled first: a fold of known values, where two
bodies differing only in one literal's sign cover their shared rest. One model
with all their cones active witnesses them; the others get their own solves.
Anything less blocks the plan in both modes. Forcing, discovery, check 1 and ranking probes
then substitute these constants; totality, existence, check 2, classification
and trace checks keep the original equations. A proof found on the substituted
equations is installed only once the original scope has an interpretation on a
run of the path. The facts stay out of the value cycles, proof targets and
splits, and are settled only by computation. Facts of relations declared
`event` are settled true only by computation too, with or without precedence
facts: proofs, fixes and choices under H, the hypothesis included, may settle
them false only. Every other fact keeps its proofs. The reference interpreter
rejects a plan that proves a precedence fact or a true event. With warnings
requested, the build also reports an event rule that reads an undeclared alias
of a wait it does not read itself (`HiddenWait`) and a rule that reads a
`result` input without a positive event literal or a precedence literal in the
same body (`UnguardedRead`).
A split that lets a precedence fact be computed counts
as progress. A path blocked with every split tried, whose open facts still wait
on each other through a precedence fact, is reported as `CannotSequence`; at a
split limit, when the candidate cap dropped a candidate, or when a fact read once
was left out of the split candidates and feeds the cycle, the block stays a
search limit.

**Fixes and split ranking.** Before split trials, the computed candidates of the
current turn are tested together, in one question on one encoding: one run
reaching the path proposes each value, and each further run whose computation
contradicts a proposal removes it. The survivors are fixed at once, with no
branch and no depth, also at a split limit. Fixed constants hold on every
reachable input. Splits and fixes also propagate required raw input values
through the candidate's saved computation. A required true tuple excludes its
siblings in the same declared or selected exclusive input group. The path
retains the original outcome formula. Its derived fact remains a prerequisite
when an implied input simplifies a later rule. Input refinements are private
to the arm unless all feasible arms agree at a join.

A candidate shown to vary stays varying on the path and is
not proposed again until a split adds an outcome. With no frontier, the fix
candidates are ordered by the number of live rules of open facts reading them,
and the fix is asked before the proofs over every open fact.

Splitting and fixing use separate candidate lists. A fact mentioned by exactly
one ground rule of the program, and only positively, passes that reader's
weight upstream when a live rule has an eligible computed premise. If there
is no replacement, the fact itself stays eligible. Weight passes transitively; split candidates are ordered by these
counts. H stays a candidate. The fix list keeps the facts read once and reaches
what they read. A split's rules-only trial starts
from the candidate's readers, since the path is at a rules fixpoint, and is
undone on one working copy. The first
`ranking_probes` candidates (default 8) in the reader-ordered shortlist are
probed: on each arm, one forcing question over the frontier facts most read by
frontier rules. Candidates that resolve weight on both arms come first, by the
lowest average weight left open. A conclusive zero on one arm moves a candidate
last, where it remains the fallback. An unanswered probe changes nothing.
Unless a probe of the ranking found a candidate two-sided, the split is the
first candidate, in ranked order, whose full trial makes progress on either
arm; the rest are not tried. A candidate whose rules-only trial settles at least
90% of the open facts on one arm (a peel) is ranked first, the first such in
rules-only order, and that ranking asks no probes (`ranking_peel`). Within one
ranking, the effect of an implied input set shared by several trial arms is
computed once without a candidate and replayed (`trial_cache`), within a
storage bound that counts keys, rows and retained formulas; a set whose effect
does not fit is not built again in that ranking. Each trial still installs its
own candidate and propagates it to the same fixed point, so the scores are
unchanged. An effect that decides the candidate the other way is not used for
that arm: the trial pins the candidate first, as without the cache. A peel that
cannot be taken (both arms unreachable) leaves the rest of its turn ranked as
usual, without it.

**Choices under H are a last resort.** Split trials, speculative arms and the
finishing of trial arms make no choices under H. When the actual path would
otherwise block, also at a split limit, a designated fact of a frontier cycle may
be chosen under H: one choice, then rules and ordinary scheduling resume. A
fallback that found nothing is not repeated in the same path context. If no
choice holds on the path, the split whose arms let H force the most open
designated frontier facts is taken (H discovery in each arm, nothing installed),
and each arm schedules on its own.
When H has already been computed, it is also eligible as a split candidate on
the frontier and deferred turns. If the capped list omits H, it is added before
the candidates are scored. This split branches on the computed classification
and can finish its false arm without a designated proof.

**Budgets.** Scheduling uses counted allowances for oracle calls, solves,
conflicts, worlds, dependencies and work. A completion plan has no default
split count; `max_splits` bounds it when set, and `max_split_depth` (64)
always applies. A path stopped by either limit is reported as a limit stop
(`Blocked::Splits` or `Blocked::SplitDepth`, with the bound; one summary event
per limit), which leaves the build inconclusive. Each ordinary question receives
`question_work` (1G by default) across all its searches. The two root
classification probes share `classification_probe_work` (100M). Each ranking
probe receives `ranking_probe_work` (20M), and each question in a trace
diagnosis receives its own `question_work`. Nested search work is counted
once in the shared allowance. A question that exhausts its work during
preparation or solving returns a cutoff. For example, a ranking probe that
runs out of work leaves its score unknown.

By default, `plan-den` runs a completion plan without a deadline. With
`--timeout-ms`, the same counted allowances are used. When the deadline is
reached, a watchdog stops the build and findings so far are retained. A
caller cancellation is returned as `Cancelled`. Opt-in pruning views
(`--completion-prune`) still use time slices. Odd-cycle explanations keep a
100 ms diagnostic allowance. When a work pool is set, both those explanations
and the split candidate's guard report are funded separately.

**The loop.** On each path the planner:

- computes a fact from its rules once the derived facts those rules test are
  settled, and waits for the settled literals that eliminate sibling rules;
- proves a constant on its own cone, one open component at a time. At least one
  interpretation must exist across the inputs reaching the path, and all such
  interpretations consistent with the branch outcomes and earlier choices must
  agree on the value;
- tries splits on settled derived facts, including the deferred turn before a
  path blocks. Free inputs are read by rule computations. Arms that settle the
  same stuck cycle can join;
- at fallback, settles one designated frontier fact when some run has an H-model
  and every H-model in the proof scope gives that literal (check 1). With
  validation, every run must also have an interpretation consistent with H's
  equations, the earlier choices and the literal (check 2). After an installation
  ordinary scheduling resumes. If the fallback finds no choice, a split can be
  ranked by the designated facts forced under H on its arms, as described above.

A path rejects once no run reaching it has an interpretation of H's cone with H.
Later facts may stay open there. Classification no-meaning and ambiguity block
export. On a complete path every run the plan accepts (every run, without H) must
satisfy the whole program's equations with its computed values. A failing run is
diagnosed on its exact input, with the authored program only. When H is
declared, classification existence is checked first. If the classification
equations have no model for either value of H, classification no-meaning is
reported. If the classification accepts the input and the whole program has no
model with H, processing no-meaning is reported. Two such models that differ
on a decision are processing ambiguity. Otherwise it stays a trace violation,
with the mismatching facts and any cut-off diagnostic question. A path that
cannot settle a fact reports the facts, their remaining rules and why proof failed.

**Root cycle warnings.** In completion mode, `plan-den` reports
`plan-input-only-cycle` for a residual cyclic component that reads at least one
input directly and whose external derived premises in live rules are all settled
constants. A warning gives the source locations of the input-reading rules, up
to eight input atoms, and the total number of distinct inputs. It describes the
root after rule evaluation. A proof or a later branch can still settle the
component. A derived copy of an input can supply a split candidate; permission
to read a field belongs to the lowering's availability rules.

`Planner::build_with_diagnostics` returns the build, events, and warnings. The
scan uses remaining resources after planning. A skipped or incomplete scan is
reported in the events and preserves the verdict.

**Export (v10).** One tree of blocks, and `leftOut`: the rules left out of
designated facts' definitions (ask 39a). A block holds steps and an end:

- `compute`: the fact's expression over its prerequisites and the inputs, and its
  retained `definition`, which those values decide. The `covered` and `implied` fields
  identify omitted rules and the signed premises proved redundant per rule.
- `settle`: a value proved for every run reaching the step, under the path or
  under H, with its prerequisites (branch outcomes and earlier choices);
- `join`: the arm for the computed value of `on`, then the listed facts for the
  rest of the block; the arm's other values stay private;
- end `complete`, `rejected` (records H false) or `branch` on a settled fact.

A step runs once its prerequisites are settled; independent steps run in any
order. Origins are attached to steps from their rules.

**Interpreter.** `completion::Plan::execute` runs one permitted input assignment in
`Semantic` or `ReverseSemantic` order. A rule step sees only its prerequisites and
the inputs, and must agree with its definition. Proof steps are returned with their
pre-step context for a validator with a checker (`Execution::proofs`). A rule step
consumes its expression in order: `And` and `Or` stop at the first operand that
decides them, and the planner lists settled facts before inputs and declared
results last, so a false guard leaves its result unread. `Execution::reads` lists
the inputs consumed, each placed before the fact its own step settles; proofs and
definition checks consume nothing. `Execution::computed_true` records the trace
positions where a rule step published a true value, including inside a join
arm whose private values go out of scope. Task calls are layer 2: the embedding decides
what happens when a fact is evaluated, and which event produces which result.
