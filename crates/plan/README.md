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
with the existing per-call `OracleLimits`. Additional defaults are 16 nested splits
(hard safety ceiling 64), 128 attempted splits, 256 candidate guard/component pairs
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

`denotate_plan::completion::Planner` is the separate completion driver. It uses
`completion_query`, preserves helper freedom, and emits JSON **v7**; the stable
planner and v4 export keep their existing contract.

```sh
just plan-den fixtures/execution-plan-completion --verification checks --output result
just plan-completion-example
```

The first command exports a plan from `.den`, with no read descriptors or extra
syntax. The plan records the facts leading to each requested output (below). The second builds and executes a small Rust example in all three ready-node
orders. Message inputs are available at entry. The Rust API accepts task
descriptors through `build_with_tasks`. The CLI currently builds plans from
the relational program alone.

Construction certifies only the input contract (W) up front. A path driver then
walks runtime paths from entry: on each path (input pins along the splits taken)
it sequences ordinary equations over available values, substitutes constants the
checker proves on the path, splits on an input when stuck, and ends the path in an
explicit terminal. Outcome invariant, the first property its tests check: on every
permitted observation the plan accepts exactly when a classification
interpretation with H exists (unique on the decisions), rejects otherwise, and then
returns the unique requested values.

- **Classification.** If no message on the path has an H-interpretation, the path
  rejects. Otherwise the checker proves constants for stuck cyclic derived atoms
  under W, the path and H (`planning_path_step`), never for inputs. A constant whose
  definition is not implied there keeps a runtime check: the plan rejects unless the
  definition, evaluated on the computed values, gives the constant. The terminal
  tests the actual computed H value. So `h :- raw` rejects when raw is false, and an
  input with no classification interpretation at all (invalid input, 024.38)
  rejects through a check or the test. Targets are H and the declared decisions in
  C(H); unused helpers stay free, but the unsequenced remainder must have no odd loop.
- **Processing**, per accepted leaf with that leaf's path facts and values: if an
  accepted message on the path has no processing interpretation, construction
  reports `plan-meaning-failure`; an arm no accepted message reaches is
  `unreachable`. Only constants with implied definitions are substituted; otherwise
  the driver splits or reports the path unresolved. Outputs sequenced on every
  accepted leaf are determined by construction.
- **Splits** are on unpinned inputs and pure computed atoms (every live rule reads
  inputs and pure atoms; values that follow from the pins are folded through them),
  including W-grouped inputs below pure atoms, chosen by a structural test: the pin
  must cut stuck rules or let stuck atoms sequence in an arm. A pin propagates W's
  input groups. A guarded cycle that one pin settles in both arms is computed in
  place as a conditional expression (a local split), one per stuck component,
  unless its arms order its facts oppositely: then a plan split keeps each
  arm's order (Recorded facts, below).
  Only leaf cycles are tried: a component that reads an open cycle, directly or
  through acyclic readers, stays open until that cycle settles (then a later round
  tries it) or a plan split decides it. Its local splits would mostly need the
  upstream values in an arm. Each round rebuilds the components, so the remainder
  of a partly settled cycle is relabeled.
- **Ambiguity.** The checker is asked for two interpretations (with H) on the
  path's input region that differ on the decisions (classification) or the outputs
  (processing): as a probe with deterministic SAT caps (`probe_conflicts`,
  `probe_propagations`) when the stuck atoms may close a positive loop for some
  observation in the region (again only once the loop has shrunk to half after a
  cutoff), and in full when a bottom stuck component has no split of its own. A
  confirmed pair refuses the build with `plan-multiple-meanings`, naming the path
  and the differing atoms; no pair settles the question for the region; otherwise
  the path splits on, component by component.
- **Root.** Before the root's forcing question, the driver sequences plainly and
  runs the loop probe, so a confirmed pair refuses before the root's dearest
  question. A classification that sequences completely there needs no forcing: the
  leaf tests the computed H, and the path rejects outright when H folded false or
  one solve finds no H-interpretation.

`completion::Plan::execute_permitted` follows the splits on actual input values,
evaluates a leaf's checks and terminal, then that leaf's accepted region, and
returns `Accepted { outputs }` or `Rejected` with the computations and branches
taken. The caller certifies the input contract; missing input values are errors. It
performs no runtime SAT query. A rejected run cannot execute an accepted region.
Reject-only plans are complete and `plan-den` exits 0 for them. Unresolved paths,
meaning failures, ambiguity and limits exit 2 and expose no partial plan; the
problem names the path. Checking verdicts remain independent.

**Tasks.** `completion::Planner::build_with_tasks` takes the same `Task`
descriptors, validated as for stable plans.

**Every applicable task runs.** On an accepted message, every applicable
declared task runs exactly once, including one whose outputs nobody reads.
[Decision record](../../docs/decisions.md#completion-tasks-run-according-to-applicability)
- **Placement.** Tasks have no intrinsic phase; the planner places each call per
  path.
  - **Before acceptance:** a call the decision needs on the path. It can run
    on a message that then rejects, under the safeguards below.
  - A false premise can settle a rule, and a true alternative can settle its
    head. The planner follows both possibilities through helpers and negation
    when deciding which callbacks a classification target or checked body
    needs. Once a prerequisite publishes a value, that value can decide
    rejection before a task that would consume it runs.
  - **Guards, arguments and waits:** a needed call's guard is needed. Its
    arguments and waits are needed only where the call runs for certain
    (guard settled true, or no guard). Under an open guard the path decides the
    guard first, so a skipped call's argument writers do not run before a
    rejection. The analysis is a worklist fixpoint without recursion; it
    belongs to its settle round, and a local split's arms do not change it.
  - **A result behind another undecided premise** is needed only where that
    premise holds. The path splits on the premise before calling, so a message
    that rejects without the task never calls it. If no split can decide the
    premise, the path is unresolved.
  - **After acceptance:** every task the path has not resolved is a target of
    the accepted region. It resolves by a call (its runtime guard tested there)
    or by a skip the path establishes. A known or unused result value never
    resolves it. A call made before acceptance is not repeated.
- **Undecidable applicability.** A task whose applicability the path cannot
  decide, for example a guard that is the raw result of a skipped task, is
  unresolved.

- **Results.** A task's results stay inputs of the relational model, so the checker
  quantifies over them, but they are not entry inputs. The plan reads a result only
  after a call publishes it on that path. This holds for expressions, split
  choices and local-split candidates, and for every declared result, including
  those of tasks the requested outputs do not reach. A selected cardinality
  constraint can settle a predicate over a pending result. Folding that predicate
  publishes nothing. Only the call supplies a raw result to another call or a
  runtime read.
- **Calls.** A call is emitted once its guard and arguments are computed, outside
  a local split's arms. Where the path settles the guard true, the call has no
  runtime guard. Where the guard is computed but undecided, the call tests it at
  runtime, so both outcomes continue in one shared order instead of a split per
  guard. With the guard false the task writes nothing and its results stay
  unset; where the path settles the guard false, the plan has no call. A task
  whose result is itself an output, H or a classification target waits for its
  guard to settle true, since a returned Boolean needs a value on every path
  that returns it. Where the guard can be false, that output is unresolved;
  returning the guard and a gated value instead works. A call publishes all its
  results together and runs at most once per path. If one callback supplies
  another call's guard, the plan can test that guard only on a path where the
  first callback published it. Guard values settled on a path are runtime
  values: classification never substitutes an H-implied constant into a call's
  dependencies, and processing runs only on accepted messages.
- **Readers.** In each alternative of a reader, a read of a result whose guard
  the path left open sits under an `If` on that guard. Alternatives are guarded
  separately, so independent guards add terms rather than multiply them. The
  false branch is simplified with the guard false and must not read the result.
  A premise that requires the guard (each of its live rules has the guard, or
  such a premise, as a positive premise) is false there too, so a rule can gate
  a read without naming the guard.
  A rule that still reads it there leaves the atom for a split. A read of a
  result whose call the path has decided skipped leaves the atom unresolved:
  the skipped call gives the plan no value to distinguish the observations.
  Splits and local splits never test such a result. Paths still split where no
  shared order exists, such as two calls that each need the other's result on
  different arms.
- **Pending and absent.** A pending result (call not yet resolved) differs from
  an absent one (call skipped). A reader runs only after every call it depends on
  has run or been skipped. An atom that only a skipped task could have written
  computes as absent.
- **Repeated-element arguments.** For a task consuming a whole finite set,
  pass the element's presence atom and one membership atom for every value in
  the element's resolved candidate set, across all its sources. The presence
  atom also distinguishes an empty set from an absent element in languages
  that support both. A task consuming a single membership test can take that atom
  alone. The callback can identify each argument by its semantic key.
  These arguments convey the modeled value. If another rule already guarantees
  a member, the reader can receive the complete set while a writer that can
  only add that member is still pending. A runtime that requires every writer
  to finish or be skipped before a workspace read needs that ordering
  dependency represented separately.
- **Mandatory arguments.** The plan does not check that a mandatory argument has
  a source. The DSL library states that as an obligation: a violation holds
  where the task applies and the source is absent, and the relation must be
  empty. A call made during classification also runs on messages that reject,
  so the verification for the obligation omits the hypothesis. The planner
  establishes only that the value exists before the call, so two tasks that each
  need the other's result are unresolved, and so is a call on a path that
  decided its argument's writer skipped. At runtime, a call reading an unset
  argument (its writer's guard was open and false) fails with
  `AbsentArgument`. An optional port is passed as a
  presence atom plus a value atom, so false is a present value.
- **Workspace waits.** `build_with_tasks_and_waits` also takes `(reader,
  writer)` pairs of task keys from the lowerer: the reader's call reads a whole
  workspace element the writer can write, so it runs only after the writer has
  resolved on its path. A writer resolves when its call returns (an emission of
  nothing included), its runtime guard tests false, or the path settles its
  guard false. A value known from W, H, a pin or folding is never evidence that
  the writer ran. Writers impose no order among themselves. A reached reader
  reaches its writers, under the same classification safeguards. Every writer
  runs where its own guard holds; a wait only orders the reader after it.
  Before acceptance, a reader the decision needs takes its definite waits'
  writers with it. Two active readers waiting for each other are unresolved. In the plan, the wait is a prerequisite of the reader's call node:
  the writer's smallest result joins `Node::inputs`, not `Call::arguments`. The
  interpreter releases the node when that result is published or recorded
  absent. Exporters and code generators must honor node inputs that are not
  arguments. Which reads need a wait is the lowering's decision; a decision
  that reads one membership needs none.
- **Scope.** The driver also sequences each reached task's guard and arguments,
  transitively. A call made during classification can run on a message that
  will reject. For tasks reached from C(H), the driver keeps H-dependent
  substitutions out of what such a call can still read on the path: the guard
  and arguments of each task whose guard may hold there, through rules the
  path's pins leave live. Where no rule can make the guard hold, the call is
  skipped on every message of the path and reads nothing. A constant is still
  substituted when it is the actual value on every message of the path: the
  checker proves it without H in every interpretation of C(H), and proves that
  every permitted message of the path has such an interpretation (no
  classification no-meaning there). A message with none can still reach a
  call before it rejects, and a forcing answer says nothing about it. A task
  reached only from the outputs runs after acceptance, where H holds, so its
  guard may rest on an H-decided cycle. The checker's live cones are unchanged.
- **Unresolved.** A guard that needs its own task's pending result is reported as
  unresolved.
- **Execution.** `execute_with_tasks` takes entry inputs and a callback, and rejects
  a task result supplied at entry. Plans declaring task results use this API
  even when all calls are skipped.
  The entry inputs and the returned results must extend to an observation that
  satisfies W. A skipped call's event has `invoked: false` and no results.
  Reading an unset value fails with `AbsentValue`. Expressions evaluate only the
  `If` branch they take. Stable plans keep their convention: a skipped call
  publishes false.
- **Export.** The export lists `producedInputs` apart from `inputs`. A completion call's
  `inactiveResults` is `"unset"`; a stable call's is `false`.

**Recorded facts.** A requested output is the endpoint of the plan; the plan
records the named ground facts leading to it. A code generator locates a fact
by its semantic key and decides which facts carry instructions; the program
needs no descriptor, reserved names or separate ordering relation, and the same
program works with every library name changed.
[Decision record](../../docs/decisions.md#completion-plans-record-the-facts-leading-to-an-output)
- **What is recorded.** Every derived atom of the requested outputs'
  dependency cone that an accepted path settles has a node on that path: one the
  path computes, and every constant it holds there (an authored fact, a fold, a
  constant the checker proves), as a constant node. A constant decides a
  value; the node is where the fact resolves, and code attached to it runs
  there. An atom the path never settles (its value is not needed there, or
  genuinely varies among interpretations) has no node: no constant justifies
  one. An input requested by itself needs no computation. The facts of
  C(H) are recorded too, whatever the request: the classification region
  gives them nodes (constants included), so a guard the acceptance decision
  reads keeps its place when the caller requests an unrelated output.
- **Order.** In both regions a node runs after the recorded facts its
  ground rules read, for either polarity of a premise, reaching through atoms
  the path does not record. A rule drops out only where a premise is false by
  the path's settled values (pins, path-known values, its constants), with
  three-valued helper values derived from them; a head proved through another
  rule keeps the waits of its other live rules. The waits come from the rules,
  not from the folded expressions, so a node whose value folds keeps them; they
  appear in `Node::inputs` next to the reads, always naming a node of the same
  region or an ancestor, and every valid order of ready nodes honors them.
  Before acceptance a cycle of waits forks on its deciding input
  (classification has no joins). Two gaps remain there: a constant the
  checker proves for a cyclic fact under H gets its node at substitution,
  without waits on its rule predecessors; and such a provisional true is not
  yet kept from resolving a recorded fact on a message where the fact is
  false (code attached there would run before the definition check
  rejects).
- **Opposite orders.** Where facts wait for each other in a cycle and open
  values decide which waits apply, the path splits on a readable input below
  the cycle's live rules: preferably one whose pins leave no cycle in an arm,
  remove a wait inside it, or decide an open atom on the way. When no single
  input does (a route `x XOR y` needs both), it splits on the first one and
  its arms search again. The cycle others wait for goes first. When the
  cycle's values are all settled on the path, only the order is open and the
  region splits after sequencing what it can. Otherwise the value planning
  goes first (its ambiguity questions included). The waits are never dropped:
  without a readable input or room for another split, the path is unresolved.
- **Joins.** Such a split is a join when each feasible arm can finish the
  cycle in its own order, also where the value planning would split while
  the cycle's values are open. It is the stable planner's join node
  (`Operation::Split`): each arm, pinned on the input, settles the cycle and
  what it needs, and the join supplies the facts every feasible arm computes
  (`outputs`; their values may differ). The rest of the region is the shared
  continuation: it runs once, on the unpinned path, and its waits on a
  supplied fact wait for the join. An arm's other values stay private; an arm
  proved infeasible is dropped and the other's work inlined. A guarded even
  loop whose arms order its two facts oppositely (`x :- c, !y; y :- !c, !x`)
  is therefore a join on `c` (a local split before facts were recorded), and
  n independent ones are n joins, not 2^n - 1 forks. Arms nest (`x XOR y`).
  The path forks instead when an arm cannot finish the cycle without a fork,
  meets a problem, calls a task, or records a fact the other feasible arm omits.
  Keeping those paths separate prevents the continuation from recording that
  fact a second time. A split of the value planning with no cycle of waits
  also forks. In the independent-pair control a join costs two oracle calls,
  one per arm. The continuation reuses the
  path's answer, and an arm tries its pin alone before substituting proved
  constants (which would need a proof that the substitution is exact). A join
  runs its arm whole: the continuation cannot interleave with it.
- **Waits on every message.** Members of a cycle that wait on each other
  through waits applying on every message of the path (every other premise on
  the way already holds) have no order to keep. With settled values they are
  settled together: unordered within, each member after what any member waits
  for outside, and every reader after all members. The checker can prove such
  a program's meaning unique; a code generator that attaches code to two
  members needs its own order.
- **Inputs.** Every input is read where a node reads it; the plan does not
  tell message data from a value attached code supplies. A callback result the
  lowering reads only with its fact (`seen :- lookup, raw`) is read after that
  fact's node, inside a conjunction its fact decides. The planner can still
  split on such an input; reads that callbacks supply, and the facts
  classification needs before a message rejects, are later work.
- **Export.** v7: v5's shape and fields, with the recorded facts as nodes,
  their waits in node `inputs`, and joins as `split` nodes in accepted regions
  (`then` and `else` node lists, `join.outputs`; `size.joins` counts them).
  An executor runs the arm the input selects, then passes on the listed
  facts; a v6 consumer must reject v7. Code attached to a fact runs at its
  computation node. The enclosing split uses one supplied key as its node ID.

The header names the verification, assumptions, hypothesis and decision
selection, with live scope counts. `plan` is the tree: a region's `nodes`, then
`next`: a `split` (`on`, `then`, `else`) or a `leaf` with `checks`, `terminal`
(`accept`, `reject` or `classify` on H) and its `accepted` region (`nodes`, then
`return`, `unreachable` or a `split`). `.den` adds origins for every region.
Plan-only failures retain unresolved atoms and signed dependencies; bounded failure
does not prove that no executable order exists.

Existing node, oracle-call, split, split-depth, work and deadline bounds apply.
Repeated builds prepare fresh immutable engines: there is no planner cache or scale
claim. Joins for value splits without a cycle of waits, splits on computed
expressions and SAT diagnosis of stuck paths follow. On the public guarded-schema
controls the input-split strategy does not yet finish (it splits one element-level
input at a time).
