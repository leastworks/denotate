# Decisions

Settled design choices and why they were made. Current behavior is specified in the
[`.den` format](den-format.md), the [architecture](architecture.md) and the
[editor protocol](../crates/den-lsp/PROTOCOL.md); this page records the reasons and the
alternatives that were rejected. Revisit a decision only with new evidence, such as a
real program that the current choice serves badly.

## Completion splits partition inputs, not definitions

Bounded completion branch search starts opt-in. Declared and selected input
cardinalities justify excluding multi-value cases; only exactly-one also excludes
absence. Selected derived groups can transfer this restriction to inputs through
an injective one-positive-input equivalence, proved from their own equations and
Fitting substitutions under the current pins. H or processing cannot supply that
equivalence. A second live producer defeats this conservative certificate.

A rest child fixes only the singled-out input values false. Other values stay
unknown, including absence for at-most-one groups; rest may split again later.
Without a group certificate, binary input splits preserve all observations. A proved obligation is not silently promoted to an
assumption. The permitted domain W is the disjoint union of W restricted to
each choice. Searching every part therefore preserves existence of a failing
observation and universal absence of one. Within each partition, Fitting substitutions are
exact for completion equations; parity proves existence, while a separate local
pair query is needed for uniqueness. Unknown branches cannot establish a universal
result, and confirmed failures survive another branch's cutoff.

Each branch owns its specialized cones and solver allowances. Work/query limits
are divided, not multiplied by the number of children. The original scopes and
W/H distinction stay intact. Branch-specific SAT pruning proofs are deferred
until their context can be recorded and reused safely; no mutable pruning cache
crosses a branch boundary. Default depth zero preserves the existing query path
while real programs compare the optional strategy.

## Rejection needs a classification interpretation without the hypothesis

An empty answer under H is not enough to establish rejection: the classification
rules themselves may be contradictory. For example, `h() :- !h();` has no
interpretation with or without H. Calling it rejection would hide a specification
bug, especially when rejecting observations is allowed.

After an unsatisfiable H query, check the same classification cone without
H. One independently validated interpretation suffices; its uniqueness is irrelevant.
If none exists, report classification no-meaning for that observation. The later
[diagnostic policy](#classification-no-meaning-is-a-diagnostic) makes a confirmed
case a warning and an unsettled no-meaning search an information note.
`no_rejections` forbids only the combination of existence without H and nonexistence
with H. Both facts are retained in rejection evidence.

## Completion determinacy can select decision relations

The verification's optional `decisions` set declares its determinacy interface.
No names or DSL concepts are inferred. Each selected relation must have the same
set of tuples in every relevant interpretation; comparing tuple counts would miss
two interpretations containing different singleton tuples. Omitting the selection
keeps full-relation determinacy. An explicit empty set makes no uniqueness claim.

Existence still considers all equations. Classification counts decisions only in
H's live ground cone, so a downstream decision cannot choose a classification.
Processing and properties retain that cone's equations and H, and pin only its
established decision values. Choosing and pinning one helper interpretation would
hide failures in another valid interpretation. Property queries therefore continue
to search all relevant helper assignments. Returned models remain examples, not
claims that every helper value is forced.

Decision references belong to the IR declaration and the semantic-keyed request
identity. Edits require a new completion preparation; stable consumers explicitly
refuse selected decisions until they support that contract.

## Verification semantics are authored, and rejection queries are obligation-only

Rule semantics and an optional acceptance hypothesis belong to the verification.
Use an ordinary zero-arity relation as the hypothesis, with normal resolution,
identity and provenance, rather than another declaration wrapping that relation.
Existing constructors and syntax default to stable semantics with no hypothesis.
Consumers explicitly refuse completion declarations until their preparation and
checking paths implement that meaning; they never silently fall back to stable
checking. The experimental Rust completion API and SAT CLI support this meaning;
the BDD CLI, editor and scorecard still refuse it. The separate completion planner
exports whole-program v10 plans. The stable planner exports v4 output-cone plans.

`no_rejections(H)` is a selectable obligation, with the same hypothesis as its
completion verification. It is not an assumption: restricting inputs to the ones
that do not reject would discard the observations this query is supposed to check.
It has no invented tuple or cardinality group. The IR therefore separates
`Requirement` from `Restriction`, sharing the four cardinality forms while keeping
this query obligation-only. Declaration support lands before solver support.

Whole-verification completion checking queries W independently of H. Processing
and property candidates retain the classification equations and H, while a separate
pair query checks decision uniqueness for that observation. Properties use their own
live cones. This prevents a downstream
contradiction from hiding an independent property failure. Classification sets
retain established witnesses through exhaustion; unresolved observations cannot
complete a universal property proof. An all-rejected context is explicitly named,
with vacuous processing requirements, and is allowed unless `no_rejections` forbids
it. A contradiction in W is never a vacuous success.

Evidence is labeled `completion-model` and retains its interpretation, observation
and scope. It is not passed through reduct acceptance or finite-derivation attribution;
the first presenter falls back to the checked obligation. The optional circular
support detector uses the reduct only to identify an advisory, then locates a real
supported positive cycle. Its identity uses the original positive component, not
the chosen cycle or world. It runs after required checking under a separate bounded
allowance, is off by default, and cannot change required completeness or exit codes.

## Completion preparation preserves unseeded definitions

Completion reads a derived atom as equivalent to the disjunction of its producers.
For `p() :- p();`, both truth values are possible. Stable preparation's possible-tuple
closure and input-free least-model folding would erase the true interpretation.
The completion grounder instead computes a greatest fixpoint of possibly true
tuples. Start derived tables at the full domain, remove a tuple only when every
producer has a positive premise already impossible, and ignore negation for this
upper bound. Every completion's true atoms survive each iteration. Conversely,
every omitted producer has a premise false in every completion, so deleting it
preserves both directions of each completion equation. Sparse positive joins avoid
materializing substitutions whose premises are impossible. Unseeded loops remain.
Small full-enumeration model oracles guard this distinction from stable grounding.

Descend coordinates with concrete positive anchors before expanding a symbolic-full
table. Every producer must have its variables bound by concrete premises, or be
empty, for a relation to take that priority. Install each result immediately and
reschedule affected positive readers. This is fair chaotic iteration from top of
the same monotone operator: each update remains above every fixpoint and below the
previous upper bound; termination therefore yields the same greatest fixpoint.
Unanchored cycles still fall back to finite-domain enumeration and retain self-support.
A bounded anchor on one producer does not suppress an unanchored alternative.

This matters for static providers too: a few thousand eligible tuples can otherwise
require a huge temporary product before anchors propagate. Provider scope discovery
also uses a shared relation dependency index instead of whole-corpus rescans at each
dependency depth. Neither change uses assumptions or changes the live scope. Reports
separate final ground counts, transient possibility allowance demand, and consumed
work per attempt/stage; these are different quantities.

## Completion encoding folds equations without changing their meaning

Completion encoding starts from the frozen live scope and computes the Fitting
(Kripke–Kleene) three-valued fixpoint. Inputs remain unknown. Facts settle true;
producer-less atoms settle false; a certainly true body settles its head true and
all certainly false bodies settle their head false. W, H and restriction formulas
do not participate. In particular `p() :- p();` remains unknown and keeps both
completion interpretations, unlike stable least-model folding.

Each settled value holds in every interpretation of those equations, by induction
on the propagation steps. Substituting it preserves all original models. Conversely,
a settled true head has a body already true in every extension, and a settled false
head has every body already false; omitting its equation introduces no new model.
The remaining biconditionals stay exact. Scopes and original rules are unchanged,
and reconstructed assignments are still validated against the original equations.

The encoder shares literal normalization with the CNF measurement tool. It deduplicates
bodies, reuses single literals, shares Boolean expressions inside each gate, and
eliminates the private body register of a single-definition equation by emitting
that definition directly. All named atoms remain protected query/replay targets;
the measurement tool's broader named-variable elimination is not applied without a
query-target and model-reconstruction contract. Definitions cannot be shared across
independently disabled gates.

W consists only of declared input constraints and selected assumption formulas.
Input-only restrictions use the existing world variables; general assumption cones
keep independent copies, sharing only inputs. Joining those cones could demand
agreement between free helper interpretations. Pair queries likewise retain two
independent interpretations. Rejection search reuses one classification copy across
separate solves with and without H, with candidate-exclusion clauses disabled for
the H-existence solve. No assumption or downstream equation chooses classification.

## Completion verdict scopes use a fixed live-instance graph

A dead producer must not connect processing into classification. For example,
`h(); h() :- p(), absent(); p() :- p();` with producer-less `absent` has a determined
classification and ambiguous processing. More seriously, a dead link can pull a
processing contradiction into C(H), making H impossible while a model without H
exists. Calling that rejection hides the processing bug. Production DSL feedback
exposed this; it reverses the earlier original-boundary choice.

Freeze scopes at the positive-support greatest fixpoint used by sparse grounding:
eligible inputs seed possibility, no-producer relations are empty, negative premises
are ignored, and unseeded positive loops survive. Classification, property and
assumption/provider scopes use that graph. W, H, decisions and later simplifications
cannot change it. A condition false only under a selected assumption is still live.
The original graph remains for circular-support identity and an optional advisory
explaining dead instances that would link outside atoms into classification.

## Completion input contracts distinguish truth from tuple determinacy

An assumption promises a restriction, not a choice of interpretation. Two models
with different singleton tuples can both satisfy `exactly_one`; rejecting that
assumption would unnecessarily impose decision determinacy. Check the truth of the
whole restriction in its own live cone, before H, other assumptions or downstream
rules. With grouping, check the conjunction, naming a differing group when it varies.
Helpers remain free. Independent cone copies share only inputs: merging helpers can
otherwise turn a processing contradiction into apparent inconsistent W.

Known truth ambiguity or no model is a declaration Error with evidence. Continue
checking only inputs where every selected assumption is determined and satisfied,
retain counterexamples, and conservatively mark all universal claims of that
verification incomplete. An empty remaining set proves nothing and is not ordinary
inconsistent W. Queries that exhaust also cannot license an arbitrary model.

`within` determines which input tuples exist, so it needs tuple-set determinacy,
not just invariant cardinality. An invalid or unknown provider stops dependent
preparations; independent verifications continue and explicitly omit irrelevant
bounded inputs. A conservative possibility graph may establish that an input is
unreachable through dead references; it never supplies an approximate universe to
checking. Recursive reachability may therefore error under completion even when
its stable least model is unambiguous. Definition islands are future work.

Stable validation is unchanged. Completion-only declarations are not vetoed by a
stable audit; shared declarations receive both consumers' checks. Explicit auditing
of unselected assumptions uses stable semantics until they acquire a completion
consumer.

The acceptance hypothesis is checked only in its live ground dependency cone.
A unique satisfying decision interpretation accepts an observation; several are
ambiguous. Zero triggers the separate existence query described above. Processing
is a separate extension query, retaining the equations and H and pinning only
established decisions. Otherwise a downstream contradiction could select a classification or turn
a processing error into a rejection. Without a hypothesis, zero interpretations is
ordinary no meaning. Uniqueness compares the selected original relational atoms
(all when no selection is authored), never auxiliary SAT variables, and interpretations are validated against the original equations,
without requiring a finite derivation. An immutable preparation can serve repeated
queries; each query initially owns its solver, so partial encodings and learned
clauses do not cross query or semantics boundaries.

## Completion whole-verification searches generalize equations, not derivations

Enumerating every observation bounds useful checking by the number of input bits.
Instead, decision ambiguity uses two completion copies sharing inputs. Existence
and rejection use counterexample-guided searches: candidates are selected from W
(or the appropriate classification equations), while certification runs without
candidate exclusions or downstream constraints.

A validated interpretation covers every variation of unpinned inputs when each
true head retains a true producer and every producer of each false head retains a
false premise. Derived values remain fixed, including circular support; requiring
a finite derivation would silently switch to stable semantics. A hypothesis that
is itself an input is pinned. W is always enforced separately. The intersection
of two such cubes preserves ambiguity. No negative ground cycle implies existence
by successive positive least fixpoints, but says nothing about uniqueness.

Each search owns its solver and allowance. Exhaustion remains inconclusive;
independently established failures survive. Optional circular-support sampling and
detection share a separate allowance and cannot affect required results. These
changes remove exhaustive message enumeration, not every exponential worst case.

## Positive recursive evaluation schedules changed premises

A full scan of all producers on every round can turn a simple propagation chain
inside a positive SCC into quadratic evaluation work. Start with every producer,
then revisit only readers of changed atoms. Keep the original producer order
within each sparse round and include replacement-expression dependencies. All
internal dependencies are positive and external premises are fixed, so the fair
worklist computes the same least fixpoint as repeated scans. It cannot make
inherently large symbolic conditions cheap.

The worklist is optional metadata, charged to existing work and storage limits.
If its storage is unavailable, scan; if it obstructs a condition, release it and
restart from bottom before marking a head unknown. This avoids treating an
optimization's reservation as a semantic inability to evaluate a condition.
Partial approximations remain private even when profiling shows them. Detailed
snapshots separate counted condition nodes, distinct retained arrays, cumulative
result traffic and process memory; none is a substitute for the others.

## Structural input ordering is bounded optimization work

Ordering allowances may fall back to semantic-key order; they do not make a
program inconclusive unless the shared preparation budget itself is exhausted.
Expose the entry and work allowances as deterministic request configuration, so
raising an allowance cannot reuse a preparation that fell back under a smaller
one. Report the effective order before constructing W, when the information is
already available and most useful for diagnosing a slow preparation.

Retained support storage and cumulative work are different demands. Intern exact
support sets, reuse unions of provider sets, and retain a repeated hyperedge only
once while accumulating its original weight. Charge construction and comparisons
even on a storage hit. This removes repeated expansion for shared wide aggregates
without changing the placement objective, its eight passes or its tie-breaking.
Distinct exact support sets can still be quadratic; neither a new near-linear
complexity guarantee nor a default-order change follows from this representation.

## Input cardinality is part of the input universe

Scalar values and exclusive enum/check outcomes describe which input assignments
can represent a message. Declare coverage, uniqueness, or both on the input, beside
`within`, rather than requiring every verification to select the same assumption.
This is visible input typing, not global activation of a named assumption. General
constraints on derived relations remain named and selected. One grouping per input
is supported initially; binary encoding and cross-input implications are deferred.

Input declaration groups are projections of eligible tuples onto the grouping
columns, not the Cartesian product of the grouping domains. At-least-one permits
any nonempty subset of each candidate-bearing group. Exactly-one requires exactly one
tuple from each such group. This makes sparse output-pair domains expressible
directly as input typing. No candidates means no groups, including for
`group_by: ()`; an empty value domain without `within` behaves the same way. This
revises the initial rule that such missing groups made U empty. The current disjoint,
one-declaration-per-input model therefore always has a legal input assignment.

Obligations and selected assumptions retain Cartesian coverage, including one global
group for `group_by: ()`. A lowerer that requires candidates for every authored
output checks that fixed metadata separately; missing candidates must not be hidden
by projecting away an output. Shipping News uses `no_missing_result_candidates` for
that purpose. Unlike a selected assumption, the new input declaration applies in
every verification; migrate only contracts that are unconditional input typing.

Component evaluation carries only the declared group factors touched by its closed
structural input support. For a dependency, the consumer's support contains the
provider's support, so its mask implies the provider's mask. Each mask contains U.
Re-mask operands into the consumer's mask before negation, combination or truth
shortcuts. Positive iteration is pointwise in each world; outside-mask values cannot
change a legal world's least fixpoint. Final questions use exact W, a subset of U.
The default symbolic type is now exact on U, not on illegal input combinations;
the separate opt-in checking mode remains exact on the smaller selected W.

Admission keeps its proof obligations. Bounds are lower/upper guarantees on legal
worlds; their removal containment queries use W. Guarded certificates and case
splits cover their question's W-domain, and retain their ordinary anti-self-support
and stable-model checks. Discharge proves implication within W. Structural proofs
that use no Boolean query remain pointwise syntactic identities. None may use a
claim about an illegal world to change a legal one. The universe is computed before
these proofs; no rewrite or selected assumption establishes its own input typing.
Tiny exhaustive stable-model tests compare the original and rewritten programs on
legal worlds, in addition to concrete replay and cold/warm agreement.

Input-only selected at-most-one assumptions can now be inconsistent: two declared
exactly-one groups require two tuples, while a selected at-most-one over their
union forbids that. Check their conjunction after choosing the input order, before
admission. Keep only its consistency result independently of the BDD variable map;
empty U and inconsistency introduced by the selected assumptions stay distinct.

Input declaration shape is part of the relation schema used in cache identity;
resolved domains and fixed eligibility already participate in preparation identity.
Programs with declarations use whole-program verification initially: the local
cache's all-absent extension cannot satisfy a general exactly-one group. Keeping
that optimization would require a separate legal-world extension contract.

## SAT cardinality groups use size-specific encodings

SAT at-most-one group encodings use pairwise exclusions through five candidates
and one-way sequential counters for larger groups, in both the engine and the CNF
measurement tool. At five, pairwise and sequential each need ten clauses; pairwise
needs no auxiliary variables. Above five, the sequential form uses n-2 auxiliaries
and 3n-5 binary clauses. Exactly-one adds its coverage clause. The previous full
Tseitin OR chain encoded unnecessary reverse implications and an unused final
register. These registers are private existential variables, so one-way prefix
implications suffice: any two true candidates conflict, and every assignment with
at most one true candidate extends to a satisfying register assignment. Named
conditions retain their equivalent encodings. Query-local constraints gate every
clause, including those for registers, to preserve selector isolation.

## Resume experiments through plain ground source, preserving assumption meaning

Repeated private-program experiments can spend many minutes redoing successful
admission rounds before reaching the component under investigation. Export the
committed ground program as `.den`, rather than a version-sensitive binary
checkpoint. Ground instances prevent removed source-rule instances from returning;
shared helper relations preserve replacement-expression DAGs without DNF expansion.
Resolved domains, exact eligible inputs, fixed true tuples and unrelated residual
regions stay in the artifact. BDD conditions and proof history do not: preparation
and symbolic evaluation still repeat.

Preserving meaning under the source's W is insufficient if the export changes W.
For `good() :- x(), !y()` with selected coverage of `good`, W is `x ∧ ¬y`.
Admission can discharge `!y`; reusing `good() :- x()` as the assumption's meaning
would wrongly permit `y`. Export selected assumptions over separate original cones,
sharing the original inputs and fixed truth. Copy only the reachable ground
instances: copying whole relations could duplicate an unrelated cycle at other
tuples and invent program-wide findings. Exhaustive tests compare W first,
then stable models projected onto original atoms.

One export contains one verification. It is derived experimental source, not a
verdict or substitute for reviewing the original program. Locations/identities
belong to the export and already-applied rewrite warnings disappear. Independent
limits and atomic, no-overwrite publication keep diagnostic export failure outside
checker outcomes. An explicit stop after an entire admission round is intentionally
incomplete, skips checking and cannot populate the complete-admission cache.

## Amortize deadline clock reads, preserve cancellation and boundary checks

Per-charge monotonic clock reads were measurable overhead during grounding and
admission. Poll every 256 charges, while checking cancellation at every opportunity
and reading the clock immediately at explicit boundaries and zero-work checks.
The bound is skipped polling opportunities, not elapsed time; this remains a
cooperative deadline. Charging work and detecting deterministic exhaustion remain
unchanged. A controlled-clock test covers the schedule without timing thresholds.
Boolean operations make their formerly implicit boundary reads explicit, including
failed preflights and failed construction; scripted-clock tests cover those paths.

## Guarded replacements batch only across untouched proof dependencies

Pruning shares candidate-independent Boolean tests within one snapshot and exact
domain representation: producer liveness and whether an atom's exact producers
guarantee it under D. A relaxed exact producer changes that producer set and misses
the cache. Keeping only the most recent domain bounds ownership without retaining
large numbers of guard BDDs. A small conservative storage reservation covers the
entries; optional retention yields on pressure. Whole-cone reuse would be unsound:
relaxation and reachability differ between candidates even if no producer is dead.

One admission snapshot may supply several guarded replacements, including readers
in the same component. There is at most one replacement per reading rule. The
complete dependency set includes live producers, dead producers and their reasons,
transitive pruning sources outside the executable cone, and implied-guard sources.
A batch is accepted only if no reading rule is a dependency of another certificate.
Candidate order and selection remain deterministic; the graph and proofs commit
atomically after rebuilding and validating retry inputs.

Apply such a batch sequentially. Earlier replacements leave every rule used by
certificate i unchanged, including the evidence for excluding producers. Its
relaxed computation, pruning and rank argument therefore remain valid. Existing
settled summaries cannot depend on those previously blocked reading rules. Each
step preserves the supported and stable meanings under W in both directions, as
the individual replacement does; composition preserves them too. This avoids
requiring a new joint-replacement proof.

Dead producers cannot be ignored: `h :- guard, q` may be dead because q is
impossible, but replacing q removes that reason. Adding a settled conjunct does
not establish preservation of the old pruning argument. More permissive batching
needs a separate justification.

A replacement no longer clears all admission attempts. Complete guarded footprints
are compared across the staged commit, including changed settled dependencies and
component membership relative to the reader. Retry footprints also include the
one-hop inputs of guard discovery, including producers that did not strengthen the
guard: a rewrite can make them useful on a later attempt. Without a complete footprint, the
old transitive reader-cone invalidation applies. Whole-component bounds still
retry after a change anywhere in their component. Exact-cover and obsolete-literal
cleanup retain their existing rules.

Prepared cone descriptors and ranking sizes can survive rounds within one
admission. They keep the domain, atom/rule IDs and pruning metadata, not bound
values or whole-round producer snapshots. Reuse requires untouched complete inputs
and identical G and W representations (so the saved G ∧ W can be reused without
another BDD operation); current summaries and component IDs are rebound.
Changed membership invalidates the descriptor, rather than trusting an old SCC
number. These IDs never cross preparations or session boundaries. Storage and
lookup work use existing allowances; optional descriptors yield on preparation
storage pressure. Reusing bounds across changed snapshots remains separate work.

## Admission dumps capture the computation that actually ran

Component diagnostics borrow each selected guarded attempt before its cone and
implied guard are released, and the last committed graph before admission returns
or propagates an error. Reconstructing attempts from the final graph would invent
history after rewrites split components. Signed premises and Boolean expressions
are preserved; dependency read sets cannot stand in for guards. A pruning fallback
and an attempt's outcome are separate facts.

The checker supplies structure without IO. The CLI streams bounded local JSONL,
reserving allowance for the final graph, excluding recording time from admission's
deadline and reporting diagnostic failures separately. Structural identities use
semantic keys; reused admission records reuse rather than fabricated attempts.
The file intentionally retains program names and is not an anonymized export.

## Measurement

- **Show direct structural justification; expand chains on request.** A source
  warning can group thousands of ground proofs sharing a long settling chain.
  Traversing that chain for every proof, then resolving repeated source locations,
  made presentation dominate a production run. Default warnings show the immediate
  justification, including settled premises used by subsumption and accurate
  absence reasons. Bound the union per source warning and disclose omissions;
  retain full certificates for explicit verbose expansion. Internal structural
  evidence keys use direct support, while local cache inputs retain the full
  original dependency closure. All diagnostic identities, checker proofs and
  limits stay unchanged. Snapshot-local coordinate/hash indexes avoid rescanning
  the whole source for each displayed location without using newer buffer text.

- **Measure process memory separately from retained payload.** Cache accounting
  cannot explain a process killed during admission. Phase observations distinguish
  RSS, physical footprint, lifetime peaks and sampled span peaks. Optional checker
  profile events carry no semantic inputs and perform no OS reads; drivers own
  sampling and delivery. BDD result-node traffic and deduplicated retained node
  payload are labeled separately from allocator traffic. Profile through semantic
  indexing and admission refresh before choosing a representation or backend
  change; a large fixed graph alone does not establish the cause of a later peak.

- **Project ground keys on demand instead of duplicating the ground program.**
  Production profiling attributed the largest growth to keyed copies of original
  and committed rule bodies, followed by another complete index during admission.
  Share source schemas and bindings, and read the existing graph's original rules
  and admission changes when a query, replay or finding needs keyed content.
  Cross-edit query inputs still include complete relevant structure, not just rule
  identity. This removes index duplication without changing admission, the BDD
  backend, or the fixed evidence graph. Measure through checking and presentation
  so deferred work cannot hide a later memory peak.
- **Use direct fixed preparation for the one-shot CLI.** `check-den` shares work
  across verifications in one snapshot but has no later snapshot to reuse a
  portable fold. Avoid its reconstruction, export and rebinding there; keep session
  retention for editors. Limits remain unchanged; transfer receipts and valid
  witness choices may differ between direct and retained preparation.

## Meaning and checking

- **A program means its stable models; every permitted world must have exactly
  one, and the checker says so up front when it does not.** Where a negation cycle
  has no consistent value in some world (an odd loop) or two (an even one), an
  implementation that evaluates by propagation still behaves somehow: it breaks the
  tie by its evaluation order, and may do so consistently. That choice is not part
  of the program's meaning and is not verified; a change of order can flip it
  silently. The intended behavior must be stated in the rules instead. A real
  lowered program had an odd loop that its compiler resolved consistently; the
  checker could only report the component as unresolved. Today admission refuses
  such components and the opt-in SAT probe answers uniqueness (at most one stable
  meaning per world, with a witness pair when not). Reporting non-unique and
  non-existent meanings as findings, with the world and the loop, is planned
  ([roadmap](roadmap.md)); positive self-support stays legitimate (least-model
  meaning) and is reported only on request.

- **Replace cyclic premises only with a guard-relative, non-circular certificate.**
  A premise need not be always false to cut its cycle edge. Under a rule's settled
  guard G, it may equal an input-dependent expression over globally settled atoms.
  For example, under `!perishable`, `claim_fails :- docked, !reefer_booked` can
  equal `docked` when every producer of `reefer_booked` requires `perishable`.
  Replace the signed premise by that expression while retaining the reading
  rule's guard. Store one bounded Boolean expression on the ground rule rather
  than distributing negative formulas into rule variants. This avoids branch
  growth and preserves the authored rule and occurrence identities.

  The certificate starts with atoms whose descending upper bounds are false
  under G. Further atoms are marked only when all live producers depend on
  earlier marks and globally settled facts; unresolved external providers stay
  unknown. The reading producer is never a live producer of its own certificate.
  Bounds used here relax that producer to G and exclude it from exact guarantees.
  This is essential: bounds must survive the replacement, rather than rely on
  the very cyclic premise being removed. Replacements with mutually untouched
  complete proof dependencies can share the atomic batch, as described above.

  For supported models in either graph, the relaxed operator bounds the component
  because the reading producer can imply no more than G. By induction on the
  certificate ranks, every marked atom therefore equals its expression in either
  graph whenever G holds. Outside G the changed rule is dead. The original and
  rewritten rule consequently accept the same supported models.
  For stable models, globally settled facts have finite derivations independent
  of the unresolved component. Each positive mark that is true expands into a
  finite derivation through earlier marks; false marks have no live producer.
  With negative premises fixed by a candidate model, these expansions preserve
  the least reduct model in both directions. No support can be supplied by the
  changed rule itself. This excludes the unsound unfolding of `h :- !p; p :- !h`
  into `h :- h; p :- !h`, which loses a stable model despite preserving supported
  models. Exhaustive stable and supported-model oracles cover both directions.

  **Guarded bounds run in their own domain and live cone.** Conjoin the retained
  guard with W before iterating. The upper-bound operator is pointwise: starting
  from G ∧ W, and restricting producer contributions and exact guarantees to that domain,
  gives the unrestricted candidate-relaxed bounds conjoined with G ∧ W at every
  iteration and at the fixed point. Comparisons use ordinary Boolean difference;
  no care-set simplification changes values outside the domain. A distinct
  `GuardedBounds` certificate carries that domain and cannot be passed to the
  unrestricted removal/discharge path.

  Follow dependencies backward from the candidate premise. The reading producer
  is relaxed before traversal: keep its guard, omit its cyclic premises, exclude
  it from exact guarantees and never use it as a live settling producer.

  **Deadness propagates before guarded bounds.** Under D = G ∧ W, a producer
  cannot fire if its settled condition is impossible, a positive premise is
  already dead, or a negative premise's atom is guaranteed by the union of its
  exact producers' settled conditions. An atom becomes dead only when every
  producer is dead. These marks are monotone; a positive cycle with no such seed
  remains possible. Never inspect the reading producer's loop premises to kill
  it: it remains free to fire within G, before and after the replacement.

  Induction over these reasons establishes falsity in every supported
  interpretation of that relaxed program. Rebuilding reachability without dead
  producers' edges therefore loses no supported interpretation and cannot
  introduce one: their bodies were already false. Full bounds on retained atoms
  still equal the full component's restricted fixed point. No new settled
  meaning or unrestricted bound is inferred. The guarded replacement's existing
  supported/stable-model argument applies unchanged.

  Dead producers keep their reasons, including all producers of a dead positive
  premise and the exact sources of a negative guarantee. Transitive sources
  outside the rebuilt cone are owned proof evidence, included in local query
  dependency closure and full evidence expansion, never executable cone edges.
  Pruning is optional: resource cutoffs discard the entire partial pass and use
  the original cone without a new inconclusive result. Global work, deadlines
  and cancellation still propagate, and spent work is not refunded.

  **Temporary cones retain only their own storage.** Borrow immutable producer
  summaries already charged to the current round; keep domain-relative live/dead
  flags rather than a masked BDD per producer. With a large W, retaining W conjoined
  into every producer multiplied storage by the number of producers, and also
  charged shared settled-premise conditions again. Dead producers remain evidence
  through their snapshot summaries without storing their false masked conditions.

  Restriction stays inside accumulation: `D ∧ (C ∧ X) = (D ∧ C) ∧ X`, and
  restriction distributes over the union of producers. Upper and lower per-atom
  values therefore remain exactly the previous restricted functions, including
  false outside D. Restrict each live contribution transiently before joining it;
  building an unrestricted union first can exhaust a BDD limit on worlds outside
  D even when the restricted result is small. Global bounds keep their existing
  unrestricted computation and accounting.

  On success, a certificate owns only its referenced immutable summaries, shared
  individually, and its bound values. It never retains the whole old round or
  resolves old rule IDs against a later executable graph. Committed certificates
  keep conservative storage charges after round-local summaries and caches drop;
  borrowing removes duplicate temporary charges, not ownership accounting. Domain
  size, partial visited/live counts and existing/added retained storage are reported
  even when preparation fails. Failed attempts release partial storage and retain
  spent work; limits and failure classification are unchanged.

  Preprocessing is charged and lazy. Informative guards precede unrestricted ones;
  smaller guard representations and immediate producer counts estimate cost,
  with stable original-order ties. One snapshot-local cache entry retains the
  latest bounds or failed computation's key. A hit requires identical domain,
  component, cone, snapshot and relaxed rule; the relaxed rule is irrelevant only
  when its head is outside the cone. Different representations may miss a hit,
  never invent one. There is no broad-to-narrow failure inference. One entry
  bounds optional reuse's retention without introducing another tuning limit;
  metadata and conditions count against storage/work allowances. If cone preparation
  hits storage pressure, release the optional entry and retry once with the same
  cap; only a repeated failure becomes a skip. It is also released at replacement
  or end of the snapshot. Work already spent remains charged.

  Candidate-relative guarded settlement runs after producer removal and negation
  discharge have no batch. The component-wide structural split pass described
  below now precedes bound-backed removal/discharge; it may therefore replace
  warnings that those later passes used to produce. Bounds and
  settlement have separate attempt identities. Replacements invalidate attempts
  whose complete inputs changed; commits track expression leaves as settled
  dependencies. Replay, completion,
  certification and keyed local queries execute the same attached expression.
  The certificate stays separate from the executable condition and points back
  to original source. New `guarded-settlement` warnings describe an equivalence,
  not redundancy; they are advisory for CLI exit codes. Finding identities remain
  tied to the source rule and occurrence. Display is bounded, with full steps on
  request; no source edit is authorized.

- **Structural split scoring reuses bounded branch cones.**
  Scoring already proves branch liveness and computes each branch's cyclic size.
  Rebuilding the same cone when entering that child repeats those BDD and graph
  operations. Reuse the completed cone and score within the immutable component
  attempt; the certificate and its semantic checks are unchanged.

  Keep the best pair and in-flight scoring pair under one small charged reservation,
  rather than an owned sibling cone on every recursive frame. Deeper scoring may
  release a waiting sibling, and superseded candidates release theirs. The split
  choice is independent of retention: on a miss, rebuild. Release parent scratch
  before descent and the reservation before staging. If optional storage obstructs
  completion, retry without retention; previous work is never refunded. The exact
  reservation is provisional in checker policies.

  The per-node scoring allowance is configurable and part of cache validity. It
  stops further complete scores, keeps the best improving split, and does not reserve
  work for leaf evaluation. A single score can exceed it, subject to total search
  and query limits. Cheaper approximate scoring and multi-way splitting remain
  separate work: neither is needed to reuse an already completed computation.

- **Split guarded certificates on independently settled atoms.** When ordinary
  guarded settlement has a completed negative answer or a recoverable bounds
  failure, it may partition the effective domain I ∧ W on a settled atom c.
  Globally settled derived atoms are eligible too; atoms in the unresolved
  component are never guesses. Each live branch obtains its own candidate-relaxed
  bounds and rank-ordered certificate. Its reading producer remains relaxed and
  cannot justify itself. Empty branches need only evidence of an empty domain.

  Branch leaves may be constant. False upper bounds justify false seeds; a union
  of independently exact producers covering the branch justifies a true seed,
  even if another producer remains unresolved. This uses the existing exact
  guarantees, which exclude the reading producer; it does not turn a cyclic lower
  bound into truth. Constant leaves are combined before applying the existing
  whole-replacement policy, which leaves constant outcomes to removal/discharge.

  For every permitted world in I, exactly one of c or !c holds. Combining branch
  expressions as `(c and e1) or (!c and e2)` therefore preserves that world's
  premise value. Each branch has the original non-circular certificate, so both
  supported models and least reduct models are preserved in both directions.
  Outside I the reading body remains disabled: the original guard remains in the
  body and the implied guard remains in the replacement. No partial tree is
  installed. Execution, replay and local queries still use `SettledExpression`;
  the case tree is evidence, not a separate evaluator.

  Structural scores are heuristics only. Score the executable cone, including the
  reading producer's edges, by each branch's number of cyclic atoms. Omitting that
  producer for scoring can already break the cycle and hide every useful split.
  Compare `(max(left, right), left + right)` with `(N, 2N)`: one improving branch
  is enough to justify trying a second split. A condition fixed by I, W or an
  earlier split is not a split and consumes no depth or leaves. Branch proof cones
  are separately pruned and relaxed; scores never enter a certificate.

  There is no branch memoization. Branches bypass rule/occurrence attempt caches
  that lack a domain key. Evidence and batching use all branches' live, dead and
  transitive pruning sources, plus implied-guard sources. Negative-search retry
  footprints conservatively include the whole current component, because scoring
  also depends on producers omitted by successful proof cones. Cutoffs retain the
  original rule; global work, deadlines and cancellation still propagate. Limits
  and ranking are provisional [checker policies](checker-policies.md#case-splits).

- **Prove an acyclic partition of the original component before computing bounds.**
  After structural reduction, summaries and cheap exact-cover removals, admission
  tries binary splits over globally settled atoms for each unresolved negative
  component in provider-first order. The domain is all permitted worlds W. The
  existing deadness pass removes impossible settled conditions, dead positive
  premises and negatives guaranteed by independently exact producers. Every
  component atom remains a root, so a disconnected cyclic island cannot vanish.
  Splits rank the executable graph; this path computes no upper, guaranteed or
  guarded bounds. Cheap producer frequency and selected exclusivity-group size
  order candidates before scoring. The charged scoring allowance controls search
  effort, not soundness: keep the best improving split found when it expires,
  rather than losing useful work because later candidates remain unscored. An acyclic leaf is evaluated topologically, using only globally
  settled external facts and earlier leaf values. A live unresolved external
  dependency fails the attempt; it is never interpreted as absence.

  The certificate is joint, over the original component: each leaf owns its order,
  every atom's value and the pruning reasons. All original producer summaries,
  including dead producers, are shared by its edge proofs. In each permitted
  world, pruning preserves supported interpretations and the remaining graph is
  acyclic, hence has one supported model, also its stable model. Its topological
  values are that model. Replacing every internal premise simultaneously by its
  signed value produces an acyclic component with the same model. Thus neither
  an old meaning is lost nor a new one introduced. Combining disjoint branch
  values preserves this argument over W. Original external guards remain; the
  expressions do not claim meaning outside W.

  These edge proofs are not independently installable: one can use producers
  rewritten by another. They share one certificate and commit atomically, including
  constant replacements and several occurrences in one rule. Independent batches
  retain their symmetric dependency checks. Complete expressions, evidence and
  storage accounting are staged before mutation; a failed stage installs nothing.
  Joint certificates share executable expression nodes as well as evidence. The
  small single-premise certificate cap rejected tree combination on the layered
  workload, so this path uses charged construction/storage with separate safety
  caps. Sharing survives semantic projection and runtime reconstruction; simply
  relaxing accounting while copying each edge's expanded tree would move the
  memory problem downstream. Expression hashing/equality ignore sharing layout.
  Combination reuses identical interned branches and folds direct complementary
  children. These identities hold in all worlds, so no new proof query is needed.
  Leaf truths are masked by their domains and cannot justify cross-branch
  simplification; that would require evaluating an expression on the other domain.
  Installed expressions continue to mention only settled external atoms. Optional
  profiling measures unrestricted replacement BDDs separately from certificate
  truths under W, with its own budget and no effect on the certificate or verdict.
  A cutoff is retried only after a relevant dependency changes within admission;
  it is not a semantic result or a session cache entry.
  Shared evidence is charged once per joint batch. Positive forwarding sources
  remain in finding replay scopes even when their executable premise was replaced.
  Collection confirms those authored facts and gives the expanded evidence DAG
  its own topological order; execution order can now precede an authored source.
  This preserves source attribution without reintroducing execution dependencies.
  Global work, deadlines and
  cancellation propagate; optional cutoffs or BDD/storage failures fall back to the
  ordinary pipeline without turning a semantic result inconclusive.

  Existing `(verification, source rule, occurrence)` finding identities are kept.
  Earlier settlement can replace discharge or redundant-producer warnings with
  guarded-settlement warnings, and report more occurrences at once. Default notes
  explain the joint proof; full detail shows each branch's evaluation and dead
  producers. Equivalence alone does not permit deleting an authored condition:
  redundant negations keep code `redundant`, the specific redundancy wording and
  frontend-certified removal edits when every original instance is covered.
  This applies whether discharge or a joint certificate proves the negated premise
  always true under its settled guard. Joint staging records this guard-relative
  fact under its existing budget; it does not change the global executable
  replacement. Presentation reads that classification without another proof query.
  Positive, false or genuinely varying replacements retain `guarded-settlement`
  and have no inferred removal edit. Mixed or partial source coverage cannot
  authorize deletion. Cutoffs remain provisional [policies](checker-policies.md#structural-splits).
  Search effort is bounded by total charged work per component; depth and leaves
  remain configurable safety caps. A short one-sided split path must not be cut
  off just because a balanced tree would already have many leaves. Local exhaustion
  restores the outer budget and falls back; global exhaustion still propagates.
  No branch or failed-component memoization is introduced in this increment.

- **Rank a bounded window of guarded candidates by their prepared cones.** An
  informative guard can leave almost the entire component live. Running expensive
  bounds on each such candidate first can consume the budget before a useful
  reader is reached. Prepare a bounded window in the existing order, defer full
  and nearly full cones, and try the smallest prepared cone. If every candidate
  is deferred, extend the search within a deterministic charged-work allowance per
  snapshot. Many cheap full-cone writer candidates can otherwise fill every window
  and hide useful readers. Try the first non-deferred cone found; fall back to the
  best deferred one when the allowance is spent or the queue ends. Finishing an
  in-flight preparation may overshoot the scheduling allowance; actual checker
  limits still apply. This fallback neither records a failed proof nor makes a
  result inconclusive. Elapsed time cannot influence scheduling. Window size,
  allowance and the near-full threshold are provisional policies.
  The window retains charged size metadata; prepared descriptors can rebind the
  chosen cone when their complete inputs stay unchanged. Rediscover the guard
  and yield optional ranking and descriptor storage under pressure. Global work
  and cancellation still apply to preparation. This changes scheduling, not
  certificates or admission semantics. Ranking does not truncate cones or relax
  the separate dependency check for batching replacements. Stable/supported-model oracles and fresh/cold/warm agreement guard
  correctness; workload measurements assess the scheduling benefit.

- **Use one-hop implied guards when the reader's guard is in another rule.**
  A reading rule's settled guard G can omit conditions already necessary for its
  unresolved body. For a negative premise `!q`, exact producers of q give a lower
  guarantee L, so `!L` is necessary. For a positive q, the union of *all* producer
  settled guards gives a necessary upper condition. Conjoin these conditions with
  G to obtain I. This is one hop over immutable producer summaries, not recursive
  inference. A reading producer in the union contributes only its original G;
  its loop premises cannot justify its own guard, and it supplies no exact lower
  guarantee.

  Keep I in the executable replacement, not just in the proof's domain. For
  example, `claim() :- !unsatisfied()` can imply a class test through an exact
  producer `unsatisfied() :- !class_ok()`. Replacing its premise with `!docked()`
  alone would invent a claim when the class is absent. The executable expression
  must include `class_ok() and !docked()`.
  When constructing guard and replacement expressions, known constant conditions
  remain constants. Complementing a producer with `!never()` must not manufacture
  a positive dependency on an impossible atom omitted by sparse grounding. The
  original producer and its premises remain in the proof's source evidence.

  Every original supported model satisfies body ⇒ I: a true positive premise has
  a supporting producer, and a false negative premise's atom excludes every exact
  producer. The same implication holds after adding I, since all other producers
  are unchanged and the reading producer still requires G. Thus adding I neither
  loses nor creates supported models. Its leaves are settled independently of the
  unresolved component. For each fixed lower interpretation, I is either true
  (the rule is unchanged) or false (the original body is false in every candidate
  model). In the latter case its reduct cannot fire in any subset of that model,
  so its removal cannot alter reduct minimality. Stable models are preserved too.
  Guarded settlement then uses I under the existing candidate-relaxed bounds and
  rank-ordered replacement argument. The original G still relaxes the reading
  producer; inside I the two relaxations agree.

  Certificates own each inference's producer snapshots, including sources outside
  the replaced premise's cone. They participate in structural keys, original
  dependency closure, local reconstruction and warning evidence. The finding's
  source-rule/occurrence identity is unchanged. Direct notes name I and its source
  premises; full notes expand producer conditions.

  Cheap summary hints promote potentially informative readers before discovery.
  Only the next candidate is inferred, with at most one refined candidate waiting
  in the priority queue; other waiting candidates keep their ordinary priorities.
  A single most-recent signed producer union is reused within the snapshot.
  Discovery and expression cutoffs, or recoverable BDD/storage failures, discard
  incomplete inference and use G. Optional failures are reported in progress but
  do not turn a completed fallback into an inconclusive region. Global work,
  cancellation and deadlines still stop the run. All retained metadata and
  conditions are charged; temporary accounting is conservative. See the
  [provisional cutoffs](checker-policies.md#guarded-settlement).

- **Strengthen cycle bounds with independent exact guarantees.** A cyclic
  producer can require a condition implied by another producer only after
  following several positive and negative dependencies. After cheap removals,
  union the exact producers for each atom into a lower guarantee and descend
  upper bounds from true, using the complement of that guarantee for internal
  negative premises. Remove a non-exact producer only when its body's upper
  bound implies the head's exact cover under the selected assumptions. Bounds
  remain proof metadata; they never settle executable atoms. Recursive lower
  coverage and well-founded bounds are deliberately excluded.

  Soundness must hold in both directions. All guarantees and covering producers
  have settled premises, independent of the blocked component, and stay present
  throughout the batch. Consequently the same descending operator bounds the
  unresolved part of every supported model of both the original graph and any
  graph with this batch removed. Unknown external premises are relaxed, never
  treated as absent. A deleted body's truth therefore implies a retained cover
  in either graph: deletion loses no supported model and creates none. For stable
  models, that cover has a finite derivation through the settled upstream graph.
  In the original model's reduct, any use of a deleted producer can be replaced
  by that independent derivation, preserving the least model. Conversely a stable
  model after deletion satisfies the deleted rules via the same cover; adding
  those rules back cannot change its least reduct model. All reasoning is within
  the selected world's assumptions and the existing settled meanings.

  Reusing a recursive alternative as lower cover would invalidate that argument:
  in `a :- !i, !b; a :- c; c :- a; b :- a, i`, with `i` absent, removing the first
  rule changes the stable model from `{a,c}` to `{}`. Exact-only cover prevents
  such circular support. Independent stable/supported-model oracles check the
  new pass, including this counterexample and the two-step removal pattern.
  Bound attempts have separate skip identities and conservative dependency-cone
  invalidation: even a change confined to blocked premises can tighten a bound.
  Certificates retain the bounds, exact guarantees and producer summaries;
  default warnings show the direct cover, with bounded details and full expansion
  on request. Public finding identities and existing proof keys do not change.

- **Input domains define the universe; assumptions constrain its worlds.** A
  restricted input names an input-free, stratified derived provider. We evaluate
  that provider exactly before grounding inputs, independently of verifications,
  over the checked program's closure and resolved sort domains. Using the possible
  grounding closure would wrongly include tuples excluded by negation; using a
  partial evaluation after exhaustion could hide real counterexamples. Preparation
  therefore fails inconclusively as a whole when domain evaluation exhausts its
  limits. Input eligibility alone still permits the all-absent assignment, but an
  empty provider can make uniqueness or emptiness trivially true; coverage continues to enumerate
  groups from sort domains. A sort-correct excluded atom is false in rule bodies,
  and invalid as a supplied present observation. Observation lists omit it.
  This is an explicit declaration constraint, not an imported implicit assumption
  ([syntax and meaning](den-format.md#restricted-input-domains)).

- **Assumptions stay named and selected; all four cardinality forms are supported.**
  Trusted library contracts can constrain independently stratified input-dependent
  relations. Global activation would silently change a consumer's declared context;
  library verifications instead select reusable assumptions over consumer metadata.
  Restricting the new vocabulary to `empty` would make authors encode ordinary
  cardinality contracts indirectly. We therefore allow `empty`, `at_most_one`,
  `at_least_one` and `exactly_one`, with the same grouping domains as obligations.
  Constraint meaning is computed before assumption-based admission, with no cycle
  through negation in a constraint cone. A real consistency check prevents vacuous
  proofs; exhaustion cannot discard constraints. No unsatisfiable-core explanation
  is attempted yet. A directional warning catches assumptions of a checked conclusion
  without warning on ordinary assume-guarantee use. Sharing a derived intermediate
  alone is not enough to warn, because it is common in valid assume-guarantee models.

- **Ordinary rule negation is admitted by justification, not by stratification.**
  Business DSLs naturally define mutually exclusive cases that negate each other. Relation-level
  stratification would reject them, so the checker proves such negations redundant
  under the assumptions, or certifies a world, and reports everything else as
  unsupported or no-meaning ([meaning](den-format.md#meaning)).
  The well-founded semantics is not adopted until a real program needs it.
- **Commit independent producer coverage before analysing remaining cycles.** An
  atom in a negative component can already have an independently settled producer
  covering every case in which its cyclic alternative could apply. Previously that
  alternative's removal waited in a batch while bounds were computed for the same,
  unreduced component; exhaustion could discard the available proof. Admission now
  commits producer removals first, rebuilds components and repeats before attempting
  negation discharge. Exact coverage under the selected assumptions remains the
  justification, and original rules and replay evidence remain available. This is
  an ordering change, not structural body subsumption or a new meaning for unresolved
  atoms. Extra snapshots and changed proof choices are possible; limits stay explicit.
- **Reuse exact producer coverage only within its admission snapshot.** Non-exact
  removal candidates for one head all compare against the same exact producers.
  Rebuilding their disjunction for each candidate repeats potentially expensive BDD
  work. Compute it lazily, retain it only through that head's last candidate, and
  count the retained condition against the existing storage allowance. Keep the
  original candidate and producer order, proof contents and transactional commits.
  This does not change the symbolic fold, upper bounds or rewrite policy. Covering
  producer summaries are still cloned per successful proof; reducing that separate
  evidence cost requires a later change.
- **Reduce structure before asking BDDs to prove redundancy.** Admission first
  propagates structural truth and falsity, removes dead alternatives, and compares
  signed bodies after bounded unfolding of single-producer positive premises.
  A true producer has a finite settling chain; its alternatives add no result.
  With no live producer a non-input atom is false, so positive consumers cannot
  fire and negative consumers are satisfied. Existing concrete evaluation supplies
  input-free settled boundaries; the pass adds no inference about unseeded cycles
  in blocked regions. These deductions preserve every stable model of the
  current snapshot, not just one chosen observation.
  For subsumption, positive unfolding substitutes a unique producer's body.
  Closure and support give equivalence in each stable model; the terminating
  positive expansion also preserves finite derivations in its reduct. A producer
  requiring a superset of a retained producer's signed premises therefore adds
  neither a model nor support. Negative premises, inputs, multiple producers and
  cyclic expansion are boundaries. Equal bodies retain a deterministic survivor;
  mutually dependent proposed deletions cannot delete every duplicate.
  Structural deletions are sequentially justified inside one private worklist and
  committed transactionally before symbolic evaluation. Later rounds inherit any
  earlier assumption-dependent rewrites; the pass makes no new use of assumptions
  or Boolean conditions. Its flat, shared certificates retain settling and
  unfolding sources without copying a long chain into each warning. Original
  rules remain available to replay and local query construction. The fixed fold's
  original-cycle and assumption-validation policies are unchanged.
  This increment removes rules only in blocked regions. Settled producers still
  supply truth and unfolding evidence, but do not gain new warnings: folding has
  already taken them out of execution on the session path. Whole-program shadowing
  warnings would require a separate pass over the retained fixed graph. Supporting
  source chains and their location order agree on folded and unfolded paths.
- **Cycle-relevant admission precedes downstream rewrites.** Negative components
  and their blocked provider cones receive structural reduction, producer-removal
  proofs and discharge before downstream proof/evaluation work. A wide consumer
  cannot consume the proof budget before a small cycle that would settle it.
  Supporting settled producers remain available; whole-program graph maintenance
  and the full input universe remain necessary shared work. Proof rules and
  transactional commits are unchanged. Downstream work still checks blocked heads
  and assumption-dependent input negations on settled rules. It may produce fewer
  warnings when previously blocked producers become exact; preserving all earlier
  warnings would require a separate lint policy. Logical downstream exhaustion is
  advisory, recorded separately from admission limits and displayed at the
  verification. It cannot relabel phase A's admitted or unsupported regions. The
  graph, marker and logical receipt are reusable together at the same limits;
  cancellation/deadlines remain operational aborts and are not reused.

- **An unevaluable symbolic atom remains unknown.** A per-operation BDD node/task
  or condition-storage failure while evaluating one head no longer ends admission.
  The head and readers that need it are inconclusive; independent conditions keep
  evaluating. False conjunctions and true alternatives can decide readers without
  the unknown. In positive recursive components evaluation restarts from bottom
  with failed heads opaque, so earlier least-fixed-point approximations cannot
  escape as exact answers. Consumed work is never refunded. Shared context setup,
  global work, deadlines and cancellation keep their existing boundaries. Unknown
  results retain the originating atom and resource; session artifacts use semantic
  keys and invalidate with their producer inputs and logical limits. Reader-specific
  guarded evaluation and partial symbolic bounds are deferred.

- **An expensive admission proof does not stop independent proofs.** A per-operation
  BDD task or result-node failure inside coverage, a removal check, component bounds
  or a discharge check skips that attempt. Partial batches remain sound: each proof
  uses one immutable snapshot, removals never remove the exact producers covering
  them, and a discharge does not assume another proposed rewrite. A skip adds no
  rewrite. Temporary bound computations (including guarded-cone preparation)
  also skip on retained-condition storage exhaustion: their partial values are
  dropped and their storage accounting restored before continuing. This lets a
  small guarded certificate run after an unrestricted bound exceeded storage.
  Guarded certificate retention also recovers at its existing attempt boundary.
  Limits are unchanged; successful certificates, shared values and cache entries
  still count against them. Shared retained-storage failures, global work,
  deadlines, cancellation and failures in shared context setup stop the current phase and discard the pending batch;
  downstream exhaustion is recorded separately as above.
  Failed preflights consume their task allowance plus one stopping step; a preflight
  constrained by remaining work (including a tie with the task cap) reports global
  work exhaustion. Bounds and discharge retries follow both signs of dependencies
  from changed producer heads through the pre-commit graph, including old SCC members.
  Current skips accompany reused admission and explain only their own unresolved
  components; a downstream skip cannot label an upstream cycle as exhausted.
- **Pending component proofs own their storage failure.** A real three-component
  chain exhausted condition storage in producer removals before reaching guarded
  settlement. Treating that failure as global discarded useful work elsewhere.
  Removal, bound-removal and discharge passes now run in provider-first target
  levels, ties by size and deterministic graph order. A successful component batch
  commits immediately, before another component can consume global work. Every
  commit rebuilds the schedule against the new graph, including splits.
  Guarded batches also commit before crossing a component boundary; independent
  readers within one component retain their existing batching rule and ranking.

  A storage failure escaping a component's narrower attempt boundaries drops only
  its pending proofs and temporary conditions, then restores storage accounting.
  It cannot release shared summaries, prepared caches or committed evidence, and
  never refunds computation. It leaves a visible `component-storage` skip; later
  passes do not revisit it until a rewrite changes its inputs. A representative
  atom and the pre-commit reader closure provide retry identity across SCC changes.
  Interrupted graph commits remain atomic. More graph rebuilds and changes to
  warnings made unnecessary by earlier settlement are accepted trade-offs for
  preserving progress. Shared preparation and global exhaustion still stop;
  enforced work sharing remains separate scheduling work.
- **Declared input groups are blocks; selected-assumption groups are preferences.**
  Originally, a writer-ring reproduction showed that forcing a route uniqueness
  group together separated each route from its co-read flags. Structural order
  version 2 therefore let all inputs move independently; version 3 added shared
  supports and configurable allowances. Selected assumptions retain that policy:
  their potentially overlapping groups remain weighted hyperedges.

  Input cardinality declarations changed the trade-off. They define U before
  selected assumptions, and component evaluation carries their masks. A real
  program exhausted preparation while building U: interleaved declared groups
  doubled its size per group. Version 4 packs each declared at-most-one/exactly-one
  group into a block, with members in semantic-key order and hyperedges on blocks.
  These groups partition inputs, so the representation of U and each group mask
  conjunction is linear in total membership. Fact conditions and selected W can
  still be expensive, and separating co-read inputs can regress writer rings.

  A structural allowance cutoff uses `grouped-key`, ordered by each block's minimum
  key, preserving contiguity even with zero optional allowance. The mandatory
  O(inputs) block baseline is globally work-charged and bounded by grounding/input
  limits; optional heuristic accounting includes its retained arrays. Explicit
  key/reverse-key orders stay unchanged, report scattered declared groups, and
  key remains the default. Order-sensitive cache identity includes version 4.
  Binary encodings, edit stability and a default-order change remain separate work.
- **Admission retains proof readers, not every evaluated intermediate.** A real
  provider cone filled storage during symbolic evaluation, then its shared summary
  construction stopped admission. Proofs need complete producer sets for target
  components and one-hop support for implied guards, not summaries for every
  upstream rule. Those summaries' premises and replacement leaves define the final
  readers. Other conditions are released after their last consuming component,
  with explicit released-value sentinels and charged bookkeeping. Recursive
  components retain their providers through restarts. Needed conditions are not
  evicted; limits and Boolean meanings, including outside W, are unchanged.

  A partial summary group cannot serve as complete coverage. Summary construction
  therefore commits whole producer-head groups, or drops the group and marks all
  dependent attempts `summary-storage` on local BDD/storage exhaustion. Independent
  work survives; shared context setup, total work and transactional graph commits
  retain their global boundaries. Dependency-based retries and session reuse carry
  the explicit skips. Profiling separates accounted pools from actual shared BDD
  arrays. Checking retention and cross-round symbolic reuse are separate work.
- **Guarded attempts take upstream-first component turns.** On a three-component
  production chain, global cone ranking spent nearly the whole round on the large
  downstream component while its two providers barely ran. Component dependency
  order now takes priority over candidate cost, with size/order ties. Within a
  component the existing ranking, deferral and lookahead stay intact. Four bounds
  candidates per turn allow small batches but return control to other components
  even when the upstream cannot settle. A lone component can continue directly.
  Successful batches still commit before work crosses the component boundary.

  Queues resume within their immutable snapshot; commits rebuild all scheduling.
  Waiting ranks and inferred guards remain charged and can be evicted without
  losing candidates; the bounds cache stays one entry. The
  extended-lookahead allowance is shared across the snapshot. This is scheduling
  by attempts, not a work share: a single long operation or preprocessing sequence
  can still exhaust globally. No proof criterion, admission limit or within-attempt
  cancellation behavior changes.
- **Retry coverage and removal only when their summary inputs can change.**
  A rewrite preserves meaning under the selected assumptions W, but can change
  unrestricted conditions outside W (for example, dropping `!value(b)` from
  `value(a), !value(b)` when W forbids both). An already settled atom has no blocked
  dependency. Changes inside blocked regions therefore cannot change its condition:
  they can only settle more atoms. Changes to already settled producer heads can
  affect conditions throughout their reader cone, through either polarity.
  After each tentative graph rebuild, compare exact-producer membership and the
  settled premises of their current bodies. Also check whether those premises
  depend on a rewritten, previously settled head. Removal retries additionally
  compare the candidate's own settled premises. Rule identity alone is insufficient:
  an exact producer on a blocked head can lose an input guard without changing ID.
  Settled premises entering a summary always invalidate it; changes confined to
  premises that remain blocked do not. Obsolete attempts are discarded.
  The input universe, order, W and operation limits remain fixed during admission;
  rewrites change bodies and edges, never inputs or their prepared key order.
  Identical ordered operands therefore give the same BDD operation, with an equal
  or smaller remaining-work preflight allowance. Repeating a local failure adds
  nothing. A defensive input/order comparison invalidates every skip if a future
  rebuild changes this invariant. No BDD fingerprints or cross-run cache are used.
  Bounds and discharge retain conservative invalidation. Retry analysis is charged
  and finishes before committing either the graph or the retry state.
- **Remember completed negative admission proofs within an invocation.** A proof
  attempt that found no justification need not repeat after an unrelated rewrite.
  Removal, bound-removal and discharge cache only that outcome and the stable
  ground attempt identity; they use the existing skip invalidation, including
  unrestricted settled-condition changes under assumption-relative rewrites.
  Bounds and discharge remain conservative across either sign of dependency and
  SCC splits. Cache lookup happens before otherwise-unused coverage/bounds work.
  Computed coverage, bounds and summaries are data, not negative proofs, and are
  not retained across rounds by this change. A negative is never an exhaustion
  record and cannot turn an unsupported region inconclusive. Metadata and
  invalidation work are charged, and cache state ends with admission. Complete
  runs must preserve proofs and diagnostics; saved work may improve limited runs,
  whose differences must be reviewed for soundness. Per-round measurements separate
  proof savings from rebuilt prerequisites before extending reuse further.
- **Index original dependencies within a checking invocation.** Repeated full
  scans made local query construction depend on the size of unrelated fixed
  evidence and on the depth of dependencies restored by rewrite proofs. A borrowed
  head index and worklist recover exactly the same originals, dropped alternatives
  and certificate dependencies, projecting each reached item once per query.
  Keep the index local to the invocation and release it after the local queries:
  retaining another keyed copy of the entire graph would reverse the memory savings
  from on-demand keys. This changes neither cache inputs nor logical receipts;
  the graph-sized index is physical metadata, not BDD storage or a session cache.
- **Assumption cones may be stratified after grounding.** Generic library relations
  can contain a relation-level negative cycle whose ends are used by different
  tuples. Requiring relation stratification forced authors to split those relations
  even when no ground cycle existed. The IR now classifies such cones for deferred
  validation; the checker follows independent dependencies from the assumption's
  ground atoms. Selected assumptions cannot prune this graph,
  and no admission proofs are used, so W's meaning never depends on W. Negative
  cycles elsewhere in the program do not invalidate an independent assumption.
  Validation is reported at program level; its selection policy is described below.
  Selecting an invalid or inconclusive assumption prevents that verification from
  running. Ground validation is fresh and bounded. This deliberately leaves
  assumption-free redundancy proofs for later. Fixed-truth specialization is now
  permitted as described below.
- **Fixed facts are evaluated once per run.**
  Large authored structures should not become repeated symbolic work in every
  verification. Relations reaching no inputs through either polarity can be
  evaluated independently of the selected context. Only settled atoms are folded;
  unresolved components keep existing admission and findings. Original fixed rules,
  dependencies, completed absences and presence derivations remain shared evidence,
  with their size reported separately from residual execution. This first version
  retains the full fixed graph rather than compacting away diagnostic information.
  The initial version left assumption validity unchanged. The subsequent
  fixed-truth specialization below deliberately broadens accepted cones.
  The fold has its own bounded allowance and receipt; retained atoms, rules and dependencies also count against
  preparation's size limits. Reuse is measured with the `.den` scorecard and the
  multi-verification benchmark.
- **Assumption validation and W share a fixed-truth specialization.** Grounding the
  entire original program for validation duplicated millions of fixed atoms already
  evaluated by the fold. Reusing the residual graph alone was insufficient: it keeps
  dead instances for evidence, so a false guard still connects a syntactic cycle.
  Validation initially performed one specialization using exact assumption-independent
  fixed truth. Ground-atom propagation below extends it to a fixpoint. False positive or true negative premises kill an instance; satisfied
  fixed premises disappear. Structural blocking alone never establishes falsity. This is sound independently of W:
  removing an impossible producer and substituting known constants preserves the
  rules' meaning in every input world. Assumptions cannot justify themselves or
  one another. A genuinely residual negative cycle still invalidates its cone.
  W is evaluated on that same view, avoiding a later failure on the unsimplified
  graph. Original instances and evidence remain intact for ordinary admission and
  rewrite warnings; specialization itself is not a rewrite finding.
  The sealed artifact retains the fold, original residual graph and specialized
  view, with one keyed cycle per root. Requests reuse the residual rather than
  grounding it again. Classification retains its relation-stratified fast path;
  unnamed restrictions use the same validity policy. Explicit all-declaration
  validation also works without verifications. The fold and residual-validation query have separate bounded allowances
  and receipts; the latter depends on the former. Logical exhaustion is explicit,
  established validity survives, and operational interruption installs no partial
  reusable artifact. Sharing is bound to snapshot, domains, keys and deterministic
  limits, and never caches validation across edits. Direct or relation-cache requests
  needing ground validation also use this preparation; requests with only
  relation-stratified restrictions keep their existing path.
- **Ground-validate only assumptions selected by the run.** Whole-program declaration
  validation spent substantial time grounding unused library assumptions, even for
  a partial CLI run. Resolve executed verifications first, then validate the union
  of their assumption keys once. Relation-stratified classification stays universal;
  unselected ground cones get Information with state `not-selected`, not an invalid
  or inconclusive result. They do not affect verdicts or exit codes. Selection uses
  declaration identity rather than relation identity, so aliases are not accidentally
  selected. No selected assumption supplies truth to validation; this is a scheduling
  change, not layered assumptions. When a selected cone needs it, the existing shared
  residual preparation and cycle index remain whole-program. Run selection and
  validation are fresh across edits, with the independent fixed fold still reusable.
  The explicit all-declaration API and `check-den --validate-all-assumptions` preserve
  the authoring check on demand, including without verifications.
- **Build W from the selected restriction cones, with the full input universe.**
  A positive knowledge-form program spent its assumption-preparation deadline
  evaluating unrelated rules before any restriction was combined. The same input
  restrictions alone were cheap. Independent evaluation now follows only the
  selected restriction relations' ground dependencies, without assuming W. It
  preserves every input variable and its chosen order so restriction conditions
  combine safely with input uniqueness and other restrictions. Missing-producer
  coverage groups retain their meaning. Whole-program reports and general-context
  checking remain unchanged; this is not projection of W or local verdict reuse.
- **Verification can compute exact meaning within W; proof construction stays unrestricted.**
  After cone-scoped W construction, the knowledge ring still exhausted checking
  while evaluating combinations forbidden by its assumptions. Per-world least
  fixpoints are independent, so storing `c ∧ W` throughout checking preserves
  every permitted world's result, including stratified derived negation. Truth
  and short circuits must use W, not raw Boolean true. A distinct symbolic type
  keeps these conditions out of admission and rewrite-proof APIs. Generalized
  cofactors are deferred; cached local evaluations remain unrestricted. Masking
  can enlarge simple conditions, so its resource costs are measured separately
  from semantic equivalence. Masking is opt-in (`checking_within_w`, default
  false): the ring improves, but independent assumption groups can exceed storage
  limits that raw evaluation satisfies. The option changes checking cache identity
  only, preserving W/admission reuse; no limit defaults change.
- **Share a context, not its selected checks.** Residual grounding, permitted worlds,
  indexes and admission depend on the program, resolved domains, restrictions and
  deterministic limits. Obligation groups, notices, verification identity and
  example policy are separate attachments. Requests sharing a context still check
  their own selections; neither exhaustion nor an attachment can contaminate another.
  Context graphs remain bound to one source snapshot. Across snapshots, the single
  Salsa fold query retains semantic keys and original instance substitutions, then
  binds current evidence. The first query covers the whole fixed cone, preserving
  its whole-operation allowance. The existing possibility-grounding SCCs follow
  positive edges and cannot directly cache fixed truth through negative providers;
  finer fixed SCC invalidation is deferred pending measurements. No failed fold or
  incomplete cycle-relevant admission is reused as a completed artifact. Completed
  cycle admission may retain explicitly marked logical downstream exhaustion.
- **Keep a completed fixed fold without a separate byte cap.** There is one
  replaceable fold per program session, and checker limits already bound its work
  and atom/rule counts. The old quarter-of-session cap discarded larger completed
  folds while still paying for their portable form on every run. Retain that work,
  count its bytes separately, and leave the other cache pools' budgets intact.
  This accepts additional retained memory; the count is conservative payload
  accounting, not a measured peak or RSS limit. Reset, eviction and failed or
  interrupted fold preparation release it. Setting `max_entries` to zero explicitly
  disables retention and uses direct preparation, avoiding reconstruction/export;
  semantic outcomes agree, while chosen evidence and transfer receipts may differ.
- **Cycle diagnostics show retained ground dependencies.** A generic rule can have
  many instances with different recursive behavior. Showing concrete arguments and
  signed edges identifies the reported instance without searching for a new cycle
  or changing checking work. The displayed path is structural evidence; no-meaning
  retains its separate input observation, and the path is not a minimal inconsistent
  subset or an execution trace. Frontends share this rendering and keyed evidence;
  DSLs can keep their own vocabulary. Finding identities and verdicts are unchanged.
- **Conclusive answers must be sound.** A false counterexample or a silent success
  misleads the author; an explicit inconclusive or unsupported outcome does not. Hence
  counterexamples only after concrete replay (or certification); blocked or unknown
  facts are never evidence of absence.
- **Certification search preserves whole-program certification.** Emptiness and
  coverage may exclude equivalent input worlds using the target cones plus every
  blocked component's cone. Using only the target would miss cases where an unrelated
  component decides certification; certifying just the target would change existing
  results. Complete dependency discovery is required, selected assumptions still
  constrain witnesses, and an unresolved outcome stays unresolved. This removes
  repeated attempts across irrelevant inputs without changing admission or limits
  ([policy](checker-policies.md#certification-search)).
- **BDD-only retirement (historical; the opt-in CLI below is a later decision).** The SAT experiment had synthetic/test-DSL performance
  wins but no demonstrated need on real programs. It increased implementation and test
  work for every obligation kind and made diagnostics depend on a setting. We retired
  it before extending the vocabulary further. Reintroduce an alternative only for a
  real program that exhausts BDD evaluation within reasonable limits, re-scored with
  the `.den` scorecard, with better conclusive
  outcomes under comparable limits and agreement with the independent semantic oracles.
  The existing protocol backend/configuration identity remains fixed BDD metadata for
  result validation and compatibility; it is not a user-selectable option.
- **SAT initially returned only as an opt-in diagnostic probe.** A real program exhausted
  BDD admission after several optimizations, leaving ambiguity versus proof cost
  unresolved. A two-completion SAT query separates those questions without changing
  checking behavior. The initial pre-admission whole-cone query remains available
  for explicit comparisons; the CLI now probes actual admission snapshots as
  described below. Candidates must
  pass independent reduct evaluation; external-support refinements remove unfounded
  candidates without losing stable models. UNSAT establishes at most one stable
  meaning, never existence or admissibility. The first increment declines unresolved
  negative upstream components rather than assuming them settled. BDD remains the
  only backend; progress-only probe results do not alter findings or exit codes.
  See [the probe policy](checker-policies.md#diagnostic-sat-probe) for bounds and scope.
- **Probe components under exact settled boundaries during admission.** A real
  pre-admission query pulled in 56K upstream atoms and did not finish. Symbolic
  evaluation already knows most of those providers as exact Boolean functions.
  After cheap structural/producer reductions, encode those functions and W by
  read-only Tseitin definitions rather than reconstructing upstream rules. Include
  installed replacement expressions. Shared acyclic definitions have one stable
  extension for every input world; composing them with target rules therefore
  preserves target stable models under W. Reduct checks and existence covers also
  include these definitions, preserving false guards of alternative producers.
  This introduces no new BDD evaluation or change to admission's proofs.

  Probe in provider-first order and report an unresolved external provider as
  unknown. Ordinary admission may settle it, enabling a later snapshot's query.
  Queries are fresh per component/snapshot, independently bounded for uniqueness
  and existence; time including report delivery is excluded from admission's
  deadline. Limits before the hook can prevent a query. Cheaply admitted components,
  reused admission and inconsistent contexts need no probe. SAT answers never
  influence scheduling or admission. Snapshot-qualified report indices prevent
  later components from overwriting earlier probe records after graph revisions.

- **Existence is a separate diagnostic query after uniqueness.** At most one stable
  model allows zero. The existing BDD completion check is sufficient to find some
  contradictions, but a supported, unfounded solution can hide the absence of a
  stable model. The SAT probe therefore alternates permitted-world proposals with
  stable-model search at pinned inputs, refining positive self-support as in the
  uniqueness probe. Target equations are disabled while choosing a world; encoding
  them there would silently omit no-meaning worlds. A selector keeps these two
  logical queries separate in one SAT engine, with aggregate CNF accounting.
  A model query with no solution supplies a no-meaning input world; exhausting
  uncovered worlds establishes existence. Empty W is reported separately, never
  as meaningful totality. Limits yield unknown; cancellation propagates.

  Generalization preserves the verified model's derived atoms while allowing
  unneeded inputs to vary. Keep all input literals of each true body. For each
  false body, a false derived/fixed premise already keeps it false; otherwise
  keep one false input literal. Every true body remains true and every false body
  remains false, so the same derived interpretation is a completion model. Its
  original reduct derivations survive, giving the least reduct model all its true
  derived atoms. Conversely it models the new reduct, so the least model cannot
  gain any derived atom outside it. The interpretation is therefore stable
  throughout the cube. This covers absence and alternative producers too; retaining
  only successful derivation leaves would be unsound. Cover clauses exclude worlds
  only in the proposal query; model refinements are gated to the model query.
  Only both successful questions establish exactly one meaning in the probed cone.
  No normal verdict, finding, admission result or exit code changes.

- **The guarded-candidate SAT filter relaxes support, not just the body.**
  A reading producer r may contribute independently in either supported-model
  copy, only under its effective settled guard G. It is never forced to fire.
  For `h :- !p; p :- !h`, forcing `h :- true` would make p unique and hide the
  very freedom the certificate must tolerate. The query instead requires two
  supported models in the same G-and-W world that disagree on p. Settled upstream
  providers retain their exact BDD conditions, so positive upstream self-support
  cannot invent a value. Only the unresolved cone retains supported-model freedom.

  Why a verified pair rules out this certificate: the candidate-relaxed upper
  bounds cover every supported interpretation with r's contribution bounded by G;
  their lower guarantees hold in all of them. False upper bounds therefore seed
  sound false marks. By induction on the certificate's ranks, an exact mark built
  from globally settled conditions and earlier marks has the same value in every
  such interpretation. The reading producer never supplies live settling support
  or a guarantee; it can only help rule out a body when its upper bound is false.
  Thus a completed mark for p contradicts a pair disagreeing on p in one world.
  This includes positive self-support in the unresolved cone, so stable-model
  refinement would weaken the diagnostic and is deliberately omitted. A settled
  case split cannot separate this same-world pair. UNSAT only fails to rule the
  candidate out; it establishes neither a certificate nor existence. The scope is
  the actual effective guard, verification and snapshot, not all future rewrites.

  Queries run after final guard discovery for bounds iteration. A lookahead
  preview can have a weaker guard when inference was deferred; its answer must
  not be reused for the strengthened guard on the same graph snapshot.
  The filter remains diagnostic-only. It receives aggregate time/work and a
  candidate cap, reports unexamined candidates, and never guides admission.
  Its active time is excluded from admission's deadline while preserving elapsed
  checker time and cancellation. Component uniqueness probes retain their separate
  stable-model refinement semantics.
- **Assumptions take effect only through an explicit verification.** Assumptions are
  the domain constraints a library author chooses. When every declared assumption was
  active, declaring or importing one silently changed every check, and one obligation
  could not be checked under two sets of assumptions. A verification names its
  context, so the author's choice is visible and the same obligation can be checked
  under several contexts.
- **No verification, no semantic checking.** Any implicit context (unrestricted inputs,
  or all assumptions) would be a choice the author never made, and could report a
  library as wrong, or as proved, for inputs it was never meant to accept. The
  editor and `check-den` say "unconfigured" instead.
- **Analysis is per verification.** Admission, rewrite proofs and no-meaning findings
  depend on the permitted worlds, so they are computed for each verification, never
  once for the program and reused. Finding identities include the verification, so
  two verifications of one obligation never overwrite or deduplicate each other.
- **Coverage ranges over resolved domains.** Enumerating only groups with producing
  tuples would silently miss missing assignments. `at_least_one` therefore includes
  all grouping-domain combinations, including overrides. Enumeration is bounded;
  exhaustion remains explicit, with known failures preserved. An empty grouping
  domain proves coverage vacuously but gets an Information note to expose accidental
  empty scope. Empty grouping itself still creates one global group.
- **Coverage failures are aggregated; uniqueness failures remain per group.** One
  diagnostic per missing domain combination could flood an obligation declaration.
  Coverage therefore retains a bounded sample and an exact count or explicit lower
  bound. Its identity depends on the obligation, component and verification, never
  on sample selection. Each example retains its own input world.
- **Exactly one is one declaration with independent parts.** Splitting it into hidden
  authored obligations would complicate selection, rename and source identity. Instead,
  the same obligation runs coverage and uniqueness under the same selected assumptions;
  neither part constrains the other. Component identities keep both findings visible,
  and a failure survives an inconclusive result in the other part. Existing standalone
  coverage and uniqueness identities remain unchanged.
- **Emptiness is ungrouped and requires replayed presence to fail.** `empty(R)` has
  no grouping argument and one result per obligation/verification. Its finding identity
  uses component `emptiness`, independent of the selected example tuple or world.
  Unknown facts are neither presence nor proof of emptiness. A replayed failure is
  retained alongside unresolved analysis. Like coverage, it reuses session preparation
  but recomputes its verdict under bounded work rather than adding a verdict cache.
- **Emptiness placement follows its retained derivation, as uniqueness does.** A
  replayed present tuple already has grounded support, so use its producing rules
  and facts instead of introducing author syntax for diagnostic targets. Certified
  presence uses the certified derivation. One derivation per tuple is retained;
  placement may depend on that choice, but finding identity does not. Attribution
  runs after semantic checking under a fresh bounded allowance; exhaustion is
  reported separately and falls back to the obligation without changing the verdict
  or semantic completeness. Explicit diagnostic targets remain deferred.
- **Library counterexamples stop at the first consumer producers.** Traversing the
  retained proof's positive support gives a useful ownership frontier without
  author syntax: the consumer rule or fact that supplies the library's result is
  primary, while its guards and supporting declarations stay related. Traverse
  unlocated generated rules and the full transitive library closure; declaration
  or literal locations cannot stop the walk. Deduplicate shared support rather than
  enumerating proof paths. Union frontiers per reported tuple and preserve each
  tuple's fallback independently. Locally authored obligations keep their existing
  detail; unknown ownership also keeps existing placement. This is presentation
  over the same proof, with no new checker policy, evidence or attribution budget.
- **Library rewrite noise is an optional view filter.** A rewrite proof may hold in
  one consumer and fail in another, so a per-library merged warning would lose its
  verification context. Keep all proofs and finding identities. The CLI's
  `--hide-library-rewrites` and editor's `denotate.showLibraryRewrites: false` hide
  only diagnostics for rewritten rules owned by included libraries. Use rule
  ownership, not primary location or namespace; retain unknown ownership. Keep
  home-program warnings, other diagnostics, full status inventories and exit codes.
  Report the hidden finding count so a filtered view does not imply a clean check.
- **Several emptiness examples belong to one finding.** Independent invalid tuples
  should be visible together, without changing the obligation/verification identity
  when an author fixes one. By default retain up to three confirmed tuples in semantic-key
  order, each with its own world, replay scope and bounded attribution. Count
  distinct tuples across worlds, exactly when checking completes and as a lower
  bound otherwise. Keep the semantic scan order and its existing work charges;
  sample retention does not spend the semantic allowance. Attribute each retained
  tuple after checking with a fresh allowance, then union its locations and label
  them with the tuple. Per-tuple identities are deferred until suppressions, waivers
  or another consumer needs to track individual errors; introducing them now would
  add identity and publication machinery without a consumer.
- **Emptiness sampling is an invocation-level reporting choice.** Debugging a
  generated library sometimes requires seeing every invalid tuple: an omitted
  example must not be mistaken for an impossible one. `check-den --empty-examples
  N|all` and `PreparedCheck::with_emptiness_examples` control retention, with the
  editor's default unchanged. Keep this outside the semantic request and cache
  inputs; sessions already recompute emptiness evidence. Scan and deterministic
  charges stay unchanged; retain all by appending during the scan and sorting once
  afterwards. Additional worlds and attribution consume memory and time. `all`
  means all confirmed tuples, not all worlds or derivations, and a count remains a
  lower bound when checking is incomplete. No per-tuple identity is needed.
- **Obligation world notes use structural input cones.** Filtering to retained proof
  leaves hides inputs behind negative derived premises: `violation() :- order(),
  !approved(); approved() :- signed();` still depends on `signed()`. The checker
  collects each retained tuple's ground dependency-cone inputs, including alternative
  producers, after semantic checking under a separate bounded allowance. Uniqueness
  uses the union for its conflicting tuples; coverage uses all candidates of the
  missing group, since there is no present violating tuple. Session
  projection uses semantic keys; presentation only restricts the observation to that
  supplied scope. Empty cones omit the note; unavailable cones explicitly fall back
  to the full world. The complete replay witness remains in structured evidence.
- **Coverage failures point to the missing group's authored constants.** A missing
  tuple has no derivation to blame, but its grouping constants are already in the
  checked evidence. Their locatable current declarations in the program's own files
  provide useful primary locations without new syntax or checker work; the obligation
  becomes related. Union retained examples and merge notes at shared locations.
  A group with no qualifying declaration keeps obligation placement, including
  library fallback: neither library-only constants nor upstream origins should
  displace it. Multiple diagnostics still represent one coverage finding per
  obligation and verification. This is placement, not a change to group eligibility
  or an explanation of why no tuple was derived.
- **Correctness and usability before performance.** Performance policies are
  provisional until re-scored on real programs ([checker policies](checker-policies.md)).
- **Budgets, receipts, timings and witness choices are not goldens.** They change
  whenever a provisional policy changes. Tests compare outcomes, identities,
  diagnostics and cold/warm equality.

- **Contextual condition notices are selected advisory queries.** `notice n:
  varies(condition, within: scope)` references zero-arity relations and is selected
  separately from obligations. A reachable parent with only a false condition gives
  Warning; one with only a true condition gives Information. Both reachable sides
  require replayed witnesses. An unreachable parent suppresses child noise, and
  unsupported or incomplete meaning stays unknown, with one Information diagnostic
  at the notice declaration. This distinguishes unanalysed conditions from quiet,
  varying ones without changing verdicts or exit codes. The checker retains keyed
  blockers and cycle rules or the phase/resource cause; presentation does not infer
  dependencies again. Inconsistent assumptions keep only the existing context Error
  and never produce notices by vacuity. The author supplies the complete enclosing scope;
  conclusions and siblings are not implicit assumptions. This keeps contextual
  authoring advice out of business-rule verdicts and avoids DSL-specific metadata
  interpretation in the checker. Each notice gets an independent bounded query after
  ordinary checking; exhaustion cannot change obligation results. Results use stable
  notice/verification keys. The current implementation recomputes notice queries in
  warm sessions; no cached result may capture stale source locations. Full worlds
  stay in evidence, declaration origins support source-use placement, and no automatic
  rewrites or formula interning are implied.

## The `.den` format

- **`.den` is both an authoring and an export format**, MLIR-style: plain files with
  embedded `loc(...)` origins that reload into the same program.
- **C#-style namespaces, independent of files.** Nested, reopenable, spanning files;
  `use` is visibility only. Qualified paths are absolute; inner names do not shadow
  outer ones (ambiguity is an error). Relaxing shadowing later would be compatible;
  relative paths would not, so they were rejected.
- **No `order N`.** Cross-file rule interleaving has no meaning and is not transported.
- **Identity is independent of files and positions**, so moving, reformatting or
  splitting files does not change cached results or finding identities.
- **Origins identify sources by content** (URI, view, SHA-256), so a changed source is
  detected rather than navigated to the wrong place.

## Programs and roots

- **`den.root` JSON manifests define programs.** Kept as JSON rather than `.den` syntax
  to keep membership separate from program text.
- **No implicit roots.** A workspace-folder root would exist only in the editor, so the
  editor and `check-den` would check different programs. A file outside every
  `den.root` is a standalone program instead, with a quick fix to create a root.
- **Every program is checked; there is no "active root" selection.** Because scanning
  stops at nested roots, each file already has exactly one owning root, its home
  program. A selection could only choose which consumer's results a shared library
  file displays, making its diagnostics depend on hidden per-document state that every
  switch would withdraw and republish. Instead each consumer's results appear on its
  own files, and the library file shows the library checked alone. This replaced an
  earlier design with an explicitly selected active root per document.
- **Included verifications run in every consumer; consumers only add.** A library's
  verification states a contract that each consumer must meet with its own facts, so
  it runs in every program that includes it and cannot be overridden or weakened by
  a consumer, which may only add verifications of its own.
- **Unchecked obligations are noticed, including in libraries.** Moving from implicit
  to explicit selection creates a new silent failure: an obligation nothing checks.
  Each program reports every obligation in its closure that no verification selects,
  at the declaration (through the labeled fallback for library files), as information
  rather than as a finding.
- **A finding belongs to the program whose check produced it.** When a consumer's
  finding involves none of its own files, it is published on the library location,
  labeled with the consumer, rather than lost; it is not deduplicated, because each
  consumer checks the library under its own facts and assumptions. Likewise a consumer
  declaration that makes a library name ambiguous is reported on the consumer, since
  the library checked alone has no such failure.

## The editor

- **Warm sessions survive temporary breakage.** A program with a syntax error is
  blocked but keeps its checker session, so typing does not cost a cold check; only
  removing the root releases it.
- **Rename is validated by re-resolving, not by a reference list.** A dry run over
  every affected program catches capture, new ambiguity and structural changes that a
  list of references cannot.

## CNF size experiments preserve the original rule program

Whole-program completion size can be measured independently of admission and BDD
checking. The size experiment folds fixed facts, encodes the residual program and
declared input cardinality, and returns no semantic verdict. Selected assumptions
and checking queries are outside this increment.

Optional variable elimination operates on CNF only, with reconstruction information;
the original ground rules remain available for stable-model validation. Inlining
across recursive negation in Datalog would change meaning. Inputs and recursive
atoms stay protected in the initial experiment. Completion models alone are not
stable-model witnesses, and smaller CNF does not establish lower total memory:
reconstruction storage is reported separately.


## Pre-encoding simplification starts with U-only acyclic definitions

The size experiment can share identical acyclic derived definitions, fold constants
under declared input cardinality U, and remove dead bodies, implied premises and
syntactically subsumed producers. Inputs remain distinct. Each local proof uses the
current transformed snapshot; bounded cones leave external atoms free and include
whole input groups or conservatively omit their constraints. Selected assumptions
are not used. The original ground graph and sequential rewrite mappings stay intact
through encoding, independently of CNF variable elimination.

Even a correct implication in the original least model does not justify a recursive
removal: in `p :- seed; p :- q; q :- p`, removing `p :- seed` because `seed` implies
`q` loses the only finite support. This first increment therefore skips recursive
heads, including for syntactic subsumption. Recursive rewrites need independent
support or a before/after least-fixpoint certificate. Exhaustive tiny stable-model
tests cover composition, no-meaning and multiple-meaning cases. These passes remain
measurement-only until a later increment adopts them for checking.

## Stable queries keep world selection separate from program meaning

The experimental query foundation encodes original residual rules, U and selected
assumptions without admission or global BDD W. Fixed preparation and assumption-cone
validation retain their existing meaning; measurement-only elimination is not yet
used for queries. A candidate must equal its reduct's least model before it is
returned. Loop refinements reject unfounded interpretations, not their entire input
worlds.

Program refinements are gated by the program-model selector. For example, after a
query for `p :- flag, !p; p :- p` rules out a model with `flag`, assumption-only world
selection must still return that permitted world. Otherwise a future existence check
could silently hide a no-meaning world. The two modes share inputs but keep their
own derived definitions. Exact memoized queries include their mode and all pins and
excluded cubes, and belong to one immutable verification. No projected-model reuse
or cross-session cache is introduced. A query's `NoModel` answer alone does not prove
whole-program totality, uniqueness or an obligation.

## SAT property results do not substitute for existence or uniqueness

The experimental whole-verification check records context consistency, existence,
uniqueness and properties independently. `p :- flag, !p` has no meaning when `flag`
holds; a violation query cannot see that world through full-program equations.
Conversely `a :- !b; b :- !a` has two meanings, even though `a, b` never hold together.
Neither program is proved merely because a particular violation query is UNSAT.
Empty declared U and inconsistent selected assumptions are separate context states;
resource exhaustion is inconclusive, never unsupported.

Original ground stratification is sufficient for unique meaning in every world.
Otherwise existence selects worlds independently of program equations and uses the
probe's sufficient stable-model cover. Uniqueness asks for two interpretations sharing
inputs but differing in derived truth, and validates both against their reducts.
The additional encoding is lazy and selector-gated. Its refinements are valid only
for their respective interpretation; they must not exclude no-meaning input worlds
or contaminate later primitive queries.

An emptiness failure counts distinct violating tuples across stable models, not
worlds. Query-local exclusions remove already counted tuples, and every retained
tuple keeps its own model for attribution. Known failures survive later exhaustion;
optional attribution has its own allowance per example. Finite positive support and
negative truth in that model supply the existing presentation contract. Meaning is
still reported separately: unlike ordinary BDD evidence that may certify just a
cone, these witnesses have whole-program scope. Comparisons between engines must
use matching scopes. This API is experimental; ordinary checking remains on BDDs.

## Meaning can be skipped explicitly without changing property semantics

The SAT CLI supports `--sat-meaning full|uniqueness|none`, defaulting to full.
A skipped phase is not analysed, not proved and not resource-exhausted. The aggregate
remains incomplete (exit 2), including when a property or context failure is already
confirmed; those findings stay visible. Even stratification does not silently mark
a deliberately skipped phase as checked. Fixed structural results keep their scope.
This lets a corpus run inspect properties without paying for totality, while keeping
the difference explicit: properties still use stable models, not arbitrary completion
models. In particular, `p :- p` cannot invent a present `p`.

Existence searches now own a selector for their changing exclusion set. Each cube
is appended once behind that selector; repeated ordinary queries must not re-emit
all preceding cubes. Enumeration answers bypass the ordinary immutable-query cache,
so advancing the exclusions cannot reuse an old answer or overwrite an unfiltered
world answer. World and program query modes, uniqueness and property selectors stay
independent. A new check gets a new enumeration selector. Existing partial-append
failure rules apply: the engine must be rebuilt after incomplete emission.

Counters distinguish the sum of distinct cube widths from actual exclusion-literal
emission, with selector literals separate. A complete append-only run emits exactly
one payload occurrence per cube literal. This is an encoding-size property, not a
witness, timing or iteration-count golden. The aggregate retains whole-program
support; scoped measurements below report each cone separately.

## SAT existence cubes preserve finite support, and components have isolated searches

A certified cube preserves the derived interpretation of one reduct-validated model.
For each true derived atom, retain one producer discovered by the reduct worklist;
its positive premises were established earlier. Pin the free input premises of these
producers. For each false derived atom, keep one false premise in every producer,
preferring a non-input or an already pinned input. Negative derived premises are
protected by these false-atom conditions, not by requiring an acyclic proof through
both polarities. In particular, `p :- p` cannot replace the input that first derived p.

For any input world matching the cube, keep the same derived interpretation. False
heads still have no satisfied producer; true heads retain finite positive derivations
in that interpretation's reduct. Thus it is a model, and every true atom is in the
reduct's least model: no extra or missing derived truth is possible. Input truth may
vary outside the cube. U and selected restrictions W are enforced separately by world
selection, never added to the certificate. An unfinished certificate is not an exclusion.
The implementation repeats the linear reduct walk to obtain finite producers; it
neither shrinks with unsat cores nor changes the diagnostic probe's older cover.

Existence visits original negative components in provider-first order. Each search
encodes just that component and its transitive upstream, shares input variables with
W, and owns its completion/refinement gate and enumeration selector. Positive or
stratified components extend a fixed upstream interpretation uniquely. A negative
component is eligible only when its upstream is uniquely determined in every permitted
world. Local existence plus a separate two-model query establishes that condition for
its readers. W's own reduct is validated in scoped queries, including eligibility.

Ambiguous upstream triggers a whole-program existence fallback with the remaining
budget. Local ambiguity is not a global finding: downstream equations can eliminate
an alternative (`a :- !b; b :- !a; c :- a, !c`), and individually satisfiable downstream
cones can be incompatible (add `d :- b, !d`). Global uniqueness requires two full
program models, obtained as described below. Coverage from one component never excludes a world from another.
One aggregate work/deadline/world allowance covers eligibility, certificates, all
component searches and fallback; per-query caps and cumulative engine CNF caps remain.
No partial result changes a verdict or erases earlier property findings.

## Global SAT uniqueness reuses local proofs and scopes possible differences

Completed existence/uniqueness proofs for negative cones are passed directly to
uniqueness within one check; statistics and cached reports are not proof inputs.
If every negative cone is proved existent and unique in every permitted world,
provider-first composition proves global uniqueness: positive components have a
unique least extension given their upstream. No further pair query is needed.

Otherwise take the downstream closure X of negative components without a completed
local proof, then include X's upstream dependencies for encoding. This deliberately
includes unclassified components when existence was skipped, exhausted or stopped
after a failure. Outside X, every negative ancestor is certified, so two whole-program
stable models for the same permitted world agree there. By the splitting-set property,
their restrictions to the dependency-closed query scope are stable models too. Any
global difference must therefore appear in this scope. No scoped pair proves global
at-most-one, without claiming existence.

A scoped pair alone is not reported as global ambiguity. Pin its complete input
observation and each scoped interpretation in separate full-program queries. Both
extensions must pass the existing reduct validation, producing the same whole-program
witness contract as before. If either extension is absent or inconclusive, use the
whole-program pair query with the remaining uniqueness allowance. Cancellation and
partial-append poisoning keep their existing behavior. Correct, complete local proofs
normally ensure extension; the validation boundary remains defensive and is tested
with a pair from a deliberately smaller scope that omits an inconsistent component.

The uniqueness phase shares one work/deadline allowance across scope construction,
the scoped pair, extension queries and fallback. Each query retains the existing
solver caps, and emitted CNF still accumulates across the engine. No fresh phase
allowance is granted on fallback. These are SAT CLI optimizations; BDD admission,
obligation semantics and editor finding identities are unchanged.

## A larger local cone need not prove more under bounded resources

Local BDD proof cones replace unexpanded definitions with free cut points. Enlarging
a cone can substitute a costly definition for a cheap independent variable, even
when the target implication did not need that definition. Thus larger node/work caps
can still lose a proof through resource exhaustion. Sequential simplification can
also change the later candidate set. The measurement tool offers a paired proof on
an unchanged snapshot to distinguish the first effect. Existing local limits are
unchanged; this evidence is not a reason to tune them without a workload benefit.


## An explicit SAT CLI mode for corpus validation

Real-program BDD exhaustion motivated the separate original-rule stable-query engine.
`check-den --engine sat` now makes that engine available for validation runs; BDD
remains the default and editor engine. The mode checks emptiness and uniqueness,
plus every input-independent obligation already decided by fixed preparation.
Symbolic coverage/exactly-one and notices are explicitly not analysed; there is no
silent fallback to BDD or assumption-based admission. This does not reinstate the
retired SAT backend or make it a standing feature-parity requirement.

A fixed structural error remains a failure even if an unrelated cycle has no stable
meaning. Its evidence is a fixed cone under a permitted input observation, not a
fabricated whole-program interpretation. Symbolic counterexamples are still checked
against the whole original program. Existence and uniqueness remain separate, and
incomplete work retains earlier failures. Shared property presentation preserves
wording, finding identities, ownership-frontier placement and library fallback.

Backend identity is explicit in CLI output. BDD-only options are rejected in SAT
mode. Sessions and editors are not switched; their cache/protocol integration is a
later increment. The ordinary exit-code precedence and advisory treatment of notices
stay unchanged. Private-corpus comparisons remain reviewer follow-up, not a claimed
performance result of the in-repo tests.


## Expression proofs separate availability from truth and meaning

The experimental stable oracle accepts a path context C and available values K.
A value in K is known at runtime; it need not be true. For `x :- a, !b`, both a
and b being available permits the expression `a && !b`. Merely a being available
does not: two stable interpretations can agree on a and disagree on x. The driver
owns readiness; the oracle returns expressions over K without imposing a schedule
or additional IR ordering declarations.

Feasibility, constants and equivalences are relative to full-program stable models
under the selected verification and C. An empty model set is reported as infeasible,
never as a vacuous constant/equivalence proof. This is different from an empty set of
permitted inputs: `p :- flag, !p` has no full-program model for `flag = true` although
that input is permitted. Likewise an expression can be valid in a program with
multiple meanings. Existence and uniqueness remain independent checks for the
caller; successful expression extraction does not discharge them.

Supplied equivalences use SAT mismatch queries with reduct-confirmed counterexamples.
Synthesis checks constants and then branches on the declared available values,
sharing identical Boolean DAG nodes. Every feasible leaf has a proven constant;
empty branches are don't-cares inside C. A pair of stable interpretations agreeing
on all of K but differing on x proves K insufficient. A search cutoff does not.
The initial implementation is bounded and deterministic for a fixed value order,
with no recursive call stack or global BDD. It reuses exact verification-local
queries rather than introducing unsat-core or cross-context proof reuse. More
advanced synthesis and memoization need measured workloads, not new defaults here.

## Execution plans separate meaning, availability and scheduling

The first plain Boolean driver lives in `denotate-plan`, above the checker's stable
oracle. A plan names its verification and explicit output atoms. Construction first
required a nonempty permitted context and whole-program existence and uniqueness.
The output-cone decision below narrows that scope while retaining both meaning
requirements; expression proofs alone cannot justify a world without a stable
model in the claimed scope. Obligation success is not required.

Entry inputs are available values, not true facts. Straight-line rules read already
available values; positive relational cycles use a least-fixpoint kernel; bounded
expression extraction can replace a cyclic dependency with an input expression.
This can remove the need for a scheduling branch altogether. Branches should solve
remaining ordering problems, not be mandatory merely because authored rules cycle.
A positive self-support cycle has its least model, often false, and is not itself an
execution impossibility.

The plan records value dependencies, leaving order among ready nodes to a separate
policy. Output priority affects order only. Semantic keys identify values and source
rules, while source spans and embedded origins are export metadata. An unrelated
insertion with stable frontend keys should not renumber the plan. Keys alone are not
cache identities: a changed program/domain/verification needs fresh construction.

The initial interpreter explicitly requires independently validated permitted
inputs (`execute_permitted`). It is a reference API, not input admission or a
production runner. Missing values are errors. Tasks, produced inputs, contract
validation and run-and-log remain future increments.
Unknown or exhausted construction yields no partial executable plan.


## Execution-plan splits preserve availability without leaking path facts

The driver first tries positive kernels and bounded expressions, with support
restricted to the target's transitive producer cone. An unrelated available value
must not become an artificial execution dependency. Removing a relevant support
value still requires an oracle proof under the selected verification and current
path; availability alone never implies truth. Greedy reduction is bounded, and an
unknown reduction retains the previous proven expression.

Remaining cyclic work can split on an already available guard. Both paths are
validated against the original program and selected assumptions, then their ground
components are recomputed after specialization. Existence/uniqueness within the
prepared scope is established first, so a conclusive absence of models makes an arm infeasible;
unknown never does. With only one feasible arm, its pin is implied by the parent
context and its work can be inlined.

With two arms, both supply the chosen component's result bindings. A join shares
availability, not truth: true on one arm and false on the other is valid. Only these
bindings escape child scope, and the shared continuation is planned under the
parent context. This preserves soundness when child-specific rules or equivalences
would be wrong outside their branch. The current implementation uses structured
sibling joins and the first ranked split, with no arbitrary state merging or
backtracking. Failure is a bounded construction result, not an impossibility proof.

The plan export introduced nested regions in version 2; semantic node IDs are local to
those regions. The `.den` adapter renders its constant keys as qualified names,
while the generic driver keeps frontend keys opaque. The partition's later use for
meaning and checking needs a separate proof. The output-cone prerequisite below
is independent of that future partition sharing; checking behavior is unchanged.


## Independent ground-atom propagation precedes SAT meaning and assumption evaluation

Relation-level fixed folding misses a constant tuple inside an input-dependent
relation. A separate residual view therefore propagates true from any independently
satisfied producer and false when all producers are independently dead (or absent).
Each value has a finite reason rooted in fixed truth or prior settlements. No
selected assumption, cardinality correlation or unknown value justifies a fold.
Structural blocking does not prevent such a proof, and does not establish one.
New unfounded-set detection is deferred.

Substitution preserves stable models in both directions, world by world: every
propagated value follows in the original reduct; removing dead producers and
substituting these already-supported constants preserves its least model. Settled
true heads retain one unconditional producer in the view, false heads retain no
producer, and all atom indices remain. Original rules and reasons are retained for
finite evidence and query/output reconstruction. The view is shared by SAT meaning,
encoding, planning and assumption/W evaluation. Ordinary BDD admission and its
rewrite warnings keep the original graph. A newly valid assumption cone is an
intended improvement.

The view depends on input-dependent producers too and is recomputed on full residual
edits, even when the relation-level fixed fold is reused. Its separately bounded
receipt is a dependency of validation/encoding preparation. Exhaustion is explicit;
cancellation and deadlines install no reusable partial view.

SAT checking also exposes advisory subsumed-producer notices, one per source rule.
A settlement proof must not use any instance of the reported source rule. This guards against
circular simplifications; partial instance coverage is stated explicitly. Notice
work and presentation are separately bounded, and neither changes semantic status.
The user selected SAT-first publication; BDD/editor integration remains separate.


### Syntactic subsumption and SAT component reporting (2026-11-19)

After independent propagation, a same-head producer with signed body B1 is removed
when a retained producer has body B2 contained in B1. This does not need head
independence: for any candidate interpretation, if the B1 rule survives the reduct,
the B2 rule survives too and has a subset of its positive premises. The extra rule
cannot change the reduct's least model. Thus stable models are preserved in both
directions, including recursive heads. Shorter bodies are considered first; equal
bodies keep a semantic-key-ordered survivor. A supporting survivor is never removed
later in this pass. Source notices identify original rules and partial instance
coverage; no source edit is offered. SAT-proved implication remains separate work.

SAT's negative-component inventory observes the resulting view before meaning
search, even when that search is disabled. Signed cycle edges cite original rules.
The representative cycle uses a deterministically chosen negative edge and a
shortest return path; it is not claimed to be the globally shortest cycle.
Reporting and optional dumps have independent bounds. Truncation and IO failures
are diagnostic limitations, not inconclusive checking results.

## Obligation-cone SAT checking is a distinct scoped claim

`--sat-meaning cone` checks existence in every permitted world and the selected
obligations over the upstream-closed union of their original grounded dependencies.
Scope is chosen before independent producer simplification; fixed evidence belongs
to it. Splitting-set restriction maps every whole-program stable model to a cone
model, but not conversely: downstream rules can eliminate cone models. Therefore
both meaning and obligations must use isolated cone equations. Filtering a
whole-program meaning report alone would miss violations. W retains all selected
assumptions and input restrictions, with a separate encoding sharing only inputs.

Universal obligations (`empty`, `at_most_one`) do not require a unique cone model.
Cone-mode success requires consistent W, existence and every selected obligation
proved; it does not require global or cone uniqueness. Human and JSON output state
the scope, size and unanalysed outside. Other modes and exit-code precedence are
unchanged. API callers can request uniqueness on an explicitly scoped engine;
there is no additional CLI switch yet. Empty obligation selections still check W.

Each engine owns one immutable scope. Models leave out-of-scope derived atoms
unreported and queries/oracles reject them; program clauses, refinements and caches
cannot cross scopes. The existing cone walker and meaning search are shared with an
explicit-root preparation API for future output-scoped planning. The planner's
whole-program meaning prerequisite was retained in that increment; the output-cone
plan decision below supersedes it. Full grounding, atom slots
and evidence remain retained; this increment makes no preparation-memory claim.

## Verification-local SAT pins and exactly-one meaning splits

An input literal can seed propagation only after the independent world encoding
proves it. One W model establishes consistency and supplies a candidate polarity;
UNSAT for its opposite proves the literal in every permitted world. Program-model
queries are unsuitable: a no-meaning world could disappear and manufacture a false
pin. Unknown queries establish nothing. W and assumption validation are never folded
using the consequences they are being used to justify.

Given these input facts, ordinary propagation preserves stable models in W. A true
producer supplies finite support; every producer of a folded-false atom has a false
premise. Values, components, completion and planning use this verification-local
view, while witnesses reconstruct original derivations. Conditional propagation does
not turn its removed producers into assumption-independent subsumption notices.

An exactly-one input group partitions W by choosing one member true and every other
member false. Ranking is structural propagation only, ordered by worst remaining
negative atom count and then the other arms, with semantic ties. Actual branch
meaning uses isolated encodings of W plus the pins. W-only UNSAT can skip an empty
arm; unknown cannot. Existence and uniqueness are combined separately, preserving
known failures across unknown siblings. Neither a partition nor proving an obligation
changes the parent program's input contract or property queries.

The first increment is automatic, one level, input groups only, with bounded ranking
and branch counts and a shared deadline. Branch phase allowances remain separate;
this multiplication is explicit in the checker policies. A CLI relation hint permits
experiments without adding language syntax. Derived families, nested partitions and
input-correlation rewrite notices remain separate work. The generic checker service
is used by the planner's meaning prerequisite; executable plan scheduling retains its
own availability-aware partition, because truth and availability are different.


## Plans require unique meaning of their output cone

A plan computes explicit outputs, so its meaning prerequisite is existence and
uniqueness of the original grounded upstream union of those atoms, in every world
permitted by the full input contract and selected assumptions. Use the existing
checker `PreparationScope::Roots`; no separate planning resolver or meaning engine.
An unrelated `p :- !p` does not stop an output plan. Conversely, downstream rules
cannot eliminate a cone alternative and make an ambiguous output appear unique.
For `r :- x; c :- r, !c`, planning r yields x, including the world x=true where the
whole program has no model. This is a scoped guarantee, not whole-program success.

Scope follows original dependencies, including fixed evidence and producers later
removed by propagation/subsumption. Arm feasibility, extraction and support removal
all use that same scoped engine. W keeps all selected restrictions, including those
whose relations lie outside the outputs' cone. Interpretation still requires an
independently validated permitted input snapshot; no execution permission is added.

The planner waits until build supplies the outputs before grounding/encoding.
Repeated builds with the same semantic atom set reuse one immutable engine; changing
roots discards it and its caches before fallible preparation. Priority changes do
not change scope. Full grounding and evidence remain, and no memory saving is claimed.
Plan JSON version 3 states the narrower guarantee, cone sizes, required meaning
phases and the unanalysed outside. Failed builds carry scope metadata too; unknown
sizes after failed preparation are null, not an empty cone. No partial plan is
published on failure, and CLI success/error exit codes are unchanged.


## Produced inputs are scheduled by explicit task descriptors

The first task increment uses the Rust planning API, without new IR or `.den`
declarations. A lowerer supplies stable task keys, applicability, arguments, result
input atoms and source rule keys. The checker still sees a plain relational model;
produced inputs are inputs to its meaning, not facts available to execution at entry.
Task results require a call even if W pins their truth. They cannot be replaced by
an interpreter entry read, a constant computation or a positive fixpoint kernel.

Scope must also reach task applicability and arguments, transitively. The checker's
`RootsWithDependencies` follows caller-supplied edges together with original ground
dependencies, before simplifying scope. This changes scope selection only. All W
restrictions remain. A changed task descriptor gets a fresh scoped engine.

A task publishes its whole result bundle at once. False applicability skips the
callback and publishes false for each result; known-inactive paths do not wait for
arguments. The completed observation must satisfy W: this reference API does not
validate function contracts at runtime or implement execution permission policies.
This convention does not make an unexecuted active task's result absent. A bounded
failure to schedule is unresolved, not a proof that no schedule exists.

Plain sibling joins carry Boolean bindings. Losing an arm's task state there could
call a multi-result task twice. Until producer-state joins are designed, task splits
keep the region's remaining requested work in each arm. This may duplicate plan
structure but ensures calls are one-shot along a path. Pure callbacks and explicit
value dependencies make all ready-node ordering policies agree on results.

JSON v4 distinguishes entry and produced inputs and exports call operations. The
reference interpreter accepts only declared callback result keys, rejects missing
results and rejects produced inputs supplied at entry. Slots, writer safety proofs,
classification rejection, trace-before-use and task syntax remain later increments.

## Completion v8 schedules one whole-program dataflow

One verification selects the input assumptions and optional hypothesis H. On
each path, the planner settles every derived fact unless rejection is proved.
A rule reads free inputs as values and records its derived prerequisites.
Branches test settled derived facts. Arms may rejoin and share the remaining
steps.

A designated fact may be settled under H when H is possible on the path and
all H interpretations agree on its value. For every permitted assignment
reaching that path, an interpretation with H unconstrained must also allow
the branch outcomes and all designated choices together. On a complete
accepted run, or any run without H, the computed values must satisfy the
whole program. The reference interpreter executes fact steps. The embedding
owns any code attached to them.

The next three decisions record the completion interfaces superseded by v8.

## Completion tasks run according to applicability (historical)

On an accepted message, every declared task whose guard holds runs
exactly once, including tasks whose results have no readers. Calling the task
is observable in its own right. Its results remain optional as requested
outputs of the plan.

Tasks have no intrinsic phase. On each execution path the planner schedules
the calls needed to decide acceptance first, including their transitive
prerequisites. Such a call can run on a message that subsequently rejects
and must see its actual guard and arguments there. All other applicable calls
run after acceptance. Rejection ends the path. A wait orders two calls;
each task's own applicability determines whether its callback runs.

The completion planner uses the following placement rules.

- **Before acceptance:** the classification region calls only the tasks the
  decision needs on the path. These are the results that classification targets
  read through atoms that cannot be settled without them; another undecided
  premise in front of a result makes the path split on it first.
- **After acceptance:** each task not yet resolved on the path is a target. It
  resolves by a call or by a skip the path establishes.
- **Undecidable applicability:** a task whose applicability the path cannot
  decide is a plan problem.
- **Unchanged:** plans without tasks.

## Completion plans record the facts leading to an output (historical)

A requested output is the endpoint of a completion plan. The plan records the
named ground facts leading to it: every derived fact of the output's cone that
an accepted path settles has a node there, including an authored fact or one
whose value is known when planning, and runs after the facts its live rules
read, before acceptance as after it. The facts the acceptance decision reads are
recorded whatever the request: a guard whose call supplies an answer the
decision reads keeps its place and its order.
A code generator locates facts by semantic key and decides which carry
instructions, such as a synchronous call where a readiness fact is true.
Readiness is ordinary library rules; the program carries no descriptor,
reserved name or second description of the order, and renaming the library
changes nothing.

A fact's value and its resolution are separate: a constant the checker proves
gives the value, the node resolves the fact. The waits come from the ground
rules, not from the simplified expressions, and fall only with a rule that is
dead on every message of the path. A reader whose definition folds to a
constant would otherwise run before the writer it waits for. Where waits form a
cycle that open values decide, the path splits on an input below them, again in
each arm until the order is fixed. The waits are never dropped; without an input
or room to split, the path is unresolved. Only members that wait on each other
on every message of the path are settled together, unordered within; checking
can prove a unique meaning where no order between them exists.

Such a split is a join, the stable planner's contract: when each feasible arm
can finish the cycle in its own order and supply the same named facts, the rest
of the path is one shared continuation, whatever values the arms give. A guarded
loop whose arms order its facts oppositely becomes a join rather than a local
split, and independent loops become one join each instead of a fork that copies
every later loop into both arms (2^n - 1 splits for n loops). The continuation
runs on the unpinned path and may split on the same input again. The path still
forks where an arm cannot finish the cycle, later work needs separate proofs,
or only one feasible arm records a fact. In the last case a shared
continuation could execute code attached to the same fact twice.
Only a proof that an arm is infeasible drops it.

Recording does not change meaning or the values returned. It does not yet say
which inputs code supplies: an input is read where a node reads it, and the
lowering reads a callback result only together with its fact. The facts
classification needs before a message rejects follow the existing task
contract and are later work.

## Completion plans separate runtime rejection from accepted-value proofs (historical)

Completion planning has its own driver and v5 export; the stable driver keeps its
meaning and v4 contract. Message inputs are entry-available. An accepted-value proof
under H cannot replace an input or decide runtime acceptance: `h :- raw` must still
reject the actual raw=false message. Mixed straight-line classification therefore
computes its equations without H substitutions, then uses an explicit accept/reject
barrier. A context already certified accept-only or reject-only can use that terminal
directly. Only accepted processing may use H-conditional constant proofs.

Before emitting processing, check existence on every accepted observation in the
union of requested live output cones and C(H), and uniqueness of the requested
atoms. A conditional constant proof by itself can hide missing interpretations;
checking each output cone separately can also miss incompatible helper assignments
in their union. Helpers need not be unique and outside processing contradictions
cannot choose classification or block unrelated outputs. Explicitly requested input
outputs require their providers even if the verification otherwise ignores them.

The reference interpreter has no runtime solver. Its control barrier prevents a
ready-node scheduler from running processing before acceptance or after rejection.
No least-model kernel is valid for completion self-support: `p :- p; h :- p` instead
uses a checked p=true value. The first construction slice is straight-line; unresolved
mixed cycles await splits and joins, and task descriptors remain a later integration.
Checking results are never gated by planning success.


## Share immutable completion setup within a preparation

Corpus feedback showed identical whole-program domain work charged for every static
provider and substantial preparation work outside the grounding records. Each
provider's temporary query engine also rebuilt the original advisory dependencies,
including a second domain-validation pass. Neither value depends on that provider's
scope, W, H or its chosen interpretation.

Completion now validates domains once and shares the normalized result across its
grounding attempts. Provider and runtime engines also share one immutable original
advisory dependency index. Query equations, eligibility and live scopes remain
provider-specific. These common values are local to one preparation and rebuilt on
edits; no cache key or semantic contract changes. Limits are unchanged. Overall
preparation accounting includes common setup and provider queries so grounding-only
measurements cannot hide their cost; the diagnostic LFP has its own budget.


## SAT CLI exploration is time-boxed; diagnostics are separate work

Repeated private-corpus runs exhausted successive counters without reaching the
next bottleneck. The SAT CLI now uses a shared cooperative deadline, with larger
explicit runaway guards; new queries cannot restart that deadline. Library, BDD
and editor defaults remain unchanged. This is a provisional CLI policy, not a new
semantic guarantee or a claim that every program completes in two minutes.

A runtime sample also showed cost in ordered join lookups, per-charge string-map
accounting and an LFP comparison enabled implicitly by verbose/JSON output. Concrete
joins now use hash indexes and current-binding selectivity. Phase counters use
interned integer slots, and errors at hot checked-arithmetic/ground-variable sites
are constructed lazily. The diagnostic LFP requires its own opt-in flag. Ordinary
size output retains stage work/time and costly-rule records, so requesting an
explanation does not automatically run another fixpoint. The GFP, live scopes,
completion equations and anchored-first scheduling are unchanged.


## Completion descent propagates lost support, not least-model growth

Completion's possibility tables descend from the full finite domains. Use a
removed tuple to find heads that may have lost support, then recheck those heads
against every producer. Removing a head immediately on loss of one derivation
would be unsound: another producer, including an unseeded cycle, may still support
it. Delta joins therefore read the old tables, so simultaneous removal of two
premises cannot hide an affected binding. Negative premises are ignored by this
positive-support calculation, as before.

A concrete representation of an unchanged full table is not a semantic update.
It can help anchor work already pending, but need not reschedule readers that have
finished. Likewise, an anchored join stays anchored as tables shrink. Both facts
avoid repeated scans caused by thousands of per-site zero-arity conditions.
All state is preparation-local; eligibility, domain and rule edits rebuild it.
The full-product oracle checks live instances as well as existing model tests.

## Completion existence composes total components; local failures are not verdicts

A positive component has a completion model for each assignment of its providers.
For negative components, prove the same property over independent provider atoms.
If every component is total, models compose in dependency order. If a component is
not total, retain it and its upstream cone for the ordinary permitted-world search.
A failing local provider assignment might be unreachable, or an upstream helper
might have another extendible value: neither is a no-meaning counterexample.
Processing retains classification and H; classification existence does not assume H.

Model cubes can be lifted by holding the derived interpretation fixed and asking
whether an original equation can fail after removing a pin. Only unsatisfiability
permits removal. All returned models still undergo independent equation validation;
precomputed validation indexes avoid checking unrelated producer-less false slots
on every round. Component proofs, lifting and fallback share existing search limits.
The shared CLI deadline is divided among remaining required questions; unused time
passes forward. This changes which partial answers fit, not conclusive meaning.

## Completion diagnostic models are bounded views of checked interpretations

Full interpretations repeated at every finding made diagnostic output larger than
the program and consumed substantial memory after checking. Default presentation
now projects to the relevant cone or declared decisions and retains at most 64
atoms per model, with explicit omitted counts. A verification-local model table is
shared by findings and summary; its references are not finding identities. Omitted
display atoms are unknown to the reader, never implicitly false. Validation always
uses the original full interpretation. `--completion-full-models` explicitly opts
into full scoped interpretations; `--verbose` alone does not. The bound is a display
policy, not a semantic or cache input.

## Completion eligibility and property queries reuse work within one search

Processing candidates are checked for classification eligibility before validating
or retaining their complete interpretations. An ineligible observation contributes
only its independently validated classification pair. If eligibility succeeds,
re-solve the candidate under that same observation before validating its evidence;
never pin arbitrary classification helpers or reuse the eligibility solver's model
as a processing witness.

An ambiguity cube preserves both classification interpretations and H. Lifting
tries groups of input pins, splitting a group after a failed deletion. Only UNSAT
of the original-equation violation query permits deletion, under the same W and
path context. Both lifted cubes are intersected. This uses the existing 64-attempt
allowance per model and can remove more than 64 pins without increasing it.

Successive models of an immutable cone are independently validated incrementally:
validate the first fully, then read changed variable values, update truth of their
original rules, and check affected heads and input restrictions. Reader indexes,
producer counts and prior assignments are local to that encoding; no state crosses
an edit, verification or query scope. This is not trusting the encoded equations
or applying stable-model semantics to completion.

Each obligation now owns one W/property solver and one eligibility pair. Tuple or
group conditions are assumptions for their own query, never permanent constraints.
Only ambiguity cubes independent of the property target are shared between parts.
An existing certified interpretation can witness another present tuple for `empty`;
it cannot prove absence. Per-part SAT solve/poll/conflict/propagation allowances are
preserved using fresh counter windows. The enclosing work allowance, physical CNF
limits, cancellation and deadline never restart.

## Completion totality uses signed components before boundary enumeration

A finite equation component with no odd-negation cycle has a completion model for
any assignment of its boundary atoms. Label each signed SCC with two colours so a
positive edge preserves colour and a negative edge flips it. Complementing the
atoms in one colour makes the component's equations monotone (including when the
head is complemented, by De Morgan). A finite monotone Boolean map has a fixed
point. Compose components in dependency order. This proves existence, not a unique
answer, and uses neither W nor H. Inputs and fixed facts may remove rules or edges;
they cannot invalidate the argument for a component already certified this way.

The checker computes signed SCCs and parity labels in linear graph work. Search
retains only parity-inconsistent SCCs and their upstream dependencies; downstream
call-consistent components can always extend a model of that retained part. An
impossible local boundary assignment is not a no-meaning finding: the ordinary
upstream-cone query must still establish its reachability in W, with the existing
classification/processing contexts.

Within a searched core, input substitution may remove its odd cycles. A guarding
cube keeps false only the producers that could violate the resulting signed
component ordering or colouring. Other rules may switch on and off, and derived
values may change. This is an existence certificate, not a frozen interpretation.
The checker keeps the existing model-cube route too and selects the smaller cube;
equation lifting, which freezes derived values, is never applied to a structural
cube. This avoids turning a broad model certificate into many narrow guard cubes.

## A decided completion failure does not require exhaustive failure enumeration

Completion obligation checking stops after a bounded number of distinct failed
parts. The Rust API has separate `max_failures` (default eight) and `max_examples`
controls; the CLI uses its existing `--empty-examples N|all` selection for both
(default three). At least one failure is required before early stopping, even when
an API caller sets a zero cap. `all` requests continued triage under ordinary query
limits. Other obligations still run, using the remaining shared time.

A confirmed failure decides the obligation even when additional failures have not
been enumerated. Early stopping is recorded as `failures_truncated`, not a solver
exhaustion. The failure count is a lower bound, and presentation says more may exist.
Incomplete input contracts, unavailable property kinds and actual query exhaustion
remain incomplete as before. Finding identities and stable/BDD checking are unchanged.

## Completion determinacy shares functions, not unresolved choices

An acyclic equation is a function of its providers. Two interpretations on the
same input can share its literal when those providers are shared. A cyclic
component can also be shared after a local two-copy SAT query proves at most one
assignment to **all** its atoms for arbitrary shared boundary values. This proof
uses neither W nor H. Local UNSAT proves uniqueness, not existence; parity remains
an existence certificate only. Even negation cycles and positive self-support can
have multiple completion models.

A locally non-unique boundary may be unreachable. The checker therefore searches
under W and the existing classification/processing context, duplicating a candidate
component and its readers while sharing its upstream and other atoms. Acyclic
readers of differing atoms require two evaluations. Full equations and independent
model replay remain necessary: an unselected downstream equation can prevent an
otherwise valid local assignment from extending to a program model.

Such a restricted pair search finds sound counterexamples, but does not generally
prove global uniqueness. For example, two independent self-supporting bits may
have only the full interpretations `00` and `11`, because downstream equations
forbid differing bits. Sharing either bit would hide the pair. The checker retains
a joint residual pair query unless the component search already includes every
unshared atom and the only possible first differing component. Only certified
functions of shared boundaries are aliased in that final query. This preserves
helper freedom and decision projection without trusting local boundary reachability.

Local proof solvers are released after each component, with work, solves, polls,
conflicts, propagations and deadline charged to the enclosing query. There is no
new allowance or branch-splitting policy. Results and caches remain invocation-local.

### Completion producer pruning uses common equations

This is opt-in (`CheckOptions::prune`, CLI `--completion-prune`), default off.
The large synthetic run showed a regression despite successful removals, so neither
pruning nor its H-first classification search enters the default checking path.

Completion checks can remove a producer or replace a head by true within a frozen
question scope. For a head equation `x <=> (A or B)`, let E contain the current
unchanged equations for every other head in that scope, and C be W or W and H.
The proof excludes x's defining equation. If E and C imply `A => B`, replacing
x's equation by `x <=> B` preserves exactly the same interpretations. If they
imply `A or B`, replacing it by `x = true` does likewise. This proves both that
no meaning is lost and that no meaning is introduced, including for circular or
inconsistent equations. Sequential proofs use the already transformed equations.

E may include dependents of x: their equations are common to both systems.
Freeing every dependent would unnecessarily prevent, for example, removing
`accepted :- profile` when `accepted :- type_guard` and
`profile :- type_guard, accepted`. This argument is specific to completion;
it does not authorize stable-model rewrites.

Each simplification is confined to its exact original question scope and proving
context. Processing contradictions must not justify classification or property
simplifications. H-conditioned changes never enter W, input contracts, providers,
or a query without H. Classification existence first covers observations with an
H-model; only an UNSAT H query allows the query without H. A failed or exhausted
proof installs nothing; a completed prefix remains valid. Scopes still come from
024.11's live instances, before these solver-only changes.

These simplifications produce bounded Information findings per head and context,
with source instances and scope labels. They do not offer authored-rule deletion:
one grounded producer being redundant in one question is insufficient for that edit.

### Optional completion pruning targets unresolved cyclic work

The first implementation spent proof time on acyclic and already locally unique
heads, and processed every producer of one head before moving on. One exhausted
candidate ended the pass and retained its prefix, which could leave another covered
head untouched. There was no one-head cap. We now target odd components for existence
and independently non-unique cyclic components for determinacy, rank by existing
cycle witnesses and negative-edge relation histograms, and give multiply-produced
heads round-robin turns. A subsumption must remove an internal edge. Proven prefixes
remain valid; candidate cutoffs and considered/proved counters are visible. This
changes which optional optimization notices appear, not authored scopes or meaning.

Pruning stays opt-in with a bounded time share, including candidate discovery and
individual SAT calls. H-pruning extends a W-pruned view of the same original scope;
classification's structural analysis, H-first coverage and no-H fallback consistently
use those views. H proofs never enter a W query. Common-equations proofs and original
model validation are unchanged.

A coupled determinacy query can be omitted after individual component queries prove
no decision difference if their downstream closures are disjoint in the original
equations. Each component's second-model choices can then replace its first-model
choices independently, with no shared downstream equation changed. Hidden constraints
count as readers too: selected outputs alone are insufficient. The initial check is
conservatively size-bounded; declining it retains the existing coupled fallback.


## Completion splits use verified local cuts and inherit context-tagged views

Transitive influence through a cyclic component made unrelated inputs tie on every
witness edge. Split discovery now stops at cyclic atoms; bounded incremental
Fitting trials measure actual edge deletion, retaining an edge while any parallel
producer remains live. Rank per-child witness cuts; one-sided cuts are useful too.
This guides search only: every permitted child still needs its semantic query.

An ancestor proof under W is valid under W and pins; an ancestor proof under W+H
is valid under W+H and pins. Children therefore inherit both views separately,
keyed by the original scope. H-first classification coverage and processing under
H use the stronger view, while no-H classification fallback and rejection use W.
Original scopes and validation equations remain unchanged. Branch-relative proof
search is deferred. Separate pruning time reservations prevent W work from
consuming all the allowance intended for H-context coverage; global deadlines
still apply. Splitting and pruning remain opt-in.


## Completion pruning saturation and useful split fallback

Optional completion pruning repeats common-equations proof rounds after changes,
refreshing targets from the proved prefix. A completed candidate queue is not a
fixed point: earlier proofs may become possible, and a timed-out candidate remains
unresolved. Reports distinguish saturation, candidate cutoff and overall cutoff.
Original scopes, validation equations and context tags remain unchanged.

Views are built before dividing the question between unsplit and branch searches.
One aggregate time reservation is divided fairly across verifications, scopes and
W/W+H, so enabling splits cannot silently cache a weaker H view from a half-sized
first attempt. There is no new pruning-time knob. Both optimizations stay opt-in.

Rank first: no verified witness cut means one unsplit attempt with all remaining
allowance. Otherwise retain an unsplit-first opportunity, then visit children
breadth-first with per-unit deadlines. Uncut targets still receive residual checks;
untouched components remain eligible for ranking in each path. Removing one witness
never settles every component, and no useful partition must not rerun the same
expensive query.

Automatic SAT CLI search guards scale with the time box and retain a whole-run
floor after branch division: folding and encoding a large program do not become
cheaper just because it has many branches. The absolute deadline still binds.
Explicit limits retain conservative division; structural limits remain separate.
Library, stable semantics and editor defaults are unchanged. The policy and its
provisional amounts live in checker-policies.md.


## Saturated pruning views return time; successful heads supply hints

Global classification pruning can finish while processing still needs time to
prove similar removals. A saturated classification or processing view releases
its unused reservation equally to buckets not yet started in that verification.
Unfinished views and either kind of cutoff keep their reservations, so one view
cannot borrow time reserved for W+H. Multiple property cones share a bucket:
finishing one does not release the others' time. Separate verifications retain
their reserved allowances; the aggregate bound and absolute deadline are unchanged.

Processing tries classification-W successful heads before other candidates. It
re-proves each rewrite using processing's common equations; the hint is neither
a transferred proof nor a permission to prune. H-only successes never enter this
set. Keep every successful head in an invocation-local, program-bounded set,
separate from the bounded diagnostic records, so truncating reports cannot change
search order. Default checking, semantic scopes and model validation are unchanged.


## Branch-relative pruning keeps proof context and trial ownership explicit

A producer can be redundant under a resolved input guard even when neither
global pruning nor Fitting alone removes its cycle edge. Input split discovery
therefore includes bounded guards from alternative producers of witness heads.
Each tentative child can prove common-equations replacements under W and its
assignments, or W+H and its assignments. The target equation remains disabled in
the proof. Ordinary Fitting consequences are not independent premises: proof
setup uses only explicit assignments and already-proved ancestor constants.

The selected trial transfers proved views to its matching children. Keys contain
the original scope, W/W+H and complete canonical assignments; descendants may
inherit, siblings and weaker contexts may not. The assignment carrier is not
restricted to a particular split-group syntax. The initial increment constructed
only input splits; formula partitions and their retained input predicates are
covered by the later decision below.

Root pruning keeps its full shares and first claim on time released by saturated
views. Fund trials from existing split-ranking time, with independent W/H shares.
Only genuinely leftover root time can supplement ranking, transferred once within
the question's deadline. Reserving a quarter of root shares for trials lost a
confirmed result on the scale control, so optional trials do not tax root pruning.
All attempts, including setup, failed queries and discarded candidates,
consume it. Sharing an accounting ledger does not share solver state or mutable
proof caches. Partial proof prefixes remain valid after later candidate cutoffs.
Every child still receives residual checking; cutting a witness never proves the
whole question. Source findings describe only selected partitions and explicitly
name their branch conditions; discarded proofs remain telemetry. Conditional
records have their own bounded space so a full root report cannot hide all of them.

## Completion pruning can remove implied positive body literals

A producer `x :- A, L` can become `x :- A`
when the remaining body implies the positive literal L. This removes a dependency
edge without removing the producer. SAT candidates retain the existing odd or
non-unique component targeting, original scopes, W/W+H contexts and branch pins.
The search-free structural path below now applies to all live rules.

Let E be all other current equations and C the view's context. The proof asks
whether `E ∧ C ∧ A ∧ ¬L` is unsatisfiable, with x's equation disabled. Then the
old and new right-hand sides agree in every model of E and C, so replacing x's
equation neither loses nor creates models in that context. Each later proof sees
the updated equations. Exhaustion keeps only proved prefixes. Using x's old
equation in this implication would be circular and could conceal contradictions.

A structural fast path needs no SAT call: if L differs from x and its current
definition includes a one-positive-atom producer `L :- a`, with a in A, the
unchanged equation for L gives the implication. Index these one-atom supports;
update the index when a shortening creates another. Transitive implications and
context-dependent cases use the common-equations proof instead.

Shortened rules retain their original ground-rule provenance explicitly; matching
them back by body would fail after editing or confuse distinct groundings of one
source rule. Provenance does not participate in equation equality. Evidence names
the removed literal and proof path, with literal counts separate from removed
producer counts. Finding identity remains head/context. These are scoped solver
simplifications; no authored-source quick fix is offered.


## Formula splits retain an input predicate after substituting a derived atom

An atom with wholly acyclic upstream in a branch's current solver view is a total
Boolean function of inputs, including observations for which the remaining
program has no model. True/false cases therefore partition inputs, unlike guesses
about a cyclic atom, which partition models and can conceal ambiguity or absence
of meaning. Admit these formula candidates to the existing opt-in split ranking;
one live cyclic upstream producer still disqualifies a candidate.

Keep a compact formula DAG with the pin. Substituting the atom alone would erase
its defining equation and invent input cases. Each branch search asserts the
retained formula's chosen value and independently replays it on returned inputs.
Carry original scope and W/W+H with the certificate; inherited pins retain their
formulas in descendants. H-only certificates never enter no-H questions. For now,
classification existence's mixed H-first/no-H search uses only W-valid formulas.
Independent assumption and free-boundary certificates remain unrestricted.

Per-child trial records distinguish producer removals from target settlement;
closing a target is not proof of the residual question. The diagnostic 32-guard
cap belongs to the split, shared across all children with unused shares passed
forward and per-child omissions. Telemetry limits never change the chosen partition.
Forcing and model-case splits remain separate work; no default policy changes.


## Completion structural analysis sees search-free reductions

A fixed fact can make a negated body false even when the positive-support GFP kept
that producer. Likewise, `selected :- value, present` need not depend on `present`
when `present :- value` is one of its definitions. Discovering SCCs before these
reductions sends spurious cycles to proof search. Restricting structural literal
removal to optional odd/non-unique pruning targets missed these cases in other
views, while encoder-only Fitting happened too late for graph analysis.

Apply completion-preserving Fitting and indexed unary-support implications before
analysis in every solver view. Recompute analysis components from that view,
rather than retaining preparation SCC membership after edges have disappeared.
These reductions need no hypothesis or search. Context-dependent reductions remain
restricted to the W/W+H/pinned view that proves them. Optional SAT pruning remains
opt-in; the search-free pass is part of ordinary completion checking.

Keep semantic C(H), property and contract scopes frozen by live GFP. A dead edge
can disappear from an analysis graph without removing its old dependency from
semantic classification membership. Keep original source rule slots and replay
returned models against the original equations. Fitting does not decide unseeded
positive recursion: `p :- p` still has two completion models. No well-founded or
least-fixpoint reduction is substituted for that contract.


## Completion partition discovery and traversal must not starve alternatives

Raw edge influence is not comparable across input and formula candidates. Reserve
fair space for both in the bounded inventory and eight trial slots, alternating
within each kind's stable score order and transferring unused slots. Share the
existing trial allowance across remaining candidates; a costly failed trial does
not entitle itself to all later candidates' time. Completed trials rank by total
per-child witness cuts per extra child, rather than requiring a common cut.

A parent's cut-component set is evidence of progress, not a whitelist for child
ranking. Untouched components must get their own opportunity in both paths. For
one-sided progress on the selected target, the unchanged side of that target
receives residual checking; unrelated components on that same path remain eligible.
New pins rediscover the graph. This preserves bounded useful exploration without
mistaking a cut for a proof or suppressing an untouched loop's independent split.

Use breadth-first pending units and give each an absolute share cutoff, inherited
by nested SAT work and bounded by the original question deadline. A cutoff remains
inconclusive, while siblings can still produce confirmed failures. No new limits,
no changed default split setting, and no change to W/H/formula soundness contracts.


## Completion existence can project acyclic equations without shrinking semantic scope

Removing a redundant presence premise can disconnect many value equations from H
while they remain in the frozen classification scope. Fixing every derived value
in an existence cube then pins inputs for those disconnected equations, even when
they are acyclic and would simply recompute. Set-valued elements cannot be given a
scalar assumption to suppress that variation.

For existence only, encode and fix the upstream closure of every remaining cyclic
SCC, H and restriction targets in the reduced view. Include positive self-loops as
well as negative cycles. Every omitted unknown head is acyclic, so its equation
has exactly one value once its providers are assigned; topological evaluation
extends every retained model. Restricting a full model gives a retained model, and
extending a retained model gives a full one. Thus existence is preserved both ways.
Reconstruct and replay the original equations before accepting a model certificate.
Context-dependent reductions remain local to their W, W+H or pinned view; the
independent W/formula constraints are not projected away.

This does not change classification membership, decisions, assumptions or
obligations. Existing total-component certificates still justify any
prior existence-residual reduction. Source-rule slots remain for validation and
provenance: a producer contradicted by a formula pin is inactive in analysis and
encoding without needing a covered-producer proof.

Ambiguity queries use the same projection with the compared decision atoms as
additional roots. A pair of retained models extends uniquely to a pair of full
models with the same inputs, and a full pair restricts to a retained one; every
compared difference lies on a retained atom, so ambiguity is preserved both ways.
Reported pairs are reconstructed and replayed against the original equations.
Without declared decisions every derived atom is compared and nothing is omitted;
the saving needs a decision selection narrower than the scope.

## Path-local constants retain their defining equations

Completion forcing is opt-in and preserves the model set within the question's
W or W+H context and its path pins. A proof that all models assign an atom a
constant does not prove that each input has a model. Replacing only the head's
equation would lose this distinction: `x() :- i(), !x();` forces false where a
model exists, yet `i=true` must remain a no-meaning input.

Keep both the forced constant and its old equation, with substitutions, as a
residual constraint. The constant is entailed by the old equations; conversely,
any new model still satisfies the retained equation and the unchanged equations.
Fitting and subsequent context-tagged pruning preserve this equality. Existence
projection retains residual constraints and their dependencies, cube coverage and
lifting certify them, and replay checks them. A structural totality shortcut is
not sufficient while such constraints remain. When the forced view (its constants
without the retained equations) already implies them, in the same context and
under the same pins, the equations are dropped: the view alone then has exactly
the original models. Otherwise a constant that removes a node's only odd component
leaves the node unsplittable yet unable to close structurally, and its cover loop
enumerates inputs the constant made irrelevant. H-dependent constants never enter
no-H views. Shadow SAT-cache hits are always checked by the solver; enabling hits
to answer queries is a separate decision.

## Classification no-meaning is a diagnostic

An input whose classification equations have no interpretation even without the
hypothesis is invalid input, as in the DSL compilers this checker follows: such a
message is neither accepted nor processed (the compiler rejects it at runtime). So
classification existence does not gate a completion verification (user decision,
2026-11-24). A confirmed no-meaning input is a warning with its witness input and
the odd loop that causes it; an unsettled search is an information note; neither
makes the verification fail or incomplete, nor changes the exit status, and
all-rejected counts such inputs as invalid. Other questions are unaffected: an input
with no classification interpretation has no H-model, so processing under H never
sees it. The search runs after every gating question, on a bounded share (the share
it would have had beside them; exploration gives it the invocation's remaining
time), so it cannot starve them. On a first real program it was the one question
that would not conclude, while every gating question did.

## Completion exploration separates algorithm measurements from scheduling shares

Nested local time and work shares can prevent a useful proof or split trial from
finishing. Reallocating those shares repeatedly makes it difficult to distinguish
an expensive algorithm from an algorithm that was never given enough opportunity.

Provide an opt-in exploration scheduler using the same completion algorithms,
proofs and validation. It removes implicit allowance subdivisions while retaining
explicit limits, structural bounds, cancellation and a shared invocation deadline.
Pruning runs to saturation or cutoff; ranking attempts its finite shortlist;
verified partitions are explored before residual leaf queries. With no useful
partition, the question is checked unsplit.
Pruning, forcing and splitting remain separate opt-ins.

The exploration order may spend a long time in an early mechanism. Report live
work and whether mechanisms completed, stopped or were not started, rather than
promise that all questions receive time. A cutoff cannot justify a proof or erase
a confirmed finding. Production budget simplification is a separate decision,
to be informed by these measurements; no new default performance policy is implied.

Exploration first gives each split-enabled unit a small, explicitly bounded work
probe, so easy questions do not pay for structural trials. The probe is the
ordinary unsplit search, cover loops and lifting included, under that deterministic
cap; it reuses existing context-correct views and never starts pruning, forcing or
ranking. Only an unbounded cover is harmful: on an odd core it can consume the
invocation (a corpus run spent 365 s there), whereas forbidding covers in the probe
sent a question that ordinarily proves in 0.35 s into minutes of structural trials.
An exhausted probe stays charged, hands the question to the structural driver and
never counts as a proof. After it, exploration runs enabled forcing and splits
before any unbounded cover, and classification existence last. Ordinary mode retains its
previous scheduling except for classification existence, which runs enabled
splits before covers within a bounded question share. In particular, processing
existence keeps its cheap first attempt: forcing it through structural work first
lost a public control's conclusive proof. Rejection and acceptance's new branch
driver remains exploration-only.
This scheduling decision does not demote no-meaning findings or change verdicts.
