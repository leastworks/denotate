# The `.den` format

`.den` is the text form of the Denotate IR. It is both an authoring format and an
export format: a DSL can print its lowered program as `.den`, with embedded origins
pointing back to the DSL source. The grammar is `grammars/den/grammar.js`; the loader
and printer are in `crates/ir-text`.

## Terms

A DSL on Denotate involves two levels: the DSL program an author writes, and the
data that program receives when it runs. The checker distinguishes facts by when they
are known, not by where they came from.

- **DSL program** (DSL source): what the DSL author writes. It is lowered, not input.
- **Library:** `.den` rules, written once per DSL, that give the DSL its meaning.
- **Lowering:** translates a DSL program into program facts that the library uses.
- **Fixed facts:** `.den` facts that are the same in every world. **Program facts**
  come from lowering a DSL program; **library facts** are written by the library
  author.
- **Runtime input:** an `input` relation, the data the DSL program receives when it
  runs. It is unknown when checking. In this documentation, "input" alone means a
  runtime input.
- **World:** one choice of every runtime input. Fixed facts are the same in all worlds.

## A small program

```den
namespace demo;
sort S;
const a, b: S;
input value(x: S);
relation present(x: S);
present(X) :- value(X);
assumption unique_input: at_most_one(value, group_by: ());
obligation unique_output: at_most_one(present, group_by: ())
    message "At most one value.";
domain S = [a, b];
verification single_value {
    assumptions: [unique_input];
    obligations: [unique_output];
}
```

- **Sorts and constants.** A sort's domain defaults to all its declared constants in
  the program (none means empty). One `domain Sort = [...]` may override it.
  Constants used by rules must belong to the domain.
- **Relations** are `input` (supplied by the environment) or derived (`relation`).
  Inputs cannot be defined by rules.
- **Rules** are `head :- body` with positive and `!`negated atoms; facts have no body.
  Variables are uppercase identifiers or `?'any name'`; `_` in a positive body is a
  fresh variable. Integers are typed constants (`01` canonicalizes to `1`).
- **Contracts.** `obligation name: at_most_one(rel, group_by: (cols))` is a property to
  check; `obligation name: at_least_one(rel, group_by: (cols))` checks coverage.
  `obligation name: exactly_one(rel, group_by: (cols))` requires both coverage and
  uniqueness; `obligation name: empty(rel)` requires no tuples.
  `assumption name: at_most_one(input, group_by: (cols))` restricts input
  worlds. Assumptions support all four cardinality forms over input or derived
  relations, validated under the verification's semantics (see [selected assumptions](#selected-assumptions)).
  Declarations take effect through selection: a [verification](#verifications)
  selects which are checked, and under which assumptions.
- **Names.** Quote any non-identifier or reserved word: `'007'`, `'module'`.
  Escapes: `\\`, `\'`, `\n`, `\r`, `\t`. Parameter names and `group_by` columns accept
  reserved words unquoted. `$condition_N` is a generated helper (zero-arity, derived),
  distinct from a frontend relation spelled `'$condition_N'`.
  Diagnostic tuple notes use canonical `.den` spelling too: uppercase constants
  such as `'F3'` stay quoted, as do hyphenated names such as `flags::'new-mode'`.
  Unnecessary source quotes need not be preserved. This affects display only,
  not semantic keys or finding identity.

The reserved words are `module`, `namespace`, `use`, `sort`, `const`, `relation`,
`input`, `within`, `domain`, `obligation`, `assumption`, `notice`, `verification`
and `source`. For example, write `relation 'source'();`. Contract operators such as
`empty` and `exactly_one`, and list labels such as `assumptions`, are contextual:
they do not need quotes when used as declaration names.

### Equality in rules

Rule bodies have no `=` or `!=` operators. Reusing a variable requires the same
constant in each position: `matches(I) :- actual(I, V), expected(I, V);`. A literal
constant tests that value directly, as in `actual(I, approved)`.

For inequality, a library can define a reflexive helper and negate it:

```den
same_value(V, V) :- candidate_value(V);
differs(I) :- actual(I, V), expected(I, W), !same_value(V, W);
```

These are rule fragments; declare the relations with compatible sorts first.
`candidate_value` must enumerate every value that either relation can contain.
Otherwise a missing reflexive tuple would incorrectly make equal values differ.
When the requirement is simply “no more than one value for each item”, an
`at_most_one` obligation expresses it directly without an inequality helper.

## Restricted input domains

An input normally has one possible atom for every combination of its parameters'
resolved sort values. `within` instead names a derived relation whose true tuples
are its entire set of eligible input tuples:

```den
sort S;
const a, b: S;
relation candidate(x: S);
relation excluded(x: S);
relation eligible(x: S);
candidate(a);
candidate(b);
excluded(b);
eligible(X) :- candidate(X), !excluded(X);
input selected(x: S) within eligible;
```

Here only `selected(a)` can be supplied. The provider must have the same arity and
positional sorts as the input (parameter names may differ). Its whole dependency
cone must be input-free. Under stable semantics it must also be stratified:
positive recursion and layered negation are allowed, but a cycle through negation
is rejected, even if selected assumptions could discharge it. Completion instead
requires tuple-set determinacy, as described under [verifications](#verifications). Provider references follow ordinary relation lookup,
including namespaces, `use` and forward references. Only inputs can carry `within`;
the clause precedes an optional `loc(...)`.

The checker evaluates this cone exactly before creating input atoms. It uses the
checked program's library closure and resolved sort domains, including `domain`
overrides. Consumers can supply different provider facts to a library input. Domain
evaluation is bounded preparation work; exhaustion yields an inconclusive result
with phase `input domains` and a resource, never a partially restricted universe.

An excluded atom has no Boolean variable. Supplying it as a present observation is
an error. Sort-correct rule references remain valid: positive references are false,
negative references are true. Excluded atoms do not appear in observations, even in
the absent list; derivations may still show an authored negative premise about one.
An empty provider gives zero input atoms. For a zero-arity input, a true provider
tuple gives one atom and a false provider gives none.

Restrictions belong to the input declaration and apply in every verification.
Assumptions constrain assignments within that universe; they do not affect domain
evaluation. Eligibility alone permits the all-absent world; input cardinality
declarations or selected assumptions may exclude it. Coverage groups still range over
the grouping columns' resolved sort domains: an empty provider with sort values
`a` and `b` gives two failing groups for `at_least_one(selected, group_by: x)`.
It does not remove those groups or prove coverage.

## Input cardinality domains

An input may constrain its assignments as well as its eligible tuples:

```den
input value(field: Field, value: Value) within candidate
    at_most_one(group_by: (field));
input result(output: Output, value: Value) within result_candidate
    exactly_one(group_by: (output));
```

There is at most one cardinality clause per input. It follows optional `within`
and precedes optional `loc(...)`. `at_most_one`, `at_least_one` and `exactly_one`
are allowed. Columns name distinct parameters of this input. A single column
may omit the parentheses. `group_by: ()` describes one group containing all eligible tuples
when at least one tuple is eligible, and no groups otherwise.

These declarations define the legal input universe **U** in every verification,
without selection. They do not assert properties of derived relations. Selected
assumptions further restrict U to W; no obligation becomes an assumption.
Admission, checking, notices, replay and the diagnostic SAT probe respect U.
Its construction depends on the resolved domains and fixed `within` facts, never
on selected assumptions or admission proofs.

An input declaration's groups are the projection of its eligible tuples onto the
grouping columns. At-least-one permits any nonempty subset of a group. Exactly-one
requires exactly one tuple in that group. Eligibility uses the program's resolved
domains and fixed `within` facts. With no eligible tuples
there are no groups, even for `group_by: ()`; the empty input assignment is legal.
An empty non-grouping domain has the same effect for an input without `within`.
Group construction remains bounded preparation work; exhaustion is inconclusive.

This rule is specific to **input declarations**. Coverage obligations and named
assumptions still range over the grouping columns' resolved domain product, and
`group_by: ()` still has one group there. To require candidates for every output,
write a fixed structural obligation such as
`at_least_one(result_candidate, group_by: (output))`. For sparse authored output
pairs, derive the declared pairs with no candidate and require that relation to be
empty. Candidate checks do not search input worlds; their enumeration is still
bounded work. A missing candidate is a structural finding, not an empty input
universe caused by the input declaration.

## Precedence relations

A derived relation may be declared `precedence`, after its parameters and any
`within`, before `loc(...)`:

```den
relation inputs_ready(t: Task) precedence;
```

Its facts are used only to order the plan's steps. Each ground fact must have
one value on every permitted input, in every interpretation of its own
dependency cone. The planner certifies this in one checker question before it
relies on it. For example, `b, q` and `b, !q` together cover `b`. If `b`
always holds, the head is always true wherever its equations have a model.
One model with the relevant cones active can witness many such constants.
A fact that varies, has no interpretation, or is left undecided by
a limit blocks the plan in either lowering mode. Value questions then treat the
facts as constants, so they stay out of cycles, proofs and splits. A precedence
fact is settled only by computing it from its rules. A path whose remaining
facts wait on each other is reported as one that cannot be sequenced. Inputs
may not be declared `precedence`.

A derived relation may instead be declared `event`: its facts are the moments
at which results appear, such as a call that runs.

```den
relation task_applies(t: Task) event;
```

An event is observed, not inferred: a true event fact is settled only by
computing it from a rule whose premises are settled, never by a proof or a
choice under the hypothesis, including when it is the hypothesis. It may be
proved false. The waits an event owes are the precedence facts in the rule
that supports it; a wait in an alternative rule that is dead on the path adds
nothing. Every other derived fact keeps its proofs. Events may vary by input
and need no certificate.

An input may be declared `result` in the same place: it exists only once a call
has run.

```den
input amount_usd(v: Amount) exactly_one(group_by: ()) result;
```

The planner warns about two lowering forms. An event rule that reads an
undeclared fact whose rule reads a precedence fact the event rule does not
read itself, such as `!blocked(t)` with `blocked(t) :- !inputs_ready(t)`,
hides that wait: a proof of the alias skips it. Declare a constant alias
`precedence`, or write the wait on the event rule. A rule that reads a result
is guarded syntactically by a positive event literal or a precedence literal in
the same body. A negated event alone leaves the read unguarded.
Both warnings are advisory. A missing event declaration is not visible in the
Boolean trace; an early read is found only by a replay that knows which call
produces each result.

## Coverage obligations

`at_least_one` requires a tuple for every grouping tuple in every permitted input
world. Groups come from the program's resolved domains, including `domain S = [...]`
overrides. They include combinations with no possible producing tuples: checking
only existing facts would miss the omissions that coverage is meant to detect.

```den
obligation complete_assignment: at_least_one(assignment, group_by: (customer));
```

This requires an assignment for every customer in the resolved customer domain.
`group_by: ()` instead creates one global group and requires a nonempty relation.
If a grouping column's domain is empty, there are no groups: coverage is proved,
with an Information note on the obligation, “no groups: the grouping domain is
empty”. The global group is always present, even if the relation has no possible
result tuples, and never receives that note. Duplicate derivations count as one tuple.

Coverage failures are aggregated into one finding per obligation and verification.
The finding retains a bounded sample of missing groups, each with its own replayed
input world, and a count of distinct groups that fail in at least one permitted world. Counts
are exact only when checking is complete; otherwise they are lower bounds and the
incompleteness is explicit. Limits bound enumeration as well as checking, preserving
failures already established. Unknown or blocked facts never count as absence.
An independent guaranteed tuple can establish coverage despite other unsupported
producers; a settled failure remains a failure alongside unresolved worlds.

Each retained missing group is placed on the declarations of its constants that
are locatable in the checked program's own files, with the obligation related.
Several grouping columns can therefore give several primary locations for one
group. Locations are unioned across retained examples; shared locations merge their
group and world notes. If a group has no qualifying declaration (`group_by: ()`,
library-only constants or missing current spans), it keeps the obligation placement,
with the labeled library fallback when needed. Upstream origins remain related.
Placement uses only the retained examples; counts, checking and finding identity
are unchanged.

Coverage also constrains worlds when used as a [selected assumption](#selected-assumptions).
Coverage obligations use the same verification selection, unchecked-obligation notices,
names, origins and editor services as uniqueness.

## Exactly-one obligations

```den
obligation one_assignment: exactly_one(assignment, group_by: (customer));
```

This is one declaration with two independent checks: every customer in the program's
resolved domain has at least one assignment, and no customer has more than one distinct
assignment. Both checks use the verification's selected assumptions; neither check is
assumed while proving the other. `group_by: ()` requires exactly one tuple overall.

Both parts must prove for the obligation to be proved. Both failures are reported,
even when they occur in different input worlds. Coverage failures are aggregated as
above; uniqueness retains one finding per overlapping group. A known failure remains
a failure if the other part is unsupported or inconclusive, and that incompleteness
remains visible. Findings label their coverage or uniqueness component.

With an empty grouping-column domain, both parts are vacuously satisfied and the
coverage Information note remains. With a zero-arity relation or grouping by every
column, uniqueness is trivial because tuples are distinct; coverage still has to prove.
Duplicate derivations never create a second tuple. Exactly-one assumptions constrain
both parts together. Names, selection, origins, printing and editor services use the
same shared paths as other obligations.

## Counterexample placement

For a library-declared emptiness or uniqueness obligation, each reported tuple's
retained proof is followed along positive support. The first locatable producer
in the checked program's own files on each branch is primary. Producers include
empty-body facts. Unlocated generated rules do not stop the search; declarations,
argument tokens and negative premises never form the frontier. The rest of the
derivation remains related, including guard helpers below a primary producer.

Frontiers are unioned across tuples: a producer needed for one tuple remains primary
even when it is below another tuple's frontier. A tuple with no locatable consumer
producer keeps its previous placement, including labeled library fallback. The
boundary includes all transitive libraries. Obligations declared in the program's
own files, or with no current declaration location to establish ownership, keep
their previous placement. Only current provenance supplies primaries; upstream
origins remain related.

This changes placement only, not verdicts, finding identities, retained derivations
or attribution status. Coverage uses its separate missing-group constant placement.

## Counterexample world notes

Uniqueness notes restrict the observation to the union of the structural input cones
of the conflicting tuples. Coverage notes use the union of the cones of all candidate
tuples in the missing group, since there is no present violating tuple. Both include
negative dependencies and alternative producers, and omit the input note when the
cone has no inputs. These scopes come from the checker after semantic checking with
an independent bounded allowance per witness. If collection exhausts its allowance,
the note explicitly falls back to the full world. The full replayed observation
always remains in structured evidence. This filtering changes neither verdicts nor
primary/related source placement.

## Emptiness obligations

```den
obligation no_conflicts: empty(conflict);
```

`empty(R)` requires no tuple of `R` in any permitted input world, using the program's
resolved domains and the verification's selected assumptions. It has no grouping;
even `empty(R, group_by: ())` is rejected. A relation with no possible tuples is
proved empty; a zero-arity relation fails as soon as its single tuple is present.
Duplicate derivations do not change this.

One finding per obligation and verification reports, by default, up to three distinct,
replay-confirmed present tuples. Each retains its own input world, replay scope and
derivation. The count includes every confirmed tuple, including those beyond the
sample: it is exact when checking completes and a lower bound otherwise. This is a
count across permitted worlds, not a claim that all the tuples occur together.
Repeated derivations or worlds for the same tuple count only once. The sample keeps
the smallest confirmed tuples by semantic key, independently of checking order.

For debugging, `just check-den <program> --empty-examples N` retains up to `N`
examples per emptiness obligation; `--empty-examples all` retains every confirmed
tuple. This also applies to `--json`. The editor keeps the default of three.
Changing retention does not change the candidate scan or deterministic checking
allowance; each additional example needs memory and separate attribution work.
“All” does not override limits or make incomplete checking complete. A tuple absent
from a truncated sample or an incomplete result has not been shown impossible.

The identity has component `emptiness` and does not depend on the tuples or worlds
shown. Blocked or unknown facts never count as presence. Unresolved worlds and
exhausted limits make checking inconclusive, never proved. Known counterexamples
survive that incompleteness, which remains visible in the message and result.

Failure locations are the union of the retained tuples' derivations: producing
rules (including facts) are primary, narrowed to the ownership frontier for
library-declared obligations as described above. Premise occurrences and the
obligation are related. Normal ownership and labeled library fallback apply separately
to each tuple. Each primary has a note naming its tuple; shared locations merge
those notes. Input notes restrict the replayed observation to the tuple's structural
dependency-cone inputs, collected by the checker from the ground dependency graph.
This includes inputs behind negated derived relations and alternative producers,
even when absent from the selected derivation. A cone with no inputs has no input
note. Cone collection has a separate bounded allowance; if unavailable, presentation
explicitly falls back to the full observation without changing checking or source
attribution. Structured evidence always retains the full replayed world and the
separate cone-input status. Multiple locations still share one finding identity.
Alternative derivations of a tuple are not enumerated.

Attribution runs after checking with a fresh bounded allowance per retained tuple.
If it cannot finish, that tuple falls back to the obligation with an attribution
notice; other tuples keep their own attribution allowances. Verdict and checking
completeness are unchanged. Current `.den` locations and upstream origins remain
separate. Findings without a witness stay at the obligation.

`empty` also constrains worlds as a [selected assumption](#selected-assumptions).
For obligations, selection, unchecked-obligation notices,
consistency-only verifications, origins, printing and editor services work as for
other obligations.

## Verifications

```den
verification normal_operation {
    assumptions: [one_value_per_input, lib::one_request_per_customer];
    obligations: [unique_assignment];
}
```

- A verification names the assumptions that define its permitted input worlds and the
  obligations checked in them. Both lists are required, in this order; either may be
  `[]`. `assumptions: []` permits every assignment satisfying the input declarations.
  An optional `notices: [...]` list follows `obligations`. With no obligations or
  notices selected, the verification is consistency-only: semantic analysis still
  runs and the declaration gets a warning. Selecting only notices is allowed and
  gets no consistency-only warning.
- References follow the usual namespace lookup and resolve only to their own kind; an
  unknown, wrong-kind, ambiguous or repeated reference is an error. `verification` is a
  reserved word; `assumptions`, `obligations` and `notices` are not.
- Declaring or importing an assumption activates nothing. The same obligation can be
  checked under several verifications, each with its own results.
- Every verification in a program's closure runs in that program: a library's
  verifications run in the library's own program and in every consumer, with that
  consumer's facts and domains. A consumer may add verifications over library
  declarations; it cannot replace or weaken an included one. Domains are per program,
  not per verification.
- A program with no verification gets **no semantic checking**: syntax, resolution and
  type errors are still reported, but no implicit context is ever assumed. An
  obligation that no verification in the program selects gets a notice, also when it
  is declared in a library.

### Completion semantics and acceptance

Verifications may declare `semantics: completion;`, `hypothesis: recognized;`,
and `decisions: [leaf, kept, output];` before `assumptions`, in that order.
Each field is optional. Omitting `semantics` means `stable`; omitting the hypothesis
selects no acceptance contract. Omitting `decisions` checks determinacy of every
original relation. An explicit list checks that each selected relation has the
same **set of tuples** across interpretations; it does not require one tuple.
Relations of any arity are allowed, using ordinary namespace resolution.
`decisions: [];` checks existence and properties without requiring uniqueness of
any relation. Selection never removes equations or hides contradictions. These field
names and `stable`/`completion` are contextual, not globally reserved words. The hypothesis
uses ordinary namespace resolution and must be a zero-arity input or derived
relation. Each field occurs at most once, in that order.

```den
input recognized();
obligation all_inputs_recognized: no_rejections(recognized);
verification acceptance {
    semantics: completion;
    hypothesis: recognized;
    assumptions: [];
    obligations: [all_inputs_recognized];
}
```

`no_rejections(H)` declares an obligation over the verification's reject set. It
takes no `group_by` and cannot be an assumption. Selecting it requires completion
semantics and the same hypothesis relation; a mismatch is an error at the selection.
Ordinary declaration identity, messages, origins and unchecked-obligation notices
apply. Merely declaring it activates nothing.

Run these verifications with `just check-den ROOT --engine sat`. The authored
semantics selects the meaning; the engine flag alone does not change a stable
verification. Completion requires `--sat-meaning full` (the default); other analysis
modes and split hints are explicitly unsupported. BDD, the editor checker and the
scorecard still refuse completion before stable preparation, while editor reference
services remain available. `just plan-den` exports whole-program completion
plans (v10, no `--output`); see [the planning API](../crates/plan/README.md#completion-plans). Stable with a
hypothesis or an explicit decision selection is also unsupported. Independent
supported verifications still run.

For each complete observation permitted by W, completion interprets every derived
atom as equivalent to the disjunction of its producers. Positive self-support is
therefore possible: `p() :- p();` permits both values. Without a hypothesis, zero
interpretations is no meaning; several distinct decision interpretations are
ambiguity. With H, classification uses only H's live upstream **ground**
dependency cone C, requiring H true. Decisions outside C do not enlarge it.
One decision interpretation accepts the observation; several are classification
ambiguity. If there is none, a second query checks C **without H**: an interpretation
there establishes rejection. If no interpretation exists even with H unconstrained,
the checker reports a classification no-meaning warning for that observation.
For example, `h() :- !h();` has no consistent truth value. A confirmed warning or
an inconclusive classification no-meaning search leaves the verification status unchanged.

Processing then retains C's equations and H, pins only the established decision
values in C, and checks whole-program existence and decision determinacy. Unselected
helpers remain free, rather than being fixed to an arbitrary classification witness.
A processing contradiction cannot reject the input or choose a classification.

A selected assumption is evaluated in its own live dependency cone under completion,
independently of H, downstream equations and other assumptions. Its entire formula
must have the same truth in every interpretation for an input. For example, two
interpretations with different singleton tuples both satisfy `exactly_one`; this
is a valid assumption, although selecting that relation in `decisions` reports
ambiguity. With grouping, determinacy applies to the conjunction over all groups.

An assumption whose truth varies, or whose cone has no interpretation, produces
an Error with an input observation and two interpretations or a no-model witness.
Checking continues only on inputs where every selected assumption is determined
and satisfied. Confirmed counterexamples survive; this increment marks every
universal result in an affected verification incomplete, citing its assumptions.
Exhaustion has the same conservative effect. An empty remaining set cannot produce
inconsistent-W, all-rejected or vacuous proofs.

A static `within` provider instead needs a determined **tuple set**, with free
helpers. Ambiguity or no meaning produces an Error on the bounded input, related
to its provider, and stops preparation of dependent verifications. No least model
or guessed input universe is substituted. Inputs outside a verification's dependency
scope are explicitly omitted from its observations; querying them is unsupported,
not an assertion that their tuples are absent. Ordinary processing includes all
live rules; an input read by any such rule is a dependency. Direct selections and
input-cardinality declarations also require the input. Input-dependent providers
remain declaration errors. Stable consumers retain their existing provider and
assumption-validation rules.

Processing obligations are checked over accepted observations, in their live
property cones together with C's equations, H and the established decision values.
They search all relevant helper interpretations, including ones different from the
retained classification example. An independent property failure survives unrelated
processing no meaning. The SAT completion path supports
`empty`, `at_most_one`, and coverage/exactly-one on input-independent acyclic cones.
Other coverage work and notices remain explicitly unanalysed. `no_rejections(H)`
fails exactly when some permitted observation has an interpretation of C without H,
but none with H. Its evidence includes both the validated interpretation without H
and confirmation that the query with H is unsatisfiable. Classification ambiguity
fails verification. Classification no-meaning is reported separately as a warning.

Completion SAT may stop enumerating counterexamples once an obligation has several
confirmed failures. The obligation remains failed; the reported count is explicitly
“at least”, with a note that further failures may exist. This is distinct from a
solver cutoff. `check-den --empty-examples N|all` controls this completion triage
bound as well as retained examples; `all` continues under the usual query limits.

With certified assumptions, the result says `all-rejected` when at least one
observation rejects and the searches establish that none are accepted or ambiguous:
processing is not applicable and processing obligations are vacuous. This is allowed
unless `no_rejections` is selected; it is never an unqualified program proof.
Inconsistent W remains a context error. Exit precedence is 2 for required incomplete
or unanalysed work (including partial selection), then 1 for context, meaning or
obligation failure, otherwise 0. Operational failures use 3.

The SAT path asks these questions symbolically over W. Pair queries compare
interpretations sharing an observation; existence and rejection generalize checked
interpretations into input cubes. `--sat-max-worlds` bounds candidate observations
per search, rather than all concrete observations covered by a cube. Exhaustion is
still inconclusive. Scope liveness is fixed before W, H and decision selection:
a producer is live when every positive premise belongs to the positive-support
greatest fixpoint, starting from eligible inputs and ignoring negation. Relations
without producers are empty. Unseeded positive loops survive. Dead producers do
not add scope edges; later solver pruning must not change this boundary. Thus
`h(); h() :- p(), absent(); p() :- p();` with producer-less `absent` accepts under H,
while p's ambiguity belongs to processing.

Completion counterexamples carry checked interpretations and their scope, with the
checked input observation, rather than claiming a finite derivation. Default CLI
output projects and bounds those models, with explicit omissions and shared model
references; `--completion-full-models` requests the full scoped interpretations.
Display bounds do not change validation or verdicts. Unlocated support
falls back to the obligation. `--completion-circular-support` optionally reports an
accepted classification that needs a positive support cycle. It is off by default,
bounded separately, and neither its findings nor exhaustion affect required verdicts
or exit codes. `--completion-dead-producers` separately explains dead producer
instances that would connect outside atoms to the classification cone; it is also
bounded, opt-in and advisory only. The Rust API is documented in
[the checker](../crates/check/README.md#experimental-completion-queries).

## Contextual condition notices

A runnable [editor example](../editors/den/examples/condition-notices/README.md)
shows each conclusive case.

A notice asks whether a Boolean condition varies within a specified scope, under
one verification's selected assumptions. It is advisory: it does not assert an
obligation or change the verification's verdict.

```den
input selected();
input eligible();
relation parent_scope();
parent_scope() :- selected(), eligible();
notice repeated_selection: varies(selected, within: parent_scope)
    message "Nested condition";
verification authoring {
    assumptions: [];
    obligations: [];
    notices: [repeated_selection];
}
```

This reports Information: the condition is always true whenever `parent_scope`
holds. `varies` takes a zero-arity input or derived relation; optional `within`
takes another zero-arity relation and defaults to true. References use ordinary
relation lookup. `notice` and `within` are reserved; `varies` and `notices` are contextual
words. The declaration supports `loc(...)` origins. An optional message prefixes the
explanation; it is a label, not a replacement for the checked result.

Let W be the permitted-world condition, P the complete enclosing scope, and G the
condition being inspected. W must be consistent before any notice can be concluded.

| Result | Meaning |
| --- | --- |
| `impossible` | P has a replayed permitted witness, but P AND G has none; Warning. |
| `always-true` | P has a replayed permitted witness, but P AND NOT G has none; Information. |
| `varying` | Both sides have replayed permitted witnesses; no diagnostic. |
| `parent-unreachable` | No permitted world satisfies P; no child diagnostic. |
| `unknown` | Required meaning or checking work is unsupported or incomplete; Information (`unanalysed-condition`). Inconsistent assumptions produce only the context Error. |

`within` must describe **all** enclosing conditions, not just the immediate parent's
own condition. The author/lowerer supplies this relation; the checker does not infer
lexical nesting or assume a containing conclusion or sibling requirements. Give an
ancestor its own notice to report its impossibility; children with unreachable
parents then remain quiet. Recursive relations keep their existing meaning.

Each notice has its own semantic identity, even when two notices inspect the same
relation. Findings identify both notice and verification. The notice's declaration
is primary, its condition and enclosing-scope declarations are related, and upstream
origins remain available. Normal program ownership and labeled library fallback
apply. A lowerer can attach the authored condition's origin to the notice.

An unknown notice produces one Information diagnostic at that declaration. Unsupported
dependencies include the blocking cycle's rules as related locations; exhausted limits
name the phase and resource, and deadlines name the phase and deadline. The checker
retains this cause. An inconsistent context gets only its existing Error, and a query
not reached because prerequisite checking failed produces no extra condition diagnostic.
These advisory findings do not change verdicts, completeness, aggregate status or CLI
exit codes. A notice that later becomes decidable keeps the same finding identity.

Selected notices appear in the status summary, including quiet and unknown results.
Each is a separately bounded checker query after obligation checking; exhausting a
notice's allowance cannot spend an obligation's allowance or turn an unknown into a
proof. Its evidence retains complete replayed worlds; ordinary messages omit world
lists. Notices make no automatic rewrite suggestions. Unselected notices are inert
and do not generate unchecked-obligation warnings.

## Selected assumptions

Assumptions have the same cardinality vocabulary as obligations: `at_most_one`,
`at_least_one`, `exactly_one`, and `empty`. Grouping uses the program's resolved
sort domains, including overrides. `group_by: ()` has one global group; an empty
grouping domain has no groups. `empty` takes no grouping argument.

```den
input selected();
relation missing();
missing() :- !selected();
assumption required: empty(missing);
verification check_presence { assumptions: [required]; obligations: []; }
```

The following validation policy is for stable semantics. Completion verifications
use the independent formula-truth checks described [above](#verifications).

A stable assumption's dependency cone must be stratified independently of assumptions.
Positive recursion and layered negation are allowed. A cycle between relation names
is accepted when no negative cycle is reachable from the assumption relation's
ground atoms after independently propagating settled truth to a fixpoint.
One producer with all premises satisfied proves its head true. A non-input atom
with every producer independently dead (or no producer) is false. Each new value
can settle more premises. Structural blocking alone proves neither truth nor
falsity; an unresolved negative cycle stays residual. This happens before admission,
without selected assumptions, input-cardinality reasoning or rewrite proofs. Validation and evaluation of the assumptions use the same specialized view;
original rules remain available for diagnostics and ordinary admission. A cycle outside
that cone remains subject to ordinary admission and reporting. Edits to facts, rules,
resolved domains or `within` eligibility can therefore introduce or remove an invalid
assumption cone. The separate
input-free, relation-stratified restriction on `within` providers is unchanged.

`Corpus::validate_assumptions` and loading classify cones as `RelationStratified` or
`NeedsGrounding`; loading alone does not establish validity in the latter case.
Each run validates the union of assumptions selected by its executed verifications.
Relation-stratified declarations are checked cheaply whether selected or not. An
unselected declaration needing grounding instead gets an `unvalidated-assumption`
Information diagnostic: its ground cone is validated when a verification selects
it. Its evidence state is `not-selected`, distinct from inconclusive; it does not
make the run incomplete. With no verifications, no ground validation runs.

A selected invalid cone produces an `invalid-assumption` Error on its declaration,
with the ground cycle related. Fixed preparation, grounding or validation exhaustion
produces an `unvalidated-assumption` Information diagnostic naming the phase and
resource. Verifications selecting invalid or inconclusive assumptions do not run;
other verifications can still run, but the program is not reported proved.
Selection changes which declarations are validated, not how: validation uses no
assumption's truth, and the same selected declaration has the same meaning regardless
of other selections. Constraints sharing a relation still have distinct declaration
identities. Ground validation remains bounded and may be inconclusive.

Construction clients use `validate_selected_assumption_cones_using` with the run's
requests and a lazy fixed-preparation factory. The explicit all-declaration APIs
(`validate_assumption_cones` and its run/factory variants) remain available.
Request preparation independently enforces validity of its selected restrictions,
including unnamed ones.

Before admission, the checker evaluates these cones without assumptions or rewrites
and conjoins their cardinality conditions into the permitted-world condition W.
W must allow at least one world. Otherwise that verification reports
`inconsistent-assumptions` and checks no obligations; a consistency-only verification
uses the same test. Exhaustion is inconclusive and cancellation aborts the run.
Admission, rewrites, no-meaning analysis, obligation checks, replay and certification
all use this W. Input eligibility and grouping domains do not change with selection.

An `assumed-conclusion` warning appears on the selecting verification when an
assumption constrains an obligation's relation or a relation transitively derived
from it. The assumption and obligation declarations are related locations. The
reverse direction is ordinary assume-guarantee reasoning and does not warn; sharing
inputs, fixed facts or another derived intermediate does not by itself warn.
Warnings do not alter the selected context or its results.

## Meaning

A program's meaning is defined separately for each **permitted input world**: a choice
of eligible input tuples over the finite domains that satisfies the assumptions
selected by the verification being checked. In each world, the derived relations hold
exactly the least fixed point of the rules. Admission, rewrites, no-meaning and
unsupported findings below are therefore per verification: the same program can be
admitted under one verification and unsupported under another, while the meaning of
a fixed world never depends on the verification.

- Positive recursion is admitted.
- A cycle through negation is admitted only with a justification: a proof that the
  negation is redundant under the other premises and the assumptions (for example two
  rules with mutually exclusive guards that each negate the other's head), or a
  certification of one world's meaning. Removing a provably redundant or dead
  producer can also break the cycle. Before Boolean proofs, structural admission
  removes such producers in blocked regions using settled premises and signed-body
  containment, including bounded unfolding of single-producer positive chains.
  Boolean removal can also follow cycle bounds strengthened by guarantees from
  independent exact producers. A cyclic producer is redundant when those bounds
  show that its head is already covered whenever its body could hold. The exact
  covering producers stay present; bounds do not themselves settle cyclic atoms.
  A cyclic premise can also be replaced by a Boolean expression over settled
  facts when a non-circular proof establishes that equivalence under the reading
  rule's guard. The guard remains in force; an unresolved external dependency is
  never assumed absent. The `guarded-settlement` warning identifies the original
  premise, shows its replacement and retained guard, and is advisory for CLI exit
  codes. Full justification is available with `--verbose`.
  Rewrite warnings identify the source rule and its supporting definitions; they
  never authorize edits.
- Otherwise the affected component and everything depending on it is reported as
  **unsupported**, never treated as false, or as **no meaning** where some permitted
  input has no consistent result.
- Obligations are checked over every permitted world. A **counterexample** is reported
  only after concrete replay confirms it; exhausted limits give an explicit
  **inconclusive** outcome.

Cycle diagnostics show concrete arguments, so different instances of the same
generic rules can be distinguished. For example:

```text
Ground dependency cycle (structural; arrows mean "depends on"): p(a) -not-> q(a) -> p(a).
```

`->` is a positive dependency; `-not->` is a negative dependency. The checker retains
one closed path per negative component, not every possible cycle. The path is
structural: it is not an execution trace, a minimal explanation of inconsistency,
or a claim that all its rules are active in the displayed world. A `no-meaning`
finding retains its separate example input observation. Unsupported and inconclusive
region findings can show a cycle without having such a witness. Invalid assumptions
show the retained cycles reachable from their ground cones. Names use canonical
`.den` spelling, including quoted constants and generated helpers.

## Namespaces

- `namespace a::b;` applies to the rest of the file; `namespace a::b { ... }` blocks
  allow several namespaces per file and nest. Namespaces can span files. Top-level
  declarations without a namespace are global. `module a;` is a deprecated alias of
  the file-scoped form. Only `use` lines and comments may precede a file-scoped header.
- Segments are decoded names: `'a::b'` is one segment, `a::b` two.
- `use a::b;` opens names for its file or block. It loads nothing, is not transitive
  and does not open nested namespaces. Code also sees enclosing namespaces.
- Qualified references always start from the global namespace; `::name` selects a
  global declaration. An unqualified name visible from several namespaces is an
  error (inner names do not shadow outer ones).
- All declarations are installed before rules, so files in one namespace can refer to
  each other without `use`. Duplicates are rejected across the whole namespace.

## Programs: `den.root`

A program is defined by a `den.root` JSON manifest:

```json
{"libraries": ["../common/den.root"]}
```

`libraries` lists other manifests by paths relative to this one, each ending in
`den.root`; `{}` means no libraries. A root contains every `.den` file under its folder, stopping
at nested roots. Library roots are included transitively; diamonds and cycles are
visited once. The root's own files are user-owned; reachable library files are
library-owned. There is no implicit root: a `.den` file outside every `den.root` is a
standalone one-file program. Membership never depends on `use`.

## Embedded origins

Origins use MLIR-style locations. Source entries and aliases are file-local and may
be forward-referenced:

```den
p() loc(#positions);
#src = source("file:///example.dsl", view: "dsl", hash: "sha256:ba7816bf…");
#positions = loc(#src { self: 1:1 to 1:4, head: 1:2 to 1:3 });
```

- Coordinates are one-based lines and **Unicode scalar** columns; ranges are
  half-open. Only LF advances a line; CR, BOM and non-BMP characters each count as one
  scalar. A source is identified by URI, view and the SHA-256 of its exact bytes
  (no newline or Unicode normalization).
- Scalar form `loc(#src 1:1 to 1:4)`; several origins `loc(fused[#a 1:1 to 1:2, #b 2:1 to 2:3])`.
  Occurrence maps assign origins per position: `self`, `head`, `head.N`, `body.N`,
  `body.N.M` (zero-based), and `decl.N` for grouped constants. Compact maps
  (`loc(#src { … })`) are equivalent when one source covers every position.
- Undefined, cyclic, duplicate or wrong-kind aliases, malformed hashes and nonexistent
  positions are load errors, including in unused aliases. If a source is missing or
  changed, the loader reports a notice per source and checking continues over the
  current `.den` text.

Every loaded program also has **current `.den` provenance**: every declaration, rule,
atom and term maps to its exact span in the current text, whether or not origins
are embedded. Upstream origins are kept in a separate table.

## Identity

Semantic keys use namespace-qualified declaration identities, never files or source
positions. Rule keys use the rule's namespace, its resolved structure and a duplicate
ordinal. Comments, whitespace, location syntax, moving a declaration between files in
one namespace, and switching between qualified and unqualified spellings of the same
reference do not change keys. Rule order is preserved within a file; cross-file
interleaving is not part of a program's meaning.

## Printing

`ir-text::print` writes an API-built program as `.den` given an explicit file layout.
Names print bare when legal for their kind (constant `i`, variable `I`, integer `1`)
and are qualified only where lookup from the owning namespace would be ambiguous.
Library files go under `library/` with their own root. Output without embedded
origins still reloads with full current-text provenance.

## Commands

```sh
just check-den <folder-or-den.root> [--verification QUALIFIED_NAME] [--json] [--verbose]
just check-den <folder-or-den.root> --timeout-ms 60000 --max-work 100000000
just check-den --help
just export-test-dsl <out-dir> <file.testdsl>…   # export a DSL program as .den
```

`check-den` runs each verification declared in the program and its reachable libraries,
printing its name, selected assumptions and presented diagnostics. Each diagnostic
shows its source URI, one-based line and Unicode-scalar column, kind, message, notes
and labeled related locations. By default, related locations show producing rules,
the checked obligation and upstream origins. Other related entries collapse to
"+N more related locations"; `--verbose` prints the full list. Primary locations,
messages and notes are unchanged by this option. This is a CLI layout choice;
the editor keeps all related information.

`just plan-den <root> --verification NAME --output RELATION` exports an experimental
plan after proving existence and uniqueness in the explicit outputs' original
upstream cone. Selected assumptions still constrain the full input contract.
Outside rules are not analysed and cannot filter away cone alternatives. Plan JSON
version 4 states this scope and its sizes; a plan is conditional on independently
validated permitted inputs, not a whole-program correctness or execution permission.

The default checking engine is BDD. `--engine sat` opts into experimental
original-program stable-model checking: symbolic `empty` and `at_most_one`, and
all input-independent obligations decided by fixed preparation. Symbolic coverage,
exactly-one and notices are explicitly not analysed. Context consistency,
whole-program existence and uniqueness are separate from property results; fixed
structural failures survive unrelated no-meaning cycles. The editor is unchanged.
`--sat-meaning full|uniqueness|none` can deliberately omit meaning phases; omitted
phases are explicitly not analysed and keep the aggregate result incomplete (exit 2).
Individual property results, including fixed structural findings, remain visible.
`--sat-meaning cone` instead checks the union of the selected obligations' upstream
cones. Every permitted input world must have a stable model of that cone, and the
selected obligations are checked over **all cone models**, including ones that
cannot extend through downstream rules. Uniqueness is not required or analysed in
this mode. Exit 0 means cone existence and all selected obligations proved, not
whole-program meaning; human and JSON output name the scope, its atom/rule-instance
sizes, and the unanalysed outside. W still includes every selected assumption and
input restriction. A declaration with no selected obligations checks consistency
and the empty cone. Symbolic coverage/exactly-one remain unanalysed as above.
The SAT engine also folds input literals proved by W before listing components or
checking meaning. Unknown pin queries leave inputs unfixed. Remaining negative
components may be checked by a single split on an exactly-one input group: each
nonempty arm is folded under its member/sibling pins, and all arms must satisfy the
requested meaning phases. Properties remain checked over the parent context.
Human/JSON output includes input-pin statistics and the chosen split with arm results.
`--sat-split RELATION` restricts the candidate choice using ordinary qualified-name
syntax; it never assumes exclusivity. `--sat-max-pin-candidates 0` and
`--sat-max-split-candidates 0` disable the respective optimizations. `--help` lists
the candidate, member and work caps. BDD checking and the editor are unchanged.
The option does not change stable semantics or treat worlds with no stable model
as invalid input worlds. SAT preparation propagates independently settled atoms
before its stratification and meaning checks. It also reports Information notices
for source rules subsumed by independently settled producers or surviving
same-head producers with subset bodies, listing affected head tuples when only some instances are covered and linking supporting rules.
These automatic notices are separate from declared `notice varies` checks;
they do not change verdicts or exit codes, and are not yet published by the editor.
See the [CLI guide](../crates/ir-text/README.md) for SAT limits, result fields and
option compatibility. Existing partial/incomplete exit-code precedence applies.

Verifications follow semantic-key order; diagnostics and related locations follow
source URI and numeric coordinate order, with content
as a tie-breaker. Notes are sorted by text. Library fallback messages retain their
`in <program>:` label. Each verification ends with its status.

Progress is printed and flushed to stderr by default: effective limits, sources,
phase starts and elapsed times, selected declarations, prepared sizes and result
counts. `--no-progress` silences this trace without changing stdout, results or exit
codes, including with `--json`. Progress uses the same phase/size reporter as the
editor. A long phase has no fabricated percentage or heartbeat; checking still
covers obligation and notice queries together.

Phase boundaries also report process memory, distinct from retained cache-byte
accounting. `--profile-memory FILE` creates a new file containing detailed memory
and admission events as JSON lines; it works independently of `--no-progress`.
The stream includes separate grounding, graph/component and key-ordering spans,
structured `progress` records (including sizes before/after admission), and a
terminal `run-end` record with the checker exit code. A missing terminal record
means completion was not observed. Existing `profile` record fields are unchanged.
See [memory profiling](checker-policies.md#memory-profiling) for metric definitions.

`--timeout-ms` sets the cooperative allowance per operation/query, **not** a total
command deadline. Loading and presentation are outside that allowance. Resource
overrides are `--max-atoms`, `--max-rules`, `--max-dependencies`, `--max-work`,
`--max-bdd-variables`, `--max-bdd-nodes`, `--max-bdd-tasks` and
`--max-condition-nodes`. Each accepts a nonnegative integer; zero allows no use of
that resource. Options follow the root. Invalid, overflowing, missing or repeated
values are argument errors. `--help` prints defaults from the checker itself.
Defaults, per-query accounting and inconclusive semantics remain unchanged; these
options do not alter cache retention or separate attribution allowances.
Exhaustion reports retain the subphase and show the effective limit and observed
demand where known. Provider grounding during input-domain preparation is distinguished
from eligible-input enumeration. Counts can include rejected demand and are not
estimates of final size; unknown solver counts are omitted. VS Code exposes the same
controls through `denotate.timeoutMs` and `denotate.limits` (see the
[editor guide](../editors/den/README.md#checker-limits)).

Completion ambiguity progress identifies the current component and whether it is
checking local uniqueness, reachable decision differences, or coupled unresolved
components. It reports component/boundary sizes, SAT variables and clauses before
the solve, and elapsed time afterward. A local `fallback` means that reachability
must still be checked; it is not an ambiguity finding. Acyclic functions of shared
providers need no duplicated equations. Parity/absence of odd cycles proves existence
only, never uniqueness.

Completion component records identify their scope, context (W or W + H), and
pruned/unpruned view. Completion progress explains odd components with bounded signed cycle paths,
source rule locations and the other conjuncts of each producer. Final
`--verbose` and `--json` size reports retain these explanations too.
Negative-edge relation counts and input groups reaching guards help locate
potential split or pruning targets. A guard can disable one producer while an
alternative keeps the edge present. An odd cycle alone is not a no-meaning
finding: the semantic search still determines whether it can occur under the
selected assumptions and context. Omitted examples and partial histograms are
labeled; the number of distinct cycles found is a lower bound.

`--json` retains the previous per-verification `Results: {...}` status summary
instead of human diagnostics. Root/verification headers and configuration notices
remain, so this mode is not a single JSON document. Exit codes are the same in both
modes. `--verbose` has no effect with `--json`. With no verification it prints
`No verification configured` and runs no ground assumption validation by default.
`--validate-all-assumptions` is an authoring aid that validates every declaration,
including unselected ones and programs with no verifications; it does not activate
their constraints. Invalid or inconclusive results make the run incomplete.
`--verification` selects one
declaration using the usual quoted/qualified name syntax; a bare name must be unique
across the closure. Unknown or ambiguous names are errors. Every filtered run is labeled
partial, even if the program contains only one verification. By default only that
verification's assumptions receive ground validation.

Obligations that no verification in the closure selects are listed as unchecked, also
in a filtered run. A verification with `obligations: []` is reported as consistency-only.

Exit codes: **0** for a complete run with conclusive checks, no findings and no unchecked
obligations (a consistency-only notice alone does not fail the run); **1** for findings;
**2** for incomplete, invalid, unconfigured or partial runs, including unchecked
obligations; **3** for filesystem or other operational failures. Incomplete or partial
status takes precedence over findings. The `.den` editor applies the same policy,
checking every verification in the background.

Opt-in `just check-den ROOT --engine sat --completion-prune` checks may report
`completion-pruning` Information findings for
solver-instance simplifications. They name a grounded head, the source producers,
the question scope, and the proving context: `W` (the selected input contract) or
`W+H` (that contract and the hypothesis). Coverage proves the head true in that
scope/context; subsumption makes a producer redundant there. These findings do not
change scopes or declare an authored rule globally redundant, and offer no removal
edit. Detail is bounded with explicit omitted counts; verdicts and exit codes do
not depend on these advisory findings.

`--completion-prune` is off by default. It enables both common-equations pruning
and H-first classification existence; without it the earlier query path and output
are retained. It can cost more than it saves on large programs.

Optional pruning targets odd or locally non-unique loop components. It reports
candidate and considered/proved counts per component, with bounded example heads,
the last attempted head and any cutoff. The CLI prints these summaries and optional
pruning cutoffs even without `--verbose`. A cutoff stops optimization, not checking;
it does not by itself change the semantic verdict. Pruning has its own bounded time
share, reserved fairly across verifications, scopes and W/W+H. Changed rounds
refresh targets and retry proofs. The summary distinguishes `saturated` from
`candidate-cutoff` and `overall-cutoff`; a single completed pass is not saturation.
Acyclic or locally unique heads no longer receive these optimization notices.

Completion checks can opt into bounded input partitions with
`just check-den ROOT --engine sat --completion-split-depth 2`.
`--completion-split-branches N` bounds leaves per question (default 512); depth
defaults to zero, retaining unsplit checking. When enabled, each question first
ranks candidate partitions. Without a verified witness cut it runs unsplit once
with its remaining allowance. Otherwise an unsplit attempt gets a reserved share,
and only an inconclusive result starts the partition. Uncut children still get
residual checking, without further split exploration. Declared or selected at-most-one and
exactly-one input restrictions support value partitions, including derived selected
restrictions with certified one-to-one input equations. Otherwise binary input
splits are available. A rest child keeps other values unknown, and includes absence
for at-most-one groups. All permitted choices remain
covered; Fitting propagation under each choice may cut a loop before parity and
uniqueness checks. A split is a search strategy, not an extra assumption or a change
to meaning. Depth/branch bounds fall back to residual search; solver or deadline
exhaustion stays inconclusive. The CLI reports chosen input values and branch
outcomes, work, elapsed time, cutoffs, and a bounded inventory of candidate splits
with actual edge cuts from tentative Fitting and, when pruning is also enabled,
common-equations proofs under the child assignments. Alternative-producer guards
can therefore suggest a split even when Fitting alone cuts nothing. Branches reuse
W+H proofs only for H-context questions and W proofs for no-H questions; conditional
proofs stay in their branch and descendants. Selected partitions may add
`completion-pruning` findings whose notes and evidence name the branch assignments
(with explicit omissions). Discarded trials are telemetry only. A bounded inventory
of surviving derived guards reports whether their whole upstream is acyclic in that
branch. A derived guard with wholly acyclic upstream in that view can also
be split into true/false cases. Its defining input formula remains a constraint
in each child, even when propagation substitutes the guard. Thus the cases cover
inputs with no completion model too. H-only formulas are used only for H-context
questions; classification existence, which also checks without H, uses W-valid
formulas. A cyclic upstream makes a guard ineligible, including positive cycles.
Per-child trial records report producer/literal removals, pruned heads, settled
target atoms and cut witness edges. The 32-guard telemetry cap is shared among all
children, passing unused slots forward and recording each child's omissions and
inventory completeness. Formula splitting uses the existing opt-in depth/branch
limits; it adds neither forced-atom proofs nor a new semantic assumption.

With completion pruning enabled, an implied positive body condition may be removed
from a solver view even when its producer remains. The `completion-pruning`
finding names the implied condition and the W/W+H or branch context in which the
proof holds. This changes neither authored rules nor scope membership, and offers
no source edit. The structured report distinguishes removed body literals from
removed producer instances.
