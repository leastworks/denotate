# 12. Lower a self-reading format for a completion plan

Start here when a format supplies a field that its own terms inspect. Lower
the format, the field expectation and the observed value as ordinary
relations. Use a completion verification with a recognition hypothesis.
For fields with computed sources, also read [lesson 10, “Make availability derived”](../10-computed-values/README.md#make-availability-derived).

## A rule the lowerer can emit

```text
always supply service
format Ordinary matches when service = standard
format Customs matches when service = bonded and seal = intact
    supply seal
```

The lowerer emits two supply declarations, the block activation rules and the
two format terms. A small library turns those declarations into expectations
and workspace values. The library needs no special case for the service tag.
See the complete [program](program.den).

```den
expected(F) :- supplies(B, F), active(B);
expected(F) :- supplies(_, F), expected(F), !recognized();
element_value(F, V) :- expected(F), carried(F, V);
```

The second rule encodes a specific DSL contract: a term may inspect an
expected field even if its value ultimately disqualifies the format. When
`recognized()` is true, that rule is inactive. When recognition fails, a
declared field's expectation may remain true. This permits a choice and does
not require every declared field to be expected. Use this rule only for a
relation with that meaning. A validated field, matching format, applicable
task or emitted value has a different contract.

| Carried service | Carried seal | Classification |
| --- | --- | --- |
| standard | any or absent | Ordinary |
| bonded | intact | Customs |
| bonded | broken, other or absent | Rejected after the seal comparison |
| other or absent | any or absent | Rejected |

Why does the second rule matter? Consider a path on which Customs is the only
possible match. Assuming recognition, the seal is expected. To use that choice,
the planner also checks that it is possible **for every permitted assignment on
the path**, with recognition left open and earlier choices retained. With a
broken seal, no format matches and no supplying block for the seal is active.
The second rule permits `expected(seal)` to remain true on that assignment.
The comparison still reads the carried value and returns false. Removing just
the second rule makes that choice impossible and planning this example ends
unresolved.

## Run the checker, then the planner

From the repository root:

```sh
lesson=editors/den/examples/shipping-news/12-completion-schema
just check-den "$lesson" --engine sat
just plan-den "$lesson" --verification shipments --hypothesis-settles expected
```

The checker reports both accepted and rejected assignments, no classification
ambiguity or no-meaning, and a proved verification. The planner exports a ready
v8 plan. The tutorial test compares all 16 permitted assignments with the
table and checker, in both execution orders.

## Before running a larger lowering

- **Inputs.** Bound observations by static candidate tuples. Here only fields
  declared as supplied can be received. Before shrinking an existing input
  domain, check every use of the raw relation, including selected assumptions.
  Apply scalar cardinality only to scalar fields. Repeated
  fields can contain several members at once.
- **Reads.** Have terms read the derived workspace value. Keep message values
  behind their field expectation. Keep task results behind the writer's
  applicability and, for conditional outputs, emission. A parent task can
  feed a child's term. Preserve which member is read or written when the DSL
  distinguishes members. An observed or guessed result alone establishes no
  write.
- **Conditions and declarations.** If presence is defined as having any
  workspace value, a comparison with a particular value already establishes
  presence. Lower “present and intact” to the one value test. Emit static
  writer declarations directly: whole field or listed members, required or
  conditional output. Runtime guards still decide whether a write occurs.
- **Verification.** Choose H to express the intended recognition boundary.
  If matching a leaf and passing its later constraints are separate in the
  DSL, preserve that distinction. Select observable decision relations for
  determinacy. Keep selected input assumptions for genuine input contracts.
  A hypothesis leaves rejecting assignments available for inspection. An
  always-true assumption added solely to request a stratification check on a
  relation can be dropped from the completion lowering. A real coverage or
  consistency requirement belongs in an explicit obligation.
- **Planning.** Identify the relations eligible for direct settlement under
  H, and pass each with `--hypothesis-settles`. This lesson needs only
  `expected`. The guarded-schema zoo example also designates
  `format_recognized` because its format and engagement rules depend on each
  other. Choose from the actual rules. The option authorizes a proof attempt
  and leaves the completion equations unchanged.

First check one accepted assignment and a near miss with the same tag, then a
child whose term reads a parent's result. For a larger synthetic forest,
use the [guarded-schema rehearsal](../../../../../scripts/SHAPE-ZOO.md#guarded-schema-completion).
