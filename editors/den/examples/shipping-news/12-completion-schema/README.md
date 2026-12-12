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

**Term-read contract.** Once a field is known to be given on a path, a
classification term may inspect what was carried. The field may be absent
or have an invalid value. Every permitted assignment is classified, including
one outside the recognition hypothesis H. Reading a broken seal is how a bonded
shipment is rejected. Once rejection has been established, the plan may end
that path. A task argument that requires a validated seal would depend on an
additional validation fact. That stronger requirement belongs at that consumer.

The second rule preserves this contract for a self-reading format. When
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
The comparison still reads the carried value and returns false.

Designating `expected` for the planner grants a chosen expectation the same
permission: where recognition fails, it needs no active supplying block. The
planner plans this example the same way without the second rule. The checker
reads the program as written, so the rule is what states the contract there.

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
- **Reads.** Check that term comparisons use the workspace value once a
  received field is expected, including on paths that may reject. For a
  computed source, the task's guard and output declaration decide whether
  it supplies a value. A conditional output also needs its emission fact.
  A child term can then read the value supplied by a parent task.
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
- **Planning.** Put the global recognition fact in the verification as
  `hypothesis: recognized;`. Permit the planner to settle a field
  expectation under H with `--hypothesis-settles expected`. These are the
  only two settings needed in this lesson. The planner checks H itself
  separately. Listing H again in `--hypothesis-settles` has no effect.
  The guarded-schema zoo fixture also designates `format_recognized(F)`
  (CLI argument `format_recognized`). That fact says **which format**
  matches and participates in the format/engagement cycle. Its global
  hypothesis `recognized()` says **some leaf format** matches. Each
  designation authorizes a proof attempt under the existing equations.

First check one accepted assignment and a near miss with the same tag, then a
child whose term reads a parent's result. For a larger synthetic forest,
use the [guarded-schema rehearsal](../../../../../scripts/SHAPE-ZOO.md#guarded-schema-completion).
