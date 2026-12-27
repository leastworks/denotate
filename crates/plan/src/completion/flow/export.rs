use super::*;
use crate::export::{atom, expression, object, qualified};
use serde_json::{Value, json};

fn atoms(keys: &BTreeSet<AtomKey>) -> Value {
    Value::Array(keys.iter().map(atom).collect())
}
fn rules(keys: &BTreeSet<RuleKey>) -> Value {
    Value::Array(keys.iter().map(crate::export::rule).collect())
}
fn steps(steps: &[Step]) -> Value {
    Value::Array(
        steps
            .iter()
            .map(|s| match s {
                Step::Compute {
                    fact,
                    expression: e,
                    prerequisites,
                    definition,
                    sources,
                    covered,
                    implied,
                } => object([
                    ("kind", json!("compute")),
                    ("fact", atom(fact)),
                    ("expression", expression(e)),
                    ("prerequisites", atoms(prerequisites)),
                    ("definition", expression(definition)),
                    ("sources", rules(sources)),
                    ("covered", rules(covered)),
                    (
                        "implied",
                        Value::Array(
                            implied
                                .iter()
                                .map(|(rule, premises)| {
                                    json!({
                                        "rule": crate::export::rule(rule),
                                        "premises": premises
                                            .iter()
                                            .map(|(a, v)| json!({"fact": atom(a), "value": v}))
                                            .collect::<Vec<_>>(),
                                    })
                                })
                                .collect(),
                        ),
                    ),
                ]),
                Step::Settle {
                    fact,
                    value,
                    hypothesis,
                    promised,
                    prerequisites,
                    definition,
                    sources,
                } => object([
                    ("kind", json!("settle")),
                    ("fact", atom(fact)),
                    ("value", json!(value)),
                    (
                        "under",
                        json!(if *hypothesis { "hypothesis" } else { "path" }),
                    ),
                    // Check 2 trusted as the lowering's promise, not proved.
                    ("promised", json!(promised)),
                    ("prerequisites", atoms(prerequisites)),
                    ("definition", expression(definition)),
                    ("sources", rules(sources)),
                ]),
                Step::Join {
                    on,
                    when_true,
                    when_false,
                    supplies,
                    prerequisites,
                } => object([
                    ("kind", json!("join")),
                    ("on", atom(on)),
                    (
                        "then",
                        when_true.as_deref().map_or(Value::Null, self::steps),
                    ),
                    (
                        "else",
                        when_false.as_deref().map_or(Value::Null, self::steps),
                    ),
                    ("supplies", atoms(supplies)),
                    ("prerequisites", atoms(prerequisites)),
                ]),
            })
            .collect(),
    )
}
fn block(b: &Block) -> Value {
    let end = match &b.end {
        End::Complete => json!({"kind":"complete"}),
        End::Rejected => json!({"kind":"rejected"}),
        End::Branch {
            on,
            when_true,
            when_false,
        } => object([
            ("kind", json!("branch")),
            ("on", atom(on)),
            ("then", when_true.as_deref().map_or(Value::Null, block)),
            ("else", when_false.as_deref().map_or(Value::Null, block)),
        ]),
    };
    object([("steps", steps(&b.steps)), ("end", end)])
}
impl Plan {
    pub fn to_json(&self) -> Value {
        let mut j = json!({"version":10,"state":"ready","semantics":"completion",
            "verification":qualified(&self.verification.0),
            "hypothesis":self.hypothesis.as_ref().map(atom),
            "contract":"caller-certified W; one run per permitted input assignment follows one path of the tree; a step runs once its prerequisites are settled; compute evaluates the fact's rules on the path from its prerequisites and inputs alone, which decide its definition (a settled literal that eliminates a sibling rule is a prerequisite); settle gives a value proved for every run reaching it (under the hypothesis for designated facts); a join runs the arm for the computed value of its fact and supplies the listed facts to the rest of its block, keeping the arm's other values private; a designated fact's rules listed under leftOut are not part of its definition: each reads the hypothesis negatively and the fact itself positively, so it is dead on every accepted run and supports only a value the other rules give; a compute step's covered rules are left out of its definition on that path because each is covered under the hypothesis there; a run that rejects may carry values that contradict rules left out under the hypothesis (leftOut or covered), directly or through facts proved on the whole program, while every compute step still agrees with its own definition; a compute step's implied premises are left out of its definition because its other premises imply them on that path, so its value equals its authored rules on every run; complete settles every derived fact; rejected ends a run whose path has no interpretation of the hypothesis's cone with the hypothesis, recording it false, and later facts may stay unset; the run accepts exactly when the hypothesis is true",
            "assumptions":self.assumptions.iter().map(|a|qualified(&a.0)).collect::<Vec<_>>(),
            "inputs":self.inputs.iter().map(atom).collect::<Vec<_>>(),
            "facts":self.facts.len(),
            "leftOut":self.left_out.iter().map(|(f, r)| json!({"fact":atom(f),"rules":rules(r)})).collect::<Vec<_>>(),
            "size":{"splits":self.splits()}
        });
        j["plan"] = block(&self.root);
        j
    }
}
