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
                } => object([
                    ("kind", json!("compute")),
                    ("fact", atom(fact)),
                    ("expression", expression(e)),
                    ("prerequisites", atoms(prerequisites)),
                    ("definition", expression(definition)),
                    ("sources", rules(sources)),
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
        let mut j = json!({"version":8,"state":"ready","semantics":"completion",
            "verification":qualified(&self.verification.0),
            "hypothesis":self.hypothesis.as_ref().map(atom),
            "contract":"caller-certified W; one run per permitted input assignment follows one path of the tree; a step runs once its prerequisites are settled; compute evaluates the fact's rules on the path from its prerequisites and inputs alone, which decide its definition (a settled literal that eliminates a sibling rule is a prerequisite); settle gives a value proved for every run reaching it (under the hypothesis for designated facts); a join runs the arm for the computed value of its fact and supplies the listed facts to the rest of its block, keeping the arm's other values private; complete settles every derived fact; rejected ends a run whose path has no interpretation of the hypothesis's cone with the hypothesis, recording it false, and later facts may stay unset; the run accepts exactly when the hypothesis is true",
            "assumptions":self.assumptions.iter().map(|a|qualified(&a.0)).collect::<Vec<_>>(),
            "inputs":self.inputs.iter().map(atom).collect::<Vec<_>>(),
            "facts":self.facts.len(),
            "size":{"splits":self.splits()}
        });
        j["plan"] = block(&self.root);
        j
    }
}
