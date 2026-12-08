use super::*;
use crate::export::{atom, expression, nodes_json, object, qualified};
use serde_json::{Value, json};
// Children are built once and moved into their parents (`object`): `json!`
// would serialize each subtree again at every ancestor.
fn terminal(t: &Terminal) -> Value {
    match t {
        Terminal::Accept => json!({"kind":"accept"}),
        Terminal::Reject => json!({"kind":"reject"}),
        Terminal::Test(h) => object([("kind", json!("classify")), ("on", atom(h))]),
    }
}
fn region(r: &Region) -> Value {
    let next = match &r.next {
        Next::Split {
            on,
            then,
            otherwise,
        } => object([
            ("kind", json!("split")),
            ("on", atom(on)),
            ("then", region(then)),
            ("else", region(otherwise)),
        ]),
        Next::Leaf {
            checks,
            terminal: t,
            accepted: a,
        } => object([
            ("kind", json!("leaf")),
            (
                "checks",
                Value::Array(
                    checks
                        .iter()
                        .map(|c| {
                            object([
                                ("atom", atom(&c.atom)),
                                ("value", json!(c.value)),
                                ("definition", expression(&c.definition)),
                            ])
                        })
                        .collect(),
                ),
            ),
            ("terminal", terminal(t)),
            ("accepted", a.as_deref().map_or(Value::Null, accepted)),
        ]),
    };
    object([
        ("nodes", nodes_json(&r.nodes, &json!("unset"))),
        ("next", next),
    ])
}
fn accepted(a: &Accepted) -> Value {
    let next = match &a.next {
        AcceptedNext::Return => json!({"kind":"return"}),
        AcceptedNext::Unreachable => json!({"kind":"unreachable"}),
        AcceptedNext::Split {
            on,
            then,
            otherwise,
        } => object([
            ("kind", json!("split")),
            ("on", atom(on)),
            ("then", accepted(then)),
            ("else", accepted(otherwise)),
        ]),
    };
    object([
        ("nodes", nodes_json(&a.nodes, &json!("unset"))),
        ("next", next),
    ])
}
impl Plan {
    pub fn to_json(&self) -> Value {
        let mut j = json!({"version":7,"state":"ready","semantics":"completion",
            "verification":qualified(&self.verification.0),"hypothesis":self.hypothesis.as_ref().map(atom),
            "decisions":self.decisions.as_ref().map(|rs| rs.iter().map(|r| {
                atom(&AtomKey { relation: r.clone(), arguments: vec![] })["relation"].clone()
            }).collect::<Vec<_>>()),
            "contract":"caller-certified W; on every permitted observation the plan accepts exactly when a classification interpretation with H exists (unique on the decisions), rejects otherwise (genuine rejection or invalid input), and returns the unique requested values when it accepts; outside output scopes not analysed; every derived fact leading to a requested output that an accepted path settles has a node on that path; the facts of C(H) are recorded whatever the request; node inputs also retain the waits from live rules, which every valid order of ready nodes honors, except that before acceptance a constant the checker proves for a cyclic fact under H has no waits and may resolve true on a message that its definition check then rejects; a split node in an accepted region is a join: it runs the arm its input selects, then supplies the facts it lists to the rest of its region, which runs once (their values may differ by arm; the arm's other values stay private)",
            "assumptions":self.assumptions.iter().map(|a|qualified(&a.0)).collect::<Vec<_>>(),
            "inputs":self.inputs.iter().map(atom).collect::<Vec<_>>(),
            "producedInputs":self.produced_inputs.iter().map(atom).collect::<Vec<_>>(),
            "outputs":self.outputs.iter().map(|(a,p)|json!({"atom":atom(a),"priority":p})).collect::<Vec<_>>(),
            "meaningScope":{"kind":"completion-live-cones","classificationAtoms":self.classification_scope,"outputUnionAtoms":self.output_scope,"outsideAnalysed":false},
            "size":{"computations":self.nodes().len(),"schedulingSplits":self.splits(),"joins":self.joins()}
        });
        j["plan"] = region(&self.root);
        j
    }
}
