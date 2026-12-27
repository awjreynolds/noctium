use serde::Serialize;
use serde_json::{Map, Value as Json, json};

/// A finalized receipt as a record keeps it, with contract states in hexadecimal.
pub fn recorded(receipt: &impl Serialize) -> Map<String, Json> {
    let Json::Object(mut fields) = serde_json::to_value(receipt).unwrap() else {
        panic!("a receipt is a JSON object");
    };
    let state = fields.remove("contractState").unwrap();
    fields.insert("contractStateHex".into(), hexadecimal(state));
    if let Some(Json::Object(states)) = fields.remove("secondaryStates") {
        let states: Map<String, Json> = states
            .into_iter()
            .map(|(address, state)| (address, hexadecimal(state)))
            .collect();
        fields.insert("secondaryStatesHex".into(), states.into());
    }
    fields
}

fn hexadecimal(bytes: Json) -> Json {
    let bytes: Vec<u8> = serde_json::from_value(bytes).unwrap();
    json!(hex::encode(bytes))
}
