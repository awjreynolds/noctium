use anyhow::Result;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{fs, path::PathBuf};

const RESULT_ID: &str = "Noctium.Midnight.ShieldedSendResult";
const MAYBE_ID: &str = "Noctium.Midnight.MaybeShieldedCoinInfo";
const COIN_ID: &str = "Noctium.Midnight.ShieldedCoinInfo";
pub(super) const UINT128_MAX: &str = "340282366920938463463374607431768211455";
pub(super) fn oracle() -> Result<Json> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests");
    let fixture: Json = serde_json::from_slice(&fs::read(
        root.join("fixtures/shielded-send-result/compact-0.36.1.json"),
    )?)?;
    assert_eq!(
        fixture["sourceSha256"],
        hex::encode(Sha256::digest(fs::read(
            root.join("compact/ShieldedSendResult.compact")
        )?))
    );
    assert_eq!(fixture["cases"].as_array().unwrap().len(), 9);
    Ok(fixture)
}

fn bytes(hex_value: &str) -> Json {
    json!({"kind":"bytes", "values":hex::decode(hex_value).unwrap()})
}

fn coin(value: &Json) -> Json {
    json!({
        "kind":"struct", "id":COIN_ID, "fields":[
            {"name":"nonce", "value":bytes(value["nonce"].as_str().unwrap())},
            {"name":"color", "value":bytes(value["color"].as_str().unwrap())},
            {"name":"value", "value":{
                "kind":"uint", "maximum":UINT128_MAX, "value":value["value"]
            }}
        ]
    })
}

pub(super) fn result_value(result: &Json) -> Json {
    json!({
        "kind":"struct", "id":RESULT_ID, "fields":[
            {"name":"change", "value":{
                "kind":"struct", "id":MAYBE_ID, "fields":[
                    {"name":"is_some", "value":{
                        "kind":"bool", "value":result["change"]["is_some"]
                    }},
                    {"name":"value", "value":coin(&result["change"]["value"])}
                ]
            }},
            {"name":"sent", "value":coin(&result["sent"])}
        ]
    })
}
