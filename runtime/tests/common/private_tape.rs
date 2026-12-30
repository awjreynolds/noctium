use anyhow::{Context, Result};
use serde_json::Value as Json;
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

pub type Fields = BTreeMap<String, Json>;

pub fn carries(tape: &[Fr], inputs: &Fields) -> Result<bool> {
    let mut requested = vec![];
    for input in inputs.values() {
        for byte in input["values"].as_array().context("a byte input")? {
            requested.push(Fr::from(byte.as_u64().context("a byte")?));
        }
    }
    Ok(tape == requested)
}
