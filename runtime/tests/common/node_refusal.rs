use anyhow::{Context, Result, ensure};
use noctium_runtime::localnet::Rpc;
use serde_json::{Value as Json, json};
use std::time::Duration;

/// Sends a sealed transaction to the node itself, past the checks of this library, and
/// returns the node's error. An accepted transaction is a failure.
pub fn node_refusal(endpoint: &str, finalized_hash: &str, transaction: &[u8]) -> Result<Json> {
    let timeout = Duration::from_secs(30);
    let extrinsic = Rpc::new(endpoint, timeout, 64 * 1024 * 1024)?
        .metadata(finalized_hash)?
        .extrinsic(transaction)?;
    let request = json!({"jsonrpc":"2.0", "id":1, "method":"author_submitExtrinsic",
        "params":[format!("0x{}", hex::encode(extrinsic))]});
    let answer: Json = reqwest::blocking::Client::builder()
        .no_proxy()
        .timeout(timeout)
        .build()?
        .post(endpoint)
        .json(&request)
        .send()?
        .json()?;
    ensure!(
        answer.get("result").is_none(),
        "the node accepted the transaction: {answer}"
    );
    let error = answer
        .get("error")
        .filter(|error| error.is_object())
        .context("the node gave no error")?;
    Ok(error.clone())
}
