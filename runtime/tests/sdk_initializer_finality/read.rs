#[allow(dead_code)]
#[path = "../common/cell_snapshot.rs"]
mod cell_snapshot;

use anyhow::{Context, Result, ensure};
use cell_snapshot::read_tagged_cell;
use noctium_runtime::{artifacts::digest, client::FinalizedReceipt, native_ffi::INVALID_ARGUMENT};
use serde_json::{Value, json};

pub(super) const INSPECT_PLAN_SHA256: &str =
    "2a3fffcb67e6bb6a2d256ec726bd92a4b61f1a40580e1cf40a723441ef869998";

pub(super) fn snapshot(receipt: &FinalizedReceipt, plan: &[u8]) -> Result<Value> {
    let state = &receipt.contract_state;
    let state_digest = digest(state);
    let read = |name| -> Result<Value> {
        let response = read_tagged_cell(plan, state, INSPECT_PLAN_SHA256, &state_digest, name)
            .map_err(|status| {
                anyhow::anyhow!("read finalized {name} Cell: native status {status}")
            })?;
        let value = response.get("value").context("missing native Cell value")?;
        ensure!(
            response == json!({"abiVersion": 1, "kind": "cell", "value": value}),
            "wrong native {name} Cell response"
        );
        Ok(value.clone())
    };
    let amount = read("initialAmount")?;
    let text = amount.as_str().context("initialAmount must be a string")?;
    ensure!(
        text.parse::<u16>()?.to_string() == text,
        "initialAmount must use canonical decimal"
    );
    let spent = read("spent")?
        .as_bool()
        .context("spent must be a boolean")?;

    let changed_digest = |digest: &str| {
        let mut changed = digest.to_owned();
        let replacement = if changed.starts_with('0') { "1" } else { "0" };
        changed.replace_range(..1, replacement);
        changed
    };
    for (plan_sha256, state_sha256) in [
        (changed_digest(INSPECT_PLAN_SHA256), state_digest.clone()),
        (
            INSPECT_PLAN_SHA256.to_owned(),
            changed_digest(&state_digest),
        ),
    ] {
        ensure!(
            read_tagged_cell(plan, state, &plan_sha256, &state_sha256, "spent")
                == Err(INVALID_ARGUMENT),
            "native Cell read accepted a different plan or state digest"
        );
    }
    Ok(json!({"initialAmount": text, "spent": spent}))
}
