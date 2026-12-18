//! Test-only correlation of a single-action receipt with its author RPC
//! payload and inclusion slot. The outer extrinsic is unsigned in this profile.
use super::{BoundTransaction, CONTRACT_SEGMENT, FinalizedReceipt, Node, SealedTransaction};
use crate::localnet::{hex_bytes, native_decode};
use anyhow::{Context, Result, ensure};
use blake2::{Blake2b, Digest, digest::consts::U32};
use ledger::structure::{ContractAction, Transaction};
use parity_scale_codec::{Compact, Decode};
use serde_json::{Value, json};

pub(super) fn check(
    node: &Node,
    bound: &BoundTransaction,
    receipt: &FinalizedReceipt,
    step: &str,
) -> Result<Value> {
    bound.check_receipt(receipt)?;
    super::receipt_block_hashes_match_node(node, receipt)?;
    let sealed: SealedTransaction = native_decode(bound.bytes())?;
    let Transaction::Standard(tx) = sealed else {
        anyhow::bail!("expected standard transaction");
    };
    let intent = tx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("missing contract intent")?;
    ensure!(intent.actions.len() == 1, "expected one contract action");
    let action = intent
        .actions
        .iter_deref()
        .next()
        .context("missing action")?;
    let (operation, address) = match (step, action) {
        ("deployment", ContractAction::Deploy(deploy)) => ("deploy", deploy.address()),
        ("initialization", ContractAction::Call(call))
            if call.entry_point.0.as_slice() == b"initializeOwners" =>
        {
            ("initializeOwners", call.address)
        }
        ("first-call" | "second-call", ContractAction::Call(call))
            if call.entry_point.0.as_slice() == b"tip" =>
        {
            ("tip", call.address)
        }
        _ => anyhow::bail!("unexpected ordered contract action"),
    };
    ensure!(
        hex::encode(address.0.0) == receipt.contract_address,
        "action address mismatch"
    );
    let block = node.rpc.call(
        "chain_getBlock",
        json!([format!("0x{}", receipt.block_hash)]),
    )?;
    let slot = block["block"]["extrinsics"]
        .get(receipt.extrinsic_index as usize)
        .context("missing receipt extrinsic")?;
    let bytes = hex_bytes(slot)?;
    let expected = node.metadata.extrinsic(bound.bytes())?;
    ensure!(bytes == expected, "different author RPC payload");
    let mut input = bytes.as_slice();
    let length = Compact::<u32>::decode(&mut input)?.0 as usize;
    ensure!(
        length == input.len() && input.first() == Some(&4),
        "expected unsigned v4 envelope"
    );
    let hash = hex::encode(Blake2b::<U32>::digest(&bytes));
    ensure!(
        hash == receipt.extrinsic_hash,
        "author payload hash mismatch"
    );
    Ok(json!({
        "operation": operation,
        "actionIndex": 0,
        "outcome": "TxApplied",
        "authorPayloadBlake2b256": hash,
        "outerExtrinsic": "unsigned-v4"
    }))
}
