use super::call::InspectMaterial;
use anyhow::{Context, Result, ensure};
use coin_structure::contract::ContractAddress;
use ledger::structure::LedgerParameters;
use noctium_runtime::{
    Db, check,
    deployment_audit::{decode, encode},
    localnet::Node,
    prepare,
};
use onchain_runtime::state::ContractState;
use serde_json::json;
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

#[derive(Debug)]
pub(super) enum InspectRefusal {
    CallNotAllowed,
    AlreadySpent,
}

pub(super) fn check_refusal(
    node: &Node,
    address: ContractAddress,
    material: &InspectMaterial,
    parameters: &LedgerParameters,
    finalized: &[u8],
    seed: u64,
    refusal: InspectRefusal,
) -> Result<()> {
    let address_hex = hex::encode(address.0.0);
    let before = node.finalized_contract_state(&address_hex)?;
    ensure!(
        before.bytes == finalized,
        "{refusal:?}: state differs from the finalized receipt"
    );
    let state: ContractState<Db> = decode(&before.bytes)?;
    let (allow_call, spent) = match refusal {
        InspectRefusal::CallNotAllowed => (false, false),
        InspectRefusal::AlreadySpent => (true, true),
    };
    let execution = prepare(
        &material.plan,
        &BTreeMap::from([("allowCall".into(), json!(allow_call))]),
        &state.data,
        parameters,
        address,
    )
    .with_context(|| format!("{refusal:?}: prepare inspect from finalized state"))?;

    let f = Fr::from;
    let preimage = &execution.preimage;
    ensure!(
        preimage.public_transcript_outputs
            == [u64::from(allow_call), seed, u64::from(spent)].map(f)
            && preimage.public_transcript_inputs.len() == 38,
        "{refusal:?}: wrong permission, amount or spent read"
    );
    // A generic preimage error alone does not identify the failing guard.
    // Correct only that guard's reads on a copy and require a valid circuit.
    let mut control = preimage.clone();
    match refusal {
        InspectRefusal::CallNotAllowed => {
            for slot in [4, 8] {
                ensure!(
                    control.public_transcript_inputs[slot] == f(0u64),
                    "permission slot"
                );
                control.public_transcript_inputs[slot] = f(1u64);
            }
            control.public_transcript_outputs[0] = f(1u64);
        }
        InspectRefusal::AlreadySpent => {
            ensure!(
                control.public_transcript_inputs[26] == f(1u64),
                "spent slot"
            );
            control.public_transcript_inputs[26] = f(0u64);
            control.public_transcript_outputs[2] = f(0u64);
        }
    }
    ensure!(
        control.check(&material.circuit)? == [None; 11],
        "inspect guard control"
    );
    let error = check(&execution, &material.circuit)
        .err()
        .with_context(|| format!("{refusal:?}: circuit accepted inspect"))?;
    ensure!(
        error.to_string() == "native circuit assertion or preimage check failed",
        "{refusal:?}: unexpected checker error: {error}"
    );
    ensure!(
        encode(&state)? == before.bytes,
        "{refusal:?}: changed the supplied contract state"
    );
    let after = node.finalized_contract_state(&address_hex)?;
    ensure!(
        after.bytes == before.bytes,
        "{refusal:?}: changed finalized contract state"
    );
    Ok(())
}
