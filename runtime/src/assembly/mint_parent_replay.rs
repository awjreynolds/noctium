use super::{CompositionOffer, composition_parents, partition_composition};
use crate::{Db, field_decimal};
use anyhow::{Context, Result};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::{ContractCall, INITIAL_PARAMETERS};
use serde_json::{Value, json};
use std::{fs, ops::Deref, path::PathBuf};

fn public_call(call: &ContractCall<(), Db>) -> Value {
    let claims = call
        .guaranteed_transcript
        .iter()
        .chain(call.fallible_transcript.iter())
        .flat_map(|transcript| transcript.effects.claimed_contract_calls.iter())
        .map(|claim| {
            let (_, target, entry_hash, commitment) = (*claim).deref().into_inner();
            json!({
                "target": target.0.0,
                "entryPointHash": entry_hash.0,
                "communicationCommitment": field_decimal(commitment),
            })
        })
        .collect::<Vec<_>>();
    json!({
        "address": call.address.0.0,
        "entryPointHash": call.entry_point.ep_hash().0,
        "communicationCommitment": field_decimal(call.communication_commitment),
        "claims": claims,
    })
}

#[test]
#[ignore = "requires the public offers from the fresh mint caller replay"]
fn replay_mint_parents() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_MINT_PARENT_DIR").context("set NOCTIUM_MINT_PARENT_DIR")?,
    );
    let read_offer = |name: &str| -> Result<CompositionOffer> {
        let bytes = fs::read(directory.join(name)).with_context(|| format!("reading {name}"))?;
        CompositionOffer::from_public_bytes(&bytes).with_context(|| format!("decoding {name}"))
    };
    let linked = partition_composition(
        &[read_offer("caller.offer")?, read_offer("mint.offer")?],
        &INITIAL_PARAMETERS,
    )
    .context("partitioning linked caller and mint")?;
    let burn = partition_composition(&[read_offer("burn.offer")?], &INITIAL_PARAMETERS)
        .context("partitioning standalone burn")?;
    let changed = partition_composition(&[read_offer("changed.offer")?], &INITIAL_PARAMETERS)
        .context("partitioning standalone mint with changed commitment")?;
    let [caller, mint] = linked.calls.as_slice() else {
        anyhow::bail!("expected linked caller and mint calls")
    };
    let burn = &burn.calls[0];
    let changed = &changed.calls[0];

    let mut reentry = caller.clone();
    reentry.address = mint.address;
    let mut target = mint.clone();
    target.address = ContractAddress(HashOutput([0xab; 32]));
    assert_ne!(target.address, caller.address);
    assert_ne!(target.address, mint.address);

    let cases = [
        ("linked", [caller, mint]),
        ("reversed", [mint, caller]),
        ("selector", [caller, burn]),
        ("commitment", [caller, changed]),
        ("duplicate", [mint, mint]),
        ("independent", [mint, changed]),
        ("reentry", [&reentry, mint]),
        ("target", [caller, &target]),
    ]
    .map(|(name, calls)| {
        json!({
            "name": name,
            "first": public_call(calls[0]),
            "second": public_call(calls[1]),
            "parents": composition_parents(&calls).ok(),
        })
    });
    let output = fs::File::create_new(directory.join("parents.json"))?;
    serde_json::to_writer_pretty(output, &cases).context("writing parents.json")
}
