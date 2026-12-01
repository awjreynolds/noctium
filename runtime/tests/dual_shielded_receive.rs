#![cfg(feature = "zkir-321")]

use base_crypto::{fab::AlignedValue, hash::HashOutput};
use coin_structure::{
    coin::{Info as ShieldedCoinInfo, Nonce, ShieldedTokenType},
    contract::ContractAddress,
    transfer::Recipient,
};
use futures::executor::block_on;
use noctium_runtime::{
    Plan, check, create_state, prepare_with_context,
    proof::TrustedParameters, zkir::IrSource,
};
use onchain_runtime::{context::QueryContext, state::StateValue};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use storage::arena::Sp;
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Zkir},
};

const NONCE_A: [u8; 32] = [2; 32];
const NONCE_B: [u8; 32] = [3; 32];
const COLOR: [u8; 32] = [1; 32];
const ADDRESS: [u8; 32] = [0; 32];
const SRS_SHA256: &str = "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244";

fn bytes_json(bytes: &[u8; 32]) -> Json {
    json!({"kind":"bytes", "values":bytes.iter().copied().map(u64::from).collect::<Vec<_>>()})
}

fn coin(nonce: [u8; 32], value: u128) -> ShieldedCoinInfo {
    ShieldedCoinInfo {
        nonce: Nonce(HashOutput(nonce)),
        type_: ShieldedTokenType(HashOutput(COLOR)),
        value,
    }
}

fn inputs(nonce_b: [u8; 32], amount_b: u128) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("nonceA".into(), bytes_json(&NONCE_A)),
        ("nonceB".into(), bytes_json(&nonce_b)),
        ("color".into(), bytes_json(&COLOR)),
        ("amountA".into(), json!("5")),
        ("amountB".into(), json!(amount_b.to_string())),
    ])
}

#[test]
#[ignore = "requires fresh dual-receive artifacts and pinned K14 SRS"]
fn dual_receive_binds_two_bookings_and_native_proof() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_DUAL_SHIELDED_RECEIVE_ARTIFACT")?);
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("DualShieldedReceive.receiveTwo.impact.json"),
    )?)?;
    let circuit = IrSource::load(fs::File::open(
        directory.join("DualShieldedReceive.receiveTwo.zkir"),
    )?)?;
    assert!(plan.circuit.outputs.is_empty());
    let first = coin(NONCE_A, 5);
    let second = coin(NONCE_B, 7);
    let owner = ContractAddress(HashOutput(ADDRESS));
    let first_commitment = first.commitment(&Recipient::Contract(owner));
    let second_commitment = second.commitment(&Recipient::Contract(owner));
    assert_eq!(hex::encode(first_commitment.0.0),
        "84a93c4d7971bb71252e9b01a8cc75f4daffdcac90c25c3d3ea484a1b6eae3a0");
    assert_eq!(hex::encode(second_commitment.0.0),
        "18223d0039cff09052561c92a663fc4fee14698372abf7fe1d15dbe201bf02a2");

    let initial_state = create_state(&plan, &BTreeMap::from([("pot".into(), json!([]))]))?;
    let mut context = QueryContext::new(initial_state, owner);
    context.call_context.com_indices = context
        .call_context
        .com_indices
        .insert(first_commitment.clone(), 0)
        .insert(second_commitment.clone(), 1);
    let execution = prepare_with_context(
        &plan,
        &inputs(NONCE_B, 7),
        context.clone(),
        &ledger::structure::INITIAL_PARAMETERS,
    )?;
    let receives = &execution.after.effects.claimed_shielded_receives;
    assert_eq!(receives.size(), 2);
    assert!(receives.iter().any(|entry| **entry == first_commitment));
    assert!(receives.iter().any(|entry| **entry == second_commitment));
    assert_eq!(execution.after.effects.claimed_nullifiers.size(), 0);
    assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 0);
    assert_eq!(execution.after.qualify(&first), Some(first.qualify(0)));
    assert_eq!(execution.after.qualify(&second), Some(second.qualify(1)));
    let StateValue::Array(slots) = execution.after.state.get_ref() else {
        panic!("expected dual-receive state array")
    };
    let StateValue::Map(coins) = slots.get(0).unwrap() else {
        panic!("expected dual-receive coin Map")
    };
    assert_eq!(coins.size(), 2);
    assert_eq!(
        coins.get(&AlignedValue::from(first.nonce)).as_deref(),
        Some(&StateValue::Cell(Sp::new(AlignedValue::from(first.qualify(0)))))
    );
    assert_eq!(
        coins.get(&AlignedValue::from(second.nonce)).as_deref(),
        Some(&StateValue::Cell(Sp::new(AlignedValue::from(second.qualify(1)))))
    );
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);

    for changed in [inputs(NONCE_A, 5), inputs(NONCE_B, 8), inputs([4; 32], 7)] {
        assert!(prepare_with_context(
            &plan,
            &changed,
            context.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .is_err());
    }
    let StateValue::Array(original_slots) = context.state.get_ref() else {
        panic!("expected original state array")
    };
    let StateValue::Map(original_coins) = original_slots.get(0).unwrap() else {
        panic!("expected original coin Map")
    };
    assert_eq!(original_coins.size(), 0);
    assert_eq!(context.effects.claimed_shielded_receives.size(), 0);

    let srs = fs::read(env::var("NOCTIUM_DUAL_RECEIVE_K14_SRS")?)?;
    let trusted = TrustedParameters::from_bytes(&srs, 14, SRS_SHA256)?;
    assert_eq!(circuit.k(), 14);
    let verifier_parameters = ParamsVerifier::read(srs.as_slice())?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&trusted))?;
    let (proof, statement, activity) =
        block_on(circuit.prove(OsRng, &trusted, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    let (binding, _) = execution.preimage.communications_commitment.as_ref().unwrap();
    assert_eq!(statement.get(1), Some(binding));
    let mut altered = statement;
    altered[1] = *binding + Fr::from(1u64);
    assert!(verifier_key.verify(&verifier_parameters, &proof, altered.into_iter()).is_err());
    Ok(())
}
