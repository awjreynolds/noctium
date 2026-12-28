//! Regenerate the public ScalarWitness verifier from the emitted CALL and K9 parameters.
//! The retained ledger states do not authenticate any deployment or transaction.

use anyhow::{Context, Result, ensure};
use futures::executor::block_on;
use noctium_runtime::{
    Db, Plan, artifacts::digest, create_state, load_circuit, profile, proof::TrustedParameters,
};
use onchain_runtime::state::{ContractOperation, ContractState, EntryPointBuf};
use serde_json::json;
use serialize::{tagged_deserialize, tagged_serialize};
use std::{collections::BTreeMap, env, fs, path::PathBuf, sync::LazyLock};
use transient_crypto::proofs::{VerifierKey, Zkir};

#[path = "common/scalar_states.rs"]
mod scalar_states;
use scalar_states::ScalarStates;

const SOURCE: &[u8] = include_bytes!("../../contracts/WitnessSource.lean");
const TARGET: &[u8] =
    include_bytes!("../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json");
const DEPLOY: &[u8] = include_bytes!("../../tests/fixtures/scalar-witness/deployment.bin");
const CALL: &[u8] = include_bytes!("../../tests/fixtures/scalar-witness/call.bin");
const SRS_SHA: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
static STATES: LazyLock<ScalarStates> = LazyLock::new(|| {
    serde_json::from_str(include_str!(
        "../../tests/fixtures/scalar-witness/states.json"
    ))
    .expect("the recorded scalar states")
});

fn verifier(zkir: &[u8], parameters: &TrustedParameters) -> Result<VerifierKey> {
    let circuit = load_circuit(zkir)?;
    ensure!(circuit.k() == 9, "expected the K9 circuit");
    let (_, vk) = block_on(circuit.keygen(parameters))?;
    Ok(vk)
}

fn check_state(bytes: &[u8], total: u8, plan: &Plan, vk: &VerifierKey) -> Result<()> {
    let mut input = bytes;
    let state: ContractState<Db> = tagged_deserialize(&mut input)?;
    let mut canonical = Vec::new();
    tagged_serialize(&state, &mut canonical)?;
    ensure!(input.is_empty() && canonical == bytes, "noncanonical state");

    let entry = EntryPointBuf(b"claim".to_vec());
    let operation = state.operations.get(&entry).context("missing claim")?;
    let mut installed = Vec::new();
    let mut generated = Vec::new();
    tagged_serialize(
        operation.latest().context("missing verifier")?,
        &mut installed,
    )?;
    tagged_serialize(vk, &mut generated)?;
    ensure!(installed == generated, "different claim verifier");
    ensure!(
        digest(&installed) == STATES.verifier_key_sha256,
        "unexpected verifier digest"
    );

    // Build the whole canonical state independently, including authority, balances,
    // the sole one-byte total, and exactly one operation with the new key.
    let mut expected = ContractState::<Db> {
        data: create_state(
            plan,
            &BTreeMap::from([("total".into(), json!(total.to_string()))]),
        )?,
        ..Default::default()
    };
    expected.operations = expected
        .operations
        .insert(entry, ContractOperation::new(Some(vk.clone()), None));
    let mut rebuilt = Vec::new();
    tagged_serialize(&expected, &mut rebuilt)?;
    ensure!(rebuilt == bytes, "different ledger state");
    Ok(())
}

#[test]
#[ignore = "requires fresh WitnessSource ledger emission and the official K9 SRS"]
fn emitted_scalar_key_matches_both_retained_states() -> Result<()> {
    let root = PathBuf::from(env::var("NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS")?);
    let manifest = fs::read(root.join("noctium.json"))?;
    let impact = fs::read(root.join("TypedWitness.ScalarWitness.claim.impact.json"))?;
    let zkir = fs::read(root.join("TypedWitness.ScalarWitness.claim.zkir"))?;
    let other = fs::read(root.join("TypedWitness.PairWitness.claim.zkir"))?;
    for (name, bytes, pin) in [
        (
            "source",
            SOURCE,
            "b4bda4b8f401ac4dacb5ee9828f96aabe6a437666047c5e7aa6a72e02b1031ad",
        ),
        (
            "target",
            TARGET,
            "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871",
        ),
        (
            "manifest",
            &manifest,
            "81a9c494744aee3f3d6d6f5626f1f70223d00a6a6d227ec9e5203827df82ffe2",
        ),
        (
            "impact",
            &impact,
            "f271beb300c2cf3ca8272fb0c2534d398ac7724b7693b527b6d378406adfb692",
        ),
        ("circuit", &zkir, &STATES.circuit_sha256),
        (
            "other circuit",
            &other,
            "86ffbce1736c76294b3d08381966be03c2ec25d0253d675a29731053a55669c2",
        ),
        ("initial state", DEPLOY, &STATES.deployment_sha256),
        ("final state", CALL, &STATES.call_sha256),
    ] {
        ensure!(digest(bytes) == pin, "changed {name}");
    }
    let plan: Plan = serde_json::from_slice(&impact)?;
    let target = serde_json::from_slice::<serde_json::Value>(TARGET)?;
    ensure!(plan.entrypoint == "claim" && plan.target_profile.as_ref() == Some(&target));
    ensure!(profile::validate_plan(
        plan.target.as_deref(),
        Some(&target)
    ));
    let mut altered = target;
    altered["zkir"] = json!("other");
    ensure!(!profile::validate_plan(
        plan.target.as_deref(),
        Some(&altered)
    ));

    let srs = fs::read(env::var("NOCTIUM_PAIR_WITNESS_PROOF_SRS")?)?;
    let parameters = TrustedParameters::from_bytes(&srs, 9, SRS_SHA)?;
    assert_eq!(
        TrustedParameters::from_bytes(&srs, 10, SRS_SHA).err(),
        Some(noctium_runtime::proof::Error::InvalidParameters)
    );
    let vk = verifier(&zkir, &parameters)?;
    let crossed = verifier(&other, &parameters)?;
    for (bytes, total, swapped) in [(DEPLOY, 0, 14), (CALL, 14, 0)] {
        check_state(bytes, total, &plan, &vk)?;
        let wrong_key = check_state(bytes, total, &plan, &crossed).unwrap_err();
        ensure!(wrong_key.to_string() == "different claim verifier");
        let wrong_total = check_state(bytes, swapped, &plan, &vk).unwrap_err();
        ensure!(wrong_total.to_string() == "different ledger state");
        let mut trailing = bytes.to_vec();
        trailing.push(0);
        assert_eq!(
            check_state(&trailing, total, &plan, &vk)
                .unwrap_err()
                .to_string(),
            "Not all bytes read deserializing 'midnight:contract-state[v9]:'; 1 bytes remaining"
        );
    }
    Ok(())
}
