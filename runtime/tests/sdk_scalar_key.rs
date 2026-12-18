//! Regenerate the public ScalarWitness verifier from the emitted CALL and K7 parameters.
//! The retained Ledger 9 states do not authenticate any deployment or transaction.
#![cfg(feature = "zkir-321")]

use anyhow::{Context, Result, ensure};
use futures::executor::block_on;
use noctium_runtime::{
    Db, Plan, artifacts::digest, create_state, profile, proof::TrustedParameters, zkir::IrSource,
};
use onchain_runtime::state::{ContractOperation, ContractState, EntryPointBuf};
use serde_json::json;
use serialize::{tagged_deserialize, tagged_serialize};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::proofs::{VerifierKey, Zkir};

const SOURCE: &[u8] = include_bytes!("../../tests/WitnessSource.lean");
const TARGET: &[u8] = include_bytes!("../../profiles/midnight-ledger-9-zkir-3.2.1-target.json");
const DEPLOY: &[u8] = include_bytes!("../../tests/witness62-public/states/321-deploy.bin");
const CALL: &[u8] = include_bytes!("../../tests/witness62-public/states/321-call.bin");
const SRS_SHA: &str = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d";
const VERIFIER_SHA: &str = "68158626b25f84549786a1b5f75d993b1a9ae02853e8a1dd4bc3fd08befc8482";

fn verifier(zkir: &[u8], parameters: &TrustedParameters) -> Result<VerifierKey> {
    let circuit = IrSource::load(zkir)?;
    ensure!(circuit.k() == 7, "expected the K7 circuit");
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
        digest(&installed) == VERIFIER_SHA,
        "unexpected verifier digest"
    );

    // Build the whole canonical state independently, including authority, balances,
    // the sole field-aligned total, and exactly one operation with the new key.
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
    ensure!(rebuilt == bytes, "different Ledger 9 state");
    Ok(())
}

#[test]
#[ignore = "requires fresh WitnessSource ledger emission and the official K7 SRS"]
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
            "2be72fabcb65bfe915098a68649cd6fb945ddb10f43ff80d1a16fcd503b484e8",
        ),
        (
            "target",
            TARGET,
            "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093",
        ),
        (
            "manifest",
            &manifest,
            "5ac0c9d2b5f3fde4214d8daad0b080b98637f634151f8fd0271e5628711c79c3",
        ),
        (
            "impact",
            &impact,
            "7ff9ef2745646e2ca3cee0ffefc2beb7bdc0a1a4a24a2de2f7ee41df150e7bf2",
        ),
        (
            "circuit",
            &zkir,
            "2633a900cefbc639c58b1fea4b8b003c145f637854543239ac832c243a45a0f7",
        ),
        (
            "other circuit",
            &other,
            "7b20626911c207f51fadca82ae381432abf01c793383a4fea74e007a108069ab",
        ),
        (
            "initial state",
            DEPLOY,
            "affbcd6f2b192893bb0d5b777a01446dffdb097b48af27f5aa0f2539a9cbfd4e",
        ),
        (
            "final state",
            CALL,
            "f9b24f4480110e62fe9333e5c3be687073922bd24b0935fbd62c0eb1b699c600",
        ),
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
    altered["zkir"] = json!("3.2.0");
    ensure!(!profile::validate_plan(
        plan.target.as_deref(),
        Some(&altered)
    ));

    let srs = fs::read(env::var("NOCTIUM_PAIR_WITNESS_PROOF_SRS")?)?;
    let parameters = TrustedParameters::from_bytes(&srs, 7, SRS_SHA)?;
    ensure!(TrustedParameters::from_bytes(&srs, 8, SRS_SHA).is_err());
    let vk = verifier(&zkir, &parameters)?;
    let crossed = verifier(&other, &parameters)?;
    for (bytes, total, swapped) in [(DEPLOY, 0, 14), (CALL, 14, 0)] {
        check_state(bytes, total, &plan, &vk)?;
        let wrong_key = check_state(bytes, total, &plan, &crossed).unwrap_err();
        ensure!(wrong_key.to_string() == "different claim verifier");
        let wrong_total = check_state(bytes, swapped, &plan, &vk).unwrap_err();
        ensure!(wrong_total.to_string() == "different Ledger 9 state");
        let mut trailing = bytes.to_vec();
        trailing.push(0);
        ensure!(check_state(&trailing, total, &plan, &vk).is_err());
    }
    Ok(())
}
