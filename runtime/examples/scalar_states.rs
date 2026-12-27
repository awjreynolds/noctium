//! Build the finalized ScalarWitness states from an authenticated bundle, without a ledger.
//! Usage: scalar_states BUNDLE MANIFEST_SHA256 NEW_DIRECTORY
//! scripts/proofs/write-scalar-states.py runs it and puts the result in the repository.

use anyhow::{Context, Result, ensure};
use noctium_runtime::{
    Db, Plan,
    artifacts::{Role, digest, verify},
    create_state,
    deployment_audit::{decode, encode},
};
use onchain_runtime::state::{ContractOperation, ContractState, EntryPointBuf};
use serde_json::json;
use std::{collections::BTreeMap, env, fs, path::Path};
use transient_crypto::proofs::VerifierKey;

#[path = "../tests/common/scalar_states.rs"]
mod scalar_states;
use scalar_states::ScalarStates;

fn state(plan: &Plan, key: &VerifierKey, total: &str) -> Result<Vec<u8>> {
    let mut state = ContractState::<Db> {
        data: create_state(plan, &BTreeMap::from([("total".into(), json!(total))]))?,
        ..Default::default()
    };
    state.operations = state.operations.insert(
        EntryPointBuf(plan.entrypoint.as_bytes().to_vec()),
        ContractOperation::new(Some(key.clone()), None),
    );
    encode(&state)
}

fn main() -> Result<()> {
    let arguments: Vec<String> = env::args().skip(1).collect();
    let [bundle, manifest_sha256, output] = arguments.as_slice() else {
        anyhow::bail!("usage: scalar_states BUNDLE MANIFEST_SHA256 NEW_DIRECTORY")
    };
    let bundle = verify(Path::new(bundle), Some(manifest_sha256))?;
    let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    let key_bytes = bundle.file(Role::VerifierKey)?;
    let key: VerifierKey = decode(key_bytes)?;
    let deployment = state(&plan, &key, "0")?;
    let call = state(&plan, &key, "14")?;
    let second_call = state(&plan, &key, "18")?;
    ensure!(
        call.len() == deployment.len() && second_call.len() == deployment.len(),
        "the states have different sizes"
    );
    let output = Path::new(output);
    fs::create_dir(output).with_context(|| format!("create {}", output.display()))?;
    for (name, bytes) in [
        ("deployment", &deployment),
        ("call", &call),
        ("second-call", &second_call),
    ] {
        fs::write(output.join(name).with_extension("bin"), bytes)?;
    }
    let states = ScalarStates {
        manifest_sha256: manifest_sha256.clone(),
        circuit_sha256: digest(bundle.file(Role::Circuit)?),
        verifier_key_sha256: digest(key_bytes),
        state_bytes: deployment.len(),
        deployment_sha256: digest(&deployment),
        call_sha256: digest(&call),
        second_call_sha256: digest(&second_call),
    };
    let mut record = serde_json::to_string_pretty(&states)?;
    record.push('\n');
    fs::write(output.join("states.json"), record)?;
    Ok(())
}
