use super::*;
use crate::{
    Plan,
    artifacts::{self, ContractBundleSet, Role},
    client::ContractEvent,
    funding::{CONTRACT_SEGMENT, one_intent},
    proof::{LocalProver, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use futures::{executor::block_on, future::pending};
use ledger::{error::MalformedTransaction, structure::ContractAction, verify::WellFormedStrictness};
use onchain_runtime::state::{ContractState, EntryPointBuf};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{env, fs, io::Write, path::Path};
use transient_crypto::curve::Fr;
use transient_crypto::proofs::Zkir;

#[test]
#[ignore = "proves and finalizes the selected checkpoint operation on the funded loopback node"]
fn checkpoint_bundle_binds_proof_key_and_finalized_call() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = setting("NOCTIUM_CHECKPOINT_ARTIFACT_NODE")?;
        ensure!(endpoint == "http://127.0.0.1:19944", "expected funded loopback node");
        let pin = setting("NOCTIUM_CHECKPOINT_ARTIFACT_PIN")?;
        let bundle_path = setting("NOCTIUM_CHECKPOINT_ARTIFACT_BUNDLE")?;
        let root = Path::new(&bundle_path);
        let bundle = artifacts::verify(root, Some(&pin))?;
        ensure!(bundle.manifest().profile == crate::profile::NAME, "wrong selected profile");
        let manifest_bytes = fs::read(root.join("manifest.json"))?;
        let entries = &bundle.manifest().entries;
        let payloads = entries
            .iter()
            .map(|entry| fs::read(root.join(&entry.path)))
            .collect::<std::io::Result<Vec<_>>>()?;
        let payload_size = entries.iter().map(|entry| entry.size).sum();
        let rejects_swap = |role: Role, replacement: &[u8]| {
            let selected = entries.iter().position(|entry| entry.role == role).unwrap();
            artifacts::verify_memory_with_limit(
                &manifest_bytes,
                &pin,
                payload_size,
                payloads.len(),
                |index, _| Some(if index == selected { replacement.to_vec() } else { payloads[index].clone() }),
            )
            .err()
            .map(|error| error.code)
        };
        let other_key = include_bytes!("../../../tests/fixtures/checkpoint-artifact/other-operation.verifier");
        ensure!(
            rejects_swap(Role::VerifierKey, other_key) == Some("digest_mismatch")
                && rejects_swap(Role::Profile, include_bytes!("../../../profiles/midnight-ledger-9.json"))
                    == Some("digest_mismatch"),
            "swapped operation key or profile was admitted"
        );
        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
        let source_hash = artifacts::digest(bundle.source("tests/NativeCheckpoint.lean")?);
        let compiler_revision = bundle.manifest().compiler.source_revision.clone();
        let circuit_hash = artifacts::digest(bundle.file(Role::Circuit)?);
        let plan_hash = artifacts::digest(bundle.file(Role::Plan)?);
        let key_hash = artifacts::digest(bundle.file(Role::VerifierKey)?);
        let profile_hash = artifacts::digest(bundle.file(Role::Profile)?);

        let cache = ProofCache::new(
            setting("NOCTIUM_CHECKPOINT_ARTIFACT_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let parameters = cache.parameters(circuit.k()).await?;
        let snapshot = funded.node.sync()?;
        let ttl = snapshot.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            br#"{"state":{"firstMark":"0","secondMark":"0"}}"#,
            ttl,
            &mut rng,
        )?;
        let operation = target.operation("apply", &parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "apply").await?;
        let initial: ContractState<Db> = native_decode(&deployment.contract_state)?;
        let operation_state = initial
            .operations
            .get(&EntryPointBuf(b"apply".to_vec()))
            .context("checkpoint operation missing from deployed state")?;
        let installed = operation_state
            .v3
            .as_ref()
            .context("checkpoint V3 verifier missing from deployed state")?;
        let mut installed_bytes = Vec::new();
        serialize::tagged_serialize(installed, &mut installed_bytes)?;
        ensure!(
            artifacts::digest(&installed_bytes) == key_hash,
            "deployed verifier differs from authenticated bundle"
        );

        let inputs = BTreeMap::from([("enabled".into(), json!(true))]);
        let predicted = crate::prepare(
            &plan,
            &inputs,
            &initial.data,
            &snapshot.state.parameters,
            coin_structure::contract::ContractAddress::default(),
        )?;
        ensure!(
            crate::check(&predicted, &circuit)? == predicted.activity_schedule
                && predicted.returns_json()["current"] == json!("2"),
            "official native checker rejected the active checkpoint statement"
        );

        let mut current = Some(deployed);
        let call_snapshot = funded.node.sync()?;
        let proved = operation
            .prepare_call(&mut current, &parameters, inputs, &mut rng)?
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &parameters,
                1_048_576,
                pending(),
            )
            .await?;
        let valid = one_intent(&funded.node.policy.network_id, CONTRACT_SEGMENT, proved.native().clone());
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        valid.well_formed(&call_snapshot.state, strictness, call_snapshot.block.tblock)?;
        let mut changed = proved.native().clone();
        let mut actions: Vec<_> = changed.actions.iter_deref().cloned().collect();
        let ContractAction::Call(call) = &mut actions[0] else {
            anyhow::bail!("expected the checkpoint call action");
        };
        let mut altered = (**call).clone();
        altered.communication_commitment = call.communication_commitment + Fr::from(1u64);
        *call = storage::arena::Sp::new(altered);
        changed.actions = actions.into();
        let invalid = one_intent(&funded.node.policy.network_id, CONTRACT_SEGMENT, changed);
        let failure = invalid
            .well_formed(&call_snapshot.state, strictness, call_snapshot.block.tblock)
            .err()
            .context("swapped public statement passed official verification")?;
        ensure!(matches!(failure, MalformedTransaction::InvalidProof(_)), "wrong statement rejection: {failure:?}");
        let (bound, call) = funded.finalize(proved.native()).await?;
        ensure!(
            call.event == ContractEvent::Call
                && call.contract_state == bound.expected_state()
                && call.contract_state != deployment.contract_state,
            "finalized call differs from the proved prediction"
        );
        let final_state: ContractState<Db> = native_decode(&call.contract_state)?;
        ensure!(
            final_state.data.get_ref() == predicted.after.state.get_ref(),
            "finalized state differs from the checked native execution"
        );
        let receipt = |value: &FinalizedReceipt| json!({
            "height": value.height,
            "blockHash": value.block_hash,
            "transactionId": value.transaction_id,
            "stateSha256": artifacts::digest(&value.contract_state),
        });
        let evidence = json!({
            "profile": crate::profile::NAME,
            "genesis": funded.node.policy.genesis,
            "compilerRevision": compiler_revision,
            "entrypoint": "apply",
            "manifestSha256": pin,
            "sourceSha256": source_hash,
            "circuitSha256": circuit_hash,
            "planSha256": plan_hash,
            "verifierKeySha256": key_hash,
            "profileSha256": profile_hash,
            "k": circuit.k(),
            "deployedVerifierMatchesBundle": true,
            "checkerAccepted": true,
            "otherOperationKeyRejected": true,
            "wrongProfileRejected": true,
            "changedStatementRejected": true,
            "deployment": receipt(&deployment),
            "call": receipt(&call),
        });
        println!("{}", evidence);
        if let Some(path) = env::var_os("NOCTIUM_CHECKPOINT_ARTIFACT_EVIDENCE") {
            let mut file = std::fs::OpenOptions::new().write(true).create_new(true).open(path)?;
            file.write_all(&serde_json::to_vec_pretty(&evidence)?)?;
        }
        Ok(())
    })
}
