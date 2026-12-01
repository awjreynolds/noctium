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
use base_crypto::hash::HashOutput;
use coin_structure::{coin::PublicAddress, contract::ContractAddress};
use futures::{executor::block_on, future::pending};
use ledger::{
    error::MalformedTransaction, structure::ContractAction, verify::WellFormedStrictness,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ContractState, EntryPointBuf},
};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{env, fs, io::Write, path::Path};
use transient_crypto::{curve::Fr, proofs::Zkir};

#[test]
#[ignore = "proves and finalizes the authenticated top-level caller operation on the funded loopback node"]
fn caller_bundle_binds_absent_context_and_finalized_state() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = setting("NOCTIUM_CALLER_ARTIFACT_NODE")?;
        ensure!(
            endpoint == "http://127.0.0.1:19944",
            "expected funded loopback node"
        );
        let pin = setting("NOCTIUM_CALLER_ARTIFACT_PIN")?;
        let bundle_path = setting("NOCTIUM_CALLER_ARTIFACT_BUNDLE")?;
        let root = Path::new(&bundle_path);
        let bundle = artifacts::verify(root, Some(&pin))?;
        ensure!(
            bundle.manifest().profile == crate::profile::NAME,
            "wrong selected profile"
        );

        let manifest_bytes = fs::read(root.join("manifest.json"))?;
        let entries = &bundle.manifest().entries;
        let payloads = entries
            .iter()
            .map(|entry| fs::read(root.join(&entry.path)))
            .collect::<std::io::Result<Vec<_>>>()?;
        let payload_size = entries.iter().map(|entry| entry.size).sum();
        let circuit_index = entries
            .iter()
            .position(|entry| entry.role == Role::Circuit)
            .unwrap();
        let mut changed_circuit = payloads[circuit_index].clone();
        changed_circuit[0] ^= 1;
        let altered_pin_rejected = artifacts::verify_memory_with_limit(
            &manifest_bytes,
            &pin,
            payload_size,
            payloads.len(),
            |index, _| {
                Some(if index == circuit_index {
                    changed_circuit.clone()
                } else {
                    payloads[index].clone()
                })
            },
        )
        .err()
        .is_some_and(|error| error.code == "digest_mismatch");
        ensure!(
            altered_pin_rejected,
            "altered circuit passed bundle authentication"
        );

        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
        let source_hash = artifacts::digest(bundle.source("tests/NativeCaller.lean")?);
        let compiler_revision = bundle.manifest().compiler.source_revision.clone();
        let circuit_hash = artifacts::digest(bundle.file(Role::Circuit)?);
        let plan_hash = artifacts::digest(bundle.file(Role::Plan)?);
        let key_hash = artifacts::digest(bundle.file(Role::VerifierKey)?);
        let profile_hash = artifacts::digest(bundle.file(Role::Profile)?);

        let cache = ProofCache::new(
            setting("NOCTIUM_CALLER_ARTIFACT_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let parameters = cache.parameters(circuit.k()).await?;
        let snapshot = funded.node.sync()?;
        let ttl = snapshot.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            br#"{"state":{"recorded":true}}"#,
            ttl,
            &mut rng,
        )?;
        let operation = target.operation("lookup", &parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "lookup").await?;
        let initial: ContractState<Db> = native_decode(&deployment.contract_state)?;
        let operation_state = initial
            .operations
            .get(&EntryPointBuf(b"lookup".to_vec()))
            .context("caller operation missing from deployed state")?;
        let installed = operation_state
            .v3
            .as_ref()
            .context("caller V3 verifier missing")?;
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
            ContractAddress::default(),
        )?;
        ensure!(
            crate::check(&predicted, &circuit)? == predicted.activity_schedule
                && predicted.returns_json()["hasCaller"] == json!(false)
                && predicted.returns_json()["contractCaller"] == json!(false),
            "native checker rejected absent caller or returned a present caller"
        );
        let expected_before =
            crate::create_state(&plan, &BTreeMap::from([("recorded".into(), json!(true))]))?;
        let expected_after =
            crate::create_state(&plan, &BTreeMap::from([("recorded".into(), json!(false))]))?;
        ensure!(
            initial.data.get_ref() == expected_before.get_ref()
                && predicted.after.state.get_ref() == expected_after.get_ref(),
            "checked caller transition differs from true to false"
        );
        let mut wrong_context = QueryContext::new(initial.data.clone(), ContractAddress::default());
        wrong_context.call_context.caller = Some(PublicAddress::Contract(ContractAddress(
            HashOutput([7u8; 32]),
        )));
        ensure!(
            wrong_context
                .query(
                    &predicted.program,
                    None,
                    &snapshot.state.parameters.cost_model.runtime_cost_model
                )
                .is_err(),
            "wrong caller context replayed the checked program"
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
        let valid = one_intent(
            &funded.node.policy.network_id,
            CONTRACT_SEGMENT,
            proved.native().clone(),
        );
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        valid.well_formed(&call_snapshot.state, strictness, call_snapshot.block.tblock)?;
        let mut changed = proved.native().clone();
        let mut actions: Vec<_> = changed.actions.iter_deref().cloned().collect();
        let ContractAction::Call(call) = &mut actions[0] else {
            anyhow::bail!("expected a caller call action");
        };
        let mut altered = (**call).clone();
        altered.communication_commitment = call.communication_commitment + Fr::from(1u64);
        *call = storage::arena::Sp::new(altered);
        changed.actions = actions.into();
        let invalid = one_intent(&funded.node.policy.network_id, CONTRACT_SEGMENT, changed);
        let failure = invalid
            .well_formed(&call_snapshot.state, strictness, call_snapshot.block.tblock)
            .err()
            .context("altered caller statement passed official verification")?;
        ensure!(
            matches!(failure, MalformedTransaction::InvalidProof(_)),
            "wrong statement rejection: {failure:?}"
        );

        let (bound, call) = funded.finalize(proved.native()).await?;
        ensure!(
            call.event == ContractEvent::Call
                && call.contract_state == bound.expected_state()
                && call.contract_state != deployment.contract_state,
            "finalized caller call differs from the proved prediction"
        );
        let final_state: ContractState<Db> = native_decode(&call.contract_state)?;
        ensure!(
            final_state.data.get_ref() == predicted.after.state.get_ref(),
            "finalized state differs from checked no-caller execution"
        );
        let receipt = |value: &FinalizedReceipt| {
            json!({
                "height": value.height,
                "blockHash": value.block_hash,
                "transactionId": value.transaction_id,
                "stateSha256": artifacts::digest(&value.contract_state),
            })
        };
        let evidence = json!({
            "profile": crate::profile::NAME,
            "genesis": funded.node.policy.genesis,
            "compilerRevision": compiler_revision,
            "entrypoint": "lookup",
            "manifestSha256": pin,
            "sourceSha256": source_hash,
            "circuitSha256": circuit_hash,
            "planSha256": plan_hash,
            "verifierKeySha256": key_hash,
            "profileSha256": profile_hash,
            "k": circuit.k(),
            "caller": "absent",
            "recordedBeforeCall": true,
            "recordedAfterCall": false,
            "deployedVerifierMatchesBundle": true,
            "checkerAccepted": true,
            "wrongCallerRejected": true,
            "alteredPinRejected": altered_pin_rejected,
            "changedStatementRejected": true,
            "deployment": receipt(&deployment),
            "call": receipt(&call),
        });
        println!("{}", evidence);
        if let Some(path) = env::var_os("NOCTIUM_CALLER_ARTIFACT_EVIDENCE") {
            let mut file = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(path)?;
            file.write_all(&serde_json::to_vec_pretty(&evidence)?)?;
        }
        Ok(())
    })
}
