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
use ledger::verify::WellFormedStrictness;
use onchain_runtime::{
    ops::Op,
    state::{ContractState, EntryPointBuf},
};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{collections::BTreeMap, env, fs, io::Write, path::Path};
use transient_crypto::{curve::Fr, proofs::Zkir};

#[test]
#[ignore = "proves and finalizes two guarded checkpoint cases on the owned funded development node"]
fn two_guarded_checkpoints_finalize_exact_ordered_writes() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = setting("NOCTIUM_TWO_CHECKPOINTS_FUNDED_NODE")?;
        ensure!(
            endpoint == "http://127.0.0.1:19944",
            "expected owned loopback node"
        );
        let root = setting("NOCTIUM_TWO_CHECKPOINTS_FUNDED_BUNDLE")?;
        let root = Path::new(&root);
        let pin = setting("NOCTIUM_TWO_CHECKPOINTS_FUNDED_PIN")?;
        let bundle = artifacts::verify(root, Some(&pin))?;
        ensure!(
            bundle.manifest().profile == crate::profile::NAME,
            "wrong profile"
        );
        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
        let seeded = crate::create_state(
            &plan,
            &BTreeMap::from([
                ("firstMark".into(), json!("0")),
                ("middleMark".into(), json!("0")),
                ("lastMark".into(), json!("0")),
            ]),
        )?;
        let expected = crate::create_state(
            &plan,
            &BTreeMap::from([
                ("firstMark".into(), json!("1")),
                ("middleMark".into(), json!("2")),
                ("lastMark".into(), json!("3")),
            ]),
        )?;
        let source_sha = artifacts::digest(bundle.source("tests/GuardedTwoCheckpoints.lean")?);
        let circuit_sha = artifacts::digest(bundle.file(Role::Circuit)?);
        let plan_sha = artifacts::digest(bundle.file(Role::Plan)?);
        let key_sha = artifacts::digest(bundle.file(Role::VerifierKey)?);
        let compiler_revision = bundle.manifest().compiler.source_revision.clone();

        let cache = ProofCache::new(
            setting("NOCTIUM_TWO_CHECKPOINTS_FUNDED_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let parameters = cache.parameters(circuit.k()).await?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache)
            .await
            .context("connect to the owned development node")?;
        let mut cases = Vec::new();

        for (name, first_enabled, second_enabled, expected_markers) in [
            ("both-active", true, true, 2usize),
            ("second-disabled", true, false, 1usize),
        ] {
            let snapshot = funded
                .node
                .sync()
                .context("read a finalized development snapshot")?;
            let ttl = snapshot.block.tblock.to_secs() + 1800;
            let mut rng = StdRng::from_entropy();
            let bundles = ContractBundleSet::new(vec![artifacts::verify(root, Some(&pin))?])?;
            let target = WitnessContractTarget::from_state_config(
                bundles,
                br#"{"state":{"firstMark":"0","middleMark":"0","lastMark":"0"}}"#,
                ttl,
                &mut rng,
            )?;
            let operation = target.operation("apply", &parameters, ttl)?;
            let (deployed, deployment) = funded.deploy(&target, "apply").await?;
            let initial: ContractState<Db> = native_decode(&deployment.contract_state)?;
            ensure!(
                initial.data.get_ref() == seeded.get_ref(),
                "deployment seed changed"
            );
            let operation_state = initial
                .operations
                .get(&EntryPointBuf(b"apply".to_vec()))
                .context("deployed checkpoint operation missing")?;
            let installed = operation_state
                .v3
                .as_ref()
                .context("deployed checkpoint verifier missing")?;
            let mut installed_bytes = Vec::new();
            serialize::tagged_serialize(installed, &mut installed_bytes)?;
            ensure!(
                artifacts::digest(&installed_bytes) == key_sha,
                "deployed verifier differs from authenticated bundle"
            );

            let inputs = BTreeMap::from([
                ("firstEnabled".into(), json!(first_enabled)),
                ("secondEnabled".into(), json!(second_enabled)),
            ]);
            let execution = crate::prepare(
                &plan,
                &inputs,
                &initial.data,
                &snapshot.state.parameters,
                coin_structure::contract::ContractAddress::default(),
            )?;
            ensure!(
                crate::check(&execution, &circuit)? == execution.activity_schedule,
                "native relation rejected original case"
            );
            ensure!(
                execution.returns_json()["current"] == json!("3"),
                "wrong return"
            );
            ensure!(
                execution.after.state.get_ref() == expected.get_ref(),
                "ordered writes do not produce exact 1, 2, 3 state"
            );
            let ordered: Vec<_> = execution
                .program
                .iter()
                .filter(|op| matches!(op, Op::Ins { .. } | Op::Ckpt))
                .map(|op| matches!(op, Op::Ckpt))
                .collect();
            let expected_order = if second_enabled {
                vec![false, true, false, true, false]
            } else {
                vec![false, true, false, false]
            };
            ensure!(
                ordered == expected_order,
                "ordered writes or markers changed"
            );
            let marker_positions: Vec<_> = execution
                .preimage
                .public_transcript_inputs
                .iter()
                .enumerate()
                .filter_map(|(index, field)| (*field == Fr::from(0xffu64)).then_some(index))
                .collect();
            ensure!(
                marker_positions.len() == expected_markers,
                "marker count changed"
            );
            for position in &marker_positions {
                let mut altered = execution.preimage.clone();
                altered.public_transcript_inputs[*position] = Fr::from(0u64);
                ensure!(
                    altered.check(&circuit).is_err(),
                    "changed marker passed before signing"
                );
            }
            let mut altered_return = execution.preimage.clone();
            let returned = altered_return
                .public_transcript_outputs
                .last_mut()
                .context("missing public return")?;
            ensure!(*returned == Fr::from(3u64), "wrong public return binding");
            *returned = *returned + Fr::from(1u64);
            ensure!(
                altered_return.check(&circuit).is_err(),
                "changed return passed before signing"
            );

            let mut current = Some(deployed);
            let proved = operation
                .prepare_call(&mut current, &parameters, inputs, &mut rng)?
                .prove(
                    &LocalProver::new(StdRng::from_entropy()),
                    &parameters,
                    1_048_576,
                    pending(),
                )
                .await?;
            let call_snapshot = funded.node.sync()?;
            let intent = one_intent(
                &funded.node.policy.network_id,
                CONTRACT_SEGMENT,
                proved.native().clone(),
            );
            let mut strictness = WellFormedStrictness::default();
            strictness.enforce_balancing = false;
            intent.well_formed(&call_snapshot.state, strictness, call_snapshot.block.tblock)?;
            let (bound, call) = funded.finalize(proved.native()).await?;
            ensure!(
                call.event == ContractEvent::Call
                    && call.contract_state == bound.expected_state()
                    && call.contract_state != deployment.contract_state,
                "finalized call differs from proved prediction"
            );
            let final_state: ContractState<Db> = native_decode(&call.contract_state)?;
            ensure!(
                final_state.data.get_ref() == execution.after.state.get_ref(),
                "finalized state differs from checked native execution"
            );

            let receipt = |value: &FinalizedReceipt| {
                json!({
                    "height": value.height,
                    "blockHash": value.block_hash,
                    "transactionId": value.transaction_id,
                    "finalizedHash": value.finalized_hash,
                    "contractAddress": value.contract_address,
                    "stateSha256": artifacts::digest(&value.contract_state),
                })
            };
            cases.push(json!({
                "name": name,
                "firstEnabled": first_enabled,
                "secondEnabled": second_enabled,
                "orderedWritesAndMarkers": ordered,
                "markerPositions": marker_positions,
                "markerCount": expected_markers,
                "return": "3",
                "changedMarkerRejectedBeforeSigning": true,
                "changedReturnRejectedBeforeSigning": true,
                "deployedVerifierMatchesBundle": true,
                "strictNativeVerificationPassed": true,
                "deployment": receipt(&deployment),
                "call": receipt(&call),
            }));
        }
        let evidence = json!({
            "profile": crate::profile::NAME,
            "genesis": funded.node.policy.genesis,
            "entrypoint": "GuardedTwoCheckpoints.apply",
            "compilerRevision": compiler_revision,
            "manifestSha256": pin,
            "sourceSha256": source_sha,
            "circuitSha256": circuit_sha,
            "planSha256": plan_sha,
            "verifierKeySha256": key_sha,
            "proofParametersSha256": parameters.sha256(),
            "k": circuit.k(),
            "cases": cases,
        });
        println!("{evidence}");
        if let Some(path) = env::var_os("NOCTIUM_TWO_CHECKPOINTS_FUNDED_EVIDENCE") {
            let mut file = fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(path)?;
            file.write_all(&serde_json::to_vec_pretty(&evidence)?)?;
        }
        Ok(())
    })
}
