use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    proof::{LocalProver, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use futures::executor::block_on;
use onchain_runtime::state::{ContractState, StateValue};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, io::Write, path::Path};
use transient_crypto::{curve::Fr, fab::AlignedValueExt, proofs::Zkir};

fn root_and_cursor(state: &ContractState<Db>) -> anyhow::Result<(String, String)> {
    let StateValue::Array(slots) = state.data.get_ref() else {
        anyhow::bail!("expected ordinary Merkle contract state")
    };
    let Some(StateValue::Array(tree)) = slots.get(0) else {
        anyhow::bail!("missing ordinary Merkle tree")
    };
    let Some(StateValue::BoundedMerkleTree(root)) = tree.get(0) else {
        anyhow::bail!("missing ordinary Merkle root")
    };
    let Some(StateValue::Cell(cursor)) = tree.get(1) else {
        anyhow::bail!("missing ordinary Merkle cursor")
    };
    let mut fields = Vec::new();
    cursor.value_only_field_repr(&mut fields);
    ensure!(
        fields.len() == 1,
        "ordinary Merkle cursor has the wrong width"
    );
    Ok((
        crate::field_decimal(root.root().context("missing Merkle digest")?.0),
        crate::field_decimal(fields[0]),
    ))
}

#[test]
#[ignore = "requires five authenticated Merkle bundles and the funded development node"]
fn populated_root_merkle_reset_finalizes_exact_empty_state() -> anyhow::Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = setting("NOCTIUM_ROOT_MERKLE_RESET_NODE")?;
        ensure!(
            endpoint == "http://127.0.0.1:19944",
            "expected the isolated development node"
        );
        let bundle_path = setting("NOCTIUM_ROOT_MERKLE_RESET_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&setting("NOCTIUM_ROOT_MERKLE_RESET_MANIFESTS")?)?;
        let bundles = pins
            .iter()
            .map(|(entry, pin)| artifacts::verify(&Path::new(&bundle_path).join(entry), Some(pin)))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        let (
            append_plan,
            reset_plan,
            append_circuit,
            reset_circuit,
            append_plan_sha,
            append_circuit_sha,
            reset_plan_sha,
            reset_circuit_sha,
        ) = {
            let selected = |entry: &str| -> anyhow::Result<&artifacts::VerifiedBundle> {
                let pin = pins.get(entry).context("missing Merkle operation pin")?;
                bundles
                    .iter()
                    .find(|bundle| bundle.authenticated_manifest_sha256() == Some(pin.as_str()))
                    .context("missing authenticated Merkle operation bundle")
            };
            let append_bundle = selected("append")?;
            let reset_bundle = selected("resetAndCheck")?;
            let append_plan_bytes = append_bundle.file(Role::Plan)?;
            let reset_plan_bytes = reset_bundle.file(Role::Plan)?;
            let append_circuit_bytes = append_bundle.file(Role::Circuit)?;
            let reset_circuit_bytes = reset_bundle.file(Role::Circuit)?;
            (
                serde_json::from_slice::<crate::Plan>(append_plan_bytes)?,
                serde_json::from_slice::<crate::Plan>(reset_plan_bytes)?,
                IrSource::load(append_circuit_bytes)?,
                IrSource::load(reset_circuit_bytes)?,
                hex::encode(Sha256::digest(append_plan_bytes)),
                hex::encode(Sha256::digest(append_circuit_bytes)),
                hex::encode(Sha256::digest(reset_plan_bytes)),
                hex::encode(Sha256::digest(reset_circuit_bytes)),
            )
        };
        ensure!(
            append_plan.entrypoint == "append" && reset_plan.entrypoint == "resetAndCheck",
            "wrong Merkle plans in authenticated bundles"
        );
        let cache = ProofCache::new(
            setting("NOCTIUM_ROOT_MERKLE_RESET_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let append_parameters = cache.parameters(append_circuit.k()).await?;
        let reset_parameters = cache.parameters(reset_circuit.k()).await?;
        let ttl = funded
            .node
            .sync()?
            .block
            .tblock
            .to_secs()
            .checked_add(1800)
            .context("Merkle proof TTL overflow")?;
        let mut rng = StdRng::from_entropy();
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(bundles)?,
            br#"{"state":{"claims":[]}}"#,
            ttl,
            &mut rng,
        )?;
        let append = target.operation("append", &append_parameters, ttl)?;
        let reset = target.operation("resetAndCheck", &reset_parameters, ttl)?;
        let (deployed, deployment) = funded.deploy(&target, "append").await?;
        let empty: ContractState<Db> = native_decode(&deployment.contract_state)?;
        let initial = crate::create_state(
            &append_plan,
            &BTreeMap::from([("claims".into(), json!([]))]),
        )?;
        ensure!(
            empty.data.get_ref() == initial.get_ref(),
            "deployment did not finalize the source empty Merkle tree"
        );
        let empty_root = "0";
        ensure!(
            root_and_cursor(&empty)? == (empty_root.into(), "0".into()),
            "initial root or cursor differs from pinned Compact"
        );
        let address = ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid Merkle contract address"))?,
        ));
        let append_inputs = BTreeMap::from([(
            "leafHash".into(),
            json!({"kind":"bytes","values":vec![1u8; 32]}),
        )]);
        let append_snapshot = funded.node.sync()?;
        let append_execution = crate::prepare(
            &append_plan,
            &append_inputs,
            &empty.data,
            &append_snapshot.state.parameters,
            address,
        )?;
        ensure!(
            crate::check(&append_execution, &append_circuit)? == append_execution.activity_schedule
                && append_execution.returns_json()["fullStatus"] == false,
            "append did not bind the populated non-full state"
        );
        let mut current = Some(deployed);
        let (append_bound, seeded) = funded
            .call_with_bound(&append, &mut current, &append_parameters, append_inputs)
            .await?;
        let populated: ContractState<Db> = native_decode(&seeded.contract_state)?;
        ensure!(
            append_bound.expected_state() == seeded.contract_state.as_slice()
                && populated.data.get_ref() == append_execution.after.state.get_ref()
                && seeded.contract_state != deployment.contract_state,
            "append did not finalize the exact populated Merkle state"
        );
        let seeded_root =
            "17029979906787068148615464077443109129720490673751283300379954364685288014954";
        ensure!(
            root_and_cursor(&populated)? == (seeded_root.into(), "1".into()),
            "populated root or cursor differs from pinned Compact"
        );

        let reset_snapshot = funded.node.sync()?;
        let empty_inputs = BTreeMap::new();
        let mut reset_execution = crate::prepare(
            &reset_plan,
            &empty_inputs,
            &populated.data,
            &reset_snapshot.state.parameters,
            address,
        )?;
        ensure!(
            crate::check(&reset_execution, &reset_circuit)? == reset_execution.activity_schedule
                && reset_execution.returns_json()["resetStatus"] == false
                && reset_execution.after.state.get_ref() == empty.data.get_ref(),
            "reset did not bind the canonical empty tree and non-full result"
        );
        let original_result = *reset_execution
            .preimage
            .public_transcript_outputs
            .first()
            .context("reset result is not bound in the public transcript")?;
        reset_execution.preimage.public_transcript_outputs[0] = Fr::from(1u64);
        ensure!(
            crate::check(&reset_execution, &reset_circuit).is_err(),
            "altered reset result passed the native checker"
        );
        reset_execution.preimage.public_transcript_outputs[0] = original_result;
        // The reset relation ignores old leaf contents. The contract call still binds its
        // admitted current-state token, so a proof from the deployed empty state must fail
        // against this populated on-chain contract before the reset mutation.
        let stale = target
            .deployment_binding("resetAndCheck")?
            .admit_committed_state(
                &deployment.contract_state,
                &deployment.contract_state,
                &deployment.finalized_hash,
                true,
            )?;
        let mut stale_current = Some(stale);
        let stale_prepared = reset.prepare_call(
            &mut stale_current,
            &reset_parameters,
            BTreeMap::new(),
            &mut rng,
        )?;
        let stale_proved = stale_prepared
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &reset_parameters,
                1_048_576,
                futures::future::pending(),
            )
            .await?;
        let wrong_state_error = funded
            .finalize(stale_proved.native())
            .await
            .err()
            .context("stale empty-state reset was accepted on populated contract")?;
        ensure!(
            matches!(
                wrong_state_error.downcast_ref::<crate::client::Error>(),
                Some(crate::client::Error::InvalidTransaction)
            ),
            "stale reset failed at an unexpected boundary: {wrong_state_error:?}"
        );
        let after_rejection = funded
            .node
            .sync()?
            .state
            .contract
            .get(&address)
            .context("missing contract after stale reset rejection")?
            .clone();
        ensure!(
            after_rejection.data.get_ref() == populated.data.get_ref(),
            "stale reset changed the populated contract state"
        );

        let (reset_bound, cleared) = funded
            .call_with_bound(&reset, &mut current, &reset_parameters, empty_inputs)
            .await?;
        let finalized: ContractState<Db> = native_decode(&cleared.contract_state)?;
        ensure!(
            reset_bound.expected_state() == cleared.contract_state.as_slice()
                && cleared.contract_state == deployment.contract_state
                && finalized.data.get_ref() == empty.data.get_ref()
                && root_and_cursor(&finalized)? == (empty_root.into(), "0".into()),
            "reset receipt did not restore the exact initial contract state"
        );
        let receipt = |value: &FinalizedReceipt| {
            json!({
                "height":value.height, "finalizedHash":value.finalized_hash,
                "transactionId":value.transaction_id, "contractAddress":value.contract_address,
                "stateBytes":value.contract_state.len(),
                "stateSha256":hex::encode(Sha256::digest(&value.contract_state)),
            })
        };
        let evidence = json!({
            "profile":crate::profile::NAME,
            "genesis":funded.node.policy.genesis,
            "entrypoint":"resetAndCheck",
            "contractAddress":target.contract_address(),
            "operationManifestSha256":pins,
            "appendPlanSha256":append_plan_sha,
            "appendCircuitSha256":append_circuit_sha,
            "resetPlanSha256":reset_plan_sha,
            "resetCircuitSha256":reset_circuit_sha,
            "appendK":append_circuit.k(), "resetK":reset_circuit.k(),
            "appendParametersSha256":append_parameters.sha256(),
            "resetParametersSha256":reset_parameters.sha256(),
            "emptyRoot":empty_root, "seededRoot":seeded_root,
            "emptyCursor":"0", "seededCursor":"1", "resetFull":false,
            "alteredResultRejected":true,
            "wrongPopulatedStateRejected":true,
            "wrongPopulatedStateError":format!("{wrong_state_error:?}"),
            "deployment":receipt(&deployment), "append":receipt(&seeded), "reset":receipt(&cleared),
            "resetMatchesExactDeploymentState":true,
        });
        println!("{evidence}");
        if let Some(path) = env::var_os("NOCTIUM_ROOT_MERKLE_RESET_EVIDENCE") {
            let mut file = std::fs::OpenOptions::new()
                .write(true)
                .create_new(true)
                .open(path)?;
            file.write_all(&serde_json::to_vec_pretty(&evidence)?)?;
        }
        Ok(())
    })
}
