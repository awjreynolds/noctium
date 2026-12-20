// A disposable development deployment with one update on either side of maintenance.
use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    client::ContractEvent,
    proof::{LocalProver, WitnessContractTarget},
};
use anyhow::{Context, ensure};
use futures::executor::block_on;
use onchain_runtime::state::ContractState;
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{env, future::pending, path::PathBuf};

#[test]
#[ignore = "requires pinned K6 bundles and a fresh disposable development node"]
fn finalized_calls_survive_staged_replacement_and_lock() -> anyhow::Result<()> {
    block_on(async {
        const OP: &str = "updateValue";
        let endpoint = env::var("NOCTIUM_STAGED_UPGRADE_NODE")?;
        ensure!(
            endpoint == "http://127.0.0.1:39944",
            "unexpected development node"
        );
        let root =
            PathBuf::from(env::var_os("NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES").context("bundles")?);
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&env::var("NOCTIUM_VERIFIER_MAINTENANCE_PINS")?)?;
        let load = |name: &str| artifacts::verify(&root.join(name), Some(&pins[name]));
        let prior = load("prior")?;
        let next = load("replacement")?;
        let cache = ProofCache::new(
            env::var("NOCTIUM_STAGED_UPGRADE_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let params = cache.parameters(6).await?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let owner = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let target = WitnessContractTarget::from_staged_verifier_replacement_config(
            ContractBundleSet::new(vec![load("replacement")?, load("sibling")?])?,
            &prior,
            br#"{"state":{"saved":"0"}}"#,
            owner.verifying_key(),
            ttl,
            &mut rng,
        )?;
        let op = target.operation(OP, &params, ttl)?;
        let plan: crate::Plan = serde_json::from_slice(prior.file(Role::Plan)?)?;
        let expected = |value: &str| {
            crate::create_state(&plan, &BTreeMap::from([("saved".into(), json!(value))]))
        };
        let (initial, deploy) = funded.deploy(&target, OP).await?;
        ensure!(
            deploy.event == ContractEvent::Deploy && initial.data_for_test() == &expected("0")?,
            "initial state"
        );
        let mut receipts = vec![deploy];
        let mut current = Some(initial);
        for (bundle, value, lock) in [(&prior, "14", false), (&next, "15", true)] {
            let prepared = op.prepare_staged_verifier_call(
                &mut current,
                bundle,
                &params,
                BTreeMap::from([("value".into(), json!(value))]),
                &mut rng,
            )?;
            let proved = prepared
                .prove(
                    &LocalProver::new(StdRng::from_entropy()),
                    &params,
                    1_048_576,
                    pending(),
                )
                .await?;
            let (bound, call) = funded.finalize(proved.native()).await?;
            ensure!(call.event == ContractEvent::Call, "expected call");
            let called = proved
                .contract_binding()
                .context("missing call binding")?
                .admit_committed_state(
                    &call.contract_state,
                    bound.expected_state(),
                    &call.finalized_hash,
                    false,
                )?;
            ensure!(
                called.data_for_test() == &expected(value)?,
                "wrong call result"
            );
            let before: ContractState<Db> = native_decode(&call.contract_state)?;
            receipts.push(call);
            let (draft, binding) = if lock {
                target.prepare_installation(&called, &[], &owner, true, ttl, &mut rng)?
            } else {
                target.prepare_verifier_key_replacement(&called, OP, &owner, ttl, &mut rng)?
            };
            let update = crate::native_client::prove_maintenance(
                &draft,
                &funded.node.sync()?.state.parameters,
            )?;
            let (bound, receipt) = funded.finalize(&update).await?;
            ensure!(
                receipt.event == ContractEvent::Maintain,
                "expected maintenance"
            );
            let after: ContractState<Db> = native_decode(&receipt.contract_state)?;
            ensure!(
                before.data == after.data
                    && before.balance == after.balance
                    && before.maintenance_authority.counter + 1
                        == after.maintenance_authority.counter
                    && after.maintenance_authority.committee.is_empty() == lock,
                "maintenance frame changed"
            );
            current = Some(binding.admit_committed_state(
                &receipt.contract_state,
                bound.expected_state(),
                &receipt.finalized_hash,
                false,
            )?);
            receipts.push(receipt);
        }
        ensure!(
            op.context_matches(current.as_ref().unwrap()),
            "locked call route"
        );
        let public: Vec<_> = receipts.iter().map(|row| json!({
            "contractAddress":row.contract_address,"event":row.event,"height":row.height.to_string(),
            "blockHash":row.block_hash,"finalizedHeight":row.finalized_height.to_string(),
            "finalizedHash":row.finalized_hash,"transactionId":row.transaction_id,"extrinsicIndex":row.extrinsic_index,
            "extrinsicHash":row.extrinsic_hash,"contractStateBytes":row.contract_state.len(),
            "contractStateSha256":artifacts::digest(&row.contract_state),"contractStateHex":hex::encode(&row.contract_state)
        })).collect();
        let file = std::fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(env::var("NOCTIUM_STAGED_UPGRADE_REPORT")?)?;
        serde_json::to_writer(file, &public)?;
        Ok(())
    })
}
