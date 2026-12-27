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
use transient_crypto::proofs::Zkir;

#[test]
#[ignore = "requires pinned K6 bundles and a fresh disposable development node"]
fn finalized_calls_survive_staged_replacement_and_lock() -> anyhow::Result<()> {
    run_staged_upgrade(None)
}

include!("staged_upgrade_restart.rs");
include!("staged_upgrade_audit.rs");
include!("staged_upgrade_node.rs");
include!("staged_upgrade_browser.rs");
include!("layout_migration_test.rs");
include!("layout_competition_test.rs");

#[test]
#[ignore = "requires pinned K6 bundles and a fresh disposable development node"]
fn recovers_replacement_and_lock_after_broadcast() -> anyhow::Result<()> {
    let journal = PathBuf::from(env::var("NOCTIUM_STAGED_UPGRADE_JOURNAL")?);
    let start = env::var("NOCTIUM_STAGED_UPGRADE_START")?.parse()?;
    run_staged_upgrade(Some((journal, start)))
}

fn public_receipt(row: &FinalizedReceipt) -> Json {
    json!({
        "contractAddress": row.contract_address,
        "event": row.event,
        "height": row.height.to_string(),
        "blockHash": row.block_hash,
        "finalizedHeight": row.finalized_height.to_string(),
        "finalizedHash": row.finalized_hash,
        "transactionId": row.transaction_id,
        "extrinsicIndex": row.extrinsic_index,
        "extrinsicHash": row.extrinsic_hash,
        "contractStateBytes": row.contract_state.len(),
        "contractStateSha256": artifacts::digest(&row.contract_state),
        "contractStateHex": hex::encode(&row.contract_state),
    })
}

fn run_staged_upgrade(restart: Option<(PathBuf, u64)>) -> anyhow::Result<()> {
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
        prior.check_keys(&crate::circuit_keys::local_parameters()?)?;
        let next = load("replacement")?;
        let cache = ProofCache::new(
            env::var("NOCTIUM_STAGED_UPGRADE_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let circuit = crate::zkir::IrSource::load(next.file(Role::Circuit)?)?;
        let params = cache.parameters(circuit.k()).await?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let owner = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let rebuild = || -> anyhow::Result<WitnessContractTarget> {
            Ok(
                WitnessContractTarget::from_staged_verifier_replacement_config(
                    ContractBundleSet::new(vec![load("replacement")?, load("sibling")?])?,
                    &prior,
                    br#"{"state":{"saved":"0"}}"#,
                    owner.verifying_key(),
                    ttl,
                    &mut StdRng::from_entropy(),
                )?,
            )
        };
        let mut target = rebuild()?;
        let plan: crate::Plan = serde_json::from_slice(prior.file(Role::Plan)?)?;
        let expected = |value: &str| {
            crate::create_state(&plan, &BTreeMap::from([("saved".into(), json!(value))]))
        };
        let (initial, deploy) = if let Some((journal, _)) = &restart {
            deploy_with_journal(&funded, &target, OP, journal).await?
        } else {
            funded.deploy(&target, OP).await?
        };
        ensure!(
            deploy.event == ContractEvent::Deploy && initial.data_for_test() == &expected("0")?,
            "initial state"
        );
        let node = match &restart {
            Some((journal, _)) if env::var_os("NOCTIUM_STAGED_UPGRADE_NODE_REPLAY").is_some() => {
                Some(node_recovery_config(
                    journal,
                    ttl,
                    owner.verifying_key(),
                    &deploy,
                    &funded.node.policy,
                )?)
            }
            _ => None,
        };
        let proposes = env::var_os("NOCTIUM_STAGED_UPGRADE_NODE_PROPOSAL").is_some();
        ensure!(
            !proposes || node.is_some(),
            "a Node proposal needs the Node replay"
        );
        let browser = match (&restart, env::var_os("NOCTIUM_STAGED_UPGRADE_BROWSER")) {
            (Some((journal, _)), Some(host)) if node.is_none() => Some(BrowserHost::new(
                &host
                    .into_string()
                    .map_err(|_| anyhow::anyhow!("browser host"))?,
                journal,
                ttl,
                owner.verifying_key(),
                &deploy,
                &funded.node.policy,
            )?),
            (_, None) => None,
            _ => anyhow::bail!("a browser proposal needs a journal and no Node replay"),
        };
        let mut receipts = vec![deploy];
        let mut recoveries = Vec::new();
        let mut attempts = Vec::new();
        let mut spent = None;
        let mut current = Some(initial);
        for (bundle, value, lock) in [(&prior, "14", false), (&next, "15", true)] {
            let op = target.operation(OP, &params, ttl)?;
            let prepared = op.prepare_staged_verifier_call(
                &mut current,
                bundle,
                &params,
                BTreeMap::from([("value".into(), json!(value))]),
                &funded.node.sync()?.state.parameters,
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
            let call_id = artifacts::digest(
                format!("staged-call:{}:{value}", target.contract_address()).as_bytes(),
            );
            let (bound, call) = match &restart {
                Some((journal, _)) if proposes || browser.is_some() => {
                    let bound = prepare_staged_transaction(&funded, proved.native()).await?;
                    let call =
                        finalize_with_journal(&funded, &bound, &call_id, OP, journal).await?;
                    (bound, call)
                }
                _ => funded.finalize(proved.native()).await?,
            };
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
            let update = crate::native_client::proofless_maintenance(&draft)?;
            let action = if lock {
                json!({"kind": "lock"})
            } else {
                json!({"kind": "replaceVerifier", "operation": OP})
            };
            let (successor, receipt) = if let Some(host) = &browser {
                let request = HostProposal {
                    call: node_call(&call_id, bound.transaction_id()),
                    action,
                    draft: &draft,
                    expected_state: binding.expected_state(),
                    spent: spent.take(),
                };
                let (receipt, evidence, used) =
                    maintain_in_browser(host, &funded, request, &owner).await?;
                spent = Some(used);
                recoveries.push(evidence);
                let admitted = binding.admit_committed_state(
                    &receipt.contract_state,
                    binding.expected_state(),
                    &receipt.finalized_hash,
                    false,
                )?;
                (admitted, receipt)
            } else if let Some((journal, _)) = &restart {
                let address = target.contract_address().to_owned();
                drop((op, target));
                let (lost, proposal) = match &node {
                    Some(config) if proposes => {
                        let request = HostProposal {
                            call: node_call(&call_id, bound.transaction_id()),
                            action,
                            draft: &draft,
                            expected_state: binding.expected_state(),
                            spent: spent.take(),
                        };
                        let (lost, proposal, used) =
                            propose_maintenance_in_node(config, request, &owner, journal, ttl)
                                .await?;
                        spent = Some(used);
                        (lost, Some(proposal))
                    }
                    _ => (
                        submit_and_lose_acknowledgement(
                            &funded,
                            &update,
                            &address,
                            journal,
                            node.as_ref(),
                        )
                        .await?,
                        None,
                    ),
                };
                attempts.push(lost.attempt_id.clone());
                let (recovered, receipt, mut evidence, restored) =
                    finalize_maintenance_with_restart(
                        &funded,
                        lost,
                        &address,
                        journal,
                        ttl,
                        rebuild,
                        node.as_ref(),
                    )
                    .await?;
                target = restored;
                ensure!(
                    binding.expected_state() == receipt.contract_state.as_slice(),
                    "recovered maintenance differs from the original prediction"
                );
                if let Some(proposal) = proposal {
                    evidence["proposal"] = proposal;
                }
                recoveries.push(evidence);
                (recovered, receipt)
            } else {
                let (bound, receipt) = funded.finalize(&update).await?;
                let admitted = binding.admit_committed_state(
                    &receipt.contract_state,
                    bound.expected_state(),
                    &receipt.finalized_hash,
                    false,
                )?;
                (admitted, receipt)
            };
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
            ensure!(
                successor.data_for_test() == &after.data,
                "recovered storage changed"
            );
            current = Some(successor);
            receipts.push(receipt);
        }
        ensure!(
            target
                .operation(OP, &params, ttl)?
                .context_matches(current.as_ref().unwrap()),
            "locked call route"
        );
        let public: Vec<_> = receipts.iter().map(public_receipt).collect();
        let file = std::fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(env::var("NOCTIUM_STAGED_UPGRADE_REPORT")?)?;
        if let Some((_, start)) = restart {
            let mut report = json!({"receipts": public, "recoveries": recoveries});
            if let Some(config) = node {
                let mut recovered = vec![];
                for (entry, row, id) in report["recoveries"]
                    .as_array_mut()
                    .unwrap()
                    .iter_mut()
                    .zip([&receipts[2], &receipts[4]])
                    .zip(&attempts)
                    .map(|((entry, row), id)| (entry, row, id))
                {
                    let accepted = entry
                        .as_object_mut()
                        .unwrap()
                        .remove("nodeCommit")
                        .context("missing Node commit")?;
                    let terminal = recover_in_node(&config, id, row, Phase::Committed)?;
                    recovered.push(json!({"accepted": accepted, "terminal": terminal}));
                }
                report["nodeRecoveries"] = json!(recovered);
            }
            staged_upgrade_audit::audit_staged_upgrade(
                &endpoint,
                start,
                &public,
                &[
                    ContractEvent::Deploy,
                    ContractEvent::Call,
                    ContractEvent::Maintain,
                    ContractEvent::Call,
                    ContractEvent::Maintain,
                ],
            )?;
            serde_json::to_writer(file, &report)?;
        } else {
            serde_json::to_writer(file, &public)?;
        }
        Ok(())
    })
}
