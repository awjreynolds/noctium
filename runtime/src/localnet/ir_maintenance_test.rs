use super::*;
use crate::{
    artifacts::{self, Role},
    assembly::NativeIntent,
    client::ContractEvent,
    proof::{IrMaintenanceAction, build_ir_update},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use futures::executor::block_on;
use ledger::{error::TransactionInvalid, structure::ContractDeploy};
use onchain_runtime::state::{
    ContractMaintenanceAuthority, ContractMaintenanceVerifyingKey, ContractState, EntryPointBuf,
};
use rand::{SeedableRng, rngs::StdRng};
use std::{env, path::Path};

#[test]
#[ignore = "deploys and updates one development contract on the funded loopback node"]
fn finalizes_ir_insert_and_remove() -> anyhow::Result<()> {
    block_on(async {
        let endpoint = live_endpoint()?;
        let cache = ProofCache::new(
            env::var("NOCTIUM_IR_MAINTENANCE_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache)
            .await
            .context("connect funded test")?;
        let start = funded.node.sync().context("sync initial ledger")?;
        let ttl = start.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let signer = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let entry = EntryPointBuf(b"knownOperation".to_vec());
        let sibling = EntryPointBuf(b"sibling".to_vec());
        let bundle = artifacts::verify(
            Path::new(&env::var("NOCTIUM_IR_MAINTENANCE_BUNDLE")?),
            Some(&env::var("NOCTIUM_IR_MAINTENANCE_MANIFEST")?),
        )?;
        let ir = bundle.file(Role::Circuit)?;
        ensure!(IrSource::load(ir).is_ok(), "compiled circuit is invalid");
        let verifier = bundle.check_keys(&crate::circuit_keys::local_parameters()?)?;
        let mut ready = ContractState::<Db>::default();
        ready.operations = ready
            .operations
            .insert(
                entry.clone(),
                verifier.operation(),
            )
            .insert(
                sibling.clone(),
                verifier.operation(),
            );
        ready.maintenance_authority = ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
                signer.verifying_key(),
            )],
            threshold: 1,
            counter: 0,
        };
        let deploy = ContractDeploy::new(&mut rng, ready.clone());
        let address = deploy.address();
        let address_hex = hex::encode(address.0.0);
        let deployment =
            NativeIntent::empty(&mut rng, Timestamp::from_secs(ttl)).add_deploy(deploy);
        let (_, proved_deployment) = deployment
            .prove(
                crate::funding::CONTRACT_SEGMENT,
                zswap::prove::zkir_v4::ZkirV4ProvingProvider {
                    rng: StdRng::from_entropy(),
                    resolver: &funded.dust,
                    params: &funded.dust_parameters,
                },
                &start.state.parameters.cost_model.runtime_cost_model,
            )
            .await
            .map_err(|error| anyhow::anyhow!("deployment proof: {error:?}"))?;
        let (_, deployed) = funded.finalize(&proved_deployment).await?;
        ensure!(
            deployed.event == ContractEvent::Deploy,
            "deployment did not finalize"
        );
        let before: ContractState<Db> = native_decode(&deployed.contract_state)?;
        ensure!(before == ready, "deployed state differs");

        let (insert_draft, inserted) = build_ir_update(
            &ready,
            &before,
            &address_hex,
            "knownOperation",
            ir,
            &signer,
            IrMaintenanceAction::Insert,
            ttl,
            &mut rng,
        )?;
        let insert =
            crate::native_client::proofless_maintenance(&insert_draft)?;
        let (_, inserted_receipt) = funded.finalize(&insert).await?;
        ensure!(
            inserted_receipt.event == ContractEvent::Maintain,
            "insert did not finalize"
        );
        let actual_inserted: ContractState<Db> = native_decode(&inserted_receipt.contract_state)?;
        ensure!(actual_inserted == inserted, "inserted state differs");
        ensure!(
            actual_inserted.operations.get(&sibling) == before.operations.get(&sibling),
            "sibling changed"
        );

        let stale_snapshot = funded.node.sync()?;
        let Some(ledger::structure::ContractAction::Maintain(insert_update)) =
            insert_draft.actions.iter_deref().next()
        else {
            anyhow::bail!("missing insert update")
        };
        let stale_draft = NativeIntent::empty(&mut rng, Timestamp::from_secs(ttl - 1))
            .add_maintenance_update(insert_update.clone());
        let stale = crate::native_client::proofless_maintenance(&stale_draft)?;
        let stale_transaction = crate::funding::one_intent(
            &start.chain.network_id,
            crate::funding::CONTRACT_SEGMENT,
            stale,
        );
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        let stale_verified = stale_transaction
            .well_formed(
                &stale_snapshot.state,
                strictness,
                stale_snapshot.block.tblock,
            )
            .context("stale insert failed before state application")?;
        let context = TransactionContext {
            ref_state: stale_snapshot.state.clone(),
            block_context: stale_snapshot.block.clone(),
            whitelist: None,
        };
        let (_, stale_result) = stale_snapshot.state.apply(&stale_verified, &context);
        ensure!(
            matches!(
                &stale_result,
                TransactionResult::PartialSuccess(segments, events)
                    if events.is_empty() && matches!(
                        segments.get(&crate::funding::CONTRACT_SEGMENT),
                        Some(Err(TransactionInvalid::ReplayCounterMismatch(_)))
                    )
            ),
            "wrong stale counter result: {stale_result:?}"
        );

        let (remove_draft, restored) = build_ir_update(
            &ready,
            &actual_inserted,
            &address_hex,
            "knownOperation",
            ir,
            &signer,
            IrMaintenanceAction::Remove,
            ttl,
            &mut rng,
        )?;
        let remove = crate::native_client::proofless_maintenance(&remove_draft)?;
        let (_, removed_receipt) = funded.finalize(&remove).await?;
        ensure!(
            removed_receipt.event == ContractEvent::Maintain,
            "remove did not finalize"
        );
        let actual_restored: ContractState<Db> = native_decode(&removed_receipt.contract_state)?;
        ensure!(actual_restored == restored, "removed state differs");
        ensure!(
            actual_restored.operations == before.operations,
            "verifier map changed"
        );

        let Some(ledger::structure::ContractAction::Maintain(remove_update)) =
            remove_draft.actions.iter_deref().next()
        else {
            anyhow::bail!("missing remove update")
        };
        println!(
            "{}",
            json!({
                "irMaintenanceLocalnet": {
                    "address": address_hex,
                    "operation": "knownOperation",
                    "sibling": "sibling",
                    "irHex": hex::encode(ir),
                    "irSha256": artifacts::digest(ir),
                    "insertDataToSignHex": hex::encode(insert_update.data_to_sign()),
                    "removeDataToSignHex": hex::encode(remove_update.data_to_sign()),
                    "deployment": deployed,
                    "insertion": inserted_receipt,
                    "removal": removed_receipt,
                    "staleCounterRejected": true
                }
            })
        );
        Ok(())
    })
}
