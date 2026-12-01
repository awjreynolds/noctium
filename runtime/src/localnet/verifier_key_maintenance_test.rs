use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role, VerifiedBundle},
    client::ContractEvent,
    funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction, one_intent},
    proof::{LocalProver, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, ensure};
use futures::executor::block_on;
use ledger::{
    error::{MalformedTransaction, TransactionInvalid},
    structure::{ContractAction, Signature},
};
use onchain_runtime::state::{ContractState, EntryPointBuf};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{env, future::pending, path::Path};
use transient_crypto::proofs::Zkir;

const UPDATE: &str = "updateValue";
const SIBLING: &str = "readValue";

#[test]
#[ignore = "deploys a fresh synthetic verifier-maintenance contract on the funded loopback node"]
fn finalizes_atomic_replacement_and_rejects_removed_key() -> anyhow::Result<()> {
    block_on(async {
        let endpoint = env::var("NOCTIUM_VERIFIER_MAINTENANCE_NODE")?;
        ensure!(
            endpoint == "http://127.0.0.1:19944",
            "expected the funded loopback node"
        );
        let bundle_root = env::var("NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES")?;
        let root = Path::new(&bundle_root);
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&env::var("NOCTIUM_VERIFIER_MAINTENANCE_PINS")?)?;
        let load = |name: &str| {
            artifacts::verify(
                &root.join(name),
                Some(
                    pins.get(name)
                        .with_context(|| format!("missing {name} pin"))?,
                ),
            )
            .map_err(anyhow::Error::from)
        };
        let prior = load("prior")?;
        let next = load("replacement")?;
        let sibling = load("sibling")?;
        let cache = ProofCache::new(
            env::var("NOCTIUM_VERIFIER_MAINTENANCE_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let start = funded.node.sync()?;
        let ttl = start.block.tblock.to_secs() + 1800;
        let chain = &start.chain;
        let mut rng = StdRng::from_entropy();
        let owner = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let other = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let load_target = |next: VerifiedBundle| {
            ContractBundleSet::new(vec![next, load("sibling")?]).map_err(anyhow::Error::from)
        };
        let new_bundles = load_target(load("replacement")?)?;
        let state_config = br#"{"state":{"saved":"0"}}"#;
        let target = WitnessContractTarget::from_staged_verifier_replacement_config(
            new_bundles,
            &prior,
            state_config,
            owner.verifying_key(),
            ttl,
            &mut rng,
        )?;
        let (initial, deployment) = funded.deploy(&target, UPDATE).await?;
        let mut current = Some(initial);
        let before_snapshot = funded.node.sync()?;
        let before: ContractState<Db> = native_decode(&deployment.contract_state)?;
        let entry = EntryPointBuf(UPDATE.as_bytes().to_vec());
        let neighbor = EntryPointBuf(SIBLING.as_bytes().to_vec());
        let verify_key =
            |state: &ContractState<Db>, name: &EntryPointBuf, bundle: &VerifiedBundle| {
                let operation = state
                    .operations
                    .get(name)
                    .context("entrypoint is missing")?;
                let key = operation.v3.as_ref().context("V4 verifier is missing")?;
                let mut bytes = Vec::new();
                serialize::tagged_serialize(key, &mut bytes)?;
                ensure!(
                    bytes == bundle.file(Role::VerifierKey)?,
                    "installed key differs from bundle"
                );
                Ok::<_, anyhow::Error>(())
            };
        verify_key(&before, &entry, &prior)?;
        verify_key(&before, &neighbor, &sibling)?;

        let old_k = IrSource::load(prior.file(Role::Circuit)?)?.k();
        let old_parameters = cache.parameters(old_k).await?;
        let old_call = target
            .prepare_unlocked_verifier_fixture_call(
                current.as_ref().unwrap(),
                &prior,
                BTreeMap::from([("value".into(), json!("14"))]),
                ttl,
                &mut rng,
            )?
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &old_parameters,
                1_048_576,
                pending(),
            )
            .await?;
        let old_transaction = one_intent(
            &chain.network_id,
            CONTRACT_SEGMENT,
            old_call.native().clone(),
        );
        let mut proof_check = WellFormedStrictness::default();
        proof_check.enforce_balancing = false;
        old_transaction
            .well_formed(
                &before_snapshot.state,
                proof_check,
                before_snapshot.block.tblock,
            )
            .map_err(|error| {
                anyhow::anyhow!("prior proof under its installed verifier: {error:?}")
            })?;

        let policy = &funded.node.policy;
        let descriptor = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "policy":{
                "networkId":policy.network_id, "genesis":policy.genesis,
                "specVersion":policy.spec_version, "transactionVersion":policy.transaction_version,
                "profile":policy.profile, "maxDust":policy.max_dust.to_string()
            },
            "capabilities":{"chain":"chain","funding":"wallet","signing":"signer","journal":"store"}
        }))?;
        let setup = serde_json::to_vec(&json!({
            "hostContext":{
                "protocolVersion":1, "namespace":"maintenance-test", "baseRevision":"r0",
                "attemptId":"a".repeat(64), "capabilities":[{
                    "id":"store", "namespace":"maintenance-test", "keyPrefix":"maintenance/",
                    "operations":["private_state.compare_exchange.v1"]
                }],
                "operations":[], "providers":[], "commitCapability":"store"
            }, "stages":[]
        }))?;
        ensure!(
            target
                .start_verifier_key_replacement_client(
                    &mut current,
                    UPDATE,
                    &other,
                    ttl,
                    &descriptor,
                    &setup,
                    &mut rng,
                )
                .is_err()
                && current.is_some(),
            "foreign signer consumed the state token"
        );
        ensure!(
            target
                .start_verifier_key_replacement_client(
                    &mut current,
                    SIBLING,
                    &owner,
                    ttl,
                    &descriptor,
                    &setup,
                    &mut rng,
                )
                .is_err()
                && current.is_some(),
            "unchanged sibling produced an update"
        );
        let (draft, binding) = target.prepare_verifier_key_replacement(
            current.as_ref().unwrap(),
            UPDATE,
            &owner,
            ttl,
            &mut rng,
        )?;
        let public_client = target.start_verifier_key_replacement_client(
            &mut current,
            UPDATE,
            &owner,
            ttl,
            &descriptor,
            &setup,
            &mut rng,
        )?;
        ensure!(
            current.is_none(),
            "successful construction did not consume the state token"
        );
        drop(public_client);

        let Some(ContractAction::Maintain(update)) = draft.actions.iter_deref().next() else {
            anyhow::bail!("expected one native maintenance action");
        };
        let signature = update
            .signatures
            .iter_deref()
            .next()
            .context("missing authority signature")?;
        let Signature::Schnorr(signature) = &signature.1 else {
            anyhow::bail!("expected the Schnorr signature");
        };
        ensure!(
            owner
                .verifying_key()
                .verify(&update.data_to_sign(), signature),
            "signature failed"
        );
        let proved =
            crate::native_client::prove_maintenance(&draft, &before_snapshot.state.parameters)?;
        let (bound, replacement) = funded.finalize(&proved).await?;
        ensure!(
            replacement.event == ContractEvent::Maintain,
            "missing applied maintenance receipt"
        );
        let after: ContractState<Db> = native_decode(&replacement.contract_state)?;
        ensure!(
            after.maintenance_authority.counter == 1,
            "wrong successor counter"
        );
        ensure!(
            after.maintenance_authority.committee == before.maintenance_authority.committee,
            "replacement changed the committee"
        );
        ensure!(
            after.maintenance_authority.threshold == before.maintenance_authority.threshold,
            "replacement changed the threshold"
        );
        ensure!(
            after.operations.size() == 2 && before.operations.size() == 2,
            "replacement changed the map size"
        );
        ensure!(
            before.data == after.data && before.balance == after.balance,
            "replacement changed ledger data"
        );
        verify_key(&after, &entry, &next)?;
        verify_key(&after, &neighbor, &sibling)?;
        let mut current = Some(binding.admit_committed_state(
            &replacement.contract_state,
            bound.expected_state(),
            &replacement.finalized_hash,
            false,
        )?);
        let after_snapshot = funded.node.sync()?;
        let old_error = old_transaction
            .well_formed(
                &after_snapshot.state,
                proof_check,
                after_snapshot.block.tblock,
            )
            .err()
            .context("removed proof unexpectedly passed")?;
        ensure!(
            matches!(old_error, MalformedTransaction::InvalidProof(_)),
            "wrong verification failure: {old_error:?}"
        );

        let stale_draft = crate::assembly::NativeIntent::empty(
            &mut rng,
            base_crypto::time::Timestamp::from_secs(ttl - 1),
        )
        .add_maintenance_update(update.clone());
        let stale = crate::native_client::prove_maintenance(
            &stale_draft,
            &after_snapshot.state.parameters,
        )?;
        let stale_transaction = one_intent(&chain.network_id, CONTRACT_SEGMENT, stale.clone());
        let stale_verified = stale_transaction
            .well_formed(
                &after_snapshot.state,
                proof_check,
                after_snapshot.block.tblock,
            )
            .context("stale transaction failed before ledger state application")?;
        let context = TransactionContext {
            ref_state: after_snapshot.state.clone(),
            block_context: after_snapshot.block.clone(),
            whitelist: None,
        };
        let (_, stale_outcome) = after_snapshot.state.apply(&stale_verified, &context);
        ensure!(
            matches!(
                &stale_outcome,
                TransactionResult::PartialSuccess(segments, events)
                    if events.is_empty()
                        && matches!(
                            segments.get(&CONTRACT_SEGMENT),
                            Some(Err(TransactionInvalid::ReplayCounterMismatch(_)))
                        )
            ),
            "wrong stale authority failure: {stale_outcome:?}"
        );
        let funding = DevelopmentFunding::new(
            &funded.node,
            &funded.dust,
            &funded.dust_parameters,
            FeePolicy {
                max_dust: funded.node.policy.max_dust,
                margin_blocks: 3,
                max_spends: 8,
            },
            StdRng::from_entropy(),
        );
        let approve =
            |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == &funded.node.policy;
        let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
        ensure!(
            matches!(
                BoundTransaction::prepare(
                    &stale,
                    funded.node.policy.clone(),
                    &funded.node,
                    &funding,
                    &signer
                )
                .await,
                Err(crate::client::Error::InvalidTransaction)
            ),
            "stale authority counter passed transaction admission"
        );

        // Preserve the public SDK's bootstrap lock gate. This fixture exercises the ledger
        // verifier against the unlocked contract using the same native assembly and funding.
        let next_k = IrSource::load(next.file(Role::Circuit)?)?.k();
        let next_parameters = cache.parameters(next_k).await?;
        let ordinary = target.operation(UPDATE, &next_parameters, ttl)?;
        ensure!(
            ordinary
                .prepare_call(
                    &mut current,
                    &next_parameters,
                    BTreeMap::from([("value".into(), json!("15"))]),
                    &mut rng,
                )
                .is_err()
                && current.is_some(),
            "the ordinary route accepted an unlocked state"
        );
        let call = target
            .prepare_unlocked_verifier_fixture_call(
                current.as_ref().unwrap(),
                &next,
                BTreeMap::from([("value".into(), json!("15"))]),
                ttl,
                &mut rng,
            )?
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &next_parameters,
                1_048_576,
                pending(),
            )
            .await?;
        let (_, called) = funded.finalize(call.native()).await?;
        ensure!(
            called.event == ContractEvent::Call,
            "missing replacement CALL receipt"
        );
        let called_state: ContractState<Db> = native_decode(&called.contract_state)?;
        ensure!(
            called_state.maintenance_authority == after.maintenance_authority,
            "CALL changed authority"
        );
        ensure!(
            called_state.data != after.data,
            "replacement CALL did not write state"
        );
        verify_key(&called_state, &entry, &next)?;
        verify_key(&called_state, &neighbor, &sibling)?;

        println!(
            "{}",
            json!({
                "pins": pins,
                "entrypoint": UPDATE,
                "sibling": SIBLING,
                "oldProofRejected": true,
                "staleCounterRejected": true,
                "priorDegree": old_k,
                "replacementDegree": next_k,
                "sealedReplacementHex": hex::encode(bound.bytes()),
                "dataToSignHex": hex::encode(update.data_to_sign()),
                "deployment": deployment,
                "replacement": replacement,
                "call": called,
            })
        );
        Ok(())
    })
}

#[test]
#[ignore = "finalizes two signed authority rotations on the funded loopback node"]
fn finalizes_authority_rotation_with_verifier_map() -> anyhow::Result<()> {
    block_on(async {
        let endpoint = env::var("NOCTIUM_AUTHORITY_STATE_NODE")?;
        ensure!(
            endpoint == "http://127.0.0.1:19944",
            "expected the funded loopback node"
        );
        let root = env::var("NOCTIUM_AUTHORITY_STATE_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&env::var("NOCTIUM_AUTHORITY_STATE_PINS")?)?;
        let load = |name: &str| {
            artifacts::verify(
                &Path::new(&root).join(name),
                Some(
                    pins.get(name)
                        .with_context(|| format!("missing {name} pin"))?,
                ),
            )
            .map_err(anyhow::Error::from)
        };
        let update_bundle = load("replacement")?;
        let sibling_bundle = load("sibling")?;
        let cache = ProofCache::new(
            env::var("NOCTIUM_AUTHORITY_STATE_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let start = funded.node.sync()?;
        let ttl = start.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let signer = base_crypto::schnorr::SigningKey::from_bytes(&[29; 32])
            .map_err(|_| anyhow::anyhow!("invalid public signer A"))?;
        let successor = base_crypto::schnorr::SigningKey::from_bytes(&[30; 32])
            .map_err(|_| anyhow::anyhow!("invalid public signer B"))?;
        let target = WitnessContractTarget::from_staged_state_config(
            ContractBundleSet::new(vec![update_bundle, sibling_bundle])?,
            br#"{"state":{"saved":"0"}}"#,
            &[UPDATE.to_owned()],
            signer.verifying_key(),
            ttl,
            &mut rng,
        )?;
        let (initial, deployment) = funded.deploy(&target, UPDATE).await?;
        let deployed: ContractState<Db> = native_decode(&deployment.contract_state)?;
        ensure!(
            deployed.operations.size() == 1,
            "wrong initial verifier map"
        );
        ensure!(
            deployed.maintenance_authority.counter == 0,
            "wrong initial counter"
        );

        let (install, install_binding) = target.prepare_installation(
            &initial,
            &[SIBLING.to_owned()],
            &signer,
            false,
            ttl,
            &mut rng,
        )?;
        let install = crate::native_client::prove_maintenance(
            &install,
            &funded.node.sync()?.state.parameters,
        )?;
        let (installed_bound, installed_receipt) = funded.finalize(&install).await?;
        let installed: ContractState<Db> = native_decode(&installed_receipt.contract_state)?;
        ensure!(
            installed.operations.size() == 2,
            "incomplete installed verifier map"
        );
        ensure!(
            installed.maintenance_authority.counter == 1,
            "wrong installed counter"
        );
        let installed_token = install_binding.admit_committed_state(
            &installed_receipt.contract_state,
            installed_bound.expected_state(),
            &installed_receipt.finalized_hash,
            false,
        )?;

        let (rotation, rotation_binding) = target.prepare_authority_rotation(
            &installed_token,
            &signer,
            successor.verifying_key(),
            ttl,
            &mut rng,
        )?;
        let Some(ContractAction::Maintain(update)) = rotation.actions.iter_deref().next() else {
            anyhow::bail!("missing rotation update")
        };
        let signed_bytes = hex::encode(update.data_to_sign());
        let signed_by = update
            .signatures
            .iter_deref()
            .next()
            .context("missing authority signature")?;
        ensure!(signed_by.0 == 0, "wrong signing key index");
        let Signature::Schnorr(signature) = &signed_by.1 else {
            anyhow::bail!("expected a Schnorr signature");
        };
        ensure!(
            signer
                .verifying_key()
                .verify(&update.data_to_sign(), signature),
            "bad rotation signature"
        );
        let mut signature_bytes = Vec::new();
        signature.serialize(&mut signature_bytes)?;
        let rotation = crate::native_client::prove_maintenance(
            &rotation,
            &funded.node.sync()?.state.parameters,
        )?;
        let (rotation_bound, rotation_receipt) = funded.finalize(&rotation).await?;
        let rotated: ContractState<Db> = native_decode(&rotation_receipt.contract_state)?;
        ensure!(
            rotation_receipt.event == ContractEvent::Maintain,
            "rotation did not finalize"
        );
        ensure!(
            rotated.operations == installed.operations,
            "rotation changed verifier map"
        );
        ensure!(
            rotated.data == installed.data && rotated.balance == installed.balance,
            "rotation changed contract data or balance"
        );
        ensure!(
            rotated.maintenance_authority.counter == 2,
            "wrong rotated counter"
        );
        ensure!(
            rotated.maintenance_authority.committee
                == vec![
                    onchain_runtime::state::ContractMaintenanceVerifyingKey::Schnorr(
                        successor.verifying_key()
                    )
                ],
            "wrong successor authority"
        );
        let rotated_token = rotation_binding.admit_committed_state(
            &rotation_receipt.contract_state,
            rotation_bound.expected_state(),
            &rotation_receipt.finalized_hash,
            false,
        )?;
        let third = base_crypto::schnorr::SigningKey::from_bytes(&[31; 32])
            .map_err(|_| anyhow::anyhow!("invalid public signer C"))?;
        ensure!(
            target
                .prepare_authority_rotation(
                    &rotated_token,
                    &signer,
                    third.verifying_key(),
                    ttl,
                    &mut rng,
                )
                .is_err(),
            "retired signer was accepted"
        );
        let (second, second_binding) = target.prepare_authority_rotation(
            &rotated_token,
            &successor,
            third.verifying_key(),
            ttl,
            &mut rng,
        )?;
        let Some(ContractAction::Maintain(second_update)) = second.actions.iter_deref().next()
        else {
            anyhow::bail!("missing second rotation update")
        };
        let mut stale_update = second_update.clone();
        let second_signed_bytes = hex::encode(second_update.data_to_sign());
        let second_signed_by = second_update
            .signatures
            .iter_deref()
            .next()
            .context("missing second authority signature")?;
        ensure!(second_signed_by.0 == 0, "wrong second signing key index");
        let Signature::Schnorr(second_signature) = &second_signed_by.1 else {
            anyhow::bail!("expected a second Schnorr signature");
        };
        ensure!(
            successor
                .verifying_key()
                .verify(&second_update.data_to_sign(), second_signature),
            "bad second rotation signature"
        );
        let mut second_signature_bytes = Vec::new();
        second_signature.serialize(&mut second_signature_bytes)?;
        let second = crate::native_client::prove_maintenance(
            &second,
            &funded.node.sync()?.state.parameters,
        )?;
        let (second_bound, second_receipt) = funded.finalize(&second).await?;
        let final_state: ContractState<Db> = native_decode(&second_receipt.contract_state)?;
        ensure!(
            second_receipt.event == ContractEvent::Maintain,
            "second rotation did not finalize"
        );
        ensure!(
            final_state.operations == installed.operations,
            "second rotation changed verifier map"
        );
        ensure!(
            final_state.data == installed.data && final_state.balance == installed.balance,
            "second rotation changed contract data or balance"
        );
        ensure!(
            final_state.maintenance_authority.counter == 3,
            "wrong second rotated counter"
        );
        ensure!(
            final_state.maintenance_authority.committee
                == vec![
                    onchain_runtime::state::ContractMaintenanceVerifyingKey::Schnorr(
                        third.verifying_key()
                    )
                ],
            "wrong final authority"
        );
        let final_token = second_binding.admit_committed_state(
            &second_receipt.contract_state,
            second_bound.expected_state(),
            &second_receipt.finalized_hash,
            false,
        )?;
        let fourth = base_crypto::schnorr::SigningKey::from_bytes(&[32; 32])
            .map_err(|_| anyhow::anyhow!("invalid public signer D"))?;
        for retired in [&signer, &successor] {
            ensure!(
                target
                    .prepare_authority_rotation(
                        &final_token,
                        retired,
                        fourth.verifying_key(),
                        ttl,
                        &mut rng,
                    )
                    .is_err(),
                "retired signer prepared a third rotation"
            );
        }

        let stale_snapshot = funded.node.sync()?;
        let retired_transaction = one_intent(
            &stale_snapshot.chain.network_id,
            CONTRACT_SEGMENT,
            second.clone(),
        );
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        ensure!(
            retired_transaction
                .well_formed(
                    &stale_snapshot.state,
                    strictness,
                    stale_snapshot.block.tblock
                )
                .is_err(),
            "old B transaction passed current C state admission"
        );
        stale_update.signatures = vec![ledger::structure::SignaturesValue(
            0,
            Signature::Schnorr(third.sign(&mut rng, &stale_update.data_to_sign())),
        )]
        .into();
        let stale_draft = crate::assembly::NativeIntent::empty(
            &mut rng,
            base_crypto::time::Timestamp::from_secs(ttl),
        )
        .add_maintenance_update(stale_update);
        let stale = crate::native_client::prove_maintenance(
            &stale_draft,
            &stale_snapshot.state.parameters,
        )?;
        let stale_transaction =
            one_intent(&stale_snapshot.chain.network_id, CONTRACT_SEGMENT, stale);
        let stale_verified = stale_transaction.well_formed(
            &stale_snapshot.state,
            strictness,
            stale_snapshot.block.tblock,
        )?;
        let context = TransactionContext {
            ref_state: stale_snapshot.state.clone(),
            block_context: stale_snapshot.block.clone(),
            whitelist: None,
        };
        let (stale_after, stale_result) = stale_snapshot.state.apply(&stale_verified, &context);
        ensure!(
            matches!(
                &stale_result,
                TransactionResult::PartialSuccess(segments, events)
                    if events.is_empty()
                        && matches!(
                            segments.get(&CONTRACT_SEGMENT),
                            Some(Err(TransactionInvalid::ReplayCounterMismatch(_)))
                        )
            ),
            "wrong second stale counter result: {stale_result:?}"
        );
        let address = coin_structure::contract::ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("wrong contract address size"))?,
        ));
        let stale_contract = stale_after
            .contract
            .get(&address)
            .context("missing stale contract")?;
        let current_contract = stale_snapshot
            .state
            .contract
            .get(&address)
            .context("missing current contract")?;
        ensure!(
            stale_contract.operations == current_contract.operations
                && stale_contract.maintenance_authority == current_contract.maintenance_authority
                && stale_contract.data == current_contract.data
                && stale_contract.balance == current_contract.balance,
            "stale counter mutated the contract"
        );
        println!(
            "{}",
            json!({
                "authorityStateFixture": {
                    "pins": pins,
                    "entrypoint": UPDATE,
                    "sibling": SIBLING,
                    "dataToSignHex": signed_bytes,
                    "signatureHex": hex::encode(signature_bytes),
                    "deployment": deployment,
                    "installed": installed_receipt,
                    "rotation": rotation_receipt,
                    "secondDataToSignHex": second_signed_bytes,
                    "secondSignatureHex": hex::encode(second_signature_bytes),
                    "secondRotation": second_receipt,
                    "retiredSignerRejectedBeforeSubmission": true,
                    "bothRetiredSignersRejectedBeforeSubmission": true,
                    "retiredBTransactionRejectedAtAdmission": true,
                    "secondStaleCounterRejectedWithoutMutation": true
                }
            })
        );
        Ok(())
    })
}
