use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role, VerifiedBundle},
    client::ContractEvent,
    funding::{CONTRACT_SEGMENT, FeePolicy, UnsealedTransaction, one_intent},
    proof::{self, LocalProver, WitnessContractTarget},
    recorded_receipt::recorded,
    witness_execution,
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
        let endpoint = live_endpoint()?;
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
        prior.check_keys(&crate::circuit_keys::local_parameters()?)?;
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
                let key = operation.v4.as_ref().context("V4 verifier is missing")?;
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
                &before_snapshot.state.parameters,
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
        for (operation, signer, case) in [
            (UPDATE, &other, "a signer outside the authority"),
            (SIBLING, &owner, "a replacement by the same key"),
        ] {
            let refusal = target.start_verifier_key_replacement_client(
                &mut current,
                operation,
                signer,
                ttl,
                &descriptor,
                &setup,
                &mut rng,
            );
            ensure!(
                matches!(
                    refusal,
                    Err(witness_execution::Error::Proof(
                        proof::Error::BindingMismatch
                    ))
                ) && current.is_some(),
                "{case} was not refused with the state token kept"
            );
        }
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
        let proved = crate::native_client::proofless_maintenance(&draft)?;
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
        let stale = crate::native_client::proofless_maintenance(&stale_draft)?;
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
        let refusal = ordinary.prepare_call(
            &mut current,
            &next_parameters,
            BTreeMap::from([("value".into(), json!("15"))]),
            &funded.node.sync()?.state.parameters,
            &mut rng,
        );
        ensure!(
            matches!(refusal, Err(proof::Error::BindingMismatch)) && current.is_some(),
            "the ordinary route did not refuse the unlocked state as another binding"
        );
        let call = target
            .prepare_unlocked_verifier_fixture_call(
                current.as_ref().unwrap(),
                &next,
                BTreeMap::from([("value".into(), json!("15"))]),
                &after_snapshot.state.parameters,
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
        let plan: crate::Plan = serde_json::from_slice(next.file(Role::Plan)?)?;
        let saved = stored_cell(&plan, &called_state.data, "saved")?;
        ensure!(saved == json!("15"), "replacement CALL saved {saved}");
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

fn signed_update(
    draft: &crate::assembly::NativeIntent,
    signer: &base_crypto::schnorr::SigningKey,
) -> anyhow::Result<(ledger::structure::MaintenanceUpdate<Db>, String, String)> {
    let Some(ContractAction::Maintain(update)) = draft.actions.iter_deref().next() else {
        anyhow::bail!("missing maintenance update")
    };
    let signed_by = update
        .signatures
        .iter_deref()
        .next()
        .context("missing authority signature")?;
    ensure!(signed_by.0 == 0, "wrong signing key index");
    let Signature::Schnorr(signature) = &signed_by.1 else {
        anyhow::bail!("expected a Schnorr signature");
    };
    let message = update.data_to_sign();
    ensure!(
        signer.verifying_key().verify(&message, signature),
        "bad authority signature"
    );
    let mut bytes = Vec::new();
    signature.serialize(&mut bytes)?;
    Ok((update.clone(), hex::encode(message), hex::encode(bytes)))
}

async fn maintain(
    funded: &FundedLedgerTest,
    draft: &crate::assembly::NativeIntent,
    binding: crate::proof::ContractStateBinding,
) -> anyhow::Result<(
    crate::proof::ProvedNativeIntent,
    FinalizedReceipt,
    crate::proof::CurrentStateContext,
)> {
    let proved = crate::native_client::proofless_maintenance(draft)?;
    let (bound, receipt) = funded.finalize(&proved).await?;
    ensure!(
        receipt.event == ContractEvent::Maintain,
        "the update did not finalize"
    );
    let current = binding.admit_committed_state(
        &receipt.contract_state,
        bound.expected_state(),
        &receipt.finalized_hash,
        false,
    )?;
    Ok((proved, receipt, current))
}

fn assert_only_authority_changed(
    before: &ContractState<Db>,
    after: &ContractState<Db>,
    owner: &base_crypto::schnorr::SigningKey,
) -> anyhow::Result<()> {
    ensure!(
        after.operations == before.operations,
        "the rotation changed the verifier map"
    );
    ensure!(
        after.data == before.data && after.balance == before.balance,
        "the rotation changed contract data or balance"
    );
    ensure!(
        after.maintenance_authority.counter == before.maintenance_authority.counter + 1,
        "wrong authority counter"
    );
    ensure!(
        after.maintenance_authority.committee
            == vec![
                onchain_runtime::state::ContractMaintenanceVerifyingKey::Schnorr(
                    owner.verifying_key()
                )
            ],
        "wrong authority"
    );
    Ok(())
}

fn without_prover_key(
    root: &Path,
    name: &str,
    bundle: &VerifiedBundle,
    parameters: &crate::proof::TrustedParameters,
) -> anyhow::Result<std::path::PathBuf> {
    let manifest = bundle.manifest();
    let files = manifest
        .entries
        .iter()
        .filter(|entry| entry.role != Role::ProverKey && entry.role != Role::VerifierKey)
        .map(|entry| artifacts::Selection {
            role: entry.role,
            name: entry.name.clone(),
            input: root.join(name).join(&entry.path),
        })
        .collect();
    let recipe = artifacts::Recipe {
        schema_version: manifest.schema_version,
        compiler_digest: manifest.compiler.source_digest.clone(),
        files,
    };
    let copy = root.join(format!("{name}-without-prover-key"));
    let assembled = artifacts::assemble_without_prover_key(recipe, parameters, &copy)?;
    ensure!(assembled.manifest == *manifest, "{name}: another manifest");
    Ok(copy)
}

#[test]
#[ignore = "finalizes a key replacement and two authority rotations on the funded loopback node"]
fn finalizes_two_authority_rotations_after_a_key_replacement() -> anyhow::Result<()> {
    block_on(async {
        let root = env::var("NOCTIUM_AUTHORITY_STATE_BUNDLES")?;
        let pins: BTreeMap<String, String> =
            serde_json::from_str(&env::var("NOCTIUM_AUTHORITY_STATE_PINS")?)?;
        let load = |name: &str| {
            let pin = pins
                .get(name)
                .with_context(|| format!("missing {name} pin"))?;
            artifacts::verify(&Path::new(&root).join(name), Some(pin)).map_err(anyhow::Error::from)
        };
        let cache = ProofCache::new(
            env::var("NOCTIUM_AUTHORITY_STATE_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&live_endpoint()?, &cache).await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let [first, second, third, fourth] =
            std::array::from_fn(|_| base_crypto::schnorr::SigningKey::sample(&mut rng));
        let prior = load("prior")?;
        prior.check_keys(&crate::circuit_keys::local_parameters()?)?;
        let target = WitnessContractTarget::from_staged_verifier_replacement_config(
            ContractBundleSet::new(vec![load("replacement")?, load("sibling")?])?,
            &prior,
            br#"{"state":{"saved":"0"}}"#,
            first.verifying_key(),
            ttl,
            &mut rng,
        )?;
        let (initial, deployment) = funded.deploy(&target, UPDATE).await?;
        let state = |receipt: &FinalizedReceipt| -> anyhow::Result<ContractState<Db>> {
            Ok(native_decode(&receipt.contract_state)?)
        };

        let (draft, binding) =
            target.prepare_verifier_key_replacement(&initial, UPDATE, &first, ttl, &mut rng)?;
        let (_, replacement, replaced) = maintain(&funded, &draft, binding).await?;
        let replaced_state = state(&replacement)?;
        ensure!(
            replaced_state.operations != state(&deployment)?.operations,
            "the key replacement changed no key"
        );

        let (draft, binding) = target.prepare_authority_rotation(
            &replaced,
            &first,
            second.verifying_key(),
            ttl,
            &mut rng,
        )?;
        let (_, message, signature) = signed_update(&draft, &first)?;
        let (_, rotation, rotated) = maintain(&funded, &draft, binding).await?;
        let rotated_state = state(&rotation)?;
        assert_only_authority_changed(&replaced_state, &rotated_state, &second)?;

        let mut refusals = crate::refusal::Refusals::default();
        refusals.add(
            "the first authority after its replacement",
            target
                .prepare_authority_rotation(&rotated, &first, third.verifying_key(), ttl, &mut rng)
                .map(drop),
            "noctium_proof_BindingMismatch",
        );
        let (draft, binding) = target.prepare_authority_rotation(
            &rotated,
            &second,
            third.verifying_key(),
            ttl,
            &mut rng,
        )?;
        let (mut stale, second_message, second_signature) = signed_update(&draft, &second)?;
        let (second_proved, second_rotation, last) = maintain(&funded, &draft, binding).await?;
        assert_only_authority_changed(&rotated_state, &state(&second_rotation)?, &third)?;
        for (case, retired) in [
            ("the first authority after both rotations", &first),
            ("the second authority after both rotations", &second),
        ] {
            refusals.add(
                case,
                target
                    .prepare_authority_rotation(
                        &last,
                        retired,
                        fourth.verifying_key(),
                        ttl,
                        &mut rng,
                    )
                    .map(drop),
                "noctium_proof_BindingMismatch",
            );
        }

        let live = funded.node.sync()?;
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        let check = |intent| {
            one_intent(&live.chain.network_id, CONTRACT_SEGMENT, intent).well_formed(
                &live.state,
                strictness,
                live.block.tblock,
            )
        };
        refusals.add(
            "the second rotation again under the third authority",
            check(second_proved)
                .map(drop)
                .map_err(|error| format!("{error:?}")),
            "InvalidCommitteeSignature",
        );
        stale.signatures = vec![ledger::structure::SignaturesValue(
            0,
            Signature::Schnorr(third.sign(&mut rng, &stale.data_to_sign())),
        )]
        .into();
        let draft = crate::assembly::NativeIntent::empty(
            &mut rng,
            base_crypto::time::Timestamp::from_secs(ttl),
        )
        .add_maintenance_update(stale);
        let admitted = check(crate::native_client::proofless_maintenance(&draft)?)?;
        let context = TransactionContext {
            ref_state: live.state.clone(),
            block_context: live.block.clone(),
            whitelist: None,
        };
        let (after, result) = live.state.apply(&admitted, &context);
        let TransactionResult::PartialSuccess(segments, events) = &result else {
            anyhow::bail!("wrong result of an old counter: {result:?}");
        };
        ensure!(events.is_empty(), "an old counter produced events");
        refusals.add(
            "the third authority with an old counter",
            segments
                .get(&CONTRACT_SEGMENT)
                .context("missing contract segment")?
                .as_ref()
                .map_err(|error| format!("{error:?}")),
            "ReplayCounterMismatch",
        );
        let address = coin_structure::contract::ContractAddress(HashOutput(
            hex::decode(target.contract_address())?
                .try_into()
                .map_err(|_| anyhow::anyhow!("wrong contract address size"))?,
        ));
        ensure!(
            after.contract.get(&address) == live.state.contract.get(&address),
            "an old counter changed the contract"
        );
        let finalized = state(&second_rotation)?;
        for (name, installed) in [("prior", &state(&deployment)?), ("replacement", &finalized)] {
            let bundle = load(name)?;
            let degree = IrSource::load(bundle.file(Role::Circuit)?)?.k();
            let parameters = cache.parameters(degree).await?;
            let copy = without_prover_key(Path::new(&root), name, &bundle, &parameters)?;
            let regenerate =
                |state| artifacts::verify_and_regenerate(&copy, &pins[name], state, &parameters);
            ensure!(
                regenerate(installed)?.file(Role::ProverKey)? == bundle.file(Role::ProverKey)?,
                "{name}: another prover key"
            );
            let (case, other) = if name == "prior" {
                (
                    "the prover key of the operation that was replaced",
                    &finalized,
                )
            } else {
                (
                    "the prover key of the operation before its insertion",
                    &state(&deployment)?,
                )
            };
            refusals.add(
                case,
                regenerate(other).map(drop),
                "the deployed contract does not hold the verifier key of this bundle",
            );
        }
        let counters = [&deployment, &replacement, &rotation, &second_rotation]
            .into_iter()
            .map(|receipt| Ok(state(receipt)?.maintenance_authority.counter))
            .collect::<anyhow::Result<Vec<_>>>()?;
        println!(
            "{}",
            json!({
                "pins": pins,
                "entrypoint": UPDATE,
                "sibling": SIBLING,
                "deployment": recorded(&deployment),
                "replacement": recorded(&replacement),
                "rotation": recorded(&rotation),
                "dataToSignHex": message,
                "signatureHex": signature,
                "secondRotation": recorded(&second_rotation),
                "secondDataToSignHex": second_message,
                "secondSignatureHex": second_signature,
                "authorityCounters": counters,
                "proverKeysRegenerated": ["prior", "replacement"],
                "refused": refusals.reasons(),
            })
        );
        Ok(())
    })
}
