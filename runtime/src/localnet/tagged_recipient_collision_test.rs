use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    assembly::{CheckedNativeCall, assemble_checked_calls},
    client::{ChainAdapter, FundingAdapter, HostFailure, Snapshot, Submission},
    funding::{DustFunding, FeePolicy, UnsealedTransaction},
    proof::{CompositionMaterial, PreparedComposition, WitnessContractTarget},
    zkir::IrSource,
};
use anyhow::{Context, Result, ensure};
use coin_structure::{
    coin::{PublicAddress, TokenType, UserAddress},
    contract::ContractAddress,
};
use futures::{executor::block_on, future::pending};
use ledger::structure::{
    ContractAction, GUARANTEED_SEGMENT, Transaction, UnshieldedOffer, Utxo, UtxoOutput,
};
use onchain_runtime::{
    context::{ClaimedUnshieldedSpendsKey, QueryContext},
    state::{ContractState, EntryPointBuf},
};
use rand::{SeedableRng, rngs::StdRng};
use std::{
    collections::BTreeMap,
    env,
    path::Path,
    thread,
    time::{Duration, Instant},
};
use storage::arena::Sp;
use transient_crypto::{curve::Fr, proofs::Zkir};

fn bytes(value: [u8; 32]) -> Json {
    json!({"kind":"bytes", "values":value})
}

fn address(target: &WitnessContractTarget) -> Result<ContractAddress> {
    let raw: [u8; 32] = hex::decode(target.contract_address())?
        .try_into()
        .map_err(|_| anyhow::anyhow!("contract address length"))?;
    Ok(ContractAddress(HashOutput(raw)))
}

struct SyntheticOfferFunding<'a> {
    node: &'a Node,
    dust: &'a crate::funding::DustMaterial,
    dust_parameters: &'a crate::proof::TrustedParameters,
}

impl FundingAdapter for SyntheticOfferFunding<'_> {
    async fn fund(
        &self,
        contract: &crate::proof::ProvedNativeIntent,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<UnsealedTransaction, HostFailure> {
        if *policy != self.node.policy || policy.check(&snapshot.chain).is_err() {
            return Err(HostFailure);
        }
        let state = {
            let cache = self.node.cache.borrow();
            let cache = cache.as_ref().ok_or(HostFailure)?;
            if !cache_matches(cache, snapshot) {
                return Err(HostFailure);
            }
            cache.dust.clone()
        };
        let secret = self
            .node
            .dust_secret
            .borrow()
            .as_ref()
            .ok_or(HostFailure)?
            .clone();
        DustFunding::new(secret, state)
            .fund_test_unshielded_offer(
                contract,
                &policy.network_id,
                &snapshot.state.parameters,
                self.dust,
                self.dust_parameters,
                snapshot.block.tblock,
                FeePolicy {
                    max_dust: policy.max_dust,
                    margin_blocks: 3,
                    max_spends: 8,
                },
                StdRng::from_entropy(),
            )
            .await
            .map(|funded| funded.native().clone())
            .map_err(|_| HostFailure)
    }
}

#[test]
#[ignore = "requires pinned recipient-collision bundles and a funded development node"]
fn funded_tagged_recipient_collision_preserves_spends() -> Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let root = setting("NOCTIUM_RECIPIENT_COLLISION_BUNDLES")?;
        let distribute_pin = setting("NOCTIUM_RECIPIENT_COLLISION_DISTRIBUTE_MANIFEST")?;
        let accept_pin = setting("NOCTIUM_RECIPIENT_COLLISION_ACCEPT_MANIFEST")?;
        let load_bundle = |entry: &str, pin: &str| {
            artifacts::verify(&Path::new(&root).join(entry), Some(pin)).map_err(anyhow::Error::from)
        };
        let distribute_bundle = load_bundle("distribute", &distribute_pin)?;
        let accept_bundle = load_bundle("accept", &accept_pin)?;
        let distribute_plan: crate::Plan =
            serde_json::from_slice(distribute_bundle.file(Role::Plan)?)?;
        let accept_plan: crate::Plan = serde_json::from_slice(accept_bundle.file(Role::Plan)?)?;
        let distribute_circuit = IrSource::load(distribute_bundle.file(Role::Circuit)?)?;
        let accept_circuit = IrSource::load(accept_bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_RECIPIENT_COLLISION_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let distribute_parameters = cache.parameters(distribute_circuit.k()).await?;
        let accept_parameters = cache.parameters(accept_circuit.k()).await?;
        let funded =
            FundedLedgerTest::connect(&setting("NOCTIUM_RECIPIENT_COLLISION_NODE")?, &cache)
                .await?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let mut rng = StdRng::from_entropy();
        let mut make_target = || -> Result<WitnessContractTarget> {
            Ok(WitnessContractTarget::from_state_config(
                ContractBundleSet::new(vec![
                    load_bundle("distribute", &distribute_pin)?,
                    load_bundle("accept", &accept_pin)?,
                ])?,
                br#"{"state":{}}"#,
                ttl,
                &mut rng,
            )?)
        };
        let issuer = make_target()?;
        let other_a = make_target()?;
        let other_b = make_target()?;
        let (_, issuer_deployment) = funded.deploy(&issuer, "accept").await?;
        let (_, a_deployment) = funded.deploy(&other_a, "accept").await?;
        let (_, b_deployment) = funded.deploy(&other_b, "accept").await?;
        let issuer_address = address(&issuer)?;
        let a_address = address(&other_a)?;
        let b_address = address(&other_b)?;
        ensure!(
            issuer_address != a_address && a_address != b_address && issuer_address != b_address,
            "deployment addresses collided"
        );
        let domain = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
        let color = issuer_address.custom_unshielded_token_type(domain);
        let token = TokenType::Unshielded(color);
        let snapshot = funded.node.sync()?;
        let issuer_state = snapshot
            .state
            .contract
            .get(&issuer_address)
            .context("issuer state")?;
        let a_state = snapshot.state.contract.get(&a_address).context("A state")?;
        let b_state = snapshot.state.contract.get(&b_address).context("B state")?;
        for state in [issuer_state, a_state, b_state] {
            ensure!(
                state.balance.get(&token).is_none(),
                "new contract already holds color"
            );
        }
        let distribute_inputs = BTreeMap::from([
            ("domain".into(), bytes(domain.0)),
            ("ownBytes".into(), bytes(issuer_address.0.0)),
            ("otherA".into(), bytes(a_address.0.0)),
            ("otherB".into(), bytes(b_address.0.0)),
            ("skipped".into(), json!(false)),
            ("sameBytesIsContract".into(), json!(false)),
        ]);
        let accept_inputs = |amount: u64| {
            BTreeMap::from([
                ("color".into(), bytes(color.0.0)),
                ("amount".into(), json!(amount.to_string())),
            ])
        };
        let distribute = crate::prepare(
            &distribute_plan,
            &distribute_inputs,
            &issuer_state.data,
            &snapshot.state.parameters,
            issuer_address,
        )?;
        let accepted_a = crate::prepare(
            &accept_plan,
            &accept_inputs(5),
            &a_state.data,
            &snapshot.state.parameters,
            a_address,
        )?;
        let accepted_b = crate::prepare(
            &accept_plan,
            &accept_inputs(2),
            &b_state.data,
            &snapshot.state.parameters,
            b_address,
        )?;
        for (execution, circuit) in [
            (&distribute, &distribute_circuit),
            (&accepted_a, &accept_circuit),
            (&accepted_b, &accept_circuit),
        ] {
            ensure!(
                crate::check(execution, circuit)? == execution.activity_schedule,
                "native relation did not check"
            );
        }
        let effects = &distribute
            .guaranteed
            .as_ref()
            .context("distribute transcript")?
            .effects;
        ensure!(
            effects.unshielded_mints.get(&domain).map(|value| *value) == Some(10)
                && effects.unshielded_inputs.get(&token).map(|value| *value) == Some(17)
                && effects.unshielded_outputs.get(&token).map(|value| *value) == Some(17)
                && effects.claimed_unshielded_spends.size() == 4,
            "issuer aggregate effects differ"
        );
        for (target, amount) in [
            (PublicAddress::Contract(issuer_address), 17u128),
            (PublicAddress::User(UserAddress(issuer_address.0)), 3),
            (PublicAddress::Contract(a_address), 5),
            (PublicAddress::Contract(b_address), 2),
        ] {
            ensure!(
                effects
                    .claimed_unshielded_spends
                    .get(&ClaimedUnshieldedSpendsKey(token, target))
                    .map(|value| *value)
                    == Some(amount),
                "recipient claim differs"
            );
        }
        let calls = [
            CheckedNativeCall {
                execution: &distribute,
                circuit: &distribute_circuit,
                initial_context: QueryContext::new(issuer_state.data.clone(), issuer_address),
                entry_point: EntryPointBuf(b"distribute".to_vec()),
                communication_commitment_rand: Fr::from(53u64),
            },
            CheckedNativeCall {
                execution: &accepted_a,
                circuit: &accept_circuit,
                initial_context: QueryContext::new(a_state.data.clone(), a_address),
                entry_point: EntryPointBuf(b"accept".to_vec()),
                communication_commitment_rand: Fr::from(101u64),
            },
            CheckedNativeCall {
                execution: &accepted_b,
                circuit: &accept_circuit,
                initial_context: QueryContext::new(b_state.data.clone(), b_address),
                entry_point: EntryPointBuf(b"accept".to_vec()),
                communication_commitment_rand: Fr::from(149u64),
            },
        ];
        let draft = assemble_checked_calls(
            &calls,
            &snapshot.state.parameters,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        let materials = [
            CompositionMaterial {
                bundle: &distribute_bundle,
                parameters: &distribute_parameters,
            },
            CompositionMaterial {
                bundle: &accept_bundle,
                parameters: &accept_parameters,
            },
            CompositionMaterial {
                bundle: &accept_bundle,
                parameters: &accept_parameters,
            },
        ];
        let proved = PreparedComposition::from_intent(draft, &snapshot.state, &materials)?
            .prove_locally(StdRng::from_entropy(), pending())
            .await?;
        ensure!(
            proved.native().actions.len() == 3
                && proved
                    .native()
                    .actions
                    .iter_deref()
                    .all(|action| matches!(action, ContractAction::Call(_))),
            "composed proof omitted a call"
        );
        let user_output = UtxoOutput {
            value: 3,
            owner: UserAddress(issuer_address.0),
            type_: color,
        };
        let mut intent = proved.native().clone();
        intent.guaranteed_unshielded_offer = Some(Sp::new(UnshieldedOffer {
            inputs: Default::default(),
            outputs: vec![user_output.clone()].into(),
            signatures: Default::default(),
        }));
        let funding = SyntheticOfferFunding {
            node: &funded.node,
            dust: &funded.dust,
            dust_parameters: &funded.dust_parameters,
        };
        let policy = &funded.node.policy;
        let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy;
        let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
        let bound = BoundTransaction::prepare_test_unshielded_offer(
            &intent,
            policy.clone(),
            &funded.node,
            &funding,
            &signer,
        )
        .await
        .context("bind synthetic user output")?;
        ensure!(
            funded
                .node
                .submit(&bound)
                .await
                .map_err(|_| anyhow::anyhow!("submit failed"))?
                != Submission::Rejected,
            "node rejected funded transaction"
        );
        let deadline = Instant::now() + Duration::from_secs(90);
        let receipt = loop {
            if let Some(receipt) = funded.node.finalized_receipt(&bound)? {
                bound.check_receipt(&receipt)?;
                break receipt;
            }
            ensure!(
                Instant::now() < deadline,
                "recipient-collision transaction did not finalize"
            );
            thread::sleep(Duration::from_millis(500));
        };
        let issuer_after: ContractState<Db> = native_decode(&receipt.contract_state)?;
        let a_after: ContractState<Db> = native_decode(
            receipt
                .secondary_states
                .get(other_a.contract_address())
                .context("A receipt state")?,
        )?;
        let b_after: ContractState<Db> = native_decode(
            receipt
                .secondary_states
                .get(other_b.contract_address())
                .context("B receipt state")?,
        )?;
        ensure!(
            issuer_after
                .balance
                .get(&token)
                .map(|value| *value)
                .unwrap_or(0)
                == 0
                && a_after.balance.get(&token).map(|value| *value) == Some(5)
                && b_after.balance.get(&token).map(|value| *value) == Some(2),
            "finalized contract balances differ"
        );
        let Transaction::Standard(signed) =
            native_decode::<crate::funding::SealedTransaction>(bound.bytes())?
        else {
            anyhow::bail!("recipient-collision receipt must identify a standard transaction");
        };
        let signed_intent = signed
            .intents
            .get(&crate::funding::CONTRACT_SEGMENT)
            .context("signed contract segment missing")?;
        let offer = signed_intent
            .guaranteed_unshielded_offer
            .as_deref()
            .context("signed user offer missing")?;
        ensure!(
            offer.inputs.is_empty()
                && offer.signatures.is_empty()
                && offer.outputs.len() == 1
                && offer.outputs.get(0) == Some(&user_output),
            "signed user output differs from the tagged claim"
        );
        let utxo = Utxo {
            value: user_output.value,
            owner: user_output.owner,
            type_: user_output.type_,
            intent_hash: signed_intent
                .erase_proofs()
                .erase_signatures()
                .intent_hash(GUARANTEED_SEGMENT),
            output_no: 0,
        };
        ensure!(
            funded.node.sync()?.state.utxo.utxos.contains_key(&utxo),
            "exact user output is missing from the finalized ledger"
        );
        println!(
            "{}",
            json!({
                "distributeManifestSha256": distribute_pin,
                "acceptManifestSha256": accept_pin,
                "distributeCircuitSha256": artifacts::digest(distribute_bundle.file(Role::Circuit)?),
                "acceptCircuitSha256": artifacts::digest(accept_bundle.file(Role::Circuit)?),
                "distributeParametersSha256": distribute_parameters.sha256(),
                "acceptParametersSha256": accept_parameters.sha256(),
                "issuer": {"address": issuer.contract_address(),
                    "deploymentHeight": issuer_deployment.height, "finalBalance": "0"},
                "otherA": {"address": other_a.contract_address(),
                    "deploymentHeight": a_deployment.height, "finalBalance": "5"},
                "otherB": {"address": other_b.contract_address(),
                    "deploymentHeight": b_deployment.height, "finalBalance": "2"},
                "transaction": {"color": hex::encode(color.0.0), "height": receipt.height,
                    "finalizedHash": receipt.finalized_hash,
                    "transactionId": receipt.transaction_id, "sameBytesUserClaim": "3"},
                "userOutputConfirmed": true, "taggedClaims": 4,
            })
        );
        Ok(())
    })
}
