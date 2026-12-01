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
use base_crypto::fab::AlignedValue;
use coin_structure::{coin::Info, transfer::Recipient};
use futures::{executor::block_on, future::pending};
use ledger::structure::GUARANTEED_SEGMENT;
use onchain_runtime::{
    context::QueryContext,
    state::{ContractState, EntryPointBuf, StateValue},
};
use rand::{
    SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::json;
use std::{
    collections::BTreeMap,
    env,
    path::Path,
    thread,
    time::{Duration, Instant},
};
use storage::storage::Map;
use transient_crypto::{
    commitment::PedersenRandomness,
    curve::Fr,
    proofs::{Proof, Zkir},
};
use zswap::{Offer, Output, prove::ZswapResolver};

fn bytes(value: [u8; 32]) -> Json {
    json!({"kind":"bytes","values":value})
}

fn book_inputs(
    domain: HashOutput,
    coin: &Info,
    recipient: ContractAddress,
) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("domain".into(), bytes(domain.0)),
        ("nonce".into(), bytes(coin.nonce.0.0)),
        ("color".into(), bytes(coin.type_.0.0)),
        ("recipient".into(), bytes(recipient.0.0)),
    ])
}

fn accept_inputs(coin: &Info) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("nonce".into(), bytes(coin.nonce.0.0)),
        ("color".into(), bytes(coin.type_.0.0)),
    ])
}

fn address(target: &WitnessContractTarget) -> Result<ContractAddress> {
    let raw: [u8; 32] = hex::decode(target.contract_address())?
        .try_into()
        .map_err(|_| anyhow::anyhow!("contract address length"))?;
    Ok(ContractAddress(HashOutput(raw)))
}

fn assert_collections(state: &ContractState<Db>, coin: &Info, index: u64) -> Result<()> {
    let qualified = AlignedValue::from(coin.qualify(index));
    let StateValue::Array(slots) = state.data.get_ref() else {
        anyhow::bail!("expected root collection slots");
    };
    ensure!(slots.len() == 4, "unexpected collection count");
    let Some(StateValue::Cell(cell)) = slots.get(0) else {
        anyhow::bail!("coin Cell missing")
    };
    ensure!(
        **cell == qualified,
        "coin Cell differs from finalized booking"
    );
    let Some(StateValue::Map(set)) = slots.get(1) else {
        anyhow::bail!("coin Set missing")
    };
    ensure!(
        set.size() == 1 && set.contains_key(&qualified),
        "coin Set differs from finalized booking"
    );
    let Some(StateValue::Array(list)) = slots.get(2) else {
        anyhow::bail!("coin List missing")
    };
    ensure!(
        list.len() == 3
            && matches!(list.get(0), Some(StateValue::Cell(head)) if **head == qualified)
            && matches!(list.get(2), Some(StateValue::Cell(length)) if **length == AlignedValue::from(1u64)),
        "coin List head or length differs from finalized booking"
    );
    Ok(())
}

struct ComposedReceiveFunding<'a> {
    node: &'a Node,
    dust: &'a crate::funding::DustMaterial,
    dust_parameters: &'a crate::proof::TrustedParameters,
    offer: Offer<Proof, Db>,
    randomness: PedersenRandomness,
}

impl FundingAdapter for ComposedReceiveFunding<'_> {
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
            .fund_test_shielded_offer(
                contract,
                self.offer.clone(),
                self.randomness,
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

async fn finalize_bound(node: &Node, bound: &BoundTransaction) -> Result<FinalizedReceipt> {
    ensure!(
        node.submit(bound)
            .await
            .map_err(|_| anyhow::anyhow!("submit failed"))?
            != Submission::Rejected,
        "node rejected funded call"
    );
    let deadline = Instant::now() + Duration::from_secs(90);
    loop {
        if let Some(receipt) = node.finalized_receipt(bound)? {
            bound.check_receipt(&receipt)?;
            return Ok(receipt);
        }
        ensure!(Instant::now() < deadline, "funded receipt did not finalize");
        thread::sleep(Duration::from_millis(500));
    }
}

#[test]
#[ignore = "requires accept and book bundles plus an isolated funded development node"]
fn funded_other_contract_booking_matches_cell_set_and_list() -> Result<()> {
    block_on(async {
        let setting = |name: &str| env::var(name).with_context(|| format!("missing {name}"));
        let artifact = |entry: &str| -> Result<(String, String, artifacts::VerifiedBundle)> {
            let name = entry.to_uppercase();
            let path = setting(&format!(
                "NOCTIUM_EXPLICIT_CONTRACT_COLLECTIONS_{name}_BUNDLE"
            ))?;
            let pin = setting(&format!(
                "NOCTIUM_EXPLICIT_CONTRACT_COLLECTIONS_{name}_MANIFEST"
            ))?;
            let bundle = artifacts::verify(Path::new(&path), Some(&pin))?;
            let plan: crate::Plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            ensure!(plan.entrypoint == entry, "wrong bundled entrypoint");
            Ok((path, pin, bundle))
        };
        let (accept_path, accept_pin, accept_bundle) = artifact("accept")?;
        let (book_path, book_pin, book_bundle) = artifact("book")?;
        let accept_plan: crate::Plan = serde_json::from_slice(accept_bundle.file(Role::Plan)?)?;
        let book_plan: crate::Plan = serde_json::from_slice(book_bundle.file(Role::Plan)?)?;
        let accept_circuit = IrSource::load(accept_bundle.file(Role::Circuit)?)?;
        let book_circuit = IrSource::load(book_bundle.file(Role::Circuit)?)?;
        let cache = ProofCache::new(
            setting("NOCTIUM_EXPLICIT_CONTRACT_COLLECTIONS_PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let accept_parameters = cache
            .parameters(accept_circuit.k())
            .await
            .context("accept parameters")?;
        let book_parameters = cache
            .parameters(book_circuit.k())
            .await
            .context("book parameters")?;
        let funded = FundedLedgerTest::connect(
            &setting("NOCTIUM_EXPLICIT_CONTRACT_COLLECTIONS_NODE")?,
            &cache,
        )
        .await
        .context("connect funded ledger")?;
        let ttl = funded.node.sync()?.block.tblock.to_secs() + 1800;
        let zero = bytes([0; 32]);
        let state = serde_json::to_vec(&json!({"state":{
            "coinSlot":{"nonce":zero.clone(),"color":zero,"value":"0","mtIndex":"0"},
            "coinSet":[],"coinList":[],"seedPot":[]
        }}))?;
        let mut rng = StdRng::from_entropy();
        let mut new_target = || -> Result<WitnessContractTarget> {
            let bundles = ContractBundleSet::new(vec![
                artifacts::verify(Path::new(&accept_path), Some(&accept_pin))?,
                artifacts::verify(Path::new(&book_path), Some(&book_pin))?,
            ])
            .context("pair contract bundles")?;
            Ok(
                WitnessContractTarget::from_state_config(bundles, &state, ttl, &mut rng)
                    .context("create contract target")?,
            )
        };
        let recipient = new_target().context("recipient target")?;
        let issuer = new_target().context("issuer target")?;
        ensure!(
            recipient.contract_address() != issuer.contract_address(),
            "contracts are not distinct"
        );
        let (_, recipient_deployment) = funded
            .deploy(&recipient, "accept")
            .await
            .context("deploy recipient")?;
        let (_, issuer_deployment) = funded
            .deploy(&issuer, "book")
            .await
            .context("deploy issuer")?;
        let recipient_address = address(&recipient)?;
        let issuer_address = address(&issuer)?;
        let domain = HashOutput([1; 32]);
        let coin = Info::new(
            &mut OsRng,
            5,
            issuer_address.custom_shielded_token_type(domain),
        );
        let commitment = coin.commitment(&Recipient::Contract(recipient_address));
        let snapshot = funded.node.sync()?;
        let output = Output::<_, Db>::new_contract_owned(
            &mut StdRng::from_entropy(),
            &coin,
            Some(GUARANTEED_SEGMENT),
            recipient_address,
        )?;
        let raw_offer =
            Offer::new(vec![], vec![output], vec![]).context("construct other-contract output")?;
        let randomness = raw_offer.binding_randomness();
        let (_, indices) = snapshot.state.zswap.try_apply(&raw_offer, None)?;
        let index = *indices.get(&commitment).context("output booking missing")?;
        let issuer_state = snapshot
            .state
            .contract
            .get(&issuer_address)
            .context("issuer state")?;
        let recipient_state = snapshot
            .state
            .contract
            .get(&recipient_address)
            .context("recipient state")?;
        let issuer_before = funded
            .node
            .finalized_contract_state(issuer.contract_address())?
            .bytes;
        let issuer_data = issuer_state.data.clone();
        let recipient_data = recipient_state.data.clone();
        let prepare_book = |booking: Map<_, _>| {
            let mut context = QueryContext::new(issuer_data.clone(), issuer_address);
            context.call_context.com_indices = booking;
            crate::prepare_with_context(
                &book_plan,
                &book_inputs(domain, &coin, recipient_address),
                context,
                &snapshot.state.parameters,
            )
        };
        ensure!(
            prepare_book(Map::new()).is_err(),
            "absent booking prepared a call"
        );
        let wrong = ContractAddress(HashOutput([9; 32]));
        let wrong_commitment = coin.commitment(&Recipient::Contract(wrong));
        ensure!(
            prepare_book(Map::new().insert(wrong_commitment, index)).is_err(),
            "wrong-recipient booking prepared a call"
        );
        ensure!(
            funded
                .node
                .finalized_contract_state(issuer.contract_address())?
                .bytes
                == issuer_before,
            "rejected bookings changed issuer state"
        );
        let booked = prepare_book(indices.clone())?;
        ensure!(
            crate::check(&booked, &book_circuit)? == booked.activity_schedule,
            "issuer relation did not check"
        );
        let mut accept_context = QueryContext::new(recipient_data, recipient_address);
        accept_context.call_context.com_indices = indices.clone();
        let accepted = crate::prepare_with_context(
            &accept_plan,
            &accept_inputs(&coin),
            accept_context,
            &snapshot.state.parameters,
        )?;
        ensure!(
            crate::check(&accepted, &accept_circuit)? == accepted.activity_schedule,
            "recipient relation did not check"
        );
        let book_effects = &booked
            .guaranteed
            .as_ref()
            .context("book transcript")?
            .effects;
        let accept_effects = &accepted
            .guaranteed
            .as_ref()
            .context("accept transcript")?
            .effects;
        ensure!(
            book_effects.shielded_mints.get(&domain).map(|value| *value) == Some(5)
                && accept_effects.claimed_shielded_receives.size() == 1
                && accept_effects.claimed_shielded_receives.member(&commitment),
            "mint and receive claims differ"
        );
        let calls = [
            CheckedNativeCall {
                execution: &booked,
                circuit: &book_circuit,
                initial_context: {
                    let mut context = QueryContext::new(issuer_data, issuer_address);
                    context.call_context.com_indices = indices.clone();
                    context
                },
                entry_point: EntryPointBuf(b"book".to_vec()),
                communication_commitment_rand: Fr::from(53u64),
            },
            CheckedNativeCall {
                execution: &accepted,
                circuit: &accept_circuit,
                initial_context: {
                    let mut context =
                        QueryContext::new(recipient_state.data.clone(), recipient_address);
                    context.call_context.com_indices = indices.clone();
                    context
                },
                entry_point: EntryPointBuf(b"accept".to_vec()),
                communication_commitment_rand: Fr::from(101u64),
            },
        ];
        let intent = assemble_checked_calls(
            &calls,
            &snapshot.state.parameters,
            ttl,
            &mut StdRng::from_entropy(),
        )
        .context("assemble checked calls")?;
        let selections = [
            CompositionMaterial {
                bundle: &book_bundle,
                parameters: &book_parameters,
            },
            CompositionMaterial {
                bundle: &accept_bundle,
                parameters: &accept_parameters,
            },
        ];
        let proved = PreparedComposition::from_intent(intent, &snapshot.state, &selections)
            .context("prepare composed intent")?
            .prove_locally(StdRng::from_entropy(), pending())
            .await
            .context("prove composed intent")?;
        let mut provider = cache.provider.clone();
        provider.expected_data = zswap::ZSWAP_EXPECTED_FILES.to_vec();
        let resolver = ZswapResolver(provider);
        let (_, offer) = raw_offer
            .prove(
                builtin_zkir::LocalProvingProvider {
                    rng: StdRng::from_entropy(),
                    resolver: &resolver,
                    params: &resolver,
                },
                GUARANTEED_SEGMENT,
            )
            .await?;
        let funding = ComposedReceiveFunding {
            node: &funded.node,
            dust: &funded.dust,
            dust_parameters: &funded.dust_parameters,
            offer: offer.clone(),
            randomness,
        };
        let policy = &funded.node.policy;
        let approve = |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy;
        let signer = ExplicitSeal::new(approve, StdRng::from_entropy());
        let bound = BoundTransaction::prepare_shielded_receive(
            proved.native(),
            &offer,
            policy.clone(),
            &funded.node,
            &funding,
            &signer,
        )
        .await
        .context("bind composed other-contract output")?;
        let receipt = finalize_bound(&funded.node, &bound).await?;
        ensure!(
            funded
                .node
                .finalized_contract_state(issuer.contract_address())?
                .bytes
                == receipt.contract_state,
            "issuer state differs from finalized receipt"
        );
        ensure!(
            issuer_before != receipt.contract_state,
            "issuer collections did not change after booking"
        );
        let issuer_after: ContractState<Db> = native_decode(&receipt.contract_state)?;
        assert_collections(&issuer_after, &coin, index)?;
        let recipient_after = receipt
            .secondary_states
            .get(recipient.contract_address())
            .context("recipient state absent from receipt")?;
        ensure!(
            funded
                .node
                .finalized_contract_state(recipient.contract_address())?
                .bytes
                == *recipient_after,
            "recipient state differs from finalized receipt"
        );
        let observed = funded.node.replay_to(
            &receipt.finalized_hash,
            &mut funded.node.cache.borrow_mut(),
            None,
        )?;
        let leaf = observed
            .state
            .zswap
            .coin_coms
            .index(index)
            .context("booked output missing")?;
        ensure!(
            leaf.0.0 == commitment.0.0 && leaf.1.as_deref() == Some(&recipient_address),
            "booked output commitment or recipient differs"
        );
        println!(
            "{}",
            json!({
                "bookManifestSha256":book_pin,"acceptManifestSha256":accept_pin,
                "bookCircuitSha256":artifacts::digest(book_bundle.file(Role::Circuit)?),
                "acceptCircuitSha256":artifacts::digest(accept_bundle.file(Role::Circuit)?),
                "bookParametersSha256":book_parameters.sha256(),
                "acceptParametersSha256":accept_parameters.sha256(),
                "issuer":issuer.contract_address(),"recipient":recipient.contract_address(),
                "issuerDeployment":{"height":issuer_deployment.height,"finalizedHash":issuer_deployment.finalized_hash,
                    "transactionId":issuer_deployment.transaction_id},
                "recipientDeployment":{"height":recipient_deployment.height,"finalizedHash":recipient_deployment.finalized_hash,
                    "transactionId":recipient_deployment.transaction_id},
                "book":{"height":receipt.height,"finalizedHeight":receipt.finalized_height,
                    "finalizedHash":receipt.finalized_hash,"transactionId":receipt.transaction_id,
                    "issuerStateSha256":artifacts::digest(&receipt.contract_state),
                    "recipientStateSha256":artifacts::digest(recipient_after)},
                "bookingIndex":index,"bookingCommitment":hex::encode(commitment.0.0),
                "bookingRecipient":hex::encode(recipient_address.0.0),
                "cellSetListMatchFinalizedBooking":true,
                "absentBookingRejectedBeforeSubmission":true,
                "wrongRecipientRejectedBeforeSubmission":true
            })
        );
        Ok(())
    })
}
