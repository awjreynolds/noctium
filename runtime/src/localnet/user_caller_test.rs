use super::*;
use crate::{
    artifacts::{self, ContractBundleSet, Role},
    client::{ChainAdapter, Observation, Submission},
    funding::{CONTRACT_SEGMENT, SealedTransaction},
    proof::{
        ContractOperationTarget, CurrentStateContext, LocalProver, ProvedIntent,
        ProvedNativeIntent, TrustedParameters, WitnessContractTarget,
    },
    refusal::Refusals,
    unshielded_caller::validate_guaranteed_caller_offer,
    zkir::IrSource,
};
use anyhow::{Context, anyhow, bail, ensure};
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{NIGHT, UserAddress},
    contract::ContractAddress,
};
use futures::{executor::block_on, future::pending};
use ledger::structure::{
    ContractAction, IntentHash, LedgerState, SigningKey, Transaction, Utxo, UtxoOutput, UtxoSpend,
};
use onchain_runtime::state::{ChargedState, ContractState};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::json;
use std::{env, path::Path, time::Instant};
use storage::arena::Sp;
use transient_crypto::proofs::Zkir;

const MAX_PROOF_RESPONSE: usize = 1_048_576;
const GUARANTEED_SEGMENT: u16 = 0;

struct CallerContract {
    target: WitnessContractTarget,
    operation: ContractOperationTarget,
    parameters: TrustedParameters,
    plan: crate::Plan,
    manifest: String,
    k: u8,
}

impl CallerContract {
    async fn load(
        operation: &str,
        state: serde_json::Value,
        ttl: u64,
        cache: &ProofCache,
    ) -> anyhow::Result<Self> {
        let manifest = setting("MANIFEST")?;
        let bundle = artifacts::verify(Path::new(&setting("BUNDLE")?), Some(&manifest))?;
        let plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
        let k = IrSource::load(bundle.file(Role::Circuit)?)?.k();
        let parameters = cache.parameters(k).await?;
        let target = WitnessContractTarget::from_state_config(
            ContractBundleSet::new(vec![bundle])?,
            &serde_json::to_vec(&json!({ "state": state }))?,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        Ok(Self {
            operation: target.operation(operation, &parameters, ttl)?,
            target,
            parameters,
            plan,
            manifest,
            k,
        })
    }

    fn state(&self, values: serde_json::Value) -> anyhow::Result<ChargedState<Db>> {
        crate::create_state(&self.plan, &serde_json::from_value(values)?)
    }

    fn address(&self) -> anyhow::Result<ContractAddress> {
        Ok(ContractAddress(HashOutput(
            hex::decode(self.target.contract_address())?
                .try_into()
                .map_err(|_| anyhow!("invalid contract address"))?,
        )))
    }
}

struct User {
    ledger: FundedLedgerTest,
    key: SigningKey,
    address: UserAddress,
}

impl User {
    async fn connect(wallet: u8, cache: &ProofCache) -> anyhow::Result<Self> {
        let mut seed = zeroize::Zeroizing::new([0u8; 32]);
        seed[31] = wallet;
        let private = bip32::XPrv::derive_from_path(&*seed, &"m/44'/2400'/0'/0/0".parse()?)?;
        let key_bytes = zeroize::Zeroizing::new(<[u8; 32]>::from(private.private_key().to_bytes()));
        let key = SigningKey::Schnorr(
            base_crypto::schnorr::SigningKey::from_bytes(&*key_bytes)
                .map_err(|error| anyhow!("development Schnorr key: {error}"))?,
        );
        Ok(Self {
            ledger: FundedLedgerTest::connect_wallet(&setting("NODE")?, cache, wallet).await?,
            address: UserAddress::from(key.verifying_key()),
            key,
        })
    }

    fn night(&self, state: &LedgerState<Db>) -> Vec<Utxo> {
        state
            .utxo
            .utxos
            .iter()
            .map(|entry| (*entry.0).clone())
            .filter(|utxo| utxo.owner == self.address && utxo.type_ == NIGHT && utxo.value > 0)
            .collect()
    }

    fn balance(&self, state: &LedgerState<Db>) -> u128 {
        self.night(state).iter().map(|utxo| utxo.value).sum()
    }

    fn select(&self, state: &LedgerState<Db>) -> anyhow::Result<UtxoSpend> {
        let coin = self
            .night(state)
            .into_iter()
            .min_by_key(|utxo| utxo.value)
            .context("the development wallet holds no NIGHT")?;
        Ok(UtxoSpend {
            value: coin.value,
            type_: coin.type_,
            intent_hash: coin.intent_hash,
            output_no: coin.output_no,
            owner: self.key.verifying_key(),
        })
    }

    async fn prove(
        &self,
        contract: &CallerContract,
        current: &mut Option<CurrentStateContext>,
        spend: &UtxoSpend,
    ) -> anyhow::Result<ProvedIntent> {
        let prepared = contract.operation.prepare_call_with_unshielded_caller(
            current,
            &contract.parameters,
            BTreeMap::new(),
            &self.ledger.node.sync()?,
            &self.ledger.node.policy,
            spend,
            &mut StdRng::from_entropy(),
        )?;
        ensure!(current.is_none(), "the call did not take its state token");
        Ok(prepared
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                &contract.parameters,
                MAX_PROOF_RESPONSE,
                pending(),
            )
            .await?)
    }

    async fn bind(&self, proved: &ProvedIntent) -> anyhow::Result<BoundTransaction> {
        self.ledger
            .bind(proved.native(), TestFunding::Caller(self.key.clone()))
            .await
    }

    fn returned_night_generates_dust(
        &self,
        state: &LedgerState<Db>,
        spend: &UtxoSpend,
        proved: &ProvedIntent,
    ) -> anyhow::Result<bool> {
        ensure!(
            !state.utxo.utxos.contains_key(&Utxo::from(spend.clone())),
            "the spent NIGHT coin stayed live"
        );
        let intent_hash = return_intent(proved);
        let returned = self
            .night(state)
            .into_iter()
            .find(|utxo| utxo.intent_hash == intent_hash)
            .context("the spent NIGHT did not come back")?;
        ensure!(
            returned.value == spend.value,
            "the returned NIGHT differs from the spent NIGHT"
        );
        let generating = &state.dust.generation.night_indices;
        Ok(generating.contains_key(&returned.initial_nonce()))
    }
}

fn setting(name: &str) -> anyhow::Result<String> {
    let name = format!("NOCTIUM_USER_CALLER_{name}");
    env::var(&name).with_context(|| format!("missing {name}"))
}

fn proof_cache() -> anyhow::Result<ProofCache> {
    Ok(ProofCache::new(
        setting("PARAMETER_CACHE")?.into(),
        "https://srs.midnight.network/".parse()?,
    )?)
}

fn return_intent(proved: &ProvedIntent) -> IntentHash {
    proved
        .native()
        .erase_proofs()
        .erase_signatures()
        .intent_hash(GUARANTEED_SEGMENT)
}

fn call_parts(proved: &ProvedIntent) -> anyhow::Result<Vec<&'static str>> {
    let Some(ContractAction::Call(call)) = proved.native().actions.get(0) else {
        bail!("the proved intent holds no call");
    };
    let parts = [
        ("guaranteed", call.guaranteed_transcript.is_some()),
        ("fallible", call.fallible_transcript.is_some()),
    ];
    Ok(parts
        .into_iter()
        .filter_map(|(part, used)| used.then_some(part))
        .collect())
}

fn dust_paid(bound: &BoundTransaction) -> anyhow::Result<u128> {
    let sealed: SealedTransaction = native_decode(bound.bytes())?;
    let Transaction::Standard(standard) = &sealed else {
        bail!("the bound transaction is not a standard transaction");
    };
    let mut paid = 0;
    for intent in standard.intents.iter() {
        for actions in intent.1.dust_actions.iter() {
            for spend in actions.spends.iter_deref() {
                paid += spend.v_fee;
            }
        }
    }
    Ok(paid)
}

fn check_offer(snapshot: &Snapshot, intent: &ProvedNativeIntent) -> anyhow::Result<()> {
    validate_guaranteed_caller_offer(snapshot, intent).map_err(|error| anyhow!("{error:?}"))
}

fn refuse_altered_offers(
    user: &User,
    proved: &ProvedIntent,
    refusals: &mut Refusals,
) -> anyhow::Result<()> {
    let snapshot = user.ledger.node.sync()?;
    let mut rng = StdRng::from_entropy();
    let offer = proved
        .native()
        .guaranteed_unshielded_offer
        .as_deref()
        .context("the proved call holds no offer")?;
    let stranger = SigningKey::Schnorr(base_crypto::schnorr::SigningKey::sample(&mut rng));
    let mut signed_by = |key: &SigningKey| {
        let keys = vec![key.clone(); offer.inputs.len()];
        let intent = proved.native().clone();
        intent.sign(&mut rng, CONTRACT_SEGMENT, &keys, &[], &[])
    };
    signed_by(&user.key).map_err(|error| anyhow!("the owner could not sign: {error}"))?;
    refusals.add(
        "a signature by a key that does not own the NIGHT",
        signed_by(&stranger),
        "supplied signing key does not match verifying key",
    );

    check_offer(&snapshot, proved.native()).context("the exact offer was refused")?;
    let mut altered = proved.native().clone();
    let mut altered_offer = offer.clone();
    let mut outputs: Vec<UtxoOutput> = (&altered_offer.outputs).into();
    outputs[0].value += 1;
    altered_offer.outputs = outputs.into();
    altered.guaranteed_unshielded_offer = Some(Sp::new(altered_offer));
    refusals.add(
        "a return that is larger than the spent NIGHT",
        check_offer(&snapshot, &altered),
        "InvalidOffer",
    );
    Ok(())
}

async fn observe_as_user(
    user: &User,
    contract: &CallerContract,
    state: CurrentStateContext,
    refusals: &mut Refusals,
) -> anyhow::Result<serde_json::Value> {
    let spend = user.select(&user.ledger.node.sync()?.state)?;
    let proved = user.prove(contract, &mut Some(state), &spend).await?;
    let bound = user.bind(&proved).await?;
    refuse_altered_offers(user, &proved, refusals)?;
    let receipt = user.ledger.submit_and_finalize(&bound).await?;
    let finalized: ContractState<Db> = native_decode(&receipt.contract_state)?;
    let expected = contract.state(json!({
        "observedUser": {"kind": "bytes", "values": user.address.0.0},
    }))?;
    ensure!(
        finalized.data.get_ref() == expected.get_ref(),
        "the ledger supplied another caller"
    );
    let after = user.ledger.node.sync()?;
    refusals.add(
        "a second use of the spent NIGHT",
        check_offer(&after, proved.native()),
        "SpendNotInSnapshot",
    );
    let generates_dust = user.returned_night_generates_dust(&after.state, &spend, &proved)?;
    Ok(json!({
        "callParts": call_parts(&proved)?,
        "spentNight": spend.value.to_string(),
        "returnedNightGeneratesDust": generates_dust,
        "dustPaid": dust_paid(&bound)?.to_string(),
        "height": receipt.height,
        "blockHash": receipt.block_hash,
        "finalizedHeight": receipt.finalized_height,
        "finalizedHash": receipt.finalized_hash,
        "transactionId": receipt.transaction_id,
    }))
}

#[test]
#[ignore = "spends a NIGHT coin of a development wallet in a signed call of NativeUserCaller"]
fn signed_unshielded_spend_authenticates_the_finalized_user_caller() -> anyhow::Result<()> {
    block_on(async {
        let cache = proof_cache()?;
        let user = User::connect(1, &cache).await?;
        let ttl = user.ledger.node.sync()?.block.tblock.to_secs() + 1800;
        let start = json!({"observedUser": {"kind": "bytes", "values": vec![0u8; 32]}});
        let contract = CallerContract::load("observe", start, ttl, &cache).await?;
        let (state, deployment) = user.ledger.deploy(&contract.target, "observe").await?;
        let mut refusals = Refusals::default();
        let call = observe_as_user(&user, &contract, state, &mut refusals).await?;
        println!(
            "{}",
            json!({
                "bundleManifestSha256": contract.manifest,
                "k": contract.k,
                "contractAddress": contract.target.contract_address(),
                "deploymentHeight": deployment.height,
                "observedUser": hex::encode(user.address.0.0),
                "call": call,
                "sameOwnerPrincipalReturned": true,
                "ordinaryFundingRejectedCallerOffer": true,
                "refused": refusals.reasons(),
            })
        );
        Ok(())
    })
}

async fn wait_for_failure(user: &User, bound: &BoundTransaction) -> anyhow::Result<()> {
    let sent = user.ledger.node.submit(bound).await;
    ensure!(
        matches!(sent, Ok(Submission::Broadcast)),
        "the node did not take the second claim"
    );
    let deadline = Instant::now() + Duration::from_secs(90);
    loop {
        match user.ledger.node.observe(bound).await {
            Ok(Observation::FailedInPart) => return Ok(()),
            Ok(Observation::Pending) => {}
            Ok(_) => bail!("the second claim did not end as a failed call"),
            Err(_) => bail!("the outcome of the second claim could not be read"),
        }
        ensure!(
            Instant::now() < deadline,
            "the second claim did not finalize"
        );
        std::thread::sleep(Duration::from_millis(500));
    }
}

async fn win_the_claim(
    user: &User,
    contract: &CallerContract,
    state: CurrentStateContext,
) -> anyhow::Result<(FinalizedReceipt, ChargedState<Db>)> {
    let spend = user.select(&user.ledger.node.sync()?.state)?;
    let proved = user.prove(contract, &mut Some(state), &spend).await?;
    let bound = user.bind(&proved).await?;
    let receipt = user.ledger.submit_and_finalize(&bound).await?;
    let claimed = contract.state(json!({
        "claimed": true,
        "owner": {"kind": "bytes", "values": user.address.0.0},
    }))?;
    let finalized: ContractState<Db> = native_decode(&receipt.contract_state)?;
    ensure!(
        finalized.data.get_ref() == claimed.get_ref(),
        "the first claim did not store its owner"
    );
    Ok((receipt, claimed))
}

#[test]
#[ignore = "lets two development wallets sign the same claim of UserClaim"]
fn failed_user_call_returns_the_night_and_keeps_the_fee() -> anyhow::Result<()> {
    block_on(async {
        let cache = proof_cache()?;
        let winner = User::connect(1, &cache).await?;
        let loser = User::connect(2, &cache).await?;
        let ttl = winner.ledger.node.sync()?.block.tblock.to_secs() + 1800;
        let unclaimed = json!({
            "claimed": false,
            "owner": {"kind": "bytes", "values": vec![0u8; 32]},
        });
        let contract = CallerContract::load("claim", unclaimed, ttl, &cache).await?;
        let (state, deployment) = winner.ledger.deploy(&contract.target, "claim").await?;
        let same_state = contract
            .target
            .deployment_binding("claim")?
            .admit_committed_state(
                &deployment.contract_state,
                &deployment.contract_state,
                &deployment.finalized_hash,
                true,
            )?;

        let before = loser.ledger.node.sync()?;
        let spend = loser.select(&before.state)?;
        let proved = loser
            .prove(&contract, &mut Some(same_state), &spend)
            .await?;
        let bound = loser.bind(&proved).await?;
        let (accepted, claimed) = win_the_claim(&winner, &contract, state).await?;
        wait_for_failure(&loser, &bound).await?;

        let after = loser.ledger.node.sync()?;
        let kept = after
            .state
            .contract
            .get(&contract.address()?)
            .context("the contract left the ledger")?;
        ensure!(
            kept.data.get_ref() == claimed.get_ref(),
            "the failed claim changed the contract"
        );
        let generates_dust = loser.returned_night_generates_dust(&after.state, &spend, &proved)?;
        ensure!(
            loser.balance(&after.state) == loser.balance(&before.state),
            "the failed claim changed the NIGHT balance"
        );
        println!(
            "{}",
            json!({
                "bundleManifestSha256": contract.manifest,
                "k": contract.k,
                "contractAddress": contract.target.contract_address(),
                "deploymentHeight": deployment.height,
                "acceptedClaim": accepted.transaction_id,
                "failedClaim": bound.transaction_id(),
                "failedClaimOutcome": "FailedInPart",
                "failedCallParts": call_parts(&proved)?,
                "contractUnchangedByFailedClaim": true,
                "nightBalanceUnchanged": true,
                "spentNightCameBackAsNewCoin": true,
                "returnedNightGeneratesDust": generates_dust,
                "dustPaidForFailedClaim": dust_paid(&bound)?.to_string(),
            })
        );
        Ok(())
    })
}
