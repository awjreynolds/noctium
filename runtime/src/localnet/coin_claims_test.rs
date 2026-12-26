use super::coin_exchange::CoinExchange;
use super::node_refusals::submit_bytes;
use super::*;
use crate::{
    CallCoins, Execution, Plan, ShieldedAction, WalletCoins,
    artifacts::{self, ContractBundleSet, Role},
    assembly::NativeIntent,
    client::{self, ChainAdapter, ShieldedFunding, Submission},
    field_value,
    funding::{DustFunding, FeePolicy, SealedTransaction},
    localnet::shielded_call::{ProvedOffers, prove_offers},
    prepare_with_context,
    proof::{
        CompositionMaterial, ContractStateBinding, CurrentStateCompositionCall,
        CurrentStateContext, LocalProver, PreparedComposition, PreparedProof, ProvedIntent,
        TrustedParameters, WitnessContractTarget,
    },
    zkir::IrSource,
};
use anyhow::{Context, Result, anyhow, ensure};
use base_crypto::fab::AlignedValue;
use coin_structure::{
    coin::{Commitment, Info, Nonce, Nullifier, PublicKey},
    transfer::Recipient,
};
use futures::{executor::block_on, future::pending};
use ledger::{
    construct::ContractCallPrototype,
    error::{EffectsCheckError, MalformedTransaction, TransactionInvalid},
    semantics::{TransactionContext, TransactionResult},
    structure::{ContractAction, GUARANTEED_SEGMENT, LedgerState, Transaction},
    verify::WellFormedStrictness,
};
use onchain_runtime::{
    context::{Effects, QueryContext},
    error::TranscriptRejected,
    state::{ChargedState, ContractOperation, EntryPointBuf, StateValue},
    transcript::Transcript,
    vm_error::OnchainProgramError,
};
use rand::{SeedableRng, rngs::StdRng};
use std::{cell::RefCell, env, path::Path, thread, time::Instant};
use storage::storage::HashSet;
use transient_crypto::{
    curve::Fr,
    fab::AlignedValueExt,
    merkle_tree::MerkleTreeCollapsedUpdate,
    proofs::{KeyLocation, ProofPreimage, Zkir},
};
use zswap::{Output, keys::SecretKeys, local::State as WalletState};

const DOMAIN: HashOutput = HashOutput([3; 32]);
const PAID: u128 = 2;
const VALUE: u128 = 5;
const PLACES_ENTRIES: [&str; 5] = ["keep", "resetPot", "spendPot", "spendKept", "spendPlaced"];
const CONDITIONS_ENTRIES: [&str; 3] = ["save", "paySaved", "payReceived"];
const ENTRIES: [&str; 13] = [
    "credit",
    "store",
    "storeTwice",
    "payBoth",
    "mergeBoth",
    "mergeReceived",
    "payAndReceive",
    "splitAndReceive",
    "mintTwice",
    "twoParts",
    "readBack",
    "through",
    "mintOut",
];

fn rng() -> StdRng {
    StdRng::from_entropy()
}

fn bytes(value: HashOutput) -> Json {
    json!({"kind":"bytes","values":value.0})
}

fn sent(coin: &Info, value: u128) -> Info {
    coin.evolve_from(b"midnight:kernel:nonce_evolve", value, coin.type_)
}

fn change(coin: &Info) -> Info {
    coin.evolve_from(
        b"midnight:kernel:nonce_evolve/2",
        coin.value - PAID,
        coin.type_,
    )
}

fn offered(minted: u128, coins: &[(&str, &Info)]) -> Json {
    let mut inputs = json!({"domain":bytes(DOMAIN), "minted":minted.to_string()});
    for (name, coin) in coins {
        inputs[format!("{name}_nonce")] = bytes(coin.nonce.0);
        inputs[format!("{name}_color")] = bytes(coin.type_.0);
        inputs[format!("{name}_value")] = json!(coin.value.to_string());
    }
    inputs
}

fn with(mut inputs: Json, fields: &[(&str, Json)]) -> Json {
    for (name, value) in fields {
        inputs[*name] = value.clone();
    }
    inputs
}

fn spend(coin: Info) -> ShieldedAction {
    ShieldedAction::Input { coin }
}

fn output(coin: Info, recipient: Recipient) -> ShieldedAction {
    ShieldedAction::Output { coin, recipient }
}

impl CoinExchange {
    fn digest(&self, digest: HashOutput) -> HashOutput {
        HashOutput::try_from(&*self.value(digest).value).unwrap()
    }

    fn effects(&self, honest: &Effects<Db>) -> Effects<Db> {
        let commitments = |set: &HashSet<Commitment, Db>| {
            set.iter().map(|v| Commitment(self.digest(v.0))).collect()
        };
        Effects {
            claimed_nullifiers: honest
                .claimed_nullifiers
                .iter()
                .map(|v| Nullifier(self.digest(v.0)))
                .collect(),
            claimed_shielded_receives: commitments(&honest.claimed_shielded_receives),
            claimed_shielded_spends: commitments(&honest.claimed_shielded_spends),
            ..honest.clone()
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Part {
    Guaranteed,
    Fallible,
}

struct Call {
    entry: String,
    guaranteed: Option<Transcript<Db>>,
    fallible: Option<Transcript<Db>>,
    input: Vec<Fr>,
    output: Vec<Fr>,
    private: Vec<Fr>,
}

impl Call {
    fn new(entry: &str, execution: &Execution) -> Result<Self> {
        let mut output: Vec<Fr> = vec![];
        execution.call_output()?.value_only_field_repr(&mut output);
        Ok(Self {
            entry: entry.to_owned(),
            guaranteed: execution.guaranteed.clone(),
            fallible: execution.fallible.clone(),
            input: execution.preimage.inputs.clone(),
            output,
            private: execution.preimage.private_transcript.clone(),
        })
    }

    fn exchanged(&self, exchange: &CoinExchange) -> Self {
        let transcript = |honest: &Transcript<Db>| {
            let program: Vec<_> = honest.program.iter().map(|op| (*op).clone()).collect();
            Transcript {
                program: exchange.program(&program).into(),
                effects: exchange.effects(&honest.effects),
                ..honest.clone()
            }
        };
        Self {
            entry: self.entry.clone(),
            guaranteed: self.guaranteed.as_ref().map(transcript),
            fallible: self.fallible.as_ref().map(transcript),
            input: exchange.fields(&self.input),
            output: exchange.fields(&self.output),
            private: exchange.fields(&self.private),
        }
    }

    fn placed(self, part: Part) -> Result<Self> {
        let transcript = match (self.guaranteed, self.fallible) {
            (Some(transcript), None) | (None, Some(transcript)) => transcript,
            _ => anyhow::bail!("{}: the call does not have one part", self.entry),
        };
        let (guaranteed, fallible) = match part {
            Part::Guaranteed => (Some(transcript), None),
            Part::Fallible => (None, Some(transcript)),
        };
        Ok(Self {
            guaranteed,
            fallible,
            ..self
        })
    }

    fn prototype(&self, address: ContractAddress, opening: u64) -> ContractCallPrototype<Db> {
        let key = format!("{}:{}", hex::encode(address.0.0), self.entry);
        ContractCallPrototype {
            address,
            entry_point: EntryPointBuf(self.entry.as_bytes().into()),
            op: ContractOperation::new(None, None),
            guaranteed_public_transcript: self.guaranteed.clone(),
            fallible_public_transcript: self.fallible.clone(),
            private_transcript_outputs: self.private.iter().copied().map(field_value).collect(),
            input: crate::aligned_fields(&self.input),
            output: crate::aligned_fields(&self.output),
            communication_commitment_rand: Fr::from(opening),
            key_location: KeyLocation(key.into()),
            inner_proofs: vec![],
        }
    }

    fn coins<'a>(
        &'a self,
        address: ContractAddress,
        actions: &'a [ShieldedAction],
    ) -> CallCoins<'a> {
        CallCoins {
            address,
            actions,
            guaranteed: self.guaranteed.as_ref().map(|part| &part.effects),
            fallible: self.fallible.as_ref().map(|part| &part.effects),
        }
    }
}

struct Operation {
    plan: Plan,
    circuit: IrSource,
    bundle: artifacts::VerifiedBundle,
    parameters: TrustedParameters,
}

struct Contract {
    name: &'static str,
    deployment: Json,
    target: WitnessContractTarget,
    operations: BTreeMap<String, Operation>,
    address: ContractAddress,
    current: RefCell<Option<CurrentStateContext>>,
}

struct Live<'a> {
    funded: &'a FundedLedgerTest,
    cache: &'a ProofCache,
    record: RefCell<Record>,
}

#[derive(Default)]
struct Record {
    calls: Vec<Json>,
    refusals: Vec<Json>,
}

struct Sent {
    transaction: String,
    extrinsic: String,
    answer: Json,
    identifiers: Json,
    outcome: Outcome,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Refusal {
    CoinNamedTwice(Part),
    CoinSpentBefore,
    CoinCreatedBefore,
    PaymentWithoutReceiver,
    PaymentNotInOffer,
    PaymentClaimedTwice,
    SpentCoinsDiffer,
}

impl Refusal {
    fn code(self) -> Option<u8> {
        match self {
            Self::CoinNamedTwice(Part::Guaranteed) => Some(104),
            Self::CoinNamedTwice(Part::Fallible) => None,
            Self::CoinSpentBefore => Some(239),
            Self::CoinCreatedBefore => Some(240),
            Self::PaymentWithoutReceiver => Some(218),
            Self::PaymentNotInOffer => Some(213),
            Self::PaymentClaimedTwice => Some(215),
            Self::SpentCoinsDiffer => Some(217),
        }
    }
}

enum Outcome {
    Applied,
    SecondPartFailed {
        state: LedgerState<Db>,
        error: TransactionInvalid<Db>,
        segments: String,
    },
    Invalid(TransactionInvalid<Db>),
    Malformed(MalformedTransaction<Db>),
}

impl Outcome {
    fn of(node: &Node, transaction: &SealedTransaction) -> Result<Self> {
        let snapshot = node.sync()?;
        let strictness = WellFormedStrictness::default();
        let time = snapshot.block.tblock;
        let verified = match transaction.well_formed(&snapshot.state, strictness, time) {
            Ok(verified) => verified,
            Err(error) => return Ok(Self::Malformed(error)),
        };
        let context = TransactionContext {
            ref_state: snapshot.state.clone(),
            block_context: snapshot.block.clone(),
            whitelist: None,
        };
        let (state, result) = snapshot.state.apply(&verified, &context);
        Ok(match result {
            TransactionResult::Success(_) => Self::Applied,
            TransactionResult::Failure(error) => Self::Invalid(error),
            TransactionResult::PartialSuccess(segments, _) => {
                let results: BTreeMap<_, _> = segments.into_iter().collect();
                let mut segments = Vec::new();
                for (segment, result) in &results {
                    let result = result
                        .as_ref()
                        .err()
                        .map_or("ok".to_owned(), ToString::to_string);
                    segments.push(format!("{segment}: {result}"));
                }
                let segments = segments.join(", ");
                let error = results.into_values().find_map(Result::err);
                let error = error.context("no segment failed")?;
                Self::SecondPartFailed {
                    state,
                    error,
                    segments,
                }
            }
        })
    }

    fn refusal(&self) -> Result<(Refusal, String)> {
        match self {
            Self::Applied => anyhow::bail!("the ledger applies the call"),
            Self::Invalid(
                error @ TransactionInvalid::Zswap(
                    zswap::error::TransactionInvalid::NullifierAlreadyPresent(_),
                ),
            ) => Ok((
                Refusal::CoinSpentBefore,
                format!("{GUARANTEED_FAILS}{error}"),
            )),
            Self::Invalid(
                error @ TransactionInvalid::Zswap(
                    zswap::error::TransactionInvalid::CommitmentAlreadyPresent(_),
                ),
            ) => Ok((
                Refusal::CoinCreatedBefore,
                format!("{GUARANTEED_FAILS}{error}"),
            )),
            Self::Invalid(error) if repeats_a_claim(error) => Ok((
                Refusal::CoinNamedTwice(Part::Guaranteed),
                format!("{GUARANTEED_FAILS}{error}"),
            )),
            Self::SecondPartFailed {
                error, segments, ..
            } if repeats_a_claim(error) => {
                Ok((Refusal::CoinNamedTwice(Part::Fallible), segments.clone()))
            }
            Self::Malformed(MalformedTransaction::EffectsCheckFailure(
                EffectsCheckError::CommitmentsNEClaimedShieldedReceives { .. },
            )) => Ok((
                Refusal::PaymentWithoutReceiver,
                effects_check("CommitmentsNeqClaimedShieldedReceives"),
            )),
            Self::Malformed(MalformedTransaction::EffectsCheckFailure(
                EffectsCheckError::AllCommitmentsSubsetCheckFailure(_),
            )) => Ok((
                Refusal::PaymentNotInOffer,
                effects_check("AllCommitmentsSubsetCheckFailure"),
            )),
            Self::Malformed(MalformedTransaction::EffectsCheckFailure(
                EffectsCheckError::ClaimedUnshieldedSpendsUniquenessFailure(_),
            )) => Ok((
                Refusal::PaymentClaimedTwice,
                effects_check("ClaimedUnshieldedSpendsUniquenessFailure"),
            )),
            Self::Malformed(MalformedTransaction::EffectsCheckFailure(
                EffectsCheckError::NullifiersNEClaimedNullifiers { .. },
            )) => Ok((
                Refusal::SpentCoinsDiffer,
                effects_check("NullifiersNeqClaimedNullifiers"),
            )),
            Self::Invalid(error) | Self::SecondPartFailed { error, .. } => {
                anyhow::bail!("another reason: {error}")
            }
            Self::Malformed(error) => anyhow::bail!("another reason: {error}"),
        }
    }
}

const GUARANTEED_FAILS: &str = "guaranteed execution would fail: ";

fn effects_check(error: &str) -> String {
    format!("Transaction Error: Malformed(EffectsCheck({error}))")
}

const REPEATED_CLAIM: &str = "index out of bounds in idx: 1 >= 1";

fn repeats_a_claim(error: &TransactionInvalid<Db>) -> bool {
    let TransactionInvalid::Transcript(TranscriptRejected::Execution(
        OnchainProgramError::TypeError(reason),
    )) = error
    else {
        return false;
    };
    reason == REPEATED_CLAIM
}

fn finds_a_member(error: &TransactionInvalid<Db>) -> bool {
    let TransactionInvalid::Transcript(TranscriptRejected::Execution(
        OnchainProgramError::ReadMismatch { expected, actual },
    )) = error
    else {
        return false;
    };
    *expected == AlignedValue::from(false) && *actual == AlignedValue::from(true)
}

fn contract_bytes(state: &LedgerState<Db>, contract: &Contract) -> Result<Vec<u8>> {
    let mut bytes = vec![];
    let deployed = state.contract.get(&contract.address).context("contract")?;
    serialize::tagged_serialize(&*deployed, &mut bytes)?;
    Ok(bytes)
}

fn identifiers(transaction: &SealedTransaction) -> Result<Json> {
    let mut identifiers = vec![];
    for identifier in transaction.identifiers() {
        let mut bytes = vec![];
        serialize::tagged_serialize(&identifier, &mut bytes)?;
        identifiers.push(hex::encode(bytes));
    }
    Ok(json!(identifiers))
}

fn applied(finality: Json) -> [(&'static str, Json); 2] {
    [("result", json!("applied")), ("finality", finality)]
}

fn finality(receipt: &FinalizedReceipt) -> Json {
    json!({"transactionId":receipt.transaction_id, "blockHeight":receipt.height,
        "blockHash":receipt.block_hash, "finalizedHash":receipt.finalized_hash})
}

struct Observed {
    state: Vec<u8>,
    commitments: usize,
    nullifiers: usize,
    first_free: u64,
}

impl PartialEq for Observed {
    fn eq(&self, other: &Self) -> bool {
        self.state == other.state
            && self.commitments == other.commitments
            && self.nullifiers == other.nullifiers
            && self.first_free == other.first_free
    }
}

impl Live<'_> {
    async fn deploy(
        &self,
        name: &'static str,
        bundles: &Path,
        manifests: &BTreeMap<String, String>,
        entries: &[&str],
        state: &[u8],
    ) -> Result<Contract> {
        let mut operations = BTreeMap::new();
        let mut set = vec![];
        for entry in entries {
            let manifest = manifests
                .get(*entry)
                .with_context(|| format!("{entry}: no manifest"))?;
            let verified = || artifacts::verify(&bundles.join(entry), Some(manifest));
            let bundle = verified()?;
            let circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
            let parameters = self.cache.parameters(circuit.k()).await?;
            let plan = serde_json::from_slice(bundle.file(Role::Plan)?)?;
            operations.insert(
                (*entry).to_owned(),
                Operation {
                    plan,
                    circuit,
                    bundle,
                    parameters,
                },
            );
            set.push(verified()?);
        }
        let ttl = self.funded.node.sync()?.block.tblock.to_secs() + 1800;
        let set = ContractBundleSet::new(set)?;
        let target = WitnessContractTarget::from_state_config(set, state, ttl, &mut rng())?;
        let (current, receipt) = self
            .funded
            .deploy(&target, entries[0])
            .await
            .context("deploy")?;
        let address: [u8; 32] = hex::decode(target.contract_address())?
            .try_into()
            .map_err(|_| anyhow!("contract address length"))?;
        Ok(Contract {
            name,
            deployment: finality(&receipt),
            target,
            operations,
            address: ContractAddress(HashOutput(address)),
            current: RefCell::new(Some(current)),
        })
    }

    fn context(&self, contract: &Contract) -> Result<QueryContext<Db>> {
        let state = self.funded.node.sync()?.state;
        let state = state.contract.get(&contract.address).context("contract")?;
        Ok(QueryContext::new(state.data.clone(), contract.address))
    }

    fn observe(&self, contract: &Contract) -> Result<Observed> {
        let ledger = self.funded.node.sync()?.state;
        Ok(Observed {
            state: contract_bytes(&ledger, contract)?,
            commitments: ledger.zswap.coin_coms_set.size(),
            nullifiers: ledger.zswap.nullifiers.size(),
            first_free: ledger.zswap.first_free,
        })
    }

    fn state_with(&self, contract: &Contract, data: &ChargedState<Db>) -> Result<Vec<u8>> {
        let ledger = self.funded.node.sync()?.state;
        let mut deployed = (*ledger.contract.get(&contract.address).context("contract")?).clone();
        deployed.data = data.clone();
        let mut state = vec![];
        serialize::tagged_serialize(&deployed, &mut state)?;
        Ok(state)
    }

    fn funding(&self) -> DevelopmentFunding<'_> {
        DevelopmentFunding::new(
            &self.funded.node,
            &self.funded.dust,
            &self.funded.dust_parameters,
            self.fees(),
            rng(),
        )
    }

    fn fees(&self) -> FeePolicy {
        FeePolicy {
            max_dust: self.funded.node.policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        }
    }

    fn ttl(&self) -> Result<u64> {
        Ok(self.funded.node.sync()?.block.tblock.to_secs() + 1800)
    }

    async fn bind(
        &self,
        contract: &Contract,
        entry: &str,
        inputs: &Json,
        wallet: WalletCoins,
    ) -> Result<(BoundTransaction, ContractStateBinding)> {
        self.prepare(contract, entry, inputs)
            .with_context(|| format!("{entry}: prepare"))?;
        let parameters = &contract.operations[entry].parameters;
        let operation = contract.target.operation(entry, parameters, self.ttl()?)?;
        let policy = &self.funded.node.policy;
        let approve = |_: &crate::funding::UnsealedTransaction, candidate: &NetworkPolicy| {
            candidate == policy
        };
        let signer = ExplicitSeal::new(approve, rng());
        let current = contract.current.borrow();
        let current = current.as_ref().context("current state")?;
        let inputs = serde_json::from_value(inputs.clone())?;
        self.funding()
            .bind_shielded_call_with_binding(
                &operation,
                current,
                inputs,
                wallet,
                parameters,
                self.cache,
                &signer,
                rng(),
            )
            .await
            .with_context(|| format!("{entry}: bind"))
    }

    async fn bind_without_coins(
        &self,
        contract: &Contract,
        entry: &str,
        inputs: &Json,
    ) -> Result<(BoundTransaction, ContractStateBinding)> {
        let parameters = &contract.operations[entry].parameters;
        let operation = contract.target.operation(entry, parameters, self.ttl()?)?;
        let node = &self.funded.node;
        let costs = node.sync()?.state.parameters;
        let current = contract.current.borrow();
        let current = current.as_ref().context("current state")?;
        let inputs = serde_json::from_value(inputs.clone())?;
        let proved = PreparedProof::from_contract_witness_inputs(
            &operation,
            current,
            inputs,
            &costs,
            &mut rng(),
        )?
        .prove(&LocalProver::new(rng()), parameters, 1_048_576, pending())
        .await?;
        let binding = proved
            .contract_binding()
            .context("contract binding")?
            .clone();
        let approve = |_: &crate::funding::UnsealedTransaction, policy: &NetworkPolicy| {
            policy == &node.policy
        };
        let signer = ExplicitSeal::new(approve, rng());
        let policy = node.policy.clone();
        let funding = self.funding();
        let bound =
            BoundTransaction::prepare(proved.native(), policy, node, &funding, &signer).await?;
        Ok((bound, binding))
    }

    fn reserve_fee(&self, bound: &BoundTransaction) -> Result<()> {
        let sealed: SealedTransaction = tagged_deserialize(bound.bytes())?;
        let Transaction::Standard(sealed) = sealed else {
            anyhow::bail!("expected a standard transaction")
        };
        let node = &self.funded.node;
        let secret = node.dust_secret.borrow().clone().context("fee key")?;
        let mut cache = node.cache.borrow_mut();
        let cache = cache.as_mut().context("replayed chain")?;
        for intent in sealed.intents.values() {
            let Some(actions) = intent.dust_actions.as_ref() else {
                continue;
            };
            for spend in actions.spends.iter_deref() {
                let mut outputs = cache.dust.utxos();
                let output = outputs
                    .find(|output| output.nullifier(&secret) == spend.old_nullifier)
                    .context("fee output")?;
                drop(outputs);
                cache.dust = cache.dust.spend(&secret, &output, 0, cache.block.tblock)?.0;
            }
        }
        Ok(())
    }

    async fn submit(&self, bound: &BoundTransaction) -> Result<()> {
        let submission = self.funded.node.submit(bound).await;
        let submission = submission.map_err(|_| anyhow!("submit failed"))?;
        ensure!(
            submission != Submission::Rejected,
            "the node refused the call"
        );
        Ok(())
    }

    async fn finalize(&self, bound: &BoundTransaction) -> Result<FinalizedReceipt> {
        self.submit(bound).await?;
        let deadline = Instant::now() + Duration::from_secs(90);
        loop {
            if let Some(receipt) = self.funded.node.finalized_receipt(bound)? {
                bound.check_receipt(&receipt)?;
                return Ok(receipt);
            }
            ensure!(Instant::now() < deadline, "the call did not finalize");
            thread::sleep(Duration::from_millis(500));
        }
    }

    async fn accept(
        &self,
        contract: &Contract,
        entry: &str,
        inputs: &Json,
        wallet: WalletCoins,
    ) -> Result<BoundTransaction> {
        let (bound, binding) = self.bind(contract, entry, inputs, wallet).await?;
        self.settle(contract, entry, &bound, &binding).await?;
        Ok(bound)
    }

    async fn settle(
        &self,
        contract: &Contract,
        entry: &str,
        bound: &BoundTransaction,
        binding: &ContractStateBinding,
    ) -> Result<()> {
        let receipt = self.finalize(bound).await.context(entry.to_owned())?;
        *contract.current.borrow_mut() = Some(binding.admit_committed_state(
            &receipt.contract_state,
            bound.expected_state(),
            &receipt.finalized_hash,
            false,
        )?);
        println!("{entry}: finalized in block {}", receipt.height);
        self.finalized(contract, entry, &applied(finality(&receipt)));
        Ok(())
    }

    fn finalized(&self, contract: &Contract, entry: &str, outcome: &[(&str, Json)]) {
        let call = json!({"contract":contract.name, "operation":entry, "state":"as expected"});
        self.record.borrow_mut().calls.push(with(call, outcome));
    }

    fn note(&self, field: &str, value: Json) -> Result<()> {
        let mut record = self.record.borrow_mut();
        record.calls.last_mut().context("no finalized call")?[field] = value;
        Ok(())
    }

    fn report(&self, contracts: &[&Contract]) -> Json {
        let record = self.record.borrow();
        let contracts: Vec<_> = contracts
            .iter()
            .map(|contract| {
                json!({"name":contract.name, "address":hex::encode(contract.address.0.0),
                    "deployment":contract.deployment})
            })
            .collect();
        json!({"contracts":contracts, "calls":record.calls, "refusals":record.refusals})
    }

    fn prepare(&self, contract: &Contract, entry: &str, inputs: &Json) -> Result<Execution> {
        let operation = &contract.operations[entry];
        let inputs = serde_json::from_value(inputs.clone())?;
        let parameters = &self.funded.node.sync()?.state.parameters;
        let context = self.context(contract)?;
        let execution = prepare_with_context(&operation.plan, &inputs, context, parameters)?;
        crate::check(&execution, &operation.circuit)?;
        Ok(execution)
    }

    async fn prove(
        &self,
        contract: &Contract,
        calls: &[Call],
        coins: &[CallCoins<'_>],
        wallet: WalletCoins,
    ) -> Result<(ProvedIntent, ProvedOffers)> {
        let snapshot = self.funded.node.sync()?;
        let mut wallet = Some(wallet);
        let mut offers = crate::CoinOffers {
            guaranteed: None,
            fallible: None,
        };
        let mut randomness = transient_crypto::commitment::PedersenRandomness::from(0);
        for coins in coins.chunks(1) {
            let wallet = wallet.take().unwrap_or_default();
            let proved = prove_offers(coins, &snapshot, wallet, self.cache, &mut rng()).await?;
            randomness = randomness + proved.randomness;
            offers.guaranteed = offers.guaranteed.or(proved.offers.guaranteed);
            offers.fallible = offers.fallible.or(proved.offers.fallible);
        }
        let ttl = Timestamp::from_secs(snapshot.block.tblock.to_secs() + 1800);
        let mut intent = NativeIntent::empty(&mut rng(), ttl);
        let mut materials = vec![];
        for (call, opening) in calls.iter().zip(41..) {
            let operation = &contract.operations[&call.entry];
            intent = intent.add_call::<ProofPreimage>(call.prototype(contract.address, opening));
            materials.push(CompositionMaterial {
                bundle: &operation.bundle,
                parameters: &operation.parameters,
            });
        }
        let proved = PreparedComposition::from_intent(intent, &snapshot.state, &materials)
            .context("the circuit refuses the changed call")?
            .prove_locally(rng(), pending())
            .await?;
        Ok((proved, ProvedOffers { offers, randomness }))
    }

    async fn send(
        &self,
        contract: &Contract,
        calls: &[Call],
        coins: &[CallCoins<'_>],
        wallet: WalletCoins,
    ) -> Result<Sent> {
        let node = &self.funded.node;
        let (proved, shielded) = self.prove(contract, calls, coins, wallet).await?;
        let snapshot = node.sync()?;
        let dust = node
            .cache
            .borrow()
            .as_ref()
            .context("wallet cache")?
            .dust
            .clone();
        let secret = node
            .dust_secret
            .borrow()
            .as_ref()
            .context("wallet key")?
            .clone();
        let funded = DustFunding::new(secret, dust)
            .fund_shielded_offers(
                proved.native(),
                shielded.offers,
                shielded.randomness,
                &node.policy.network_id,
                &snapshot.state.parameters,
                &self.funded.dust,
                &self.funded.dust_parameters,
                snapshot.block.tblock,
                self.fees(),
                rng(),
            )
            .await?;
        self.submit_sealed(&funded.native().seal(rng()))
    }

    fn submit_sealed(&self, sealed: &SealedTransaction) -> Result<Sent> {
        let node = &self.funded.node;
        let outcome = Outcome::of(node, sealed)?;
        let mut transaction = vec![];
        serialize::tagged_serialize(sealed, &mut transaction)?;
        Ok(Sent {
            transaction: hex::encode(sealed.transaction_hash().0.0),
            identifiers: identifiers(sealed)?,
            extrinsic: self.extrinsic(&transaction)?,
            answer: submit_bytes(node, &transaction),
            outcome,
        })
    }

    fn extrinsic(&self, transaction: &[u8]) -> Result<String> {
        let extrinsic = self.funded.node.metadata.extrinsic(transaction)?;
        Ok(format!("0x{}", hex::encode(extrinsic)))
    }

    fn height(&self) -> Result<u64> {
        let head = self.request("chain_getFinalizedHead", json!([]))?;
        let header = self.request("chain_getHeader", json!([head]))?;
        let number = header["number"].as_str().context("block number")?;
        Ok(u64::from_str_radix(number.trim_start_matches("0x"), 16)?)
    }

    fn request(&self, method: &str, params: Json) -> Result<Json> {
        let request = json!({"jsonrpc":"2.0", "id":1, "method":method, "params":params});
        Ok(self.funded.node.rpc.send(&request)?["result"].clone())
    }

    fn included(&self, from: u64, transaction: &str, extrinsic: &str) -> Result<Json> {
        let deadline = Instant::now() + Duration::from_secs(90);
        let mut next = from;
        loop {
            while next <= self.height()? {
                let hash = self.request("chain_getBlockHash", json!([next]))?;
                let block = self.request("chain_getBlock", json!([hash]))?;
                let extrinsics = block["block"]["extrinsics"].as_array().context("block")?;
                if extrinsics.iter().any(|item| item == extrinsic) {
                    let head = self.request("chain_getFinalizedHead", json!([]))?;
                    return Ok(json!({"transactionId":transaction, "blockHeight":next,
                        "blockHash":hash, "finalizedHash":head}));
                }
                next += 1;
            }
            ensure!(
                Instant::now() < deadline,
                "the call is in no finalized block"
            );
            thread::sleep(Duration::from_millis(500));
        }
    }

    async fn no_effect(
        &self,
        contract: &Contract,
        expected: (&str, Refusal),
        call: &Call,
        coins: &[CallCoins<'_>],
        wallet: WalletCoins,
    ) -> Result<()> {
        let seen = self.seen(contract)?;
        let sent = self
            .send(contract, std::slice::from_ref(call), coins, wallet)
            .await
            .context(expected.0.to_owned())?;
        self.unchanged(contract, &call.entry, expected, seen, &sent)
    }

    fn seen(&self, contract: &Contract) -> Result<(Observed, u64)> {
        Ok((self.observe(contract)?, self.height()?))
    }

    fn unchanged(
        &self,
        contract: &Contract,
        entry: &str,
        (case, expected): (&str, Refusal),
        (before, from): (Observed, u64),
        sent: &Sent,
    ) -> Result<()> {
        let (refusal, reason) = sent.outcome.refusal().context(case.to_owned())?;
        ensure!(refusal == expected, "{case}: {refusal:?}, {reason}");
        let error = &sent.answer["error"];
        let result = if let Some(code) = expected.code() {
            let data = json!(format!("Custom error: {code}"));
            ensure!(
                error["code"] == 1010 && error["data"] == data,
                "{case}: {}",
                sent.answer
            );
            json!({"refusedTransaction":sent.transaction, "answer":error})
        } else {
            ensure!(error.is_null(), "{case}: {}", sent.answer);
            let block = self.included(from, &sent.transaction, &sent.extrinsic)?;
            json!({"identifiers":sent.identifiers, "finality":block})
        };
        ensure!(
            self.observe(contract)? == before,
            "{case}: the call changed the contract or the coins, {result:?}"
        );
        println!("{case}: no effect");
        let refusal = [
            ("case", json!(case)),
            ("contract", json!(contract.name)),
            ("operation", json!(entry)),
            ("contractStateAndCoins", json!("unchanged")),
            ("expectedReason", json!(reason)),
        ];
        self.record
            .borrow_mut()
            .refusals
            .push(with(result, &refusal));
        Ok(())
    }

    fn host_refuses(&self, contract: &Contract, entry: &str, inputs: &Json) -> Result<()> {
        let result = self.prepare(contract, entry, inputs).map(|_| ());
        let refused = result.as_ref().is_err_and(|error| {
            let error = format!("{error:#}");
            error.contains("native map membership query rejected")
                || error.contains("native state transcript rejected")
        });
        ensure!(refused, "{entry}: {result:?}");
        Ok(())
    }
}

struct Wallet {
    keys: SecretKeys,
    coin: Info,
}

impl Wallet {
    fn pay(&self, live: &Live<'_>, amount: u128) -> Result<(WalletCoins, Self)> {
        let zswap = live.funded.node.sync()?.state.zswap;
        let user = Recipient::User(self.keys.coin_public_key());
        let index = zswap
            .coin_coms
            .rposition_of_hashed_leaf(self.coin.commitment(&user).0)
            .context("the coin of the wallet is not in the tree")?;
        let mut wallet = WalletState::<Db>::new();
        if index > 0 {
            let earlier = MerkleTreeCollapsedUpdate::new(&zswap.coin_coms, 0, index - 1)?;
            wallet = wallet.apply_collapsed_update(&earlier)?;
        }
        wallet = wallet.insert_coin(&self.keys, self.coin)?;
        if index + 1 < zswap.first_free {
            let last = zswap.first_free - 1;
            let later = MerkleTreeCollapsedUpdate::new(&zswap.coin_coms, index + 1, last)?;
            wallet = wallet.apply_collapsed_update(&later)?;
        }
        let stored = self.coin.qualify(index);
        let (_, input) = wallet.spend(&mut rng(), &self.keys, &stored, Some(GUARANTEED_SEGMENT))?;
        let rest = Info::new(&mut rng(), self.coin.value - amount, self.coin.type_);
        let coins = WalletCoins {
            inputs: vec![input],
            outputs: vec![self.output(&rest)?],
            encryption_keys: BTreeMap::new(),
        };
        let keys = self.keys.clone();
        Ok((coins, Self { keys, coin: rest }))
    }

    fn output(&self, coin: &Info) -> Result<Output<ProofPreimage, Db>> {
        Ok(Output::new(
            &mut rng(),
            coin,
            Some(GUARANTEED_SEGMENT),
            &self.keys.coin_public_key(),
            Some(self.keys.enc_public_key()),
        )?)
    }
}

struct Fixture<'a> {
    live: Live<'a>,
    contract: Contract,
    user: SecretKeys,
}

impl Fixture<'_> {
    fn on(self, contract: Contract) -> (Self, Contract) {
        let Self {
            live,
            contract: earlier,
            user,
        } = self;
        let test = Self {
            live,
            contract,
            user,
        };
        (test, earlier)
    }

    fn coin(&self, nonce: u8, value: u128) -> Info {
        Info {
            nonce: Nonce(HashOutput([nonce; 32])),
            type_: self.contract.address.custom_shielded_token_type(DOMAIN),
            value,
        }
    }

    fn own(&self) -> Recipient {
        Recipient::Contract(self.contract.address)
    }

    fn payee(&self) -> PublicKey {
        self.user.coin_public_key()
    }

    fn keys(&self) -> WalletCoins {
        WalletCoins {
            encryption_keys: BTreeMap::from([(self.payee(), self.user.enc_public_key())]),
            ..WalletCoins::default()
        }
    }

    fn recipient(&self) -> Json {
        json!({"recipient":bytes(self.payee().0)})
    }

    async fn accept(&self, entry: &str, inputs: &Json) -> Result<()> {
        let live = &self.live;
        live.accept(&self.contract, entry, inputs, self.keys())
            .await
            .map(drop)
    }

    fn call(&self, entry: &str, inputs: &Json, coins: &[(Info, Info)]) -> Result<Call> {
        let execution = self.live.prepare(&self.contract, entry, inputs)?;
        let payee = Recipient::User(self.payee());
        let exchange = CoinExchange::new(self.contract.address, payee, coins);
        Ok(Call::new(entry, &execution)?.exchanged(&exchange))
    }

    async fn in_each_part(
        &self,
        case: &str,
        call: impl Fn() -> Result<Call>,
        actions: &[ShieldedAction],
        wallet: impl Fn() -> Result<WalletCoins>,
    ) -> Result<()> {
        for part in [Part::Guaranteed, Part::Fallible] {
            let call = call()?.placed(part)?;
            let coins = [call.coins(self.contract.address, actions)];
            let case = format!("{case}, {part:?}");
            let expected = (case.as_str(), Refusal::CoinNamedTwice(part));
            self.live
                .no_effect(&self.contract, expected, &call, &coins, wallet()?)
                .await?;
        }
        Ok(())
    }
}

async fn correct_calls_in_each_part(test: &Fixture<'_>) -> Result<()> {
    let live = &test.live;
    for (part, nonces, second) in [
        (Part::Guaranteed, [50, 51], true),
        (Part::Fallible, [52, 53], false),
    ] {
        let [a, b] = nonces.map(|nonce| test.coin(nonce, VALUE));
        let created = 1 + usize::from(second);
        let inputs = with(
            offered(VALUE * created as u128, &[("a", &a), ("b", &b)]),
            &[("second", json!(second))],
        );
        let execution = live.prepare(&test.contract, "credit", &inputs)?;
        let call = Call::new("credit", &execution)?.placed(part)?;
        let coins = [call.coins(test.contract.address, execution.shielded_actions())];
        let before = live.observe(&test.contract)?;
        let expected = live.state_with(&test.contract, &execution.after.state)?;
        ensure!(
            expected != before.state,
            "{part:?}: the call changes nothing"
        );
        let from = live.height()?;
        let sent = live
            .send(&test.contract, std::slice::from_ref(&call), &coins, test.keys())
            .await?;
        ensure!(sent.answer["error"].is_null(), "{part:?}: {}", sent.answer);
        let block = live.included(from, &sent.transaction, &sent.extrinsic)?;
        let after = live.observe(&test.contract)?;
        ensure!(
            after.commitments == before.commitments + created,
            "{part:?}: coins"
        );
        ensure!(after.state == expected, "{part:?}: state");
        println!("credit in the part {part:?}: applied");
        live.finalized(&test.contract, "credit", &applied(block));
    }
    Ok(())
}

async fn coins_received_twice(test: &Fixture<'_>) -> Result<()> {
    let [a, b] = [2, 3].map(|nonce| test.coin(nonce, VALUE));
    let credit = |minted, a: &Info, b: &Info, second: bool| {
        with(
            offered(minted, &[("a", a), ("b", b)]),
            &[("second", json!(second))],
        )
    };
    test.accept("credit", &credit(2 * VALUE, &a, &b, true))
        .await?;

    let [c, d] = [4, 5].map(|nonce| test.coin(nonce, VALUE));
    let once = [output(c, test.own())];
    let keys = || Ok(test.keys());
    test.live
        .host_refuses(&test.contract, "credit", &credit(VALUE, &c, &c, true))?;
    let call = || test.call("credit", &credit(VALUE, &c, &d, true), &[(d, c)]);
    test.in_each_part("two receives", call, &once, keys).await?;
    let inputs = |a, b| offered(VALUE, &[("a", a), ("b", b)]);
    test.live
        .host_refuses(&test.contract, "store", &inputs(&c, &c))?;
    let call = || test.call("store", &inputs(&c, &d), &[(d, c)]);
    test.in_each_part("two receives into two Maps", call, &once, keys)
        .await?;

    let mint = json!({"domain":bytes(DOMAIN), "a":bytes(c.nonce.0), "b":bytes(d.nonce.0)});
    let spare = Wallet {
        keys: test.user.clone(),
        coin: test.coin(6, VALUE),
    };
    let surplus = || {
        Ok(WalletCoins {
            outputs: vec![spare.output(&spare.coin)?],
            ..test.keys()
        })
    };
    let call = || test.call("mintTwice", &mint, &[(d, c)]);
    test.in_each_part("two mints", call, &once, surplus).await?;

    let inputs = with(
        json!({"domain":bytes(DOMAIN), "before":VALUE.to_string(), "after":VALUE.to_string(),
            "aKey":bytes(HashOutput([1; 32])), "bKey":bytes(HashOutput([1; 32]))}),
        &coin_fields(&[("a", &c), ("b", &d)]),
    );
    let call = test.call("twoParts", &inputs, &[(d, c)])?;
    let each = [
        CallCoins {
            fallible: None,
            ..call.coins(test.contract.address, &once)
        },
        CallCoins {
            guaranteed: None,
            ..call.coins(test.contract.address, &once)
        },
    ];
    let case = (
        "a receive before the checkpoint and one after it",
        Refusal::CoinCreatedBefore,
    );
    test.live
        .no_effect(&test.contract, case, &call, &each, test.keys())
        .await
}

fn coin_fields(coins: &[(&'static str, &Info)]) -> Vec<(&'static str, Json)> {
    let mut fields = vec![];
    for (name, coin) in coins {
        let names = match *name {
            "a" => ["a_nonce", "a_color", "a_value"],
            _ => ["b_nonce", "b_color", "b_value"],
        };
        let values = [
            bytes(coin.nonce.0),
            bytes(coin.type_.0),
            json!(coin.value.to_string()),
        ];
        fields.extend(names.into_iter().zip(values));
    }
    fields
}

async fn stored_coins(test: &Fixture<'_>) -> Result<()> {
    let keys = || Ok(test.keys());
    let user = Recipient::User(test.payee());
    let [a, b, late] = [10, 11, 7].map(|nonce| test.coin(nonce, VALUE));
    test.accept("store", &offered(2 * VALUE, &[("a", &a), ("b", &b)]))
        .await?;

    let paid = json!(PAID.to_string());
    let pay = |minted, coin: &Info, recipient: &Recipient| {
        let (contract, target) = match recipient {
            Recipient::Contract(address) => (true, address.0),
            Recipient::User(key) => (false, key.0),
        };
        with(
            offered(minted, &[("b", coin)]),
            &[
                ("paid", paid.clone()),
                ("toContract", json!(contract)),
                ("recipient", bytes(target)),
            ],
        )
    };
    let split =
        |minted, coin: &Info| with(offered(minted, &[("b", coin)]), &[("paid", paid.clone())]);
    let parts = |recipient: Recipient| {
        [
            spend(a),
            output(sent(&a, PAID), recipient),
            output(change(&a), test.own()),
        ]
    };
    let again = change(&a);
    let other = Info {
        nonce: late.nonce,
        ..again
    };
    test.live
        .host_refuses(&test.contract, "payAndReceive", &pay(0, &again, &user))?;
    let call = || test.call("payAndReceive", &pay(0, &other, &user), &[(other, again)]);
    test.in_each_part("change and a receive", call, &parts(user.clone()), keys)
        .await?;
    let again = sent(&a, PAID);
    let other = Info {
        nonce: late.nonce,
        ..again
    };
    test.live
        .host_refuses(&test.contract, "splitAndReceive", &split(0, &again))?;
    let call = || test.call("splitAndReceive", &split(0, &other), &[(other, again)]);
    test.in_each_part("a part and a receive", call, &parts(test.own()), keys)
        .await?;

    let unreceived = Recipient::Contract(ContractAddress(HashOutput([7; 32])));
    let inputs = pay(VALUE, &late, &unreceived);
    let execution = test
        .live
        .prepare(&test.contract, "payAndReceive", &inputs)?;
    let call = Call::new("payAndReceive", &execution)?;
    let coins = [execution.coins()];
    let case = (
        "a payment that its contract does not receive",
        Refusal::PaymentWithoutReceiver,
    );
    test.live
        .no_effect(&test.contract, case, &call, &coins, test.keys())
        .await?;

    let inputs = pay(VALUE, &late, &user);
    let execution = test
        .live
        .prepare(&test.contract, "payAndReceive", &inputs)?;
    let call = Call::new("payAndReceive", &execution)?;
    let other = SecretKeys::from_rng_seed(&mut rng());
    let mut changed = execution.shielded_actions().to_vec();
    let paid = output(sent(&a, PAID), user.clone());
    let index = changed
        .iter()
        .position(|action| *action == paid)
        .context("payment")?;
    changed[index] = output(sent(&a, PAID), Recipient::User(other.coin_public_key()));
    let coins = [call.coins(test.contract.address, &changed)];
    let mut wallet = test.keys();
    wallet
        .encryption_keys
        .insert(other.coin_public_key(), other.enc_public_key());
    let case = (
        "a payment to another user than the call names",
        Refusal::PaymentNotInOffer,
    );
    test.live
        .no_effect(&test.contract, case, &call, &coins, wallet)
        .await?;

    let c = test.coin(12, VALUE);
    let honest = test
        .live
        .prepare(&test.contract, "payBoth", &test.recipient())?;
    let honest = Call::new("payBoth", &honest)?;
    test.accept("mergeBoth", &test.recipient()).await?;
    let added = test.coin(13, VALUE);
    test.accept("mergeReceived", &offered(VALUE, &[("a", &added)]))
        .await?;
    test.accept("storeTwice", &offered(VALUE, &[("a", &c)]))
        .await?;
    test.live
        .host_refuses(&test.contract, "payBoth", &test.recipient())?;
    let exchange = CoinExchange::new(
        test.contract.address,
        user.clone(),
        &[
            (a, c),
            (b, c),
            (sent(&a, VALUE), sent(&c, VALUE)),
            (sent(&b, VALUE), sent(&c, VALUE)),
        ],
    );
    let once = [spend(c), output(sent(&c, VALUE), user.clone())];
    let call = || Ok(honest.exchanged(&exchange));
    test.in_each_part("two payments", call, &once, keys).await?;

    test.accept("payAndReceive", &pay(VALUE, &late, &user))
        .await?;
    Ok(())
}

async fn containers(test: &Fixture<'_>) -> Result<()> {
    let live = &test.live;
    let slots = || -> Result<Vec<StateValue<Db>>> {
        let state = live.context(&test.contract)?.state;
        let StateValue::Array(slots) = state.get_ref() else {
            anyhow::bail!("expected state slots")
        };
        Ok(slots.iter().map(|slot| (*slot).clone()).collect())
    };
    let cell = |coin: Info| StateValue::from(AlignedValue::from(coin));
    let [a, b, c] = [31, 32, 33].map(|nonce| test.coin(nonce, VALUE));
    let place = [("owner", bytes(HashOutput([1; 32]))), ("index", json!("3"))];
    let start = slots()?;
    let three = offered(3 * VALUE, &[("a", &a), ("b", &b), ("c", &c)]);
    test.accept("keep", &with(three, &place)).await?;
    let kept = slots()?;
    ensure!(kept[POT] == cell(a), "the Cell holds another coin");
    let held = listed(&kept[QUEUE], &[a, b, c])?;
    ensure!(held == [a], "the List holds other coins");

    let coins = live.observe(&test.contract)?;
    let (reset, binding) = live
        .bind_without_coins(&test.contract, "resetPot", &json!({}))
        .await?;
    live.settle(&test.contract, "resetPot", &reset, &binding)
        .await?;
    let mut expected = kept;
    expected[POT] = start[POT].clone();
    ensure!(slots()? == expected, "a reset changed more than its Cell");
    let before = live.observe(&test.contract)?;
    ensure!(
        (before.nullifiers, before.commitments) == (coins.nullifiers, coins.commitments),
        "a reset spent or created a coin"
    );

    test.accept(
        "spendKept",
        &with(test.recipient(), &coin_fields(&[("b", &b)])),
    )
    .await?;
    let spent = slots()?;
    expected[QUEUE] = start[QUEUE].clone();
    expected[BAG] = start[BAG].clone();
    ensure!(spent == expected, "the List or the Set keeps its coin");
    let left = listed(&spent[QUEUE], &[a, b, c])?;
    let json = |coins: &[Info]| coins.iter().map(public_coin).collect::<Vec<_>>();
    let list = json!({"name":"queue", "before":json(&held), "after":json(&left)});
    live.note("list", list)?;

    test.accept("spendPlaced", &with(test.recipient(), &place))
        .await?;
    let StateValue::Map(places) = &mut expected[PLACES] else {
        anyhow::bail!("expected a Map")
    };
    let owner = AlignedValue::from(HashOutput([1; 32]));
    *places = places.insert(owner, StateValue::Map(Default::default()));
    ensure!(slots()? == expected, "the nested Map keeps its coin");
    let after = live.observe(&test.contract)?;
    ensure!(after.nullifiers == before.nullifiers + 3, "spent coins");
    ensure!(after.commitments == before.commitments + 3, "paid coins");
    let zswap = live.funded.node.sync()?.state.zswap;
    for coin in [a, b, c] {
        let paid = sent(&coin, VALUE).commitment(&Recipient::User(test.payee()));
        ensure!(
            zswap.coin_coms_set.contains_key(&paid),
            "a payment is missing"
        );
    }
    println!("each container paid its coin, and a reset Cell holds none");
    Ok(())
}

async fn conditional_coins(test: &Fixture<'_>) -> Result<()> {
    let live = &test.live;
    let [a, b, c] = [70, 71, 72].map(|nonce| test.coin(nonce, VALUE));
    let choice = |pays: bool| with(test.recipient(), &[("pays", json!(pays))]);
    let received = |coin: &Info, pays: bool| {
        let recipient = ("recipient", bytes(test.payee().0));
        with(
            offered(VALUE, &[("b", coin)]),
            &[("pays", json!(pays)), recipient],
        )
    };
    let start = live.observe(&test.contract)?;
    test.accept("save", &offered(VALUE, &[("a", &a)])).await?;
    let saved = live.observe(&test.contract)?;
    let (kept, binding) = live
        .bind_without_coins(&test.contract, "paySaved", &choice(false))
        .await?;
    live.settle(&test.contract, "paySaved", &kept, &binding)
        .await?;
    live.note("condition", json!(false))?;
    ensure!(
        live.observe(&test.contract)? == saved,
        "a call with a false condition moved a coin"
    );

    let (again, _) = live
        .bind(&test.contract, "paySaved", &choice(true), test.keys())
        .await?;
    live.reserve_fee(&again)?;
    test.accept("paySaved", &choice(true)).await?;
    live.note("condition", json!(true))?;
    moved(test, &saved, [1, 1], Some(&a))?;
    ensure!(live.observe(&test.contract)?.state == start.state);
    let seen = live.seen(&test.contract)?;
    let sent = live.submit_sealed(&tagged_deserialize(again.bytes())?)?;
    let case = (
        "a second payment of a stored coin",
        Refusal::CoinSpentBefore,
    );
    live.unchanged(&test.contract, "paySaved", case, seen, &sent)?;

    let before = live.observe(&test.contract)?;
    test.accept("payReceived", &received(&b, true)).await?;
    live.note("condition", json!(true))?;
    moved(test, &before, [1, 2], Some(&b))?;
    ensure!(live.observe(&test.contract)?.state == start.state);
    let execution = live.prepare(&test.contract, "payReceived", &received(&b, true))?;
    let call = Call::new("payReceived", &execution)?;
    let case = (
        "a second receipt and payment of a coin",
        Refusal::CoinCreatedBefore,
    );
    let coins = [execution.coins()];
    live.no_effect(&test.contract, case, &call, &coins, test.keys())
        .await?;

    let before = live.observe(&test.contract)?;
    test.accept("payReceived", &received(&c, false)).await?;
    live.note("condition", json!(false))?;
    moved(test, &before, [0, 1], None)?;
    ensure!(owns(test, &c)?, "the contract does not hold the coin");
    let before = live.observe(&test.contract)?;
    test.accept("paySaved", &choice(true)).await?;
    live.note("condition", json!(true))?;
    moved(test, &before, [1, 1], Some(&c))?;
    ensure!(live.observe(&test.contract)?.state == start.state);
    println!("a coin is paid only when the condition is true");
    Ok(())
}

fn moved(
    test: &Fixture<'_>,
    before: &Observed,
    [spent, created]: [usize; 2],
    paid: Option<&Info>,
) -> Result<()> {
    let after = test.live.observe(&test.contract)?;
    ensure!(after.nullifiers == before.nullifiers + spent, "spent coins");
    ensure!(
        after.commitments == before.commitments + created,
        "created coins"
    );
    if let Some(coin) = paid {
        let payment = sent(coin, VALUE).commitment(&Recipient::User(test.payee()));
        let zswap = test.live.funded.node.sync()?.state.zswap;
        ensure!(
            zswap.coin_coms_set.contains_key(&payment),
            "a payment is missing"
        );
    }
    Ok(())
}

fn two_parts(minted_after: u128, a: &Info, a_key: u8, b: &Info, b_key: u8) -> Json {
    with(
        json!({"domain":bytes(DOMAIN), "before":VALUE.to_string(),
            "after":minted_after.to_string(), "aKey":bytes(HashOutput([a_key; 32])),
            "bKey":bytes(HashOutput([b_key; 32]))}),
        &coin_fields(&[("a", a), ("b", b)]),
    )
}

async fn changed_offers(test: &Fixture<'_>) -> Result<()> {
    let live = &test.live;
    let [a, b] = [60, 61].map(|nonce| test.coin(nonce, VALUE));
    let inputs = two_parts(VALUE, &a, 7, &b, 7);
    let execution = live.prepare(&test.contract, "twoParts", &inputs)?;
    let call = Call::new("twoParts", &execution)?;
    let coins = [call.coins(test.contract.address, execution.shielded_actions())];
    let (proved, shielded) = live
        .prove(&test.contract, std::slice::from_ref(&call), &coins, test.keys())
        .await?;
    let node = &live.funded.node;
    for (keep, keep_later) in [(true, true), (false, true), (true, false)] {
        let mut funding = live.funding();
        funding.shielded = Some(ProvedOffers {
            offers: shielded.offers.clone(),
            randomness: shielded.randomness,
        });
        let offers = shielded.offers.clone();
        let expected = crate::CoinOffers {
            guaranteed: offers.guaranteed.filter(|_| keep),
            fallible: offers.fallible.filter(|_| keep_later),
        };
        let approve = |_: &crate::funding::UnsealedTransaction, candidate: &NetworkPolicy| {
            candidate == &node.policy
        };
        let bound = BoundTransaction::prepare_shielded(
            proved.native(),
            ShieldedFunding {
                offers: expected,
                chain_parameters: (*node.sync()?.state.parameters).clone(),
                proved_from: vec![],
            },
            node.policy.clone(),
            node,
            &funding,
            &ExplicitSeal::new(approve, rng()),
        )
        .await;
        let refused = bound.err();
        let expected = (!(keep && keep_later)).then_some(client::Error::Funding);
        ensure!(refused == expected, "{keep} {keep_later}: {refused:?}");
    }
    println!("the host refuses offers without one of their parts");
    Ok(())
}

async fn fill_maps_until_an_insert_has_a_constant_cost(test: &Fixture<'_>) -> Result<()> {
    for number in 80..83 {
        let [more, other] = [number, number + 10].map(|nonce| test.coin(nonce, VALUE));
        let records = two_parts(VALUE, &more, number, &other, number);
        test.accept("twoParts", &records).await?;
    }
    Ok(())
}

async fn wallet_and_two_parts(test: &Fixture<'_>) -> Result<()> {
    let live = &test.live;
    let first = test.coin(20, 4 * VALUE);
    let mint = with(
        test.recipient(),
        &[
            ("domain", bytes(DOMAIN)),
            ("nonce", bytes(first.nonce.0)),
            ("amount", json!(first.value.to_string())),
        ],
    );
    test.accept("mintOut", &mint).await?;
    let wallet = Wallet {
        keys: test.user.clone(),
        coin: first,
    };
    let [a, b, c, d, e, f] = [21, 22, 23, 24, 25, 26].map(|nonce| test.coin(nonce, VALUE));
    let (coins, wallet) = wallet.pay(live, VALUE)?;
    let inputs = with(
        offered(0, &[("a", &a), ("b", &a)]),
        &[("second", json!(false))],
    );
    live.accept(&test.contract, "credit", &inputs, coins)
        .await?;

    let (coins, _) = wallet.pay(live, VALUE)?;
    let paid = two_parts(0, &b, 1, &c, 1);
    let bound = live
        .accept(&test.contract, "twoParts", &paid, coins)
        .await?;
    ensure!(parts_with_coins(&bound)? == [true, true]);

    let inputs = with(
        offered(VALUE, &[("b", &test.coin(30, VALUE))]),
        &[
            ("paid", json!(PAID.to_string())),
            ("recipient", bytes(test.payee().0)),
        ],
    );
    test.accept("through", &inputs).await?;

    let read_back = |coin: &Info, a_key: u8, b_key: u8| {
        with(
            json!({"domain":bytes(DOMAIN), "minted":VALUE.to_string(),
                "aKey":bytes(HashOutput([a_key; 32])), "bKey":bytes(HashOutput([b_key; 32]))}),
            &coin_fields(&[("a", coin)]),
        )
    };
    let h = test.coin(28, VALUE);
    let bound = live
        .accept(
            &test.contract,
            "readBack",
            &read_back(&h, 5, 5),
            test.keys(),
        )
        .await?;
    ensure!(parts_with_coins(&bound)? == [true, false]);
    let state = live.context(&test.contract)?.state;
    let record = Some(AlignedValue::from(h));
    ensure!(stored(&state, COINS, 5)? == record && stored(&state, OTHERS, 5)? == record);

    fill_maps_until_an_insert_has_a_constant_cost(test).await?;
    let mut late = vec![];
    for (entry, inputs) in [
        ("twoParts", two_parts(VALUE, &d, 2, &e, 3)),
        ("readBack", read_back(&f, 6, 3)),
    ] {
        let (bound, _) = live
            .bind(&test.contract, entry, &inputs, test.keys())
            .await?;
        parts_with_coins(&bound)?;
        live.reserve_fee(&bound)?;
        late.push(bound);
    }
    let [g, first] = [27, 29].map(|nonce| test.coin(nonce, VALUE));
    test.accept("twoParts", &two_parts(VALUE, &first, 4, &g, 3))
        .await?;
    for (entry, call, coin, key) in [("twoParts", &late[0], &d, 2), ("readBack", &late[1], &f, 6)] {
        let outcome = first_part_only(test, call, coin, key, &g).await?;
        live.finalized(&test.contract, entry, &outcome);
    }
    ensure!(!owns(test, &e)?, "the second part moved a coin");
    Ok(())
}

fn parts_with_coins(bound: &BoundTransaction) -> Result<[bool; 2]> {
    let sealed: SealedTransaction = tagged_deserialize(bound.bytes())?;
    let Transaction::Standard(sealed) = sealed else {
        anyhow::bail!("expected a standard transaction")
    };
    let divided = sealed.actions().any(|(_, action)| match action {
        ContractAction::Call(call) => {
            call.guaranteed_transcript.is_some() && call.fallible_transcript.is_some()
        }
        ContractAction::Deploy(_) | ContractAction::Maintain(_) => false,
    });
    ensure!(divided, "the ledger did not divide the call");
    Ok([
        sealed.guaranteed_coins.is_some(),
        !sealed.fallible_coins.is_empty(),
    ])
}

fn owns(test: &Fixture<'_>, coin: &Info) -> Result<bool> {
    let zswap = test.live.funded.node.sync()?.state.zswap;
    Ok(zswap
        .coin_coms_set
        .contains_key(&coin.commitment(&test.own())))
}

async fn first_part_only(
    test: &Fixture<'_>,
    call: &BoundTransaction,
    coin: &Info,
    key: u8,
    other: &Info,
) -> Result<[(&'static str, Json); 4]> {
    let live = &test.live;
    ensure!(!owns(test, coin)?, "the coin exists before its call");
    let sealed: SealedTransaction = tagged_deserialize(call.bytes())?;
    let (expected, error, segments) = match Outcome::of(&live.funded.node, &sealed)? {
        Outcome::SecondPartFailed {
            state,
            error,
            segments,
        } => (state, error, segments),
        Outcome::Applied => anyhow::bail!("key {key}: the ledger applies the whole call"),
        Outcome::Invalid(reason) => anyhow::bail!("key {key}: {reason}"),
        Outcome::Malformed(reason) => anyhow::bail!("key {key}: {reason}"),
    };
    ensure!(finds_a_member(&error), "key {key}: {segments}");
    let expected = contract_bytes(&expected, &test.contract)?;
    let from = live.height()?;
    live.submit(call).await?;
    let deadline = Instant::now() + Duration::from_secs(90);
    while !owns(test, coin)? {
        ensure!(Instant::now() < deadline, "the first part did not finalize");
        thread::sleep(Duration::from_millis(500));
    }
    let state = live.context(&test.contract)?.state;
    let (coin, other) = (AlignedValue::from(*coin), AlignedValue::from(*other));
    ensure!(
        stored(&state, COINS, key)? == Some(coin),
        "the coin has no record"
    );
    ensure!(
        stored(&state, OTHERS, 3)? == Some(other),
        "the second part changed the state"
    );
    ensure!(
        live.observe(&test.contract)?.state == expected,
        "key {key}: state"
    );
    println!("key {key}: the failed part keeps the earlier coin");
    let block = live.included(from, call.transaction_id(), &live.extrinsic(call.bytes())?)?;
    Ok([
        ("result", json!("applied before the checkpoint only")),
        ("identifiers", identifiers(&sealed)?),
        ("expectedReason", json!(segments)),
        ("finality", block),
    ])
}

const COINS: usize = 1;
const OTHERS: usize = 2;
const QUEUE: usize = 0;
const BAG: usize = 1;
const PLACES: usize = 2;
const POT: usize = 3;

fn public_coin(coin: &Info) -> Json {
    json!({"nonce":hex::encode(coin.nonce.0.0), "color":hex::encode(coin.type_.0.0),
        "value":coin.value.to_string()})
}

fn listed(list: &StateValue<Db>, known: &[Info]) -> Result<Vec<Info>> {
    let mut coins = vec![];
    let mut rest = list.clone();
    loop {
        let StateValue::Array(node) = &rest else {
            anyhow::bail!("expected a List")
        };
        let part = |index| node.get(index).context("List node");
        let StateValue::Cell(left) = &*part(2)? else {
            anyhow::bail!("expected a length")
        };
        if **left == AlignedValue::from(0u64) {
            return Ok(coins);
        }
        let StateValue::Cell(head) = &*part(0)? else {
            anyhow::bail!("expected a List element")
        };
        let coin = known
            .iter()
            .find(|coin| **head == AlignedValue::from(**coin));
        coins.push(*coin.context("another coin in the List")?);
        let tail = (*part(1)?).clone();
        rest = tail;
    }
}

fn stored(state: &ChargedState<Db>, slot: usize, key: u8) -> Result<Option<AlignedValue>> {
    let StateValue::Array(slots) = state.get_ref() else {
        anyhow::bail!("expected state slots")
    };
    let slot = slots.get(slot).context("state slot")?;
    let StateValue::Map(coins) = &*slot else {
        anyhow::bail!("expected a Map")
    };
    let Some(value) = coins.get(&AlignedValue::from(HashOutput([key; 32]))) else {
        return Ok(None);
    };
    let StateValue::Cell(value) = &*value else {
        anyhow::bail!("expected a Cell")
    };
    Ok(Some((**value).clone()))
}

async fn paid_contract(test: &Fixture<'_>, sender: &Contract, inbox: &Contract) -> Result<()> {
    let live = &test.live;
    let coin = Info {
        type_: sender.address.custom_shielded_token_type(DOMAIN),
        ..test.coin(40, VALUE)
    };
    let paid = sent(&coin, VALUE);
    let opening = 43u64;
    let ttl = live.ttl()?;
    let operations = [&sender.operations["passOn"], &inbox.operations["take"]];
    let parameters = operations.map(|operation| &operation.parameters);
    let targets = [
        sender.target.operation("passOn", parameters[0], ttl)?,
        inbox.target.operation("take", parameters[1], ttl)?,
    ];
    let caller = with(
        offered(VALUE, &[("b", &coin)]),
        &[
            ("recipient", bytes(inbox.address.0)),
            ("opening", json!(opening.to_string())),
        ],
    );
    let callee = json!({
        "offered_nonce":bytes(paid.nonce.0), "offered_color":bytes(paid.type_.0),
        "offered_value":paid.value.to_string(),
    });
    let policy = &live.funded.node.policy;
    let approve =
        |_: &crate::funding::UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy;
    let signer = ExplicitSeal::new(approve, rng());
    let bound = live
        .funding()
        .bind_shielded_composition(
            CurrentStateCompositionCall {
                target: &targets[0],
                current: &mut sender.current.borrow_mut(),
                parameters: parameters[0],
                inputs: serde_json::from_value(caller)?,
            },
            CurrentStateCompositionCall {
                target: &targets[1],
                current: &mut inbox.current.borrow_mut(),
                parameters: parameters[1],
                inputs: serde_json::from_value(callee)?,
            },
            Fr::from(opening),
            test.keys(),
            live.cache,
            &signer,
            rng(),
        )
        .await
        .context("passOn: bind")?;
    let receipt = live.finalize(&bound).await.context("passOn")?;
    let state = live.context(inbox)?.state;
    let StateValue::Array(slots) = state.get_ref() else {
        anyhow::bail!("expected state slots")
    };
    let slot = slots.get(0).context("state slot")?;
    let StateValue::Cell(held) = &*slot else {
        anyhow::bail!("expected a Cell")
    };
    ensure!(
        **held == AlignedValue::from(paid),
        "the paid contract holds another coin"
    );
    println!("passOn: the paid contract holds the coin");
    for (contract, entry) in [(sender, "passOn"), (inbox, "take")] {
        live.finalized(contract, entry, &applied(finality(&receipt)));
    }
    Ok(())
}

#[test]
#[ignore = "requires CoinClaims bundles and an isolated funded development node"]
fn a_node_settles_the_coins_of_each_part_once() -> Result<()> {
    block_on(async {
        let setting = |name: &str| {
            let name = format!("NOCTIUM_COIN_CLAIMS_{name}");
            env::var(&name).with_context(|| format!("missing {name}"))
        };
        let bundles = setting("BUNDLES")?;
        let bundles = Path::new(&bundles);
        let manifests: BTreeMap<String, String> = serde_json::from_str(&setting("MANIFESTS")?)?;
        let cache = ProofCache::new(
            setting("PARAMETER_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&setting("NODE")?, &cache).await?;
        let live = Live {
            funded: &funded,
            cache: &cache,
            record: RefCell::default(),
        };
        let zero = bytes(HashOutput([0; 32]));
        let zero = json!({"nonce":zero, "color":zero, "value":"0"});
        let relays = ["passOn", "receiveEach"];
        let held = json!({"state":{"held":zero}}).to_string();
        let kept = json!({"state":{"queue":[], "bag":[], "places":[], "pot":zero}}).to_string();
        let state =
            json!({"state":{"credited":"0", "coins":[], "others":[], "work":"0"}}).to_string();
        let contract = live
            .deploy(
                "CoinClaims",
                bundles,
                &manifests,
                &ENTRIES,
                state.as_bytes(),
            )
            .await?;
        let sender = live
            .deploy(
                "CoinRelay",
                bundles,
                &manifests,
                &relays,
                br#"{"state":{}}"#,
            )
            .await?;
        let inbox = live
            .deploy("CoinInbox", bundles, &manifests, &["take"], held.as_bytes())
            .await?;
        let places = live
            .deploy(
                "CoinPlaces",
                bundles,
                &manifests,
                &PLACES_ENTRIES,
                kept.as_bytes(),
            )
            .await?;
        let conditions = live
            .deploy(
                "CoinConditions",
                bundles,
                &manifests,
                &CONDITIONS_ENTRIES,
                br#"{"state":{"saved":[]}}"#,
            )
            .await?;
        let test = Fixture {
            live,
            contract: conditions,
            user: SecretKeys::from_rng_seed(&mut rng()),
        };
        conditional_coins(&test).await?;
        let (test, conditions) = test.on(places);
        containers(&test).await?;
        let (test, places) = test.on(contract);
        coins_received_twice(&test).await?;
        stored_coins(&test).await?;
        wallet_and_two_parts(&test).await?;
        correct_calls_in_each_part(&test).await?;
        changed_offers(&test).await?;
        paid_contract(&test, &sender, &inbox).await?;
        println!(
            "{}",
            test.live
                .report(&[&conditions, &places, &test.contract, &sender, &inbox])
        );
        Ok(())
    })
}

mod raw_claims {
    include!("raw_claims_test.rs");
}
