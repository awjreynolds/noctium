//! Host-authorized native transaction submission and private-journal recovery.
//! Node finality reports and durable storage are explicit host trust boundaries.
use crate::{
    Db,
    chain_parameters::price_calls_alike,
    funding::{CONTRACT_SEGMENT, SealedTransaction, UnsealedTransaction, admissible_actions},
    host,
    host::private_json::{Private, private_json_bytes},
    lifecycle::{Event, Lifecycle, Phase},
    proof::ProvedNativeIntent,
};
use coin_structure::contract::ContractAddress;
use ledger::{
    semantics::{TransactionContext, TransactionResult},
    structure::{
        ContractAction, Intent, LedgerState, PedersenDowngradeable, ProofMarker, Signature,
        StandardTransaction, Transaction, UnshieldedOffer,
    },
    verify::WellFormedStrictness,
};
use onchain_runtime::{context::BlockContext, ops::Op};
use serde::{Deserialize, Serialize};
use serialize::{Serializable, Tagged, tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use transient_crypto::commitment::Pedersen;
use zeroize::{Zeroize, Zeroizing};

const MAX_TRANSACTION: usize = 4 * 1024 * 1024;
const MAX_STATE: usize = crate::native_ffi::MAX_CONTRACT_STATE_BYTES;
const MAX_REFERENCE_STATE: usize = 1_048_576;
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    Policy,
    Network,
    Parameters,
    Funding,
    Approval,
    AlteredTransaction,
    InvalidTransaction,
    OutsideTimeToDismiss,
    Identity,
    Receipt,
    StaleReceipt,
    Persistence,
    State,
    /// The contract changed after the call was proved. Load its current state and prove again.
    StaleState,
    /// The chain changed its ledger parameters after the call was prepared, so the gas in the call
    /// no longer holds. Read the current parameters and prepare the call again.
    ChainParametersChanged,
    /// The journal answered and holds no record for the attempt.
    NoRecord,
    Rejected,
    /// Another finalized transaction consumed this attempt's contract intent. The intent can never
    /// land again, but the call may have failed there. Read the contract state before deciding.
    IncludedElsewhere,
    /// This exact transaction finalized and applied in full, but its block ends with another
    /// contract state than predicted. It can never land again and commits no private write.
    StateSuperseded,
    /// This exact transaction finalized, but only a part of it applied, and no checkpoint receipt
    /// describes that part. The fee and the guaranteed part took effect. It can never land again and
    /// commits no private write.
    FailedInPart,
    /// An untyped relay reports that this attempt expired. The report is not final: the transaction
    /// may still land, and a later exact receipt is accepted. The journal records nothing.
    ReportedExpired,
    Uncertain,
    Deadline,
    Cancelled,
    CancellationAfterBroadcast,
    StorageConflict,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "noctium_client_{self:?}")
    }
}
impl std::error::Error for Error {}
type Result<T> = std::result::Result<T, Error>;

/// Safe classification for a rejected finalized receipt.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReceiptCheckReason {
    ChainPolicy,
    ChainIdentity,
    InclusionHeight,
    FinalityIdentity,
    TransactionIdentity,
    PrimaryState,
    SecondaryState,
}
impl ReceiptCheckReason {
    fn client_error(self) -> Error {
        match self {
            Self::ChainPolicy => Error::Policy,
            Self::ChainIdentity => Error::Network,
            Self::InclusionHeight => Error::StaleReceipt,
            Self::FinalityIdentity
            | Self::TransactionIdentity
            | Self::PrimaryState
            | Self::SecondaryState => Error::Receipt,
        }
    }
}
fn require(valid: bool, error: Error) -> Result<()> {
    if valid { Ok(()) } else { Err(error) }
}
#[cfg(all(test, feature = "localnet"))]
fn prepare_gate_error(error: Error, phase: &'static str) -> Error {
    if error == Error::InvalidTransaction {
        eprintln!("V2_PREPARE_REJECT phase={phase}");
    }
    error
}
#[cfg(not(all(test, feature = "localnet")))]
fn prepare_gate_error(error: Error, _: &'static str) -> Error {
    error
}
fn hash(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}
pub(crate) fn canonical_hash(text: &str) -> bool {
    text.len() == 64
        && text
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}
fn encode<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    tagged_serialize(value, &mut out).map_err(|_| Error::InvalidTransaction)?;
    Ok(out)
}
fn body<T: Serializable>(value: &T) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    Serializable::serialize(value, &mut out).map_err(|_| Error::InvalidTransaction)?;
    Ok(out)
}
fn journal_valid(journal: &serde_json::Value, identity: &JournalIdentity) -> Result<()> {
    let mut value = Private::new(journal.clone());
    let object = value.as_object_mut().ok_or(Error::Identity)?;
    require(
        object.len() == 9
            && object
                .remove("journalDigest")
                .and_then(|v| v.as_str().map(str::to_owned))
                .as_deref()
                == Some(identity.journal_digest.as_str()),
        Error::Identity,
    )?;
    let bytes = private_json_bytes(&*value).map_err(|_| Error::Identity)?;
    let mut digest = Sha256::new();
    digest.update(b"noctium.private-state-journal.v1\0");
    digest.update(&*bytes);
    require(
        hex::encode(digest.finalize()) == identity.journal_digest,
        Error::Identity,
    )
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct NetworkPolicy {
    pub network_id: String,
    pub genesis: String,
    pub spec_version: u32,
    pub transaction_version: u32,
    pub profile: String,
    pub max_dust: u128,
}
impl NetworkPolicy {
    pub fn validate(&self) -> Result<()> {
        require(
            !self.network_id.is_empty()
                && self.network_id.len() <= 128
                && canonical_hash(&self.genesis)
                && self.profile == crate::profile::NAME
                && self.max_dust > 0
                && self.spec_version > 0
                && self.transaction_version > 0,
            Error::Policy,
        )
    }
    pub fn check(&self, observed: &ChainIdentity) -> Result<()> {
        self.validate()?;
        require(
            observed.network_id == self.network_id
                && observed.genesis == self.genesis
                && observed.spec_version == self.spec_version
                && observed.transaction_version == self.transaction_version
                && observed.profile == self.profile,
            Error::Network,
        )
    }
}
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct ChainIdentity {
    pub network_id: String,
    pub genesis: String,
    pub spec_version: u32,
    pub transaction_version: u32,
    pub profile: String,
}
pub struct Snapshot {
    pub chain: ChainIdentity,
    pub finalized_hash: String,
    pub height: u64,
    pub state: LedgerState<Db>,
    pub block: BlockContext,
}
impl Snapshot {
    pub fn validate(&self, policy: &NetworkPolicy) -> Result<()> {
        policy.check(&self.chain)?;
        require(
            canonical_hash(&self.finalized_hash) && self.state.network_id == policy.network_id,
            Error::Network,
        )
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub enum ContractEvent {
    Deploy,
    Call,
    /// A maintenance action. Ledger semantics report TxApplied without a contract event.
    Maintain,
}
#[derive(Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct FinalizedReceipt {
    pub chain: ChainIdentity,
    pub block_hash: String,
    pub height: u64,
    pub finalized_hash: String,
    pub finalized_height: u64,
    pub extrinsic_hash: String,
    pub extrinsic_index: u32,
    pub transaction_id: String,
    pub intent_id: String,
    pub contract_address: String,
    pub event: ContractEvent,
    pub contract_state: Vec<u8>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    /// Canonical states at the inclusion block, keyed by other called addresses.
    pub secondary_states: BTreeMap<String, Vec<u8>>,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct PartialReceipt {
    pub receipt: FinalizedReceipt,
    pub segments: BTreeMap<u16, bool>,
    pub entrypoint: Vec<u8>,
}
#[expect(
    clippy::large_enum_variant,
    reason = "Keep the public payload types unchanged for callers matching replies by value"
)]
pub enum ObservedReceipt<T = FinalizedReceipt> {
    Full(T),
    Partial(PartialReceipt),
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Submission {
    Broadcast,
    Rejected,
    Uncertain,
}
pub enum Observation {
    Pending,
    /// The transaction did not land and can never land. The adapter has evidence for both from its
    /// own complete scan of the finalized chain, never from another party's report.
    Rejected,
    /// Another party reports that the transaction expired without landing. It may still land.
    ReportedExpired,
    Finalized(FinalizedReceipt),
    Partial(PartialReceipt),
    /// The transaction finalized and applied in full, but a contract state at the end of the block
    /// is not the predicted one. Another transaction caused that difference, before or after this
    /// one. In the second case this transaction did exactly what it predicted.
    Superseded,
    /// The transaction finalized and applied in part, always with its fee and guaranteed part. It
    /// has no checkpoint, or another transaction
    /// changed the contract around its predicted checkpoint prefix.
    FailedInPart,
    /// A finalized transaction with other bytes contains this transaction's contract intent. The
    /// intent took effect, or failed there in part, and can never land again. No receipt names this
    /// attempt, so it can never be accepted or committed.
    Merged,
}
#[derive(Clone, Copy, Debug)]
pub struct HostFailure;
/// The adapter verifies canonical finalized ancestry, exact extrinsic payload and event shape.
/// Maintenance has no contract-specific event, so its finalized state supplies the second check.
/// For partial success, the adapter also verifies the segment outcomes against finalized execution.
/// `Pending` means that no finalized transaction up to the adapter's current head contains the
/// contract intent, also not one with other bytes.
/// One adapter reads one chain view. An observation must cover at least the block of every snapshot
/// that the adapter returned before it. An adapter that spreads requests over several nodes must
/// enforce this, because a lagging `Pending` would contradict a newer snapshot.
/// Credentials, endpoints, transport limits and deadlines stay in the host adapter.
#[allow(async_fn_in_trait)]
pub trait ChainAdapter {
    async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure>;
    async fn submit(
        &self,
        transaction: &BoundTransaction,
    ) -> std::result::Result<Submission, HostFailure>;
    async fn observe(
        &self,
        transaction: &BoundTransaction,
    ) -> std::result::Result<Observation, HostFailure>;
}
#[allow(async_fn_in_trait)]
pub trait FundingAdapter {
    async fn fund(
        &self,
        contract: &ProvedNativeIntent,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<UnsealedTransaction, HostFailure>;

    /// Fund a pre-checked unshielded caller intent without changing its selected spends.
    async fn fund_unshielded_caller(
        &self,
        _contract: &ProvedNativeIntent,
        _snapshot: &Snapshot,
        _policy: &NetworkPolicy,
    ) -> std::result::Result<UnsealedTransaction, HostFailure> {
        Err(HostFailure)
    }
}
#[allow(async_fn_in_trait)]
pub trait SigningAdapter {
    async fn approve_and_sign(
        &self,
        transaction: &UnsealedTransaction,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<SealedTransaction, HostFailure>;
}

/// The DUST that every fee spend of a transaction pays together.
fn dust_spent<B: storage::Storable<Db> + PedersenDowngradeable<Db>>(
    transaction: &StandardTransaction<Signature, ProofMarker, B, Db>,
) -> Result<u128> {
    let mut spent = 0u128;
    for item in transaction.intents.iter() {
        if let Some(dust) = item.1.dust_actions.as_ref() {
            for spend in dust.spends.iter_deref() {
                spent = spent.checked_add(spend.v_fee).ok_or(Error::Funding)?;
            }
        }
    }
    Ok(spent)
}

/// Refuse what the owner must never be asked to sign. Proofs and balancing wait for the complete
/// check of the signed transaction, because signing changes the size that prices the fee.
fn check_before_signing(
    funded: &UnsealedTransaction,
    snapshot: &Snapshot,
    policy: &NetworkPolicy,
) -> Result<()> {
    let Transaction::Standard(standard) = funded else {
        return Err(Error::Funding);
    };
    require(dust_spent(standard)? <= policy.max_dust, Error::Funding)?;
    let with_signatures = standard
        .intents
        .get(&CONTRACT_SEGMENT)
        .is_some_and(|intent| {
            intent
                .guaranteed_unshielded_offer
                .as_ref()
                .is_some_and(|offer| !offer.inputs.is_empty())
        })
        .then(|| crate::funding::caller_signature_fee_candidate(funded))
        .transpose()
        .map_err(|_| Error::InvalidTransaction)?;
    let priced = with_signatures
        .as_ref()
        .unwrap_or(funded)
        .seal(rand::rngs::OsRng);
    if matches!(
        priced.cost_with_state(&snapshot.state.parameters, &snapshot.state, true),
        Err(ledger::error::FeeCalculationError::OutsideTimeToDismiss { .. })
    ) {
        return Err(Error::OutsideTimeToDismiss);
    }
    let mut strictness = WellFormedStrictness::default();
    strictness.enforce_balancing = false;
    strictness.verify_native_proofs = false;
    strictness.verify_contract_proofs = false;
    let invalid = |phase| prepare_gate_error(Error::InvalidTransaction, phase);
    let verified = funded
        .well_formed(&snapshot.state, strictness, snapshot.block.tblock)
        .map_err(|_| invalid("unsigned_well_formed"))?;
    let context = TransactionContext {
        ref_state: snapshot.state.clone(),
        block_context: snapshot.block.clone(),
        whitelist: None,
    };
    let guaranteed = snapshot
        .state
        .apply_guaranteed_only(verified, &context)
        .map_err(|_| invalid("unsigned_guaranteed"))?;
    let (_, outcome) = guaranteed.apply_fallible(&context);
    if matches!(outcome, TransactionResult::Success(_)) {
        Ok(())
    } else {
        Err(invalid("unsigned_fallible"))
    }
}

fn public_intent<B: storage::Storable<Db> + PedersenDowngradeable<Db>>(
    intent: &Intent<Signature, ProofMarker, B, Db>,
) -> Intent<Signature, ProofMarker, Pedersen, Db> {
    Intent {
        guaranteed_unshielded_offer: intent.guaranteed_unshielded_offer.clone(),
        fallible_unshielded_offer: intent.fallible_unshielded_offer.clone(),
        actions: intent.actions.clone(),
        dust_actions: intent.dust_actions.clone(),
        ttl: intent.ttl,
        binding_commitment: intent.binding_commitment.downgrade(),
    }
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct CheckpointPrefix {
    entrypoint: Vec<u8>,
    segments: BTreeMap<u16, bool>,
    state: Vec<u8>,
}

fn checkpoint_call(
    transaction: &SealedTransaction,
) -> Option<(String, Vec<u8>, BTreeMap<u16, bool>)> {
    let Transaction::Standard(signed) = transaction else {
        return None;
    };
    let contract = signed.intents.get(&CONTRACT_SEGMENT)?;
    if contract.actions.len() != 1 {
        return None;
    }
    let ContractAction::Call(call) = contract.actions.iter_deref().next()? else {
        return None;
    };
    if call.guaranteed_transcript.as_ref()?.program.is_empty()
        || !matches!(
            call.fallible_transcript
                .as_ref()?
                .program
                .iter_deref()
                .next(),
            Some(Op::Ckpt)
        )
    {
        return None;
    }
    let segments = signed
        .segments()
        .into_iter()
        .map(|segment| (segment, segment != CONTRACT_SEGMENT))
        .collect();
    Some((
        hex::encode(call.address.0.0),
        call.entry_point.0.clone(),
        segments,
    ))
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct BoundData {
    policy: NetworkPolicy,
    transaction: Vec<u8>,
    transaction_id: String,
    intent_id: String,
    contract_address: String,
    event: ContractEvent,
    expected_state: Vec<u8>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    checkpoint: Option<CheckpointPrefix>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    call_counts: BTreeMap<String, usize>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    secondary_states: BTreeMap<String, Vec<u8>>,
    after_height: u64,
}
/// Exact signed native bytes and expected execution state. No mutation or private key access.
#[derive(Clone)]
pub struct BoundTransaction {
    finalized_hash: Option<String>,
    data: BoundData,
}

#[cfg(feature = "localnet")]
pub(crate) struct ShieldedFunding {
    pub(crate) offers: crate::CoinOffers<transient_crypto::proofs::Proof>,
    pub(crate) chain_parameters: ledger::structure::LedgerParameters,
    pub(crate) proved_from: Vec<(coin_structure::contract::ContractAddress, Vec<u8>)>,
}

/// What a proved call was prepared from.
pub struct CallOrigin<'a> {
    pub states: BTreeMap<ContractAddress, Vec<u8>>,
    pub chain_parameters: &'a ledger::structure::LedgerParameters,
}

impl<'a> CallOrigin<'a> {
    pub fn from_snapshot(intent: &ProvedNativeIntent, state: &'a LedgerState<Db>) -> Result<Self> {
        let mut states = BTreeMap::new();
        for call in intent.calls() {
            let current = state.contract.get(&call.address).ok_or(Error::StaleState)?;
            states.insert(call.address, encode(current)?);
        }
        Ok(Self {
            states,
            chain_parameters: &state.parameters,
        })
    }
}

pub enum TransactionSource<'a> {
    Action(&'a ProvedNativeIntent),
    Call(&'a crate::proof::ProvedIntent),
}

impl<'a> From<&'a ProvedNativeIntent> for TransactionSource<'a> {
    fn from(intent: &'a ProvedNativeIntent) -> Self {
        Self::Action(intent)
    }
}

impl<'a> From<&'a crate::proof::ProvedIntent> for TransactionSource<'a> {
    fn from(proved: &'a crate::proof::ProvedIntent) -> Self {
        Self::Call(proved)
    }
}

impl TransactionSource<'_> {
    pub async fn bind(
        self,
        policy: NetworkPolicy,
        chain: &impl ChainAdapter,
        funding: &impl FundingAdapter,
        signer: &impl SigningAdapter,
    ) -> Result<BoundTransaction> {
        match self {
            Self::Action(intent) => {
                BoundTransaction::prepare(intent, policy, chain, funding, signer).await
            }
            Self::Call(proved) => {
                BoundTransaction::prepare_proved_call(
                    proved.native(),
                    proved.origin(),
                    policy,
                    chain,
                    funding,
                    signer,
                )
                .await
            }
        }
    }
}

enum ContractFunding<'a> {
    Offerless,
    /// Like `Offerless`, for a call whose origin must still describe the chain.
    ProvedCall(CallOrigin<'a>),
    #[cfg(feature = "localnet")]
    Shielded(Box<ShieldedFunding>),
    UnshieldedCaller(CallOrigin<'a>),
    UnshieldedMint(CallOrigin<'a>),
    #[cfg(all(test, feature = "localnet"))]
    SyntheticUnshielded,
}

impl BoundTransaction {
    pub async fn prepare(
        contract: &ProvedNativeIntent,
        policy: NetworkPolicy,
        chain: &impl ChainAdapter,
        funding: &impl FundingAdapter,
        signer: &impl SigningAdapter,
    ) -> Result<Self> {
        Self::prepare_inner(
            contract,
            policy,
            chain,
            funding,
            signer,
            ContractFunding::Offerless,
        )
        .await
    }

    /// Refuse before funding when the chain moved on. `StaleState` means that the contract no
    /// longer has the state that the call was proved against, so its predicted successor could
    /// never match the binding. `ChainParametersChanged` means that the gas is out of date.
    pub async fn prepare_proved_call(
        contract: &ProvedNativeIntent,
        origin: CallOrigin<'_>,
        policy: NetworkPolicy,
        chain: &impl ChainAdapter,
        funding: &impl FundingAdapter,
        signer: &impl SigningAdapter,
    ) -> Result<Self> {
        let offer = ContractFunding::ProvedCall(origin);
        Self::prepare_inner(contract, policy, chain, funding, signer, offer).await
    }

    /// Fund and bind a single top-level call with a same-owner unshielded return offer.
    /// The caller inputs must still exist in the fresh funding snapshot.
    pub async fn prepare_unshielded_caller(
        contract: &ProvedNativeIntent,
        origin: CallOrigin<'_>,
        policy: NetworkPolicy,
        chain: &impl ChainAdapter,
        funding: &impl FundingAdapter,
        signer: &impl SigningAdapter,
    ) -> Result<Self> {
        Self::prepare_inner(
            contract,
            policy,
            chain,
            funding,
            signer,
            ContractFunding::UnshieldedCaller(origin),
        )
        .await
    }

    /// Fund a single guaranteed custom-token mint to the user named by its proved transcript.
    /// The transaction pays the exact derived output and takes no unshielded inputs.
    pub async fn prepare_unshielded_mint(
        contract: &ProvedNativeIntent,
        origin: CallOrigin<'_>,
        policy: NetworkPolicy,
        chain: &impl ChainAdapter,
        funding: &impl FundingAdapter,
        signer: &impl SigningAdapter,
    ) -> Result<Self> {
        require(
            contract.guaranteed_unshielded_offer.is_none(),
            Error::InvalidTransaction,
        )?;
        let output = crate::unshielded_mint::derive_user_output(contract)
            .map_err(|_| Error::InvalidTransaction)?;
        let mut contract = contract.clone();
        contract.guaranteed_unshielded_offer = Some(storage::arena::Sp::new(UnshieldedOffer {
            inputs: Default::default(),
            outputs: vec![output].into(),
            signatures: Default::default(),
        }));
        Self::prepare_inner(
            &contract,
            policy,
            chain,
            funding,
            signer,
            ContractFunding::UnshieldedMint(origin),
        )
        .await
    }

    /// Test-only path for a synthetic offer bound to several composed calls.
    #[cfg(all(test, feature = "localnet"))]
    pub(crate) async fn prepare_test_unshielded_offer(
        contract: &ProvedNativeIntent,
        policy: NetworkPolicy,
        chain: &impl ChainAdapter,
        funding: &impl FundingAdapter,
        signer: &impl SigningAdapter,
    ) -> Result<Self> {
        require(
            contract.guaranteed_unshielded_offer.is_some(),
            Error::InvalidTransaction,
        )?;
        Self::prepare_inner(
            contract,
            policy,
            chain,
            funding,
            signer,
            ContractFunding::SyntheticUnshielded,
        )
        .await
    }

    #[cfg(feature = "localnet")]
    pub(crate) async fn prepare_shielded(
        contract: &ProvedNativeIntent,
        shielded: ShieldedFunding,
        policy: NetworkPolicy,
        chain: &impl ChainAdapter,
        funding: &impl FundingAdapter,
        signer: &impl SigningAdapter,
    ) -> Result<Self> {
        let offer = ContractFunding::Shielded(Box::new(shielded));
        Self::prepare_inner(contract, policy, chain, funding, signer, offer).await
    }

    async fn prepare_inner(
        contract: &ProvedNativeIntent,
        policy: NetworkPolicy,
        chain: &impl ChainAdapter,
        funding: &impl FundingAdapter,
        signer: &impl SigningAdapter,
        offer: ContractFunding<'_>,
    ) -> Result<Self> {
        policy.validate()?;
        let snapshot = chain.snapshot().await.map_err(|_| Error::Network)?;
        snapshot.validate(&policy)?;
        require(
            admissible_actions(contract)
                && contract.dust_actions.is_none()
                && contract.fallible_unshielded_offer.is_none(),
            Error::InvalidTransaction,
        )
        .map_err(|error| prepare_gate_error(error, "precondition"))?;
        let (address, event) = match contract
            .actions
            .iter_deref()
            .next()
            .ok_or_else(|| prepare_gate_error(Error::InvalidTransaction, "action_missing"))?
        {
            ContractAction::Deploy(deploy) => (deploy.address(), ContractEvent::Deploy),
            ContractAction::Call(call) => (call.address, ContractEvent::Call),
            ContractAction::Maintain(update) => (update.address, ContractEvent::Maintain),
        };
        let alike = |prepared| {
            require(
                price_calls_alike(prepared, &snapshot.state.parameters),
                Error::ChainParametersChanged,
            )
        };
        let proved_from = |address: &_, proved: &[u8]| {
            let current = snapshot.state.contract.get(address);
            let current = current.map(encode).transpose()?;
            require(current.as_deref() == Some(proved), Error::StaleState)
        };
        match &offer {
            ContractFunding::Offerless => {
                require(event != ContractEvent::Call, Error::InvalidTransaction)
                    .map_err(|error| prepare_gate_error(error, "call_without_origin"))?
            }
            ContractFunding::ProvedCall(origin)
            | ContractFunding::UnshieldedCaller(origin)
            | ContractFunding::UnshieldedMint(origin) => {
                require(event == ContractEvent::Call, Error::InvalidTransaction)
                    .map_err(|error| prepare_gate_error(error, "origin_without_call"))?;
                alike(origin.chain_parameters)?;
                for call in contract.calls() {
                    let proved = origin.states.get(&call.address).ok_or(Error::StaleState)?;
                    proved_from(&call.address, proved)?;
                }
            }
            #[cfg(feature = "localnet")]
            ContractFunding::Shielded(shielded) => {
                alike(&shielded.chain_parameters)?;
                for (address, proved) in &shielded.proved_from {
                    proved_from(address, proved)?;
                }
            }
            #[cfg(all(test, feature = "localnet"))]
            ContractFunding::SyntheticUnshielded => {}
        }
        let funded = match &offer {
            ContractFunding::UnshieldedCaller(_) => {
                crate::unshielded_caller::validate_guaranteed_caller_offer(&snapshot, contract)
                    .map_err(|_| prepare_gate_error(Error::InvalidTransaction, "caller_offer"))?;
                funding
                    .fund_unshielded_caller(contract, &snapshot, &policy)
                    .await
            }
            ContractFunding::UnshieldedMint(_) => {
                crate::unshielded_mint::validate_user_output_offer(contract)
                    .map_err(|_| prepare_gate_error(Error::InvalidTransaction, "mint_offer"))?;
                funding.fund(contract, &snapshot, &policy).await
            }
            #[cfg(all(test, feature = "localnet"))]
            ContractFunding::SyntheticUnshielded => {
                funding.fund(contract, &snapshot, &policy).await
            }
            _ => {
                require(
                    contract.guaranteed_unshielded_offer.is_none(),
                    Error::InvalidTransaction,
                )
                .map_err(|error| prepare_gate_error(error, "unexpected_offer"))?;
                funding.fund(contract, &snapshot, &policy).await
            }
        }
        .map_err(|_| Error::Funding)?;
        let Transaction::Standard(funded_stx) = &funded else {
            return Err(Error::Funding);
        };
        require(
            funded_stx.network_id == policy.network_id
                && funded_stx
                    .intents
                    .get(&CONTRACT_SEGMENT)
                    .map(|intent| {
                        encode(&*intent)
                            .map_err(|error| prepare_gate_error(error, "funded_intent_encode"))
                    })
                    .transpose()?
                    == Some(
                        encode(contract)
                            .map_err(|error| prepare_gate_error(error, "contract_intent_encode"))?,
                    ),
            Error::AlteredTransaction,
        )?;
        let offers_match = match offer {
            #[cfg(feature = "localnet")]
            ContractFunding::Shielded(shielded) => {
                let crate::CoinOffers {
                    guaranteed,
                    fallible,
                } = shielded.offers;
                let fallible_coins: storage::storage::HashMap<u16, _, Db> = fallible
                    .into_iter()
                    .map(|offer| (CONTRACT_SEGMENT, offer))
                    .collect();
                body(&funded_stx.guaranteed_coins)
                    .map_err(|error| prepare_gate_error(error, "funded_guaranteed_offer_encode"))?
                    == body(&guaranteed.map(storage::arena::Sp::new))
                        .map_err(|error| prepare_gate_error(error, "shielded_offer_encode"))?
                    && body(&funded_stx.fallible_coins).map_err(|error| {
                        prepare_gate_error(error, "funded_fallible_offer_encode")
                    })? == body(&fallible_coins)
                        .map_err(|error| prepare_gate_error(error, "shielded_offer_encode"))?
            }
            _ => funded_stx.guaranteed_coins.is_none() && funded_stx.fallible_coins.is_empty(),
        };
        require(
            offers_match && funded_stx.intents.iter().take(3).count() <= 2,
            Error::Funding,
        )?;
        for item in funded_stx.intents.iter() {
            if *item.0 != CONTRACT_SEGMENT {
                require(
                    *item.0 == crate::funding::FUNDING_SEGMENT
                        && item.1.actions.is_empty()
                        && item.1.guaranteed_unshielded_offer.is_none()
                        && item.1.fallible_unshielded_offer.is_none()
                        && item
                            .1
                            .dust_actions
                            .as_ref()
                            .is_some_and(|d| d.registrations.is_empty()),
                    Error::Funding,
                )?;
            }
        }
        check_before_signing(&funded, &snapshot, &policy)?;
        let approved = signer
            .approve_and_sign(&funded, &snapshot, &policy)
            .await
            .map_err(|_| Error::Approval)?;
        let Transaction::Standard(signed) = &approved else {
            return Err(Error::AlteredTransaction);
        };
        require(
            signed.network_id == policy.network_id
                && signed.intents.iter().take(3).count()
                    == funded_stx.intents.iter().take(3).count(),
            Error::AlteredTransaction,
        )?;
        // Signing and binding seals must preserve every proof, action and public commitment.
        for item in funded_stx.intents.iter() {
            let signed_intent = signed
                .intents
                .get(&*item.0)
                .ok_or(Error::AlteredTransaction)?;
            require(
                encode(&public_intent(&*item.1).erase_signatures())
                    .map_err(|error| prepare_gate_error(error, "funded_public_intent_encode"))?
                    == encode(&public_intent(&*signed_intent).erase_signatures()).map_err(
                        |error| prepare_gate_error(error, "signed_public_intent_encode"),
                    )?,
                Error::AlteredTransaction,
            )?;
        }
        require(
            body(&funded_stx.guaranteed_coins)
                .map_err(|error| prepare_gate_error(error, "funded_guaranteed_offer_encode"))?
                == body(&signed.guaranteed_coins)
                    .map_err(|error| prepare_gate_error(error, "signed_guaranteed_offer_encode"))?
                && body(&funded_stx.fallible_coins)
                    .map_err(|error| prepare_gate_error(error, "funded_fallible_offer_encode"))?
                    == body(&signed.fallible_coins).map_err(|error| {
                        prepare_gate_error(error, "signed_fallible_offer_encode")
                    })?,
            Error::AlteredTransaction,
        )?;
        let fees = approved
            .fees_with_margin(&snapshot.state.parameters, 0)
            .map_err(|_| Error::Parameters)?;
        let spent = dust_spent(signed)?;
        require(spent >= fees && spent <= policy.max_dust, Error::Funding)?;
        let verified = approved.well_formed(
            &snapshot.state,
            WellFormedStrictness::default(),
            snapshot.block.tblock,
        );
        let verified = verified.map_err(|error| match error {
            ledger::error::MalformedTransaction::FeeCalculation(
                ledger::error::FeeCalculationError::OutsideTimeToDismiss { .. },
            ) => Error::OutsideTimeToDismiss,
            _ => prepare_gate_error(Error::InvalidTransaction, "well_formed"),
        })?;
        let context = TransactionContext {
            ref_state: snapshot.state.clone(),
            block_context: snapshot.block.clone(),
            whitelist: None,
        };
        let guaranteed = snapshot
            .state
            .apply_guaranteed_only(verified, &context)
            .map_err(|_| prepare_gate_error(Error::InvalidTransaction, "apply_guaranteed"))?;
        let checkpoint = checkpoint_call(&approved)
            .map(|(_, entrypoint, segments)| {
                let state = guaranteed.contract.get(&address).ok_or_else(|| {
                    prepare_gate_error(Error::InvalidTransaction, "checkpoint_state_missing")
                })?;
                let state = encode(state)
                    .map_err(|error| prepare_gate_error(error, "checkpoint_state_encode"))?;
                require(state.len() <= MAX_STATE, Error::InvalidTransaction)
                    .map_err(|error| prepare_gate_error(error, "checkpoint_state_limit"))?;
                Ok(CheckpointPrefix {
                    entrypoint,
                    segments,
                    state,
                })
            })
            .transpose()?;
        let (predicted, outcome) = guaranteed.apply_fallible(&context);
        require(
            matches!(outcome, TransactionResult::Success(_)),
            Error::InvalidTransaction,
        )
        .map_err(|error| prepare_gate_error(error, "apply_fallible"))?;
        let predicted_state = predicted.contract.get(&address).ok_or_else(|| {
            prepare_gate_error(Error::InvalidTransaction, "predicted_state_missing")
        })?;
        let expected_state = encode(predicted_state)
            .map_err(|error| prepare_gate_error(error, "predicted_state_encode"))?;
        let mut call_counts = BTreeMap::new();
        let mut secondary_states = BTreeMap::new();
        let mut state_bytes = expected_state.len();
        if contract.actions.len() > 1 {
            for call in contract.calls() {
                let encoded = hex::encode(call.address.0.0);
                let count = call_counts.entry(encoded.clone()).or_insert(0);
                *count += 1;
                if *count == 1 && call.address != address {
                    let state = predicted.contract.get(&call.address).ok_or_else(|| {
                        prepare_gate_error(Error::InvalidTransaction, "secondary_state_missing")
                    })?;
                    let bytes = encode(state)
                        .map_err(|error| prepare_gate_error(error, "secondary_state_encode"))?;
                    state_bytes = state_bytes.checked_add(bytes.len()).ok_or_else(|| {
                        prepare_gate_error(
                            Error::InvalidTransaction,
                            "secondary_state_size_overflow",
                        )
                    })?;
                    require(
                        bytes.len() <= MAX_STATE && state_bytes <= MAX_TRANSACTION,
                        Error::InvalidTransaction,
                    )
                    .map_err(|error| prepare_gate_error(error, "secondary_state_size_limit"))?;
                    secondary_states.insert(encoded, bytes);
                }
            }
        }
        let transaction = encode(&approved)
            .map_err(|error| prepare_gate_error(error, "bound_transaction_encode"))?;
        require(
            transaction.len() <= MAX_TRANSACTION && expected_state.len() <= MAX_STATE,
            Error::InvalidTransaction,
        )
        .map_err(|error| prepare_gate_error(error, "bound_size_limit"))?;
        let intent_id = hex::encode(
            signed
                .intents
                .get(&CONTRACT_SEGMENT)
                .ok_or(Error::Identity)?
                .erase_proofs()
                .erase_signatures()
                .intent_hash(CONTRACT_SEGMENT)
                .0
                .0,
        );
        let transaction_id = hex::encode(approved.transaction_hash().0.0);
        Ok(Self {
            finalized_hash: Some(snapshot.finalized_hash.clone()),
            data: BoundData {
                policy,
                transaction,
                transaction_id,
                intent_id,
                contract_address: hex::encode(address.0.0),
                event,
                expected_state,
                checkpoint,
                call_counts,
                secondary_states,
                after_height: snapshot.height,
            },
        })
    }
    pub fn bytes(&self) -> &[u8] {
        &self.data.transaction
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn check_deployment_authority(
        &self,
        expected: &onchain_runtime::state::ContractMaintenanceAuthority,
    ) -> Result<()> {
        let sealed: SealedTransaction =
            tagged_deserialize(self.bytes()).map_err(|_| Error::InvalidTransaction)?;
        let Transaction::Standard(signed) = sealed else {
            return Err(Error::InvalidTransaction);
        };
        let intent = signed
            .intents
            .get(&CONTRACT_SEGMENT)
            .ok_or(Error::InvalidTransaction)?;
        let Some(ContractAction::Deploy(deploy)) = intent.actions.iter_deref().next() else {
            return Err(Error::InvalidTransaction);
        };
        let authority = &deploy.initial_state.maintenance_authority;
        require(
            intent.actions.len() == 1
                && authority == expected
                && hex::encode(deploy.address().0.0) == self.contract_address()
                && encode(&deploy.initial_state)? == self.expected_state(),
            Error::Identity,
        )
    }
    pub fn dust_paid(&self) -> Result<u128> {
        let sealed: SealedTransaction =
            tagged_deserialize(self.bytes()).map_err(|_| Error::InvalidTransaction)?;
        let Transaction::Standard(signed) = sealed else {
            return Err(Error::InvalidTransaction);
        };
        dust_spent(&signed)
    }
    pub fn transaction_id(&self) -> &str {
        &self.data.transaction_id
    }
    pub fn intent_id(&self) -> &str {
        &self.data.intent_id
    }
    pub fn contract_address(&self) -> &str {
        &self.data.contract_address
    }
    pub fn event(&self) -> ContractEvent {
        self.data.event
    }
    pub fn after_height(&self) -> u64 {
        self.data.after_height
    }
    pub fn policy(&self) -> &NetworkPolicy {
        &self.data.policy
    }
    pub fn expected_state(&self) -> &[u8] {
        &self.data.expected_state
    }
    pub fn checkpoint_entrypoint(&self) -> Option<&[u8]> {
        self.data
            .checkpoint
            .as_ref()
            .map(|prefix| prefix.entrypoint.as_slice())
    }
    /// Predicted canonical states for the other called addresses.
    pub fn secondary_states(&self) -> &BTreeMap<String, Vec<u8>> {
        &self.data.secondary_states
    }
    /// Exact address multiplicities for the receipt's contract event kind.
    pub fn contract_event_counts(&self) -> BTreeMap<String, usize> {
        match self.event() {
            ContractEvent::Maintain => BTreeMap::new(),
            _ if self.data.call_counts.is_empty() => [(self.contract_address().into(), 1)].into(),
            _ => self.data.call_counts.clone(),
        }
    }
    pub fn check_receipt(&self, receipt: &FinalizedReceipt) -> Result<()> {
        self.check_receipt_detailed(receipt)
            .map_err(ReceiptCheckReason::client_error)
    }
    /// Check a finalized receipt and retain a value-free reason for host diagnostics.
    pub(crate) fn check_receipt_detailed(
        &self,
        receipt: &FinalizedReceipt,
    ) -> std::result::Result<(), ReceiptCheckReason> {
        self.check_receipt_identity_detailed(receipt)?;
        if receipt.contract_state != self.data.expected_state {
            return Err(ReceiptCheckReason::PrimaryState);
        }
        if receipt.secondary_states != self.data.secondary_states {
            return Err(ReceiptCheckReason::SecondaryState);
        }
        Ok(())
    }
    pub fn check_partial_receipt(&self, partial: &PartialReceipt) -> Result<()> {
        let prefix = self.check_partial_identity(partial)?;
        require(
            partial.receipt.contract_state == prefix.state,
            Error::Receipt,
        )
    }

    /// Classify an authenticated partial inclusion. `after_transaction` is the replayed state
    /// directly after this transaction, and the receipt holds the state at the end of its block.
    /// Only another transaction can make either one differ from the predicted prefix, so such an
    /// attempt landed but can never be accepted. Identity and segment mismatches stay errors.
    pub(crate) fn classify_partial(
        &self,
        partial: PartialReceipt,
        after_transaction: &[u8],
    ) -> Result<Observation> {
        let prefix = self.check_partial_identity(&partial)?;
        if after_transaction != prefix.state || partial.receipt.contract_state != prefix.state {
            return Ok(Observation::FailedInPart);
        }
        Ok(Observation::Partial(partial))
    }

    fn check_partial_identity(&self, partial: &PartialReceipt) -> Result<&CheckpointPrefix> {
        let prefix = self.data.checkpoint.as_ref().ok_or(Error::Receipt)?;
        self.check_receipt_identity_detailed(&partial.receipt)
            .map_err(ReceiptCheckReason::client_error)?;
        require(
            partial.segments == prefix.segments
                && partial.entrypoint == prefix.entrypoint
                && partial.receipt.secondary_states.is_empty(),
            Error::Receipt,
        )?;
        Ok(prefix)
    }
    fn check_receipt_identity_detailed(
        &self,
        receipt: &FinalizedReceipt,
    ) -> std::result::Result<(), ReceiptCheckReason> {
        self.check_inclusion(&Inclusion {
            chain: receipt.chain.clone(),
            block_hash: receipt.block_hash.clone(),
            height: receipt.height,
            finalized_hash: receipt.finalized_hash.clone(),
            finalized_height: receipt.finalized_height,
        })?;
        if !canonical_hash(&receipt.extrinsic_hash)
            || receipt.transaction_id != self.data.transaction_id
            || receipt.intent_id != self.data.intent_id
            || receipt.contract_address != self.data.contract_address
            || receipt.event != self.data.event
        {
            return Err(ReceiptCheckReason::TransactionIdentity);
        }
        Ok(())
    }
}

/// Read-only public correlation. This type never authorizes submission or private CAS.
pub struct PublicTransactionReference {
    data: BoundData,
}
fn decode_public_transaction(
    policy: &NetworkPolicy,
    transaction: &[u8],
    after_height: u64,
    state_lengths: &[usize],
) -> Result<SealedTransaction> {
    policy.validate()?;
    let state_bytes = state_lengths
        .iter()
        .try_fold(0usize, |total, length| total.checked_add(*length))
        .ok_or(Error::InvalidTransaction)?;
    require(
        !transaction.is_empty()
            && transaction.len() <= MAX_TRANSACTION
            && state_lengths
                .iter()
                .all(|length| *length <= MAX_REFERENCE_STATE)
            && state_bytes <= MAX_TRANSACTION
            && after_height < u64::MAX,
        Error::InvalidTransaction,
    )?;
    let native: SealedTransaction =
        tagged_deserialize(transaction).map_err(|_| Error::InvalidTransaction)?;
    require(encode(&native)? == transaction, Error::InvalidTransaction)?;
    let Transaction::Standard(stx) = &native else {
        return Err(Error::InvalidTransaction);
    };
    require(stx.network_id == policy.network_id, Error::Network)?;
    require(
        stx.guaranteed_coins.is_none()
            && stx.fallible_coins.is_empty()
            && stx.intents.iter().take(3).count() <= 2,
        Error::InvalidTransaction,
    )?;
    for item in stx.intents.iter() {
        let segment = &item.0;
        let intent = &item.1;
        require(
            intent.guaranteed_unshielded_offer.is_none()
                && intent.fallible_unshielded_offer.is_none(),
            Error::InvalidTransaction,
        )?;
        if **segment == CONTRACT_SEGMENT {
            require(intent.dust_actions.is_none(), Error::InvalidTransaction)?;
        } else {
            require(
                **segment == crate::funding::FUNDING_SEGMENT
                    && intent.actions.is_empty()
                    && intent
                        .dust_actions
                        .as_ref()
                        .is_some_and(|dust| dust.registrations.is_empty()),
                Error::InvalidTransaction,
            )?;
        }
    }
    Ok(native)
}
impl PublicTransactionReference {
    pub fn from_bytes(
        policy: NetworkPolicy,
        transaction: &[u8],
        after_height: u64,
        expected_state: &[u8],
    ) -> Result<Self> {
        let native =
            decode_public_transaction(&policy, transaction, after_height, &[expected_state.len()])?;
        let Transaction::Standard(stx) = &native else {
            return Err(Error::InvalidTransaction);
        };
        let intent = stx
            .intents
            .get(&CONTRACT_SEGMENT)
            .ok_or(Error::InvalidTransaction)?;
        require(intent.actions.len() == 1, Error::InvalidTransaction)?;
        let (address, event) = match intent
            .actions
            .iter_deref()
            .next()
            .ok_or(Error::InvalidTransaction)?
        {
            ContractAction::Deploy(deploy) => {
                require(
                    encode(&deploy.initial_state)? == expected_state,
                    Error::Receipt,
                )?;
                (deploy.address(), ContractEvent::Deploy)
            }
            ContractAction::Call(call) => (call.address, ContractEvent::Call),
            ContractAction::Maintain(update) => (update.address, ContractEvent::Maintain),
        };
        let intent_id = hex::encode(
            intent
                .erase_proofs()
                .erase_signatures()
                .intent_hash(CONTRACT_SEGMENT)
                .0
                .0,
        );
        Ok(Self {
            data: BoundData {
                policy,
                transaction: transaction.to_vec(),
                transaction_id: hex::encode(native.transaction_hash().0.0),
                intent_id,
                contract_address: hex::encode(address.0.0),
                event,
                expected_state: expected_state.to_vec(),
                checkpoint: None,
                call_counts: BTreeMap::new(),
                secondary_states: BTreeMap::new(),
                after_height,
            },
        })
    }
    /// Binds exactly two ordered calls to caller-authenticated `(address, entrypoint, state)` slots.
    /// This read-only reference checks the finalized receipt; it does not verify proofs or submit.
    pub fn from_composed_calls(
        policy: NetworkPolicy,
        transaction: &[u8],
        after_height: u64,
        expected_calls: [(&[u8], &[u8], &[u8]); 2],
    ) -> Result<Self> {
        let state_lengths = [expected_calls[0].2.len(), expected_calls[1].2.len()];
        let native = decode_public_transaction(&policy, transaction, after_height, &state_lengths)?;
        let Transaction::Standard(stx) = &native else {
            return Err(Error::InvalidTransaction);
        };
        let intent = stx
            .intents
            .get(&CONTRACT_SEGMENT)
            .ok_or(Error::InvalidTransaction)?;
        require(intent.actions.len() == 2, Error::InvalidTransaction)?;
        let mut actions = intent.actions.iter_deref();
        let Some(ContractAction::Call(first)) = actions.next() else {
            return Err(Error::InvalidTransaction);
        };
        let Some(ContractAction::Call(second)) = actions.next() else {
            return Err(Error::InvalidTransaction);
        };
        require(actions.next().is_none(), Error::InvalidTransaction)?;
        let [
            (first_address, first_entrypoint, first_state),
            (second_address, second_entrypoint, second_state),
        ] = expected_calls;
        require(
            first_address.len() == 32
                && second_address.len() == 32
                && first_address != second_address,
            Error::Identity,
        )?;
        require(
            first.address.0.0.as_slice() == first_address
                && first.entry_point.0.as_slice() == first_entrypoint
                && second.address.0.0.as_slice() == second_address
                && second.entry_point.0.as_slice() == second_entrypoint,
            Error::Identity,
        )?;

        let first_encoded = hex::encode(first.address.0.0);
        let second_encoded = hex::encode(second.address.0.0);
        let intent_id = hex::encode(
            intent
                .erase_proofs()
                .erase_signatures()
                .intent_hash(CONTRACT_SEGMENT)
                .0
                .0,
        );
        Ok(Self {
            data: BoundData {
                policy,
                transaction: transaction.to_vec(),
                transaction_id: hex::encode(native.transaction_hash().0.0),
                intent_id,
                contract_address: first_encoded.clone(),
                event: ContractEvent::Call,
                expected_state: first_state.to_vec(),
                checkpoint: None,
                call_counts: [(first_encoded, 1), (second_encoded.clone(), 1)].into(),
                secondary_states: [(second_encoded, second_state.to_vec())].into(),
                after_height,
            },
        })
    }
    pub fn transaction_id(&self) -> &str {
        &self.data.transaction_id
    }
    pub fn contract_address(&self) -> &str {
        &self.data.contract_address
    }
    pub fn event(&self) -> ContractEvent {
        self.data.event
    }
    pub fn check_receipt(&self, receipt: &FinalizedReceipt) -> Result<()> {
        self.bound_view().check_receipt(receipt)
    }
    pub(crate) fn bound_view(&self) -> BoundTransaction {
        BoundTransaction {
            finalized_hash: None,
            data: self.data.clone(),
        }
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn development_submission_view(
        &self,
    ) -> std::result::Result<BoundTransaction, HostFailure> {
        if !self.data.secondary_states.is_empty() {
            return Err(HostFailure);
        }
        Ok(self.bound_view())
    }
}

#[derive(Clone, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct JournalIdentity {
    pub attempt_id: String,
    pub transaction_id: String,
    pub base_revision: String,
    pub journal_digest: String,
}
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct CasReceipt {
    pub identity: JournalIdentity,
    pub revision: String,
    pub committed: bool,
}
#[derive(Clone, Copy, Eq, PartialEq, Serialize, Deserialize)]
enum DurablePhase {
    Prepared,
    Persisted,
    Submitted,
    Uncertain,
    Accepted,
    PartiallyAccepted,
    Rejected,
    Committed,
    Conflicted,
    Cancelled,
}
#[derive(Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct RecoveryRecord {
    version: u32,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pair_digest: Option<String>,
    bound: BoundData,
    identity: JournalIdentity,
    journal: Vec<u8>,
    phase: DurablePhase,
    cas: Option<CasReceipt>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    partial_receipt: Option<PartialReceipt>,
}
impl Drop for RecoveryRecord {
    fn drop(&mut self) {
        self.journal.zeroize();
    }
}
impl RecoveryRecord {
    pub fn phase(&self) -> Phase {
        match self.phase {
            DurablePhase::Prepared | DurablePhase::Persisted => Phase::Prepared,
            DurablePhase::Submitted => Phase::Submitted,
            DurablePhase::Uncertain => Phase::Uncertain,
            DurablePhase::Accepted => Phase::AwaitingCas,
            DurablePhase::PartiallyAccepted => Phase::PartiallyAccepted,
            DurablePhase::Rejected => Phase::Rejected,
            DurablePhase::Committed => Phase::Committed,
            DurablePhase::Conflicted => Phase::Conflicted,
            DurablePhase::Cancelled => Phase::Cancelled,
        }
    }
    pub fn cas_receipt(&self) -> Option<&CasReceipt> {
        self.cas.as_ref()
    }
    pub fn partial_receipt(&self) -> Option<&PartialReceipt> {
        self.partial_receipt.as_ref()
    }
    pub fn identity(&self) -> &JournalIdentity {
        &self.identity
    }
    pub fn transaction_bytes(&self) -> &[u8] {
        &self.bound.transaction
    }
    pub fn journal_bytes(&self) -> &[u8] {
        &self.journal
    }
    pub fn immutable_digest(&self) -> Result<String> {
        let own = self.subject_digest()?;
        match &self.pair_digest {
            Some(pair) => Ok(hash(format!("paired:{pair}:{own}").as_bytes())),
            None => Ok(own),
        }
    }
    fn subject_digest(&self) -> Result<String> {
        let value =
            private_json_bytes(&(&self.version, &self.bound, &self.identity, &self.journal))
                .map_err(|_| Error::Persistence)?;
        Ok(hash(&value))
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn settlement_bound(&self) -> Result<usize> {
        let checkpoint = self
            .bound
            .checkpoint
            .as_ref()
            .map(private_json_bytes)
            .transpose()
            .map_err(|_| Error::Persistence)?
            .map_or(0, |bytes| bytes.len());
        let receipt_and_phase_fields = 4096;
        let size = self.private_bytes()?.len() + checkpoint + receipt_and_phase_fields;
        require(size <= 32 * 1024 * 1024, Error::Persistence)?;
        Ok(size)
    }

    pub fn private_bytes(&self) -> Result<Zeroizing<Vec<u8>>> {
        let bytes = private_json_bytes(self).map_err(|_| Error::Persistence)?;
        require(bytes.len() <= 32 * 1024 * 1024, Error::Persistence)?;
        Ok(bytes)
    }
}
#[allow(async_fn_in_trait)]
pub trait JournalStore {
    /// Read the current authoritative record and its storage revision atomically.
    /// Importing unauthenticated caller bytes must never implement this operation.
    async fn load(&self, attempt_id: &str) -> std::result::Result<StoredRecord, HostFailure>;
    /// After a failed `load`, whether the store read its journal and found no record. A store
    /// that cannot tell keeps the default answer.
    async fn is_absent(&self, _attempt_id: &str) -> bool {
        false
    }
    /// Durably retain exact bytes before acknowledging. Existing attempt bodies are immutable.
    /// Start with a positive revision, retain it for identical bytes and increment it
    /// by one for changed bytes. Serialize the comparison and write. For Submitted,
    /// require the current revision even for identical bytes. A predecessor retry
    /// would authorize a second fresh client to broadcast the same transaction.
    async fn persist(
        &self,
        record: &RecoveryRecord,
        expected_revision: Option<u64>,
    ) -> std::result::Result<StoreAcknowledgement, HostFailure>;
    /// Deduplicate by the complete identity. Acceptance never implies private CAS success.
    async fn compare_exchange(
        &self,
        record: &RecoveryRecord,
    ) -> std::result::Result<CasReceipt, HostFailure>;
}
pub struct StoredRecord {
    pub private_bytes: Zeroizing<Vec<u8>>,
    pub revision: u64,
}
pub struct StoreAcknowledgement {
    pub identity: JournalIdentity,
    pub record_sha256: String,
    pub revision: u64,
}
struct PersistedVersion {
    revision: u64,
    record_sha256: String,
}
#[derive(Clone, Copy)]
enum RecoveryKind {
    Single,
    ComposedCallee,
    PairCaller,
    PairCallee,
}
impl RecoveryKind {
    fn version(self) -> u32 {
        match self {
            Self::Single => 1,
            Self::ComposedCallee => 2,
            Self::PairCaller => 3,
            Self::PairCallee => 4,
        }
    }
}

mod composed_pair;
mod public_pair;
pub use public_pair::PublicPairStore;
mod outcome;
pub use composed_pair::ComposedPair;
#[cfg(feature = "localnet")]
pub(crate) use outcome::BLOCK_TIME_ERROR;
pub use outcome::{Absence, CheckpointEvidence, Inclusion, ObservationReport, OutcomeEvidence};

fn composed_subjects(
    bound: &BoundData,
    transaction: &SealedTransaction,
) -> Result<[(String, String); 2]> {
    let invalid = Error::InvalidTransaction;
    let Transaction::Standard(standard) = transaction else {
        return Err(invalid);
    };
    let intent = standard.intents.get(&CONTRACT_SEGMENT).ok_or(invalid)?;
    require(
        bound.event == ContractEvent::Call
            && bound.checkpoint.is_none()
            && intent.actions.len() == 2
            && standard
                .intents
                .iter()
                .all(|item| *item.0 == CONTRACT_SEGMENT || item.1.actions.is_empty()),
        invalid,
    )?;
    let mut actions = intent.actions.iter_deref();
    let (Some(ContractAction::Call(caller)), Some(ContractAction::Call(callee))) =
        (actions.next(), actions.next())
    else {
        return Err(invalid);
    };
    require(
        caller.address != callee.address
            && crate::assembly::composition_parents(&[caller, callee])
                .is_ok_and(|parents| parents == [None, Some(0)]),
        invalid,
    )?;
    standard.sequencing_check().map_err(|_| invalid)?;

    let caller_address = hex::encode(caller.address.0.0);
    let callee_address = hex::encode(callee.address.0.0);
    require(
        caller_address == bound.contract_address
            && bound.call_counts.len() == 2
            && bound.call_counts.get(&caller_address) == Some(&1)
            && bound.call_counts.get(&callee_address) == Some(&1)
            && bound.secondary_states.len() == 1
            && !bound.expected_state.is_empty()
            && bound.expected_state.len() <= MAX_STATE
            && bound
                .secondary_states
                .get(&callee_address)
                .is_some_and(|state| !state.is_empty() && state.len() <= MAX_STATE),
        invalid,
    )?;
    Ok([
        (
            caller_address,
            String::from_utf8(caller.entry_point.0.clone()).map_err(|_| invalid)?,
        ),
        (
            callee_address,
            String::from_utf8(callee.entry_point.0.clone()).map_err(|_| invalid)?,
        ),
    ])
}

pub struct SubmissionAttempt {
    record: RecoveryRecord,
    journal_address: String,
    last_persisted: Option<PersistedVersion>,
    observed: bool,
    #[cfg(feature = "localnet")]
    pub(crate) saved_inclusion: Option<crate::localnet::ObservedInclusion>,
    /// The intent landed without an acceptable receipt, so the same bytes can never land again.
    landed: bool,
}
impl SubmissionAttempt {
    pub fn new(
        bound: BoundTransaction,
        attempt_id: &str,
        runtime: &mut host::Runtime,
    ) -> Result<Self> {
        require(
            bound.data.call_counts.is_empty() && bound.data.secondary_states.is_empty(),
            Error::InvalidTransaction,
        )?;
        let journal_address = bound.contract_address().to_owned();
        if bound.event() == ContractEvent::Call {
            let transaction: SealedTransaction =
                tagged_deserialize(bound.bytes()).map_err(|_| Error::InvalidTransaction)?;
            let Transaction::Standard(signed) = transaction else {
                return Err(Error::InvalidTransaction);
            };
            let intent = signed
                .intents
                .get(&CONTRACT_SEGMENT)
                .ok_or(Error::InvalidTransaction)?;
            require(intent.actions.len() == 1, Error::InvalidTransaction)?;
            let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
                return Err(Error::InvalidTransaction);
            };
            let entrypoint =
                std::str::from_utf8(&call.entry_point.0).map_err(|_| Error::InvalidTransaction)?;
            require(
                runtime.has_target(&journal_address, entrypoint),
                Error::Identity,
            )?;
        }
        Self::bind(
            bound,
            attempt_id,
            runtime,
            RecoveryKind::Single,
            journal_address,
        )
    }

    /// Bind one callee journal to an already prepared caller-to-callee transaction.
    /// Full finality must match both predicted contract states before the journal CAS.
    pub fn new_composed_callee(
        bound: BoundTransaction,
        attempt_id: &str,
        runtime: &mut host::Runtime,
    ) -> Result<Self> {
        let transaction =
            tagged_deserialize(bound.bytes()).map_err(|_| Error::InvalidTransaction)?;
        let [_, (address, entrypoint)] = composed_subjects(&bound.data, &transaction)?;
        require(runtime.has_target(&address, &entrypoint), Error::Identity)?;
        require(runtime.has_staged_writes(), Error::State)?;
        Self::bind(
            bound,
            attempt_id,
            runtime,
            RecoveryKind::ComposedCallee,
            address,
        )
    }

    fn bind(
        bound: BoundTransaction,
        attempt_id: &str,
        runtime: &mut host::Runtime,
        kind: RecoveryKind,
        journal_address: String,
    ) -> Result<Self> {
        runtime
            .notify(host::Notice {
                abi_version: 1,
                event: "bind".into(),
                attempt_id: attempt_id.into(),
                transaction_id: bound.transaction_id().into(),
            })
            .map_err(|_| Error::Identity)?;
        let journal = Private::new(runtime.private_journal().map_err(|_| Error::State)?);
        require(
            journal["contractAddress"].as_str() == Some(journal_address.as_str()),
            Error::Identity,
        )?;
        let identity: JournalIdentity = JournalIdentity {
            attempt_id: attempt_id.into(),
            transaction_id: bound.transaction_id().into(),
            base_revision: journal["baseRevision"]
                .as_str()
                .ok_or(Error::Identity)?
                .into(),
            journal_digest: journal["journalDigest"]
                .as_str()
                .ok_or(Error::Identity)?
                .into(),
        };
        journal_valid(&journal, &identity)?;
        let mut journal_bytes = private_json_bytes(&*journal).map_err(|_| Error::Persistence)?;
        let record = RecoveryRecord {
            version: kind.version(),
            pair_digest: None,
            bound: bound.data,
            identity,
            journal: std::mem::take(&mut *journal_bytes),
            phase: DurablePhase::Prepared,
            cas: None,
            partial_receipt: None,
        };
        let attempt = Self {
            record,
            journal_address,
            last_persisted: None,
            observed: false,
            #[cfg(feature = "localnet")]
            saved_inclusion: None,
            landed: false,
        };
        attempt.model()?;
        Ok(attempt)
    }
    pub async fn recover(store: &impl JournalStore, attempt_id: &str) -> Result<Self> {
        Self::recover_kind(store, attempt_id, RecoveryKind::Single).await
    }

    /// Restore a composed callee attempt pinned to its trusted immutable digest.
    pub async fn recover_composed_callee(
        store: &impl JournalStore,
        attempt_id: &str,
        expected_immutable_digest: &str,
    ) -> Result<Self> {
        require(canonical_hash(expected_immutable_digest), Error::Identity)?;
        let attempt = Self::recover_kind(store, attempt_id, RecoveryKind::ComposedCallee).await?;
        require(
            attempt.record.immutable_digest()? == expected_immutable_digest,
            Error::Identity,
        )?;
        Ok(attempt)
    }

    async fn recover_kind(
        store: &impl JournalStore,
        attempt_id: &str,
        kind: RecoveryKind,
    ) -> Result<Self> {
        require(canonical_hash(attempt_id), Error::Identity)?;
        let loaded = match store.load(attempt_id).await {
            Ok(loaded) => loaded,
            Err(HostFailure) if store.is_absent(attempt_id).await => return Err(Error::NoRecord),
            Err(HostFailure) => return Err(Error::Persistence),
        };
        require(loaded.revision > 0, Error::Persistence)?;
        let attempt = Self::decode_record(&loaded.private_bytes, loaded.revision, kind)?;
        require(
            attempt.record.identity.attempt_id == attempt_id,
            Error::Identity,
        )?;
        Ok(attempt)
    }
    fn decode_record(bytes: &[u8], revision: u64, kind: RecoveryKind) -> Result<Self> {
        require(bytes.len() <= 32 * 1024 * 1024, Error::Persistence)?;
        let record: RecoveryRecord =
            serde_json::from_slice(bytes).map_err(|_| Error::Persistence)?;
        record.bound.policy.validate()?;
        require(
            record.version == kind.version()
                && record.bound.transaction.len() <= MAX_TRANSACTION
                && record.bound.expected_state.len() <= MAX_STATE
                && (matches!(kind, RecoveryKind::PairCaller | RecoveryKind::PairCallee)
                    == record.pair_digest.is_some())
                && (!matches!(kind, RecoveryKind::Single)
                    || (record.bound.call_counts.is_empty()
                        && record.bound.secondary_states.is_empty()))
                && record.journal.len() <= host::MAX_PRIVATE_BYTES,
            Error::Persistence,
        )?;
        let transaction: SealedTransaction =
            tagged_deserialize(record.bound.transaction.as_slice())
                .map_err(|_| Error::Persistence)?;
        require(
            encode(&transaction)? == record.bound.transaction
                && hex::encode(transaction.transaction_hash().0.0)
                    == record.identity.transaction_id
                && record.bound.transaction_id == record.identity.transaction_id,
            Error::Identity,
        )?;
        let journal: Private<serde_json::Value> =
            serde_json::from_slice(&record.journal).map_err(|_| Error::Identity)?;
        require(
            journal["attemptId"].as_str() == Some(&record.identity.attempt_id)
                && journal["transactionId"].as_str() == Some(&record.identity.transaction_id)
                && journal["baseRevision"].as_str() == Some(&record.identity.base_revision)
                && journal["journalDigest"].as_str() == Some(&record.identity.journal_digest),
            Error::Identity,
        )?;
        journal_valid(&journal, &record.identity)?;
        let Transaction::Standard(stx) = &transaction else {
            return Err(Error::Identity);
        };
        let contract = stx.intents.get(&CONTRACT_SEGMENT).ok_or(Error::Identity)?;
        require(
            stx.network_id == record.bound.policy.network_id
                && hex::encode(
                    contract
                        .erase_proofs()
                        .erase_signatures()
                        .intent_hash(CONTRACT_SEGMENT)
                        .0
                        .0,
                ) == record.bound.intent_id,
            Error::Identity,
        )?;
        let journal_address = match kind {
            RecoveryKind::Single => {
                require(contract.actions.len() == 1, Error::Identity)?;
                let (address, event) = match contract.actions.iter_deref().next() {
                    Some(ContractAction::Deploy(deployment)) => {
                        (deployment.address(), ContractEvent::Deploy)
                    }
                    Some(ContractAction::Maintain(update)) => {
                        (update.address, ContractEvent::Maintain)
                    }
                    Some(ContractAction::Call(call)) => {
                        require(
                            journal["entrypoint"].as_str().map(str::as_bytes)
                                == Some(call.entry_point.0.as_slice()),
                            Error::Identity,
                        )?;
                        (call.address, ContractEvent::Call)
                    }
                    None => return Err(Error::Identity),
                };
                require(
                    record.bound.event == event
                        && record.bound.contract_address == hex::encode(address.0.0),
                    Error::Identity,
                )?;
                hex::encode(address.0.0)
            }
            RecoveryKind::ComposedCallee | RecoveryKind::PairCaller | RecoveryKind::PairCallee => {
                let [caller, callee] =
                    composed_subjects(&record.bound, &transaction).map_err(|_| Error::Identity)?;
                let (address, entrypoint) = if matches!(kind, RecoveryKind::PairCaller) {
                    caller
                } else {
                    callee
                };
                require(
                    journal["entrypoint"].as_str() == Some(&entrypoint)
                        && journal["writes"]
                            .as_object()
                            .is_some_and(|writes| !writes.is_empty()),
                    Error::Identity,
                )?;
                address
            }
        };
        require(
            journal["contractAddress"].as_str() == Some(&journal_address),
            Error::Identity,
        )?;
        if let Some(prefix) = &record.bound.checkpoint {
            let (address, entrypoint, segments) =
                checkpoint_call(&transaction).ok_or(Error::Identity)?;
            require(
                record.bound.event == ContractEvent::Call
                    && record.bound.contract_address == address
                    && prefix.entrypoint == entrypoint
                    && prefix.segments == segments
                    && prefix.state.len() <= MAX_STATE,
                Error::Identity,
            )?;
        }
        let attempt = Self {
            record,
            journal_address,
            last_persisted: Some(PersistedVersion {
                revision,
                record_sha256: hash(bytes),
            }),
            observed: false,
            #[cfg(feature = "localnet")]
            saved_inclusion: None,
            landed: false,
        };
        attempt.model()?;
        match (attempt.record.phase, &attempt.record.partial_receipt) {
            (DurablePhase::PartiallyAccepted, Some(receipt)) => {
                require(attempt.record.cas.is_none(), Error::Persistence)?;
                attempt.transaction().check_partial_receipt(receipt)?;
            }
            (DurablePhase::PartiallyAccepted, None) | (_, Some(_)) => {
                return Err(Error::Persistence);
            }
            _ => {}
        }
        Ok(attempt)
    }
    pub fn record(&self) -> &RecoveryRecord {
        &self.record
    }
    pub fn transaction(&self) -> BoundTransaction {
        BoundTransaction {
            finalized_hash: None,
            data: self.record.bound.clone(),
        }
    }
    /// Record in this handle that the intent is spent. The journal keeps its Submitted or Uncertain
    /// phase, because a later restart must observe the chain again before it reports an outcome.
    fn mark_landed(&mut self, outcome: Error) -> Error {
        self.landed = true;
        outcome
    }
    /// Keep what this handle observed after it reloads the same attempt.
    pub(crate) fn keep_landed(&mut self, previous: &Self) {
        self.landed |= previous.landed;
    }
    pub(crate) fn never_persisted(&self) -> bool {
        self.record.phase == DurablePhase::Prepared && self.last_persisted.is_none()
    }
    /// Whether the journal acknowledged exactly the record that this attempt holds now.
    pub(crate) fn is_acknowledged(&self) -> bool {
        let Ok(bytes) = self.record.private_bytes() else {
            return false;
        };
        self.last_persisted
            .as_ref()
            .is_some_and(|saved| saved.record_sha256 == hash(&bytes))
    }
    pub fn phase(&self) -> Result<Phase> {
        Ok(self.model()?.phase())
    }
    fn model(&self) -> Result<Lifecycle> {
        let identity = &self.record.identity;
        let mut model = Lifecycle::new(identity.attempt_id.clone(), identity.base_revision.clone())
            .map_err(|_| Error::Identity)?;
        model
            .apply(Event::ExecutionSucceeded)
            .map_err(|_| Error::State)?;
        model
            .apply(Event::Bind {
                transaction_id: identity.transaction_id.clone(),
            })
            .map_err(|_| Error::Identity)?;
        let ids = || (identity.transaction_id.clone(), identity.attempt_id.clone());
        if self.record.phase != DurablePhase::Prepared
            && self.record.phase != DurablePhase::Cancelled
        {
            let (transaction_id, attempt_id) = ids();
            model
                .apply(Event::Persisted {
                    transaction_id,
                    attempt_id,
                })
                .map_err(|_| Error::State)?;
        }
        if matches!(
            self.record.phase,
            DurablePhase::Submitted
                | DurablePhase::Uncertain
                | DurablePhase::Accepted
                | DurablePhase::PartiallyAccepted
                | DurablePhase::Rejected
                | DurablePhase::Committed
                | DurablePhase::Conflicted
        ) {
            let (transaction_id, attempt_id) = ids();
            model
                .apply(Event::Submitted {
                    transaction_id,
                    attempt_id,
                })
                .map_err(|_| Error::State)?;
        }
        if self.record.phase == DurablePhase::Uncertain {
            let (transaction_id, attempt_id) = ids();
            model
                .apply(Event::Uncertain {
                    transaction_id,
                    attempt_id,
                })
                .map_err(|_| Error::State)?;
        }
        if matches!(
            self.record.phase,
            DurablePhase::Accepted | DurablePhase::Committed | DurablePhase::Conflicted
        ) {
            let (transaction_id, attempt_id) = ids();
            model
                .apply(Event::Accepted {
                    transaction_id,
                    attempt_id,
                })
                .map_err(|_| Error::State)?;
        }
        if self.record.phase == DurablePhase::Rejected {
            let (transaction_id, attempt_id) = ids();
            model
                .apply(Event::Rejected {
                    transaction_id,
                    attempt_id,
                })
                .map_err(|_| Error::State)?;
        }
        if self.record.phase == DurablePhase::PartiallyAccepted {
            let (transaction_id, attempt_id) = ids();
            model
                .apply(Event::PartiallyAccepted {
                    transaction_id,
                    attempt_id,
                })
                .map_err(|_| Error::State)?;
        }
        if self.record.phase == DurablePhase::Cancelled {
            model.apply(Event::Cancel).map_err(|_| Error::State)?;
        }
        if matches!(
            self.record.phase,
            DurablePhase::Committed | DurablePhase::Conflicted
        ) {
            let cas = self.record.cas.as_ref().ok_or(Error::State)?;
            require(cas.identity == *identity, Error::Identity)?;
            require(
                cas.committed == (self.record.phase == DurablePhase::Committed),
                Error::Identity,
            )?;
            let (transaction_id, attempt_id) = ids();
            let event = if cas.committed {
                Event::CasCommitted {
                    transaction_id,
                    attempt_id,
                    base_revision: identity.base_revision.clone(),
                    revision: cas.revision.clone(),
                }
            } else {
                Event::CasConflict {
                    transaction_id,
                    attempt_id,
                    base_revision: identity.base_revision.clone(),
                    revision: cas.revision.clone(),
                }
            };
            model.apply(event).map_err(|_| Error::State)?;
        }
        Ok(model)
    }
    fn notify(&self, runtime: &mut host::Runtime, event: &str) -> Result<bool> {
        runtime
            .notify(host::Notice {
                abi_version: 1,
                event: event.into(),
                attempt_id: self.record.identity.attempt_id.clone(),
                transaction_id: self.record.identity.transaction_id.clone(),
            })
            .map_err(|_| Error::State)
    }
    async fn persist(&mut self, store: &impl JournalStore) -> Result<()> {
        let digest = hash(&self.record.private_bytes()?);
        let previous = self.last_persisted.as_ref();
        let ack = store
            .persist(&self.record, previous.map(|old| old.revision))
            .await
            .map_err(|_| Error::Persistence)?;
        let valid_revision = match previous {
            None => ack.revision > 0,
            Some(old) if old.record_sha256 == digest => ack.revision == old.revision,
            Some(old) => old.revision.checked_add(1) == Some(ack.revision),
        };
        require(
            ack.identity == self.record.identity && ack.record_sha256 == digest && valid_revision,
            Error::Identity,
        )?;
        self.last_persisted = Some(PersistedVersion {
            revision: ack.revision,
            record_sha256: digest,
        });
        Ok(())
    }
    /// Before retry, restore a host runtime with the same prepared reads/writes and replay
    /// notifications. A changed journal is rejected even when attempt/transaction IDs match.
    pub fn restore_runtime(&self, runtime: &mut host::Runtime) -> Result<()> {
        let journal: Private<serde_json::Value> =
            serde_json::from_slice(&self.record.journal).map_err(|_| Error::Identity)?;
        require(
            journal["entrypoint"]
                .as_str()
                .is_some_and(|entrypoint| runtime.has_target(&self.journal_address, entrypoint)),
            Error::Identity,
        )?;
        self.notify(runtime, "bind")?;
        require(
            *Private::new(runtime.private_journal().map_err(|_| Error::State)?) == *journal,
            Error::Identity,
        )?;
        if self.record.phase != DurablePhase::Prepared
            && self.record.phase != DurablePhase::Cancelled
        {
            self.notify(runtime, "persisted")?;
        }
        if matches!(
            self.record.phase,
            DurablePhase::Submitted
                | DurablePhase::Uncertain
                | DurablePhase::Accepted
                | DurablePhase::PartiallyAccepted
                | DurablePhase::Committed
                | DurablePhase::Conflicted
                | DurablePhase::Rejected
        ) {
            self.notify(runtime, "submitted")?;
        }
        if self.record.phase == DurablePhase::Uncertain {
            self.notify(runtime, "uncertain")?;
        }
        if matches!(
            self.record.phase,
            DurablePhase::Accepted | DurablePhase::Committed | DurablePhase::Conflicted
        ) {
            self.notify(runtime, "accepted")?;
        }
        if self.record.phase == DurablePhase::Rejected {
            self.notify(runtime, "rejected")?;
        }
        if self.record.phase == DurablePhase::PartiallyAccepted {
            self.notify(runtime, "partially_accepted")?;
        }
        if self.record.phase == DurablePhase::Cancelled {
            runtime.cancel().map_err(|_| Error::State)?;
        }
        Ok(())
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn check_observed_inclusion(
        &self,
        receipt: &crate::localnet::ObservedInclusion,
    ) -> Result<()> {
        self.transaction().check_receipt(receipt)?;
        require(
            self.saved_inclusion
                .as_ref()
                .is_some_and(|saved| saved.matches(receipt)),
            Error::Receipt,
        )
    }

    #[cfg(feature = "localnet")]
    pub fn committed_contract_state(
        &self,
        target: &crate::proof::WitnessContractTarget,
        receipt: &crate::localnet::ObservedInclusion,
    ) -> Result<crate::proof::CurrentStateContext> {
        self.check_observed_inclusion(receipt)?;
        let cas = self.record().cas_receipt().ok_or(Error::State)?;
        require(
            self.phase()? == Phase::Committed
                && cas.committed
                && &cas.identity == self.record().identity(),
            Error::State,
        )?;
        let binding = target.recovery_binding(self).map_err(|_| Error::Receipt)?;
        let mut context = binding
            .admit_committed_state_on_chain(
                &receipt.contract_state,
                self.transaction().expected_state(),
                &receipt.finalized_hash,
                self.transaction().event() == ContractEvent::Deploy,
                &receipt.chain,
            )
            .map_err(|_| Error::Receipt)?;
        context.inclusion = Some(receipt.clone());
        Ok(context)
    }

    pub async fn submit_once(
        &mut self,
        runtime: &mut host::Runtime,
        chain: &impl ChainAdapter,
        store: &impl JournalStore,
    ) -> Result<Submission> {
        self.check_runtime_identity(runtime)?;
        require(
            matches!(
                self.phase()?,
                Phase::Prepared | Phase::Submitted | Phase::Uncertain
            ) && !self.landed,
            Error::State,
        )?;
        // A Submitted or Uncertain record can follow a broadcast, also one before a crash.
        let first_broadcast = matches!(self.phase()?, Phase::Prepared);
        let snapshot = chain.snapshot().await.map_err(|_| Error::Network)?;
        snapshot.validate(&self.record.bound.policy)?;
        if self.record.phase == DurablePhase::Prepared {
            self.record.phase = DurablePhase::Persisted;
        }
        self.persist(store).await?;
        self.notify(runtime, "persisted")?;
        self.record.phase = DurablePhase::Submitted;
        // A crash after this durable write is an unknown broadcast outcome. Recovery only
        // retransmits these exact bytes, never reconstructs a new funded transaction.
        self.persist(store).await?;
        self.notify(runtime, "submitted")?;
        let outcome = chain
            .submit(&self.transaction())
            .await
            .unwrap_or(Submission::Uncertain);
        // Refusing these bytes again says nothing about an earlier broadcast of them. Only a
        // correlated `Observation::Rejected` can end the attempt then.
        let outcome = match outcome {
            Submission::Rejected if !first_broadcast => Submission::Uncertain,
            outcome => outcome,
        };
        match outcome {
            Submission::Broadcast => {}
            Submission::Rejected => {
                self.record.phase = DurablePhase::Rejected;
                self.notify(runtime, "rejected")?;
            }
            Submission::Uncertain => {
                self.record.phase = DurablePhase::Uncertain;
                self.notify(runtime, "uncertain")?;
            }
        }
        self.persist(store).await?;
        Ok(outcome)
    }
    pub async fn observe_once(
        &mut self,
        runtime: &mut host::Runtime,
        chain: &impl ChainAdapter,
        store: &impl JournalStore,
    ) -> Result<Option<ObservedReceipt>> {
        self.check_runtime_identity(runtime)?;
        if let Some(receipt) = self.record.partial_receipt.clone() {
            // Retry the durable acknowledgement after an interrupted observation.
            self.persist(store).await?;
            self.notify(runtime, "partially_accepted")?;
            return Ok(Some(ObservedReceipt::Partial(receipt)));
        }
        let phase = self.phase()?;
        require(
            matches!(
                phase,
                Phase::Submitted
                    | Phase::Uncertain
                    | Phase::AwaitingCas
                    | Phase::Committed
                    | Phase::Conflicted
            ),
            Error::State,
        )?;
        match chain
            .observe(&self.transaction())
            .await
            .map_err(|_| Error::Uncertain)?
        {
            Observation::Pending => Ok(None),
            Observation::Merged => Err(self.mark_landed(Error::IncludedElsewhere)),
            Observation::Superseded => Err(self.mark_landed(Error::StateSuperseded)),
            Observation::FailedInPart => Err(self.mark_landed(Error::FailedInPart)),
            Observation::ReportedExpired => {
                require(
                    matches!(phase, Phase::Submitted | Phase::Uncertain),
                    Error::Receipt,
                )?;
                Err(Error::ReportedExpired)
            }
            Observation::Rejected => {
                require(
                    matches!(phase, Phase::Submitted | Phase::Uncertain),
                    Error::Receipt,
                )?;
                self.record.phase = DurablePhase::Rejected;
                self.notify(runtime, "rejected")?;
                self.persist(store).await?;
                Err(Error::Rejected)
            }
            Observation::Finalized(receipt) => {
                self.transaction().check_receipt(&receipt)?;
                self.observed = true;
                #[cfg(feature = "localnet")]
                {
                    self.saved_inclusion = None;
                }
                if !matches!(phase, Phase::Committed | Phase::Conflicted) {
                    self.record.phase = DurablePhase::Accepted;
                    self.notify(runtime, "accepted")?;
                    self.persist(store).await?;
                }
                Ok(Some(ObservedReceipt::Full(receipt)))
            }
            Observation::Partial(receipt) => {
                require(
                    matches!(phase, Phase::Submitted | Phase::Uncertain),
                    Error::Receipt,
                )?;
                self.transaction().check_partial_receipt(&receipt)?;
                self.record.phase = DurablePhase::PartiallyAccepted;
                self.record.partial_receipt = Some(receipt.clone());
                self.persist(store).await?;
                self.notify(runtime, "partially_accepted")?;
                Ok(Some(ObservedReceipt::Partial(receipt)))
            }
        }
    }
    pub async fn commit_private(
        &mut self,
        runtime: &mut host::Runtime,
        store: &impl JournalStore,
        request_id: u64,
    ) -> Result<CasReceipt> {
        require(
            matches!(
                self.phase()?,
                Phase::AwaitingCas | Phase::Committed | Phase::Conflicted
            ),
            Error::State,
        )?;
        self.check_runtime_identity(runtime)?;
        require(self.observed, Error::Receipt)?;
        if matches!(self.phase()?, Phase::Committed | Phase::Conflicted) {
            let receipt = self.record.cas.as_ref().ok_or(Error::State)?.clone();
            self.persist(store).await?;
            if !runtime.matches_cas(receipt.committed, &receipt.revision) {
                self.preflight_runtime_cas(runtime, request_id)?;
                self.runtime_cas(runtime, &receipt, request_id)?;
            }
            return Ok(receipt);
        }
        self.preflight_runtime_cas(runtime, request_id)?;
        // Check the current durable revision before an external private-state mutation.
        self.persist(store).await?;
        let receipt = store
            .compare_exchange(&self.record)
            .await
            .map_err(|_| Error::Persistence)?;
        require(receipt.identity == self.record.identity, Error::Identity)?;
        let mut model = self.model()?;
        let id = &receipt.identity;
        let event = if receipt.committed {
            Event::CasCommitted {
                transaction_id: id.transaction_id.clone(),
                attempt_id: id.attempt_id.clone(),
                base_revision: id.base_revision.clone(),
                revision: receipt.revision.clone(),
            }
        } else {
            Event::CasConflict {
                transaction_id: id.transaction_id.clone(),
                attempt_id: id.attempt_id.clone(),
                base_revision: id.base_revision.clone(),
                revision: receipt.revision.clone(),
            }
        };
        model.apply(event).map_err(|_| Error::Identity)?;
        self.record.phase = if receipt.committed {
            DurablePhase::Committed
        } else {
            DurablePhase::Conflicted
        };
        self.record.cas = Some(receipt.clone());
        // The store's CAS atomically retains its idempotency receipt with private writes.
        // Retain that validated receipt durably before the fallible runtime acknowledgement.
        self.persist(store).await?;
        self.runtime_cas(runtime, &receipt, request_id)?;
        Ok(receipt)
    }
    fn check_runtime_identity(&self, runtime: &host::Runtime) -> Result<()> {
        let id = &self.record.identity;
        require(
            runtime.matches_journal(
                &id.attempt_id,
                &id.transaction_id,
                &id.base_revision,
                &self.journal_address,
                &id.journal_digest,
            ),
            Error::Identity,
        )
    }
    fn preflight_runtime_cas(&self, runtime: &mut host::Runtime, request_id: u64) -> Result<()> {
        self.check_runtime_identity(runtime)?;
        require(
            runtime.public_status()["phase"] == "awaiting_cas",
            Error::State,
        )?;
        let current = Private::new(runtime.private_journal().map_err(|_| Error::State)?);
        let recorded: Private<serde_json::Value> =
            serde_json::from_slice(&self.record.journal).map_err(|_| Error::Identity)?;
        require(*current == *recorded, Error::Identity)?;
        runtime.begin_cas(request_id).map_err(|_| Error::State)?;
        let metadata = runtime.cas_metadata().ok_or(Error::State)?;
        require(
            metadata["id"].as_u64() == Some(request_id)
                && metadata["operation"] == host::CAS
                && metadata["schema"] == host::CAS_SCHEMA
                && metadata["capability"].as_str().is_some(),
            Error::Identity,
        )
    }
    fn runtime_cas(
        &self,
        runtime: &mut host::Runtime,
        receipt: &CasReceipt,
        request_id: u64,
    ) -> Result<()> {
        let id = &receipt.identity;
        runtime.begin_cas(request_id).map_err(|_| Error::State)?;
        let metadata = runtime.cas_metadata().ok_or(Error::State)?;
        require(metadata["id"].as_u64() == Some(request_id), Error::Identity)?;
        runtime.finish_cas(request_id, Some(host::CAS), metadata["capability"].as_str(), Some(host::CAS_SCHEMA), serde_json::json!({"attemptId":id.attempt_id,"transactionId":id.transaction_id,"baseRevision":id.base_revision,"journalDigest":id.journal_digest,"revision":receipt.revision,"outcome":if receipt.committed {"committed"} else {"conflict"}})).map_err(|_| Error::Identity)
    }
    pub async fn cancel(
        &mut self,
        runtime: &mut host::Runtime,
        store: &impl JournalStore,
    ) -> Result<()> {
        self.check_runtime_identity(runtime)?;
        self.model()?
            .apply(Event::Cancel)
            .map_err(|_| Error::CancellationAfterBroadcast)?;
        runtime.cancel().map_err(|_| Error::State)?;
        self.record.phase = DurablePhase::Cancelled;
        self.persist(store).await
    }
    pub async fn deadline(
        &mut self,
        runtime: &mut host::Runtime,
        store: &impl JournalStore,
    ) -> Result<()> {
        self.check_runtime_identity(runtime)?;
        match self.phase()? {
            Phase::Prepared => {
                self.cancel(runtime, store).await?;
            }
            Phase::Submitted | Phase::Uncertain => {
                self.record.phase = DurablePhase::Uncertain;
                self.notify(runtime, "uncertain")?;
                self.persist(store).await?;
            }
            _ => {}
        }
        Err(Error::Deadline)
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::refusal::refused;
    use base_crypto::{hash::HashOutput, time::Timestamp};
    use futures::executor::block_on;
    use ledger::structure::ContractDeploy;
    use onchain_runtime::state::ContractState;
    use rand::{Rng, SeedableRng, rngs::StdRng};
    use std::{
        cell::{Cell, RefCell},
        collections::BTreeMap,
    };
    use storage::arena::Sp;

    #[cfg(all(feature = "localnet", unix))]
    include!("client/competing_attempts.rs");

    #[cfg(all(feature = "localnet", unix))]
    mod journal_copy;

    mod recorded_composition;

    #[cfg(all(feature = "localnet", unix))]
    mod project_session;

    #[cfg(feature = "localnet")]
    include!("client/shielded_offers.rs");

    mod composed_callee {
        include!("client/composed_callee.rs");
    }

    mod host_journal {
        include!("client/host_journal.rs");
    }

    fn policy() -> NetworkPolicy {
        NetworkPolicy {
            network_id: "undeployed".into(),
            genesis: "1".repeat(64),
            spec_version: 3_000_000,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
            max_dust: 10u128.pow(18),
        }
    }
    fn chain_identity() -> ChainIdentity {
        let p = policy();
        ChainIdentity {
            network_id: p.network_id,
            genesis: p.genesis,
            spec_version: p.spec_version,
            transaction_version: p.transaction_version,
            profile: p.profile,
        }
    }
    // A real native deployment encoding supports lifecycle tests. Acceptance here is a
    // controlled host report, supplemented by the opt-in real-node integration test.
    fn bound() -> BoundTransaction {
        bound_deployment(ContractDeploy {
            initial_state: ContractState::<Db>::default(),
            nonce: HashOutput([3; 32]),
        })
    }
    fn bound_deployment(deploy: ContractDeploy<Db>) -> BoundTransaction {
        let mut rng = StdRng::from_seed([7; 32]);
        let address = hex::encode(deploy.address().0.0);
        let contract: ProvedNativeIntent = Intent {
            actions: vec![ContractAction::Deploy(Sp::new(deploy))].into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: None,
            binding_commitment: rng.r#gen(),
            ttl: Timestamp::from_secs(2_000_000_000),
        };
        let sealed = crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, contract).seal(rng);
        let Transaction::Standard(stx) = &sealed else {
            unreachable!()
        };
        let intent_id = hex::encode(
            stx.intents
                .get(&CONTRACT_SEGMENT)
                .unwrap()
                .erase_proofs()
                .erase_signatures()
                .intent_hash(CONTRACT_SEGMENT)
                .0
                .0,
        );
        BoundTransaction {
            finalized_hash: None,
            data: BoundData {
                policy: policy(),
                transaction_id: hex::encode(sealed.transaction_hash().0.0),
                transaction: encode(&sealed).unwrap(),
                intent_id,
                contract_address: address,
                event: ContractEvent::Deploy,
                expected_state: vec![1, 2, 3],
                checkpoint: None,
                call_counts: BTreeMap::new(),
                secondary_states: BTreeMap::new(),
                after_height: 20,
            },
        }
    }
    fn runtime(attempt: char, address: &str, value: &str) -> host::Runtime {
        runtime_at(attempt, address, value, "r0")
    }
    fn runtime_at(attempt: char, address: &str, value: &str, base: &str) -> host::Runtime {
        runtime_for_entrypoint(attempt, address, "claim", value, base)
    }
    fn runtime_for_entrypoint(
        attempt: char,
        address: &str,
        entrypoint: &str,
        value: &str,
        base: &str,
    ) -> host::Runtime {
        let context = serde_json::from_value(serde_json::json!({"protocolVersion":1,"namespace":"test","baseRevision":base,"attemptId":attempt.to_string().repeat(64),"capabilities":[{"id":"store","namespace":"test","keyPrefix":"claims/","operations":[host::STAGE,host::CAS]}],"operations":[],"providers":[],"commitCapability":"store"})).unwrap();
        let mut runtime =
            host::Runtime::new(context, &BTreeMap::new(), address.into(), entrypoint.into())
                .unwrap();
        runtime
            .stage(host::Stage {
                abi_version: 1,
                operation: host::STAGE.into(),
                capability: "store".into(),
                key: "claims/used".into(),
                ty: "Native".into(),
                value: serde_json::json!(value),
            })
            .unwrap();
        runtime.execution_finished(true).unwrap();
        runtime
    }
    /// A valid sealed transaction that shares no intent with any fixture call.
    pub(crate) fn unrelated_transaction() -> SealedTransaction {
        let mut rng = StdRng::from_seed([8; 32]);
        let deploy = ContractDeploy {
            initial_state: ContractState::<Db>::default(),
            nonce: HashOutput([4; 32]),
        };
        let other: ProvedNativeIntent = Intent {
            actions: vec![ContractAction::Deploy(Sp::new(deploy))].into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: None,
            binding_commitment: rng.r#gen(),
            ttl: Timestamp::from_secs(2_000_000_000),
        };
        crate::funding::one_intent("undeployed", 3, other).seal(rng)
    }
    /// The bound transaction merged with an unrelated deployment by another party.
    pub(crate) fn merged_copy(transaction: &BoundTransaction) -> Vec<u8> {
        let own: SealedTransaction = tagged_deserialize(transaction.bytes()).unwrap();
        encode(&own.merge(&unrelated_transaction()).unwrap()).unwrap()
    }
    pub(crate) fn prepared_driver_fixture() -> (SubmissionAttempt, host::Runtime) {
        prepared_driver_fixture_for(bound())
    }
    pub(crate) fn prepared_call_driver_fixture() -> (SubmissionAttempt, host::Runtime) {
        prepared_driver_fixture_for(synthetic_public_call_reference().bound_view())
    }
    pub(crate) fn prepared_native_state_driver_fixture() -> (SubmissionAttempt, host::Runtime) {
        let mut transaction = bound();
        transaction.data.expected_state = encode(&ContractState::<Db>::default()).unwrap();
        prepared_driver_fixture_for(transaction)
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn prepared_deployment_fixture(
        deployment: ContractDeploy<Db>,
    ) -> (SubmissionAttempt, host::Runtime) {
        let bytes = encode(&deployment.initial_state).unwrap();
        let mut transaction = bound_deployment(deployment);
        transaction.data.expected_state = bytes;
        prepared_driver_fixture_for(transaction)
    }
    fn prepared_driver_fixture_for(bound: BoundTransaction) -> (SubmissionAttempt, host::Runtime) {
        let mut runtime = runtime('a', bound.contract_address(), "11");
        let attempt = SubmissionAttempt::new(bound, &"a".repeat(64), &mut runtime).unwrap();
        (attempt, runtime)
    }
    pub(crate) fn committed_driver_fixture()
    -> (SubmissionAttempt, host::Runtime, Vec<u8>, FinalizedReceipt) {
        let mut bound = bound();
        bound.data.expected_state = encode(&ContractState::<Db>::default()).unwrap();
        let mut runtime = runtime('a', bound.contract_address(), "11");
        let mut attempt = SubmissionAttempt::new(bound, &"a".repeat(64), &mut runtime).unwrap();
        let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
        let finalized = receipt(&attempt.transaction());
        let chain = FakeChain::new();
        let store = MemoryStore::default();
        block_on(async {
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            attempt
                .observe_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            assert!(
                attempt
                    .commit_private(&mut runtime, &store, 1)
                    .await
                    .unwrap()
                    .committed
            );
        });
        (attempt, runtime, context, finalized)
    }
    struct FakeChain {
        state: LedgerState<Db>,
        identity: RefCell<ChainIdentity>,
        submission: Cell<Submission>,
        sent: RefCell<Vec<Vec<u8>>>,
        partial: RefCell<Option<PartialReceipt>>,
        unaccepted: Cell<Option<fn() -> Observation>>,
        block: BlockContext,
    }
    impl FakeChain {
        fn new() -> Self {
            Self {
                state: LedgerState::new("undeployed"),
                identity: RefCell::new(chain_identity()),
                submission: Cell::new(Submission::Uncertain),
                sent: RefCell::new(Vec::new()),
                partial: RefCell::new(None),
                unaccepted: Cell::new(None),
                block: BlockContext::default(),
            }
        }
    }
    fn receipt(tx: &BoundTransaction) -> FinalizedReceipt {
        FinalizedReceipt {
            chain: chain_identity(),
            block_hash: "2".repeat(64),
            height: 21,
            finalized_hash: "3".repeat(64),
            finalized_height: 22,
            extrinsic_hash: "4".repeat(64),
            extrinsic_index: 2,
            transaction_id: tx.transaction_id().into(),
            intent_id: tx.intent_id().into(),
            contract_address: tx.contract_address().into(),
            event: tx.event(),
            contract_state: tx.expected_state().to_vec(),
            secondary_states: tx.secondary_states().clone(),
        }
    }
    fn synthetic_public_call_transaction() -> Vec<u8> {
        synthetic_call_to(Default::default(), 8)
    }
    fn synthetic_call_to(address: ContractAddress, seed: u8) -> Vec<u8> {
        use ledger::structure::{ContractCall, ProofVersioned};
        use onchain_runtime::{state::EntryPointBuf, transcript::Transcript};
        use transient_crypto::{curve::Fr, proofs::Proof};

        let mut rng = StdRng::from_seed([seed; 32]);
        let transcript = || {
            Sp::new(Transcript {
                gas: Default::default(),
                effects: Default::default(),
                program: vec![Op::Ckpt].into(),
                version: None,
            })
        };
        let call = ContractCall {
            address,
            entry_point: EntryPointBuf(b"claim".to_vec()),
            guaranteed_transcript: Some(transcript()),
            fallible_transcript: Some(transcript()),
            communication_commitment: Fr::from(0u64),
            proof: ProofVersioned::V4(Proof::from_bytes(Vec::new())),
        };
        let intent = Intent {
            actions: vec![ContractAction::Call(Sp::new(call))].into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: None,
            binding_commitment: rng.r#gen(),
            ttl: Timestamp::from_secs(2_000_000_000),
        };
        let sealed = crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, intent).seal(rng);
        encode(&sealed).unwrap()
    }
    pub(crate) fn synthetic_public_call_reference() -> PublicTransactionReference {
        let transaction = synthetic_public_call_transaction();
        PublicTransactionReference::from_bytes(policy(), &transaction, 20, &[1, 2, 3]).unwrap()
    }
    pub(crate) async fn guarded_restart(
        tx: BoundTransaction,
        attempt_id: &str,
        mut runtime: host::Runtime,
        journal: &serde_json::Value,
    ) {
        use crate::native_client::restore_test_runtime;

        let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
        let chain = FakeChain::new();
        let store = MemoryStore::default();
        let mut attempt = SubmissionAttempt::new(tx, attempt_id, &mut runtime).unwrap();
        assert_eq!(runtime.private_journal().unwrap(), *journal);
        assert_eq!(
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap(),
            Submission::Uncertain
        );
        drop((attempt, runtime));

        let mut recovered = SubmissionAttempt::recover(&store, attempt_id)
            .await
            .unwrap();
        // An exact parent key alone does not cover the nested write.
        let mut exact_only: serde_json::Value = serde_json::from_slice(&context).unwrap();
        for grant in exact_only["context"]["capabilities"]
            .as_array_mut()
            .unwrap()
        {
            if grant["id"] == "private" {
                grant["keyPrefix"] = serde_json::json!("guarded");
            }
        }
        assert!(matches!(
            restore_test_runtime(&serde_json::to_vec(&exact_only).unwrap(), &recovered),
            Err(Error::Identity)
        ));
        let mut restored = restore_test_runtime(&context, &recovered).unwrap();
        assert_eq!(restored.public_status()["phase"], "uncertain");
        assert_eq!(restored.private_journal().unwrap(), *journal);
        assert!(restored.typed_registry().is_some());
        assert_eq!(
            recovered
                .commit_private(&mut restored, &store, 8)
                .await
                .err(),
            Some(Error::State)
        );
        assert_eq!(store.cas_calls.get(), 0);
        chain.submission.set(Submission::Broadcast);
        recovered
            .submit_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        assert_eq!(chain.sent.borrow().len(), 2);
        assert_eq!(chain.sent.borrow()[0], chain.sent.borrow()[1]);
        recovered
            .observe_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        assert_eq!(restored.private_journal().unwrap(), *journal);

        // Lose the terminal record after the store has applied its first CAS.
        store.fail_committed_persist.set(true);
        assert_eq!(
            recovered
                .commit_private(&mut restored, &store, 8)
                .await
                .err(),
            Some(Error::Persistence)
        );
        assert_eq!(store.applies.get(), 1);
        assert_eq!(restored.private_arguments().unwrap()["journal"], *journal);
        drop((recovered, restored));

        let mut retry = SubmissionAttempt::recover(&store, attempt_id)
            .await
            .unwrap();
        let mut restored = restore_test_runtime(&context, &retry).unwrap();
        assert_eq!(restored.private_journal().unwrap(), *journal);
        assert_eq!(
            retry.commit_private(&mut restored, &store, 9).await.err(),
            Some(Error::Receipt)
        );
        retry
            .observe_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        let receipt = retry
            .commit_private(&mut restored, &store, 9)
            .await
            .unwrap();
        assert!(receipt.committed);
        assert_eq!(receipt.identity.journal_digest, journal["journalDigest"]);
        assert_eq!(restored.public_status()["phase"], "committed");
        assert_eq!(store.cas_calls.get(), 2);
        assert_eq!(store.applies.get(), 1);
        assert_eq!(chain.sent.borrow().len(), 2);
    }

    impl ChainAdapter for FakeChain {
        async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
            Ok(Snapshot {
                chain: self.identity.borrow().clone(),
                finalized_hash: "2".repeat(64),
                height: 20,
                state: self.state.clone(),
                block: self.block.clone(),
            })
        }
        async fn submit(
            &self,
            tx: &BoundTransaction,
        ) -> std::result::Result<Submission, HostFailure> {
            self.sent.borrow_mut().push(tx.bytes().to_vec());
            Ok(self.submission.get())
        }
        async fn observe(
            &self,
            tx: &BoundTransaction,
        ) -> std::result::Result<Observation, HostFailure> {
            if let Some(observation) = self.unaccepted.get() {
                return Ok(observation());
            }
            Ok(self
                .partial
                .borrow()
                .clone()
                .map(Observation::Partial)
                .unwrap_or_else(|| Observation::Finalized(receipt(tx))))
        }
    }
    #[derive(Default)]
    struct MemoryStore {
        bodies: RefCell<BTreeMap<String, String>>,
        saved: RefCell<BTreeMap<String, Vec<u8>>>,
        receipts: RefCell<BTreeMap<String, CasReceipt>>,
        revision: Cell<u64>,
        applies: Cell<usize>,
        versions: RefCell<BTreeMap<String, u64>>,
        hashes: RefCell<BTreeMap<String, String>>,
        cas_calls: Cell<usize>,
        fail_committed_persist: Cell<bool>,
        refuse_persist: Cell<bool>,
        next_ack_revision: Cell<Option<u64>>,
    }
    impl JournalStore for MemoryStore {
        async fn load(&self, attempt_id: &str) -> std::result::Result<StoredRecord, HostFailure> {
            let saved = self.saved.borrow();
            let bytes = saved.get(attempt_id).ok_or(HostFailure)?;
            if self.hashes.borrow().get(attempt_id) != Some(&hash(bytes)) {
                return Err(HostFailure);
            }
            Ok(StoredRecord {
                private_bytes: Zeroizing::new(bytes.clone()),
                revision: *self.versions.borrow().get(attempt_id).ok_or(HostFailure)?,
            })
        }
        async fn persist(
            &self,
            record: &RecoveryRecord,
            expected_revision: Option<u64>,
        ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
            if self.refuse_persist.get() {
                return Err(HostFailure);
            }
            if record.phase == DurablePhase::Committed && self.fail_committed_persist.replace(false)
            {
                return Err(HostFailure);
            }
            let digest = record.immutable_digest().map_err(|_| HostFailure)?;
            let bytes = record.private_bytes().map_err(|_| HostFailure)?;
            let record_sha256 = hash(&bytes);
            let previous = self
                .versions
                .borrow()
                .get(&record.identity.attempt_id)
                .copied();
            if previous != expected_revision {
                return Err(HostFailure);
            }
            let mut bodies = self.bodies.borrow_mut();
            if let Some(old) = bodies.get(&record.identity.attempt_id)
                && old != &digest
            {
                return Err(HostFailure);
            }
            bodies.insert(record.identity.attempt_id.clone(), digest);
            let unchanged =
                self.hashes.borrow().get(&record.identity.attempt_id) == Some(&record_sha256);
            let revision = if unchanged {
                previous.ok_or(HostFailure)?
            } else {
                previous.unwrap_or(0).checked_add(1).ok_or(HostFailure)?
            };
            self.saved
                .borrow_mut()
                .insert(record.identity.attempt_id.clone(), bytes.to_vec());
            self.versions
                .borrow_mut()
                .insert(record.identity.attempt_id.clone(), revision);
            self.hashes
                .borrow_mut()
                .insert(record.identity.attempt_id.clone(), record_sha256.clone());
            Ok(StoreAcknowledgement {
                identity: record.identity.clone(),
                record_sha256,
                revision: self.next_ack_revision.take().unwrap_or(revision),
            })
        }
        async fn compare_exchange(
            &self,
            record: &RecoveryRecord,
        ) -> std::result::Result<CasReceipt, HostFailure> {
            self.cas_calls.set(self.cas_calls.get() + 1);
            if let Some(old) = self.receipts.borrow().get(&record.identity.attempt_id) {
                if old.identity != record.identity {
                    return Err(HostFailure);
                }
                return Ok(old.clone());
            }
            let committed = record.identity.base_revision == format!("r{}", self.revision.get());
            if committed {
                self.revision.set(self.revision.get() + 1);
                self.applies.set(self.applies.get() + 1);
            }
            let receipt = CasReceipt {
                identity: record.identity.clone(),
                revision: format!("r{}", self.revision.get()),
                committed,
            };
            self.receipts
                .borrow_mut()
                .insert(record.identity.attempt_id.clone(), receipt.clone());
            Ok(receipt)
        }
    }
    #[test]
    fn receipt_identity_network_finality_and_exact_state_are_required() {
        let tx = bound();
        let good = receipt(&tx);
        tx.check_receipt(&good).unwrap();
        let mut wrong = good.clone();
        wrong.chain.genesis = "f".repeat(64);
        assert_eq!(tx.check_receipt(&wrong), Err(Error::Network));
        assert_eq!(
            tx.check_receipt_detailed(&wrong),
            Err(ReceiptCheckReason::ChainIdentity)
        );
        let mut wrong = good.clone();
        wrong.chain.profile = "other-profile".into();
        assert_eq!(tx.check_receipt(&wrong), Err(Error::Network));
        for mutate in [
            |r: &mut FinalizedReceipt| r.transaction_id = "f".repeat(64),
            |r: &mut FinalizedReceipt| r.intent_id = "f".repeat(64),
            |r: &mut FinalizedReceipt| r.contract_address = "f".repeat(64),
            |r: &mut FinalizedReceipt| r.event = ContractEvent::Call,
            |r: &mut FinalizedReceipt| r.contract_state.push(0),
            |r: &mut FinalizedReceipt| r.extrinsic_hash.clear(),
        ] {
            let mut wrong = good.clone();
            mutate(&mut wrong);
            assert_eq!(tx.check_receipt(&wrong), Err(Error::Receipt));
        }
        let mut wrong = good.clone();
        wrong.height = 20;
        assert_eq!(tx.check_receipt(&wrong), Err(Error::StaleReceipt));
        let mut wrong = good;
        wrong.finalized_height = 20;
        assert_eq!(tx.check_receipt(&wrong), Err(Error::StaleReceipt));

        let mut wrong = receipt(&tx);
        wrong.finalized_hash.clone_from(&wrong.block_hash);
        assert_eq!(tx.check_receipt(&wrong), Err(Error::Receipt));
        assert_eq!(
            tx.check_receipt_detailed(&wrong),
            Err(ReceiptCheckReason::FinalityIdentity)
        );

        let mut wrong = receipt(&tx);
        wrong.contract_state.push(0);
        assert_eq!(tx.check_receipt(&wrong), Err(Error::Receipt));
        assert_eq!(
            tx.check_receipt_detailed(&wrong),
            Err(ReceiptCheckReason::PrimaryState)
        );

        let mut wrong = receipt(&tx);
        wrong.secondary_states.insert("e".repeat(64), vec![9]);
        assert_eq!(tx.check_receipt(&wrong), Err(Error::Receipt));
        assert_eq!(
            tx.check_receipt_detailed(&wrong),
            Err(ReceiptCheckReason::SecondaryState)
        );

        let mut multi = tx;
        multi.data.event = ContractEvent::Call;
        let callee = "e".repeat(64);
        multi.data.call_counts = [(multi.contract_address().into(), 1), (callee.clone(), 1)].into();
        multi
            .data
            .secondary_states
            .insert(callee.clone(), vec![4, 5]);
        let mut composed = receipt(&multi);
        multi.check_receipt(&composed).unwrap();
        composed.secondary_states.remove(&callee);
        assert_eq!(multi.check_receipt(&composed), Err(Error::Receipt));
    }

    #[test]
    fn receipt_inclusion_and_finalization_hashes_match_their_heights() {
        let tx = bound();
        let mut receipt = receipt(&tx);

        // Inclusion at the finalized height identifies the finalized block.
        receipt.finalized_height = receipt.height;
        receipt.finalized_hash.clone_from(&receipt.block_hash);
        tx.check_receipt(&receipt).unwrap();

        // A later finalized head has a distinct block identity. The archived
        // composition fixture exercises this historical-receipt shape too.
        receipt.finalized_height += 1;
        receipt.finalized_hash = "3".repeat(64);
        tx.check_receipt(&receipt).unwrap();

        // Reject both inconsistent combinations.
        receipt.finalized_hash.clone_from(&receipt.block_hash);
        assert_eq!(tx.check_receipt(&receipt), Err(Error::Receipt));
        receipt.finalized_height = receipt.height;
        receipt.finalized_hash = "3".repeat(64);
        assert_eq!(tx.check_receipt(&receipt), Err(Error::Receipt));
    }

    #[test]
    fn archived_single_call_reference_checks_receipt_before_accepting_observation() {
        // Retained PrivateClaim evidence contains receipt summaries, not public transaction bytes.
        // Use a synthetic single Call to exercise the same read-only verifier boundary.
        let reference = synthetic_public_call_reference();
        let bound = reference.bound_view();
        let mut archived = receipt(&bound);
        archived.finalized_height = archived.height + 5;
        archived.finalized_hash = "5".repeat(64);

        // The archived receipt keeps its own historical finality identity.
        reference.check_receipt(&archived).unwrap();

        // Reject an unexpected second contract state before trusting the independent observation.
        let mut observation = archived;
        observation.secondary_states.insert("f".repeat(64), vec![9]);
        assert_eq!(reference.check_receipt(&observation), Err(Error::Receipt));
    }

    #[test]
    fn partial_checkpoint_restores_receipt_and_staged_writes_without_resubmission_or_cas() {
        use ledger::structure::{ContractCall, ProofVersioned};
        use onchain_runtime::{state::EntryPointBuf, transcript::Transcript};
        use transient_crypto::{curve::Fr, proofs::Proof};

        block_on(async {
            let mut rng = StdRng::from_seed([7; 32]);
            let transcript = |program: Vec<_>| {
                Sp::new(Transcript {
                    gas: Default::default(),
                    effects: Default::default(),
                    program: program.into(),
                    version: None,
                })
            };
            let call = ContractCall {
                address: Default::default(),
                entry_point: EntryPointBuf(b"claim".to_vec()),
                guaranteed_transcript: Some(transcript(vec![Op::Ckpt])),
                fallible_transcript: Some(transcript(vec![Op::Ckpt])),
                communication_commitment: Fr::from(0u64),
                proof: ProofVersioned::V4(Proof::from_bytes(Vec::new())),
            };
            let contract = Intent {
                actions: vec![ContractAction::Call(Sp::new(call))].into(),
                guaranteed_unshielded_offer: None,
                fallible_unshielded_offer: None,
                dust_actions: None,
                binding_commitment: rng.r#gen(),
                ttl: Timestamp::from_secs(2_000_000_000),
            };
            let sealed =
                crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, contract).seal(rng);
            let mut tx = PublicTransactionReference::from_bytes(
                policy(),
                &encode(&sealed).unwrap(),
                20,
                &[1, 2, 3],
            )
            .unwrap()
            .bound_view();
            let (_, entrypoint, segments) = checkpoint_call(&sealed).unwrap();
            let mut partial = PartialReceipt {
                receipt: receipt(&tx),
                entrypoint,
                segments,
            };
            partial.receipt.contract_state = vec![1, 2];
            tx.data.checkpoint = Some(CheckpointPrefix {
                entrypoint: partial.entrypoint.clone(),
                segments: partial.segments.clone(),
                state: partial.receipt.contract_state.clone(),
            });
            assert_eq!(tx.check_receipt(&partial.receipt), Err(Error::Receipt));
            tx.check_partial_receipt(&partial).unwrap();
            for alter in [
                |p: &mut PartialReceipt| p.receipt.transaction_id = "f".repeat(64),
                |p: &mut PartialReceipt| p.receipt.contract_state.push(3),
                |p: &mut PartialReceipt| p.entrypoint.push(0),
                |p: &mut PartialReceipt| {
                    p.segments.insert(CONTRACT_SEGMENT, true);
                },
            ] {
                let mut wrong = partial.clone();
                alter(&mut wrong);
                assert_eq!(tx.check_partial_receipt(&wrong), Err(Error::Receipt));
            }
            // A competing change before or after this transaction moves one of the two states.
            let predicted = partial.receipt.contract_state.clone();
            let mut changed = partial.clone();
            changed.receipt.contract_state.push(3);
            for (observed, after, diverged) in [
                (&partial, &predicted, false),
                (&changed, &predicted, true),
                (&partial, &changed.receipt.contract_state, true),
                (&changed, &changed.receipt.contract_state, true),
            ] {
                let observation = tx.classify_partial(observed.clone(), after).unwrap();
                assert_eq!(matches!(observation, Observation::FailedInPart), diverged);
                assert_eq!(matches!(observation, Observation::Partial(_)), !diverged);
                let evidence = |checkpoint| OutcomeEvidence::FailedInPart {
                    receipt: observed.receipt.clone(),
                    checkpoint,
                };
                let replayed = evidence(Some(CheckpointEvidence {
                    segments: observed.segments.clone(),
                    entrypoint: observed.entrypoint.clone(),
                    after_transaction: after.clone(),
                }));
                if diverged {
                    tx.check_outcome(&replayed).unwrap();
                } else {
                    assert_eq!(tx.check_outcome(&replayed).err(), Some(Error::Receipt));
                }
                // The receipt alone cannot tell a failure from an accepted checkpoint.
                assert_eq!(
                    tx.check_outcome(&evidence(None)).err(),
                    Some(Error::Receipt)
                );
            }
            for alter in [
                |p: &mut PartialReceipt| p.receipt.transaction_id = "f".repeat(64),
                |p: &mut PartialReceipt| p.entrypoint.push(0),
                |p: &mut PartialReceipt| {
                    p.segments.insert(CONTRACT_SEGMENT, true);
                },
            ] {
                let mut wrong = changed.clone();
                alter(&mut wrong);
                assert_eq!(
                    tx.classify_partial(wrong, &predicted).err(),
                    Some(Error::Receipt)
                );
            }
            let mut stale = changed.clone();
            stale.receipt.height = 20;
            assert_eq!(
                tx.classify_partial(stale, &predicted).err(),
                Some(Error::StaleReceipt)
            );
            let address = tx.contract_address().to_owned();
            let id = "a".repeat(64);
            let mut staged = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &id, &mut staged).unwrap();
            let chain = FakeChain::new();
            let store = MemoryStore::default();
            attempt
                .submit_once(&mut staged, &chain, &store)
                .await
                .unwrap();
            chain.partial.replace(Some(partial));
            assert!(matches!(
                attempt
                    .observe_once(&mut staged, &chain, &store)
                    .await
                    .unwrap(),
                Some(ObservedReceipt::Partial(_))
            ));
            assert_eq!(staged.public_status()["phase"], "partially_accepted");
            drop(attempt);
            let mut recovered = SubmissionAttempt::recover(&store, &id).await.unwrap();
            let mut restored = runtime('a', &address, "42");
            recovered.restore_runtime(&mut restored).unwrap();
            assert_eq!(recovered.phase().unwrap(), Phase::PartiallyAccepted);
            assert_eq!(
                restored.private_journal().unwrap()["writes"]["claims/used"]["value"],
                "42"
            );
            chain.partial.replace(None);
            assert!(matches!(
                recovered
                    .observe_once(&mut restored, &chain, &store)
                    .await
                    .unwrap(),
                Some(ObservedReceipt::Partial(_))
            ));
            assert_eq!(
                recovered.submit_once(&mut restored, &chain, &store).await,
                Err(Error::State)
            );
            assert_eq!(
                recovered
                    .commit_private(&mut restored, &store, 1)
                    .await
                    .err(),
                Some(Error::State)
            );
            assert_eq!(chain.sent.borrow().len(), 1);
            assert_eq!(store.cas_calls.get(), 0);
        });
    }
    #[test]
    fn single_call_binds_only_the_signed_target() {
        block_on(async {
            let transaction = synthetic_public_call_reference().bound_view();
            let address = transaction.contract_address();
            let attempt_id = "a".repeat(64);
            let wrong_address = "f".repeat(64);
            for (target, entrypoint) in [(address, "inspect"), (wrong_address.as_str(), "claim")] {
                let mut runtime = runtime_for_entrypoint('a', target, entrypoint, "11", "r0");
                assert_eq!(
                    SubmissionAttempt::new(transaction.clone(), &attempt_id, &mut runtime).err(),
                    Some(Error::Identity)
                );
                refused(runtime.private_journal(), "invalid host lifecycle state");
            }

            let mut runtime = runtime('a', address, "11");
            let mut attempt =
                SubmissionAttempt::new(transaction.clone(), &attempt_id, &mut runtime).unwrap();
            let store = MemoryStore::default();
            attempt.persist(&store).await.unwrap();
            let recovered = SubmissionAttempt::recover(&store, &attempt_id)
                .await
                .unwrap();
            assert_eq!(
                recovered.transaction().transaction_id(),
                transaction.transaction_id()
            );
        });
    }
    #[test]
    fn uncertain_restart_retries_exact_bytes_and_deduplicates_private_cas() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let chain = FakeChain::new();
            let store = MemoryStore::default();
            assert_eq!(
                attempt
                    .submit_once(&mut runtime, &chain, &store)
                    .await
                    .unwrap(),
                Submission::Uncertain
            );
            assert_eq!(attempt.phase().unwrap(), Phase::Uncertain);
            assert_eq!(
                attempt.cancel(&mut runtime, &store).await,
                Err(Error::CancellationAfterBroadcast)
            );
            assert_eq!(
                attempt.deadline(&mut runtime, &store).await,
                Err(Error::Deadline)
            );
            drop(attempt);
            drop(runtime);
            let mut recovered = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            let mut restored = self::runtime('a', &address, "42");
            recovered.restore_runtime(&mut restored).unwrap();
            chain.submission.set(Submission::Broadcast);
            recovered
                .submit_once(&mut restored, &chain, &store)
                .await
                .unwrap();
            assert_eq!(chain.sent.borrow().len(), 2);
            assert_eq!(chain.sent.borrow()[0], chain.sent.borrow()[1]);
            assert!(
                recovered
                    .observe_once(&mut restored, &chain, &store)
                    .await
                    .unwrap()
                    .is_some()
            );
            assert_eq!(store.applies.get(), 0);
            assert!(
                recovered
                    .commit_private(&mut restored, &store, 8)
                    .await
                    .unwrap()
                    .committed
            );
            assert!(
                recovered
                    .commit_private(&mut restored, &store, 8)
                    .await
                    .unwrap()
                    .committed
            );
            assert_eq!(store.cas_calls.get(), 1);
            assert_eq!(store.applies.get(), 1);
            let mut recovered = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            let mut restored = self::runtime('a', &address, "42");
            recovered.restore_runtime(&mut restored).unwrap();
            assert_eq!(restored.public_status()["phase"], "awaiting_cas");
            recovered
                .observe_once(&mut restored, &chain, &store)
                .await
                .unwrap();
            recovered
                .commit_private(&mut restored, &store, 9)
                .await
                .unwrap();
            assert_eq!(restored.public_status()["phase"], "committed");
        });
    }
    #[test]
    fn chain_acceptance_and_private_storage_conflict_stay_distinct() {
        block_on(async {
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            chain.submission.set(Submission::Broadcast);
            let first = bound();
            let address = first.contract_address().to_owned();
            let mut r1 = runtime('a', &address, "42");
            let mut a = SubmissionAttempt::new(first, &"a".repeat(64), &mut r1).unwrap();
            let mut r2 = runtime('b', &address, "43");
            let mut b = SubmissionAttempt::new(bound(), &"b".repeat(64), &mut r2).unwrap();
            for (attempt, runtime) in [(&mut a, &mut r1), (&mut b, &mut r2)] {
                attempt.submit_once(runtime, &chain, &store).await.unwrap();
                attempt.observe_once(runtime, &chain, &store).await.unwrap();
            }
            assert!(
                a.commit_private(&mut r1, &store, 1)
                    .await
                    .unwrap()
                    .committed
            );
            assert!(
                !b.commit_private(&mut r2, &store, 1)
                    .await
                    .unwrap()
                    .committed
            );
            assert_eq!(b.phase().unwrap(), Phase::Conflicted);
            assert_eq!(r2.public_status()["acceptedHostEvidence"], true);
            assert_eq!(store.applies.get(), 1);
        });
    }
    #[test]
    fn changed_journal_or_transaction_cannot_reuse_a_durable_attempt() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let chain = FakeChain::new();
            let store = MemoryStore::default();
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            let saved = attempt.record.private_bytes().unwrap();
            let mut value: serde_json::Value = serde_json::from_slice(&saved).unwrap();
            let mut journal: serde_json::Value =
                serde_json::from_slice(&attempt.record.journal).unwrap();
            journal["writes"]["claims/used"]["value"] = "43".into();
            value["journal"] = serde_json::to_value(serde_json::to_vec(&journal).unwrap()).unwrap();
            assert_eq!(
                SubmissionAttempt::decode_record(
                    &serde_json::to_vec(&value).unwrap(),
                    1,
                    RecoveryKind::Single
                )
                .err(),
                Some(Error::Identity)
            );
            let mut value: serde_json::Value = serde_json::from_slice(&saved).unwrap();
            value["bound"]["transaction"][10] = 255.into();
            refused(
                SubmissionAttempt::decode_record(
                    &serde_json::to_vec(&value).unwrap(),
                    1,
                    RecoveryKind::Single,
                ),
                "Persistence",
            );
            let mut other_runtime = self::runtime('a', &address, "43");
            let changed =
                SubmissionAttempt::new(bound(), &"a".repeat(64), &mut other_runtime).unwrap();
            assert!(store.persist(changed.record(), None).await.is_err());
            let mut restored = self::runtime('a', &address, "43");
            assert_eq!(attempt.restore_runtime(&mut restored), Err(Error::Identity));
        });
    }
    #[test]
    fn recovery_authenticates_complete_current_record_and_requires_new_finality() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            let saved = store.saved.borrow()[&"a".repeat(64)].clone();
            for field in ["phase", "expectedState", "afterHeight", "cas"] {
                let mut value: serde_json::Value = serde_json::from_slice(&saved).unwrap();
                match field {
                    "phase" => value["phase"] = "Accepted".into(),
                    "expectedState" => value["bound"]["expectedState"] = serde_json::json!([9]),
                    "afterHeight" => value["bound"]["afterHeight"] = 0.into(),
                    _ => {
                        value["phase"] = "Committed".into();
                        value["cas"] = serde_json::to_value(CasReceipt {
                            identity: attempt.record.identity.clone(),
                            revision: "r1".into(),
                            committed: true,
                        })
                        .unwrap();
                    }
                }
                store
                    .saved
                    .borrow_mut()
                    .insert("a".repeat(64), serde_json::to_vec(&value).unwrap());
                assert_eq!(
                    SubmissionAttempt::recover(&store, &"a".repeat(64))
                        .await
                        .err(),
                    Some(Error::Persistence)
                );
            }
            store
                .saved
                .borrow_mut()
                .insert("a".repeat(64), saved.clone());
            attempt
                .observe_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            let accepted = store.saved.borrow()[&"a".repeat(64)].clone();
            store.saved.borrow_mut().insert("a".repeat(64), saved);
            assert_eq!(
                SubmissionAttempt::recover(&store, &"a".repeat(64))
                    .await
                    .err(),
                Some(Error::Persistence)
            );
            store.saved.borrow_mut().insert("a".repeat(64), accepted);
            let mut recovered = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            let mut restored = self::runtime('a', &address, "42");
            recovered.restore_runtime(&mut restored).unwrap();
            assert_eq!(
                recovered
                    .commit_private(&mut restored, &store, 1)
                    .await
                    .err(),
                Some(Error::Receipt)
            );
            assert_eq!(store.cas_calls.get(), 0);
            recovered
                .observe_once(&mut restored, &chain, &store)
                .await
                .unwrap();
            recovered
                .commit_private(&mut restored, &store, 1)
                .await
                .unwrap();
            assert_eq!(store.applies.get(), 1);
        });
    }
    #[test]
    fn accepted_revision_must_advance_once_and_stay_fixed_before_private_cas() {
        block_on(async {
            let (mut attempt, mut host) = prepared_driver_fixture();
            let id = attempt.record.identity.attempt_id.clone();
            let chain = FakeChain::new();
            chain.submission.set(Submission::Broadcast);
            let store = MemoryStore::default();
            attempt
                .submit_once(&mut host, &chain, &store)
                .await
                .unwrap();
            let submitted = store.load(&id).await.unwrap().revision;

            // The store retained Accepted but replied with the old Submitted token.
            store.next_ack_revision.set(Some(submitted));
            assert_eq!(
                attempt.observe_once(&mut host, &chain, &store).await.err(),
                Some(Error::Identity)
            );
            assert_eq!(store.cas_calls.get(), 0);
            assert_eq!(attempt.last_persisted.as_ref().unwrap().revision, submitted);
            drop((attempt, host));

            let mut recovered = SubmissionAttempt::recover(&store, &id).await.unwrap();
            let mut restored = runtime('a', recovered.transaction().contract_address(), "11");
            recovered.restore_runtime(&mut restored).unwrap();
            let accepted = store.load(&id).await.unwrap().revision;
            assert_eq!(accepted, submitted + 1);
            // Re-observation and the pre-CAS check both repeat the loaded Accepted bytes.
            store.next_ack_revision.set(Some(accepted + 1));
            assert_eq!(
                recovered
                    .observe_once(&mut restored, &chain, &store)
                    .await
                    .err(),
                Some(Error::Identity)
            );
            recovered
                .observe_once(&mut restored, &chain, &store)
                .await
                .unwrap();
            store.next_ack_revision.set(Some(accepted + 1));
            assert_eq!(
                recovered
                    .commit_private(&mut restored, &store, 1)
                    .await
                    .err(),
                Some(Error::Identity)
            );
            assert_eq!(store.cas_calls.get(), 0);
            assert_eq!(store.applies.get(), 0);
            recovered
                .commit_private(&mut restored, &store, 1)
                .await
                .unwrap();
            assert_eq!(store.cas_calls.get(), 1);
            assert_eq!(store.applies.get(), 1);
            assert_eq!(chain.sent.borrow().len(), 1);
        });
    }

    #[test]
    fn a_changed_record_cannot_skip_a_revision() {
        block_on(async {
            let (mut attempt, _) = prepared_driver_fixture();
            let store = MemoryStore::default();
            attempt.persist(&store).await.unwrap();
            attempt.record.phase = DurablePhase::Submitted;
            store.next_ack_revision.set(Some(3));
            assert_eq!(attempt.persist(&store).await, Err(Error::Identity));
        });
    }

    #[test]
    fn zero_is_neither_a_persisted_nor_a_recoverable_revision() {
        block_on(async {
            let (mut attempt, _) = prepared_driver_fixture();
            let id = attempt.record.identity.attempt_id.clone();
            let store = MemoryStore::default();
            store.next_ack_revision.set(Some(0));
            assert_eq!(attempt.persist(&store).await, Err(Error::Identity));
            assert!(attempt.last_persisted.is_none());
            store.versions.borrow_mut().insert(id.clone(), 0);
            assert_eq!(
                SubmissionAttempt::recover(&store, &id).await.err(),
                Some(Error::Persistence)
            );
        });
    }

    #[test]
    fn recovery_checks_the_record_version_and_bound_transaction_id() {
        let (mut attempt, _) = prepared_driver_fixture();
        let decode = |record: &RecoveryRecord| {
            SubmissionAttempt::decode_record(
                &record.private_bytes().unwrap(),
                1,
                RecoveryKind::Single,
            )
            .err()
        };
        assert_eq!(decode(attempt.record()), None);
        attempt.record.version = RecoveryKind::ComposedCallee.version();
        assert_eq!(decode(attempt.record()), Some(Error::Persistence));
        attempt.record.version = RecoveryKind::Single.version();
        attempt.record.bound.transaction_id = "f".repeat(64);
        assert_eq!(decode(attempt.record()), Some(Error::Identity));
    }

    #[test]
    fn recovery_compares_against_exact_loaded_bytes_before_reserializing() {
        block_on(async {
            let (mut attempt, _) = prepared_driver_fixture();
            let id = attempt.record.identity.attempt_id.clone();
            let store = MemoryStore::default();
            attempt.persist(&store).await.unwrap();
            let mut bytes = store.saved.borrow()[&id].clone();
            bytes.push(b'\n');
            store.hashes.borrow_mut().insert(id.clone(), hash(&bytes));
            store.saved.borrow_mut().insert(id.clone(), bytes);
            let mut loaded = SubmissionAttempt::recover(&store, &id).await.unwrap();
            loaded.persist(&store).await.unwrap();
            assert_eq!(store.load(&id).await.unwrap().revision, 2);
            loaded.persist(&store).await.unwrap();
            assert_eq!(store.load(&id).await.unwrap().revision, 2);
        });
    }

    #[test]
    fn private_cas_preflights_runtime_journal_and_pending_request() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            attempt
                .observe_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            for (letter, value) in [('b', "42"), ('a', "43")] {
                let mut wrong = self::runtime(letter, &address, value);
                for event in ["bind", "persisted", "submitted", "accepted"] {
                    wrong
                        .notify(host::Notice {
                            abi_version: 1,
                            event: event.into(),
                            attempt_id: letter.to_string().repeat(64),
                            transaction_id: attempt.record.identity.transaction_id.clone(),
                        })
                        .unwrap();
                }
                assert_eq!(
                    attempt.commit_private(&mut wrong, &store, 1).await.err(),
                    Some(Error::Identity)
                );
            }
            let mut prepared = self::runtime('a', &address, "42");
            prepared
                .notify(host::Notice {
                    abi_version: 1,
                    event: "bind".into(),
                    attempt_id: "a".repeat(64),
                    transaction_id: attempt.record.identity.transaction_id.clone(),
                })
                .unwrap();
            assert_eq!(
                attempt.commit_private(&mut prepared, &store, 1).await.err(),
                Some(Error::State)
            );
            runtime.begin_cas(77).unwrap();
            assert_eq!(
                attempt.commit_private(&mut runtime, &store, 78).await.err(),
                Some(Error::Identity)
            );
            assert_eq!(store.cas_calls.get(), 0);
            assert_eq!(store.applies.get(), 0);
            attempt
                .commit_private(&mut runtime, &store, 77)
                .await
                .unwrap();
            assert_eq!(store.applies.get(), 1);
        });
    }
    #[test]
    fn stale_recovery_cannot_overwrite_terminal_record_or_rebroadcast() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            let mut a = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            let mut b = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            let mut ra = self::runtime('a', &address, "42");
            let mut rb = self::runtime('a', &address, "42");
            a.restore_runtime(&mut ra).unwrap();
            b.restore_runtime(&mut rb).unwrap();
            a.observe_once(&mut ra, &chain, &store).await.unwrap();
            a.commit_private(&mut ra, &store, 1).await.unwrap();
            let sent = chain.sent.borrow().len();
            assert_eq!(
                b.submit_once(&mut rb, &chain, &store).await.err(),
                Some(Error::Persistence)
            );
            assert_eq!(chain.sent.borrow().len(), sent);
            let latest = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            assert_eq!(latest.phase().unwrap(), Phase::Committed);
            assert_eq!(store.applies.get(), 1);
        });
    }
    #[test]
    fn restart_reconciles_private_cas_before_runtime_ack_without_second_apply() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            attempt
                .observe_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            store.fail_committed_persist.set(true);
            assert_eq!(
                attempt.commit_private(&mut runtime, &store, 1).await.err(),
                Some(Error::Persistence)
            );
            assert_eq!(runtime.public_status()["phase"], "awaiting_cas");
            assert_eq!(store.applies.get(), 1);
            let mut recovered = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            let mut restored = self::runtime('a', &address, "42");
            recovered.restore_runtime(&mut restored).unwrap();
            recovered
                .observe_once(&mut restored, &chain, &store)
                .await
                .unwrap();
            recovered
                .commit_private(&mut restored, &store, 1)
                .await
                .unwrap();
            assert_eq!(store.applies.get(), 1);
            assert_eq!(restored.public_status()["phase"], "committed");
        });
    }
    #[test]
    fn live_retry_persists_terminal_cas_receipt_before_runtime_ack() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            attempt
                .observe_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            store.fail_committed_persist.set(true);
            assert_eq!(
                attempt.commit_private(&mut runtime, &store, 1).await.err(),
                Some(Error::Persistence)
            );
            assert_eq!(runtime.public_status()["phase"], "awaiting_cas");
            assert_eq!(store.applies.get(), 1);
            attempt
                .commit_private(&mut runtime, &store, 1)
                .await
                .unwrap();
            let stored = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            assert_eq!(stored.phase().unwrap(), Phase::Committed);
            assert_eq!(runtime.public_status()["phase"], "committed");
            assert_eq!(store.applies.get(), 1);
            assert_eq!(store.cas_calls.get(), 1);
        });
    }
    #[cfg(all(feature = "localnet", unix))]
    #[test]
    fn directory_journal_retries_lost_initial_persist_acknowledgement() {
        use crate::localnet::journal::DirectoryJournal;
        use std::time::Duration;
        let root = std::env::temp_dir().join(format!(
            "noctium-journal-retry-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        ));
        block_on(async {
            let open = || DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
            let tx = bound();
            let mut runtime = runtime('a', tx.contract_address(), "42");
            let id = "a".repeat(64);
            let mut attempt = SubmissionAttempt::new(tx, &id, &mut runtime).unwrap();

            // The first durable write reached disk, but its acknowledgement never reached the client.
            attempt.record.phase = DurablePhase::Persisted;
            let first = open().persist(attempt.record(), None).await.unwrap();
            assert_eq!(first.revision, 1);
            let store = open();
            let retry = store.persist(attempt.record(), None).await.unwrap();
            assert_eq!(retry.revision, 1);
            assert!(retry.identity == first.identity);
            assert_eq!(retry.record_sha256, first.record_sha256);
            assert!(store.persist(attempt.record(), Some(0)).await.is_err());

            // The same immutable body with a different phase is a new write, not a retry.
            attempt.record.phase = DurablePhase::Submitted;
            assert!(store.persist(attempt.record(), None).await.is_err());
            assert_eq!(store.load(&id).await.unwrap().revision, 1);
            attempt.record.phase = DurablePhase::Persisted;
            let chain = FakeChain::new();
            chain.submission.set(Submission::Broadcast);
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            assert_eq!(chain.sent.borrow().len(), 1);
            assert!(store.persist(attempt.record(), None).await.is_err());
            assert!(store.persist(attempt.record(), Some(1)).await.is_err());
            let replay = store.persist(attempt.record(), Some(2)).await.unwrap();
            assert_eq!(replay.revision, 2);
            let loaded = store.load(&id).await.unwrap();
            assert_eq!(loaded.revision, 2);
            assert!(loaded.private_bytes == attempt.record().private_bytes().unwrap());
            assert_eq!(store.revision("test").unwrap(), "r0");
        });
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(all(feature = "localnet", unix))]
    #[test]
    fn directory_journal_only_one_fresh_attempt_dispatches_identical_bytes() {
        use crate::localnet::journal::DirectoryJournal;
        use futures::{channel::oneshot, pin_mut, poll};
        use std::time::Duration;

        struct HoldFirstAcknowledgement<'a> {
            store: &'a DirectoryJournal,
            release: Cell<Option<oneshot::Receiver<()>>>,
        }

        impl JournalStore for HoldFirstAcknowledgement<'_> {
            async fn load(
                &self,
                attempt_id: &str,
            ) -> std::result::Result<StoredRecord, HostFailure> {
                self.store.load(attempt_id).await
            }

            async fn persist(
                &self,
                record: &RecoveryRecord,
                expected_revision: Option<u64>,
            ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
                let acknowledgement = self.store.persist(record, expected_revision).await?;
                if let Some(release) = self.release.take() {
                    assert_eq!(expected_revision, None);
                    assert_eq!(acknowledgement.revision, 1);
                    release.await.map_err(|_| HostFailure)?;
                }
                Ok(acknowledgement)
            }

            async fn compare_exchange(
                &self,
                record: &RecoveryRecord,
            ) -> std::result::Result<CasReceipt, HostFailure> {
                self.store.compare_exchange(record).await
            }
        }

        let root = std::env::temp_dir().join(format!(
            "noctium-journal-identical-attempts-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        ));
        block_on(async {
            let open = || DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
            let first_store = open();
            let second_store = open();
            let (release, held) = oneshot::channel();
            let paused_store = HoldFirstAcknowledgement {
                store: &first_store,
                release: Cell::new(Some(held)),
            };
            let (mut first, mut first_host) = prepared_driver_fixture();
            let (mut second, mut second_host) = prepared_driver_fixture();
            assert!(
                first.record().private_bytes().unwrap() == second.record().private_bytes().unwrap()
            );
            let id = first.record().identity().attempt_id.clone();
            let chain = FakeChain::new();
            chain.submission.set(Submission::Broadcast);

            let first_submit = first.submit_once(&mut first_host, &chain, &paused_store);
            pin_mut!(first_submit);
            assert!(poll!(&mut first_submit).is_pending());
            assert_eq!(second_store.load(&id).await.unwrap().revision, 1);
            assert_eq!(
                second
                    .submit_once(&mut second_host, &chain, &second_store)
                    .await
                    .unwrap(),
                Submission::Broadcast
            );

            release.send(()).unwrap();
            assert_eq!(first_submit.await.err(), Some(Error::Persistence));
            assert_eq!(chain.sent.borrow().len(), 1);
            let saved = second_store.load(&id).await.unwrap();
            assert_eq!(saved.revision, 2);
            assert!(saved.private_bytes == second.record().private_bytes().unwrap());
        });
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(feature = "localnet")]
    #[test]
    fn directory_journal_restart_stale_writer_conflict_and_private_permissions() {
        use crate::localnet::journal::DirectoryJournal;
        use std::time::Duration;
        let root = std::env::temp_dir().join(format!(
            "noctium-journal-test-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        ));
        block_on(async {
            let store = DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
            let other = DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
            let chain = FakeChain::new();
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut ra = runtime('a', &address, "42");
            let mut a = SubmissionAttempt::new(tx, &"a".repeat(64), &mut ra).unwrap();
            a.submit_once(&mut ra, &chain, &store).await.unwrap();
            let mut stale = SubmissionAttempt::recover(&other, &"a".repeat(64))
                .await
                .unwrap();
            let mut rs = runtime('a', &address, "42");
            stale.restore_runtime(&mut rs).unwrap();
            a.observe_once(&mut ra, &chain, &store).await.unwrap();
            let cas = a.commit_private(&mut ra, &store, 1).await.unwrap();
            assert!(cas.committed);
            assert_eq!(other.revision("test").unwrap(), "r1");
            assert_eq!(
                other.private_value("test", "claims/used").unwrap().unwrap()["value"],
                "42"
            );
            let sent = chain.sent.borrow().len();
            assert_eq!(
                stale.submit_once(&mut rs, &chain, &other).await.err(),
                Some(Error::Persistence)
            );
            assert_eq!(chain.sent.borrow().len(), sent);
            drop((store, other));
            let store = DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
            let mut a = SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .unwrap();
            let mut ra = runtime('a', &address, "42");
            a.restore_runtime(&mut ra).unwrap();
            assert_eq!(
                a.commit_private(&mut ra, &store, 2).await.err(),
                Some(Error::Receipt)
            );
            a.observe_once(&mut ra, &chain, &store).await.unwrap();
            assert!(
                a.commit_private(&mut ra, &store, 2)
                    .await
                    .unwrap()
                    .committed
            );
            assert_eq!(store.revision("test").unwrap(), "r1");
            let mut rb = runtime('b', &address, "43");
            let mut b = SubmissionAttempt::new(bound(), &"b".repeat(64), &mut rb).unwrap();
            b.submit_once(&mut rb, &chain, &store).await.unwrap();
            b.observe_once(&mut rb, &chain, &store).await.unwrap();
            assert!(
                !b.commit_private(&mut rb, &store, 3)
                    .await
                    .unwrap()
                    .committed
            );
            assert_eq!(
                store.private_value("test", "claims/used").unwrap().unwrap()["value"],
                "42"
            );
            // Advance the namespace after both the commit and the conflict.
            // A new store handle must replay the original outcome and revision.
            let mut rc = runtime_at('c', &address, "44", "r1");
            let mut c = SubmissionAttempt::new(bound(), &"c".repeat(64), &mut rc).unwrap();
            c.submit_once(&mut rc, &chain, &store).await.unwrap();
            assert!(store.compare_exchange(c.record()).await.is_err());
            c.observe_once(&mut rc, &chain, &store).await.unwrap();
            assert!(
                c.commit_private(&mut rc, &store, 4)
                    .await
                    .unwrap()
                    .committed
            );
            drop(store);
            let store = DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
            for (record, committed) in [(a.record(), true), (b.record(), false)] {
                for field in ["transactionId", "journalDigest", "baseRevision"] {
                    let mut crossed: RecoveryRecord =
                        serde_json::from_slice(&record.private_bytes().unwrap()).unwrap();
                    match field {
                        "transactionId" => crossed.identity.transaction_id = "f".repeat(64),
                        "journalDigest" => crossed.identity.journal_digest = "f".repeat(64),
                        _ => crossed.identity.base_revision = "r2".into(),
                    }
                    assert!(store.compare_exchange(&crossed).await.is_err());
                }
                let replay = store.compare_exchange(record).await.unwrap();
                assert!(replay.identity == *record.identity());
                assert_eq!(replay.committed, committed);
                assert_eq!(replay.revision, "r1");
            }
            assert_eq!(store.revision("test").unwrap(), "r2");
            assert_eq!(
                store.private_value("test", "claims/used").unwrap().unwrap()["value"],
                "44"
            );
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                assert_eq!(
                    std::fs::metadata(&root).unwrap().permissions().mode() & 0o777,
                    0o700
                );
                assert_eq!(
                    std::fs::metadata(root.join("state.json"))
                        .unwrap()
                        .permissions()
                        .mode()
                        & 0o777,
                    0o600
                );
            }
            // The host directory authenticates the current record. Corruption is rejected,
            // without treating a self-hash from imported caller bytes as authentication.
            let mut state: serde_json::Value =
                serde_json::from_slice(&std::fs::read(root.join("state.json")).unwrap()).unwrap();
            state["attempts"][&"a".repeat(64)]["bytes"][0] = serde_json::json!(0);
            std::fs::write(root.join("state.json"), serde_json::to_vec(&state).unwrap()).unwrap();
            assert_eq!(
                SubmissionAttempt::recover(&store, &"a".repeat(64))
                    .await
                    .err(),
                Some(Error::Persistence)
            );
        });
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn lost_acknowledgement_then_unfinalized_pool_refusal_retains_journal() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            assert_eq!(
                attempt
                    .submit_once(&mut runtime, &chain, &store)
                    .await
                    .unwrap(),
                Submission::Uncertain
            );
            // The first transaction may already be included at an unfinalized best head.
            // A subsequent stale/banned/replaced pool response is still uncertain.
            chain.submission.set(Submission::Rejected);
            assert_eq!(
                attempt
                    .submit_once(&mut runtime, &chain, &store)
                    .await
                    .unwrap(),
                Submission::Uncertain
            );
            assert_eq!(attempt.phase().unwrap(), Phase::Uncertain);
            assert_eq!(
                runtime.private_journal().unwrap()["writes"]["claims/used"]["value"],
                "42"
            );
            refused(
                attempt.commit_private(&mut runtime, &store, 1).await,
                "State",
            );
            assert_eq!(store.cas_calls.get(), 0);
            assert_eq!(store.applies.get(), 0);
            assert_eq!(
                attempt.cancel(&mut runtime, &store).await,
                Err(Error::CancellationAfterBroadcast)
            );
            attempt
                .observe_once(&mut runtime, &chain, &store)
                .await
                .unwrap()
                .unwrap();
            assert!(
                attempt
                    .commit_private(&mut runtime, &store, 1)
                    .await
                    .unwrap()
                    .committed
            );
            assert_eq!(store.applies.get(), 1);
        });
    }
    #[test]
    fn a_pool_refusal_after_a_crash_during_broadcast_still_commits_the_finalized_call() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let id = "a".repeat(64);
            let mut first = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &id, &mut first).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            chain.submission.set(Submission::Broadcast);
            attempt
                .submit_once(&mut first, &chain, &store)
                .await
                .unwrap();
            assert_eq!(attempt.phase(), Ok(Phase::Submitted));
            drop((attempt, first));
            // The durable record says Submitted, so the crash may have followed the broadcast.
            let mut attempt = SubmissionAttempt::recover(&store, &id).await.unwrap();
            let mut restored = runtime('a', &address, "42");
            attempt.restore_runtime(&mut restored).unwrap();
            chain.submission.set(Submission::Rejected);
            assert_eq!(
                attempt.submit_once(&mut restored, &chain, &store).await,
                Ok(Submission::Uncertain)
            );
            assert_eq!(attempt.phase(), Ok(Phase::Uncertain));
            assert!(
                attempt
                    .observe_once(&mut restored, &chain, &store)
                    .await
                    .unwrap()
                    .is_some()
            );
            assert!(
                attempt
                    .commit_private(&mut restored, &store, 1)
                    .await
                    .unwrap()
                    .committed
            );
            assert_eq!(store.applies.get(), 1);
        });
    }
    #[test]
    fn rust_calls_compare_the_proof_origin_before_funding() {
        struct Funding(Cell<usize>);
        impl FundingAdapter for Funding {
            async fn fund(
                &self,
                _: &ProvedNativeIntent,
                _: &Snapshot,
                _: &NetworkPolicy,
            ) -> std::result::Result<UnsealedTransaction, HostFailure> {
                self.0.set(self.0.get() + 1);
                Err(HostFailure)
            }
        }
        let mut chain = FakeChain::new();
        let intent = unbound(&synthetic_public_call_transaction());
        let address = intent.calls().next().unwrap().address;
        let mut state = ContractState::<Db>::default();
        chain.state.contract = chain.state.contract.insert(address, state.clone());
        let original = chain.state.clone();
        let funding = Funding(Cell::new(0));
        let signer = CountingSigner::default();
        let prepare = |chain: &FakeChain| {
            funding.0.set(0);
            let origin = CallOrigin::from_snapshot(&intent, &original).unwrap();
            let result = block_on(BoundTransaction::prepare_proved_call(
                &intent,
                origin,
                policy(),
                chain,
                &funding,
                &signer,
            ));
            (result.err(), funding.0.get())
        };
        assert_eq!(prepare(&chain), (Some(Error::Funding), 1));
        funding.0.set(0);
        assert_eq!(
            block_on(BoundTransaction::prepare(
                &intent,
                policy(),
                &chain,
                &funding,
                &signer
            ))
            .err(),
            Some(Error::InvalidTransaction)
        );
        assert_eq!(funding.0.get(), 0);
        let mut changed = (*original.parameters).clone();
        changed.cost_model.validation_factor = base_crypto::cost_model::FixedPoint::ZERO;
        chain.state.parameters = Sp::new(changed);
        assert_eq!(prepare(&chain), (Some(Error::ChainParametersChanged), 0));
        chain.state.parameters = original.parameters.clone();
        state.maintenance_authority.counter += 1;
        chain.state.contract = chain.state.contract.insert(address, state);
        assert_eq!(prepare(&chain), (Some(Error::StaleState), 0));
        let origin = CallOrigin::from_snapshot(&intent, &original).unwrap();
        assert_eq!(
            block_on(BoundTransaction::prepare_unshielded_caller(
                &intent,
                origin,
                policy(),
                &chain,
                &funding,
                &signer
            ))
            .err(),
            Some(Error::StaleState)
        );
        assert_eq!(funding.0.get(), 0);
        assert_eq!(signer.0.get(), 0);
    }

    /// Adds one fee spend of a chosen amount to the approved contract intent.
    struct FixedFee(Option<u128>);
    impl FundingAdapter for FixedFee {
        async fn fund(
            &self,
            contract: &ProvedNativeIntent,
            _: &Snapshot,
            policy: &NetworkPolicy,
        ) -> std::result::Result<UnsealedTransaction, HostFailure> {
            use transient_crypto::{curve::Fr, proofs::Proof};

            let mut funded =
                crate::funding::one_intent(&policy.network_id, CONTRACT_SEGMENT, contract.clone());
            let Some(v_fee) = self.0 else {
                return Ok(funded);
            };
            let Transaction::Standard(standard) = &mut funded else {
                return Err(HostFailure);
            };
            let spend = ledger::dust::DustSpend {
                v_fee,
                old_nullifier: ledger::dust::DustNullifier(Fr::from(1u64)),
                new_commitment: ledger::dust::DustCommitment(Fr::from(2u64)),
                proof: Proof::from_bytes(Vec::new()),
            };
            let fee: ProvedNativeIntent = Intent {
                actions: vec![].into(),
                guaranteed_unshielded_offer: None,
                fallible_unshielded_offer: None,
                dust_actions: Some(Sp::new(ledger::dust::DustActions {
                    spends: vec![spend].into(),
                    registrations: vec![].into(),
                    ctime: signing_time(),
                })),
                binding_commitment: StdRng::from_seed([10; 32]).r#gen(),
                ttl: contract.ttl,
            };
            standard.binding_randomness = standard.binding_randomness + fee.binding_commitment;
            standard.intents = standard
                .intents
                .insert(crate::funding::FUNDING_SEGMENT, fee);
            Ok(funded)
        }
    }
    #[derive(Default)]
    struct CountingSigner(Cell<usize>);
    impl SigningAdapter for CountingSigner {
        async fn approve_and_sign(
            &self,
            _: &UnsealedTransaction,
            _: &Snapshot,
            _: &NetworkPolicy,
        ) -> std::result::Result<SealedTransaction, HostFailure> {
            self.0.set(self.0.get() + 1);
            Err(HostFailure)
        }
    }
    /// One second before the fixture intents expire.
    fn signing_time() -> Timestamp {
        Timestamp::from_secs(1_999_999_999)
    }
    fn prepare_until_signing(
        intent: &ProvedNativeIntent,
        chain: &FakeChain,
        fee: Option<u128>,
    ) -> (Option<Error>, usize) {
        let signer = CountingSigner::default();
        let result = block_on(BoundTransaction::prepare(
            intent,
            policy(),
            chain,
            &FixedFee(fee),
            &signer,
        ));
        (result.err(), signer.0.get())
    }
    fn unbound(transaction: &[u8]) -> ProvedNativeIntent {
        let sealed: SealedTransaction = tagged_deserialize(&mut &transaction[..]).unwrap();
        let Transaction::Standard(sealed) = sealed else {
            unreachable!()
        };
        let intent = sealed.intents.get(&CONTRACT_SEGMENT).unwrap();
        Intent {
            actions: intent.actions.clone(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: None,
            binding_commitment: StdRng::from_seed([9; 32]).r#gen(),
            ttl: intent.ttl,
        }
    }
    #[test]
    fn dust_paid_reads_the_sealed_funding_intent() {
        let mut transaction = bound();
        assert_eq!(transaction.dust_paid(), Ok(0));
        let snapshot = block_on(FakeChain::new().snapshot()).unwrap();
        let funded =
            block_on(FixedFee(Some(129)).fund(&unbound(transaction.bytes()), &snapshot, &policy()))
                .unwrap();
        transaction.data.transaction = encode(&funded.seal(StdRng::from_seed([7; 32]))).unwrap();
        assert_eq!(transaction.dust_paid(), Ok(129));
        transaction.data.transaction.clear();
        assert_eq!(transaction.dust_paid(), Err(Error::InvalidTransaction));
    }
    #[test]
    fn the_in_memory_ledger_time_limit_is_checked_before_signing() {
        let mut chain = FakeChain::new();
        chain.block.tblock = signing_time();
        let mut snapshot = block_on(chain.snapshot()).unwrap();
        let intent = unbound(bound().bytes());
        let funded = crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, intent);
        assert_eq!(check_before_signing(&funded, &snapshot, &policy()), Ok(()));
        let mut parameters = (*snapshot.state.parameters).clone();
        parameters.limits.min_time_to_dismiss = base_crypto::cost_model::CostDuration::ZERO;
        parameters.limits.time_to_dismiss_per_byte = base_crypto::cost_model::CostDuration::ZERO;
        snapshot.state.parameters = Sp::new(parameters);
        assert_eq!(
            check_before_signing(&funded, &snapshot, &policy()),
            Err(Error::OutsideTimeToDismiss)
        );
    }
    #[test]
    fn a_fee_above_the_budget_never_reaches_the_signer() {
        let deployment = unbound(bound().bytes());
        let mut chain = FakeChain::new();
        chain.block.tblock = signing_time();
        let budget = policy().max_dust;
        assert_eq!(
            prepare_until_signing(&deployment, &chain, Some(budget + 1)),
            (Some(Error::Funding), 0)
        );
        // The budget itself is allowed, so the signer decides.
        assert_eq!(
            prepare_until_signing(&deployment, &chain, Some(budget)),
            (Some(Error::Approval), 1)
        );
    }
    #[test]
    fn a_transaction_that_the_ledger_refuses_never_reaches_the_signer() {
        let mut chain = FakeChain::new();
        chain.block.tblock = signing_time();
        let deployment = unbound(bound().bytes());
        assert_eq!(
            prepare_until_signing(&deployment, &chain, None),
            (Some(Error::Approval), 1)
        );
        let absent = unbound(&synthetic_public_call_transaction());
        assert_eq!(
            prepare_until_signing(&absent, &chain, None),
            (Some(Error::InvalidTransaction), 0)
        );
        chain.block.tblock = Timestamp::from_secs(2_000_000_001);
        assert_eq!(
            prepare_until_signing(&deployment, &chain, None),
            (Some(Error::InvalidTransaction), 0)
        );
    }
    #[test]
    fn a_refused_first_broadcast_is_terminal() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            chain.submission.set(Submission::Rejected);
            assert_eq!(
                attempt.submit_once(&mut runtime, &chain, &store).await,
                Ok(Submission::Rejected)
            );
            assert_eq!(attempt.phase(), Ok(Phase::Rejected));
            assert_eq!(
                attempt.submit_once(&mut runtime, &chain, &store).await,
                Err(Error::State)
            );
            assert_eq!(chain.sent.borrow().len(), 1);
        });
    }
    #[test]
    fn a_landed_attempt_without_an_exact_receipt_keeps_its_submitted_record_and_is_never_committed()
    {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            chain.submission.set(Submission::Broadcast);
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap();
            let submitted = store.saved.borrow().clone();
            type Landed = (fn() -> Observation, &'static str);
            let landed: [Landed; 3] = [
                (|| Observation::Superseded, "noctium_client_StateSuperseded"),
                (|| Observation::FailedInPart, "noctium_client_FailedInPart"),
                (|| Observation::Merged, "noctium_client_IncludedElsewhere"),
            ];
            for (observation, code) in landed {
                chain.unaccepted.set(Some(observation));
                let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
                let error = observed.err().map(|error| error.to_string());
                assert_eq!(error.as_deref(), Some(code));
                assert_eq!(attempt.phase(), Ok(Phase::Submitted));
                let commit = attempt.commit_private(&mut runtime, &store, 1).await;
                assert_eq!(commit.err(), Some(Error::State), "{code}");
                assert_eq!(*store.saved.borrow(), submitted);
                let resent = attempt.submit_once(&mut runtime, &chain, &store).await;
                assert_eq!(resent, Err(Error::State), "{code}");
                assert_eq!(*store.saved.borrow(), submitted);
                attempt.landed = false;
            }
            assert_eq!((store.applies.get(), chain.sent.borrow().len()), (0, 1));
        });
    }
    #[test]
    fn a_reported_expiry_changes_no_record_and_a_later_receipt_is_accepted() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut runtime = runtime('a', &address, "42");
            let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            chain.submission.set(Submission::Broadcast);
            let submitted = attempt.submit_once(&mut runtime, &chain, &store).await;
            assert_eq!(submitted, Ok(Submission::Broadcast));
            let saved = store.saved.borrow().clone();
            chain.unaccepted.set(Some(|| Observation::ReportedExpired));
            for _ in 0..2 {
                let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
                assert_eq!(observed.err(), Some(Error::ReportedExpired));
                assert_eq!(attempt.phase(), Ok(Phase::Submitted));
                assert_eq!(*store.saved.borrow(), saved);
            }
            let commit = attempt.commit_private(&mut runtime, &store, 1).await;
            assert_eq!(commit.err(), Some(Error::State));
            // The bytes may still land, so sending them again stays possible.
            let resent = attempt.submit_once(&mut runtime, &chain, &store).await;
            assert_eq!(resent, Ok(Submission::Broadcast));
            chain.unaccepted.set(None);
            let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
            assert!(matches!(observed, Ok(Some(ObservedReceipt::Full(_)))));
            // An accepted attempt has a receipt, which a report cannot contradict.
            chain.unaccepted.set(Some(|| Observation::ReportedExpired));
            let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
            assert_eq!(observed.err(), Some(Error::Receipt));
            let commit = attempt.commit_private(&mut runtime, &store, 1).await;
            assert!(commit.unwrap().committed);
            assert_eq!(store.applies.get(), 1);
        });
    }
    #[test]
    fn a_guaranteed_part_is_a_call_prefix_or_a_token_movement() {
        use coin_structure::coin::{UnshieldedTokenType, UserAddress};
        use ledger::structure::{UnshieldedOffer, UtxoOutput};

        let mut bound = synthetic_public_call_reference().bound_view();
        let Transaction::Standard(call) =
            tagged_deserialize::<SealedTransaction>(bound.bytes()).unwrap()
        else {
            panic!("expected a standard transaction")
        };
        let intent = (*call.intents.get(&CONTRACT_SEGMENT).unwrap()).clone();
        let with = |intent: Intent<_, _, _, _>| {
            let mut transaction = call.clone();
            transaction.intents = transaction.intents.insert(CONTRACT_SEGMENT, intent);
            transaction
        };
        let mut has_guaranteed_part = |transaction| {
            let sealed: SealedTransaction = Transaction::Standard(transaction);
            bound.data.transaction = encode(&sealed).unwrap();
            bound.has_guaranteed_part().unwrap()
        };
        assert!(has_guaranteed_part(with(intent.clone())));

        let Some(ContractAction::Call(action)) = intent.actions.iter_deref().next().cloned() else {
            panic!("expected a call")
        };
        let mut bare = intent.clone();
        for prefix in [None, Some(Vec::new())] {
            let mut action = (*action).clone();
            action.guaranteed_transcript = prefix.map(|program| {
                let mut transcript = (**action.guaranteed_transcript.as_ref().unwrap()).clone();
                transcript.program = program.into();
                Sp::new(transcript)
            });
            bare.actions = vec![ContractAction::Call(Sp::new(action))].into();
            assert!(!has_guaranteed_part(with(bare.clone())));
        }
        // Only the localnet feature links the crate that names a shielded offer.
        #[cfg(feature = "localnet")]
        {
            let mut shielded = with(bare.clone());
            shielded.guaranteed_coins = Some(Sp::new(zswap::Offer {
                inputs: Default::default(),
                outputs: Default::default(),
                transient: Default::default(),
                deltas: Default::default(),
            }));
            assert!(has_guaranteed_part(shielded));
        }
        let offer = || {
            Some(Sp::new(UnshieldedOffer {
                inputs: Default::default(),
                outputs: vec![UtxoOutput {
                    owner: UserAddress(HashOutput([1; 32])),
                    type_: UnshieldedTokenType(HashOutput([2; 32])),
                    value: 3,
                }]
                .into(),
                signatures: Default::default(),
            }))
        };
        let mut fallible = bare.clone();
        fallible.fallible_unshielded_offer = offer();
        assert!(!has_guaranteed_part(with(fallible)));
        bare.guaranteed_unshielded_offer = offer();
        assert!(has_guaranteed_part(with(bare)));
        // A deployment takes effect in the fallible part.
        assert!(!super::tests::bound().has_guaranteed_part().unwrap());
    }
    #[test]
    fn a_deadline_cancels_a_prepared_attempt_durably() {
        block_on(async {
            let (mut attempt, mut runtime) = prepared_driver_fixture_for(bound());
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            let deadline = attempt.deadline(&mut runtime, &store).await;
            assert_eq!(deadline, Err(Error::Deadline));
            assert_eq!(attempt.phase(), Ok(Phase::Cancelled));
            assert_eq!(runtime.public_status()["phase"], "cancelled");
            let recovered = SubmissionAttempt::recover(&store, &"a".repeat(64)).await;
            assert_eq!(recovered.unwrap().phase(), Ok(Phase::Cancelled));
            let submitted = attempt.submit_once(&mut runtime, &chain, &store).await;
            assert_eq!(submitted, Err(Error::State));
            assert!(chain.sent.borrow().is_empty());
        });
    }
    #[test]
    fn a_partial_result_is_saved_again_until_the_store_acknowledges_it() {
        block_on(async {
            let mut tx = synthetic_public_call_reference().bound_view();
            let sealed: SealedTransaction = tagged_deserialize(tx.bytes()).unwrap();
            let (_, entrypoint, segments) = checkpoint_call(&sealed).unwrap();
            let mut partial = PartialReceipt {
                receipt: receipt(&tx),
                entrypoint,
                segments,
            };
            partial.receipt.contract_state = vec![1, 2];
            tx.data.checkpoint = Some(CheckpointPrefix {
                entrypoint: partial.entrypoint.clone(),
                segments: partial.segments.clone(),
                state: partial.receipt.contract_state.clone(),
            });
            let (mut attempt, mut runtime) = prepared_driver_fixture_for(tx);
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            chain.submission.set(Submission::Broadcast);
            let submitted = attempt.submit_once(&mut runtime, &chain, &store).await;
            assert_eq!(submitted, Ok(Submission::Broadcast));
            chain.partial.replace(Some(partial));
            store.refuse_persist.set(true);
            for _ in 0..2 {
                let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
                assert_eq!(observed.err(), Some(Error::Persistence));
                let saved = SubmissionAttempt::recover(&store, &"a".repeat(64)).await;
                assert_eq!(saved.unwrap().phase(), Ok(Phase::Submitted));
            }
            store.refuse_persist.set(false);
            let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
            assert!(matches!(observed, Ok(Some(ObservedReceipt::Partial(_)))));
            let saved = SubmissionAttempt::recover(&store, &"a".repeat(64)).await;
            assert_eq!(saved.unwrap().phase(), Ok(Phase::PartiallyAccepted));
        });
    }
    #[test]
    fn an_attempt_that_was_never_sent_or_has_ended_cannot_be_observed() {
        block_on(async {
            let chain = FakeChain::new();
            // The chain holds the transaction, so only the phase can refuse these.
            let (mut prepared, mut runtime) = prepared_driver_fixture_for(bound());
            let store = MemoryStore::default();
            let observed = prepared.observe_once(&mut runtime, &chain, &store).await;
            assert_eq!(observed.err(), Some(Error::State));
            assert_eq!(prepared.phase(), Ok(Phase::Prepared));
            assert!(store.saved.borrow().is_empty());

            prepared.cancel(&mut runtime, &store).await.unwrap();
            let observed = prepared.observe_once(&mut runtime, &chain, &store).await;
            assert_eq!(observed.err(), Some(Error::State));
            assert_eq!(prepared.phase(), Ok(Phase::Cancelled));

            let (mut rejected, mut runtime) = prepared_driver_fixture_for(bound());
            let store = MemoryStore::default();
            let submitted = rejected.submit_once(&mut runtime, &chain, &store).await;
            assert!(submitted.is_ok());
            chain.unaccepted.set(Some(|| Observation::Rejected));
            let observed = rejected.observe_once(&mut runtime, &chain, &store).await;
            assert_eq!(observed.err(), Some(Error::Rejected));
            chain.unaccepted.set(None);
            let observed = rejected.observe_once(&mut runtime, &chain, &store).await;
            assert_eq!(observed.err(), Some(Error::State));
            assert_eq!(rejected.phase(), Ok(Phase::Rejected));
        });
    }
    #[test]
    fn unrelated_runtime_never_loses_writes_or_broadcasts_on_cancel_or_deadline() {
        block_on(async {
            let tx = bound();
            let address = tx.contract_address().to_owned();
            let mut ra = runtime('a', &address, "42");
            let mut a = SubmissionAttempt::new(tx, &"a".repeat(64), &mut ra).unwrap();
            let mut rb = runtime('b', &address, "43");
            let _b = SubmissionAttempt::new(bound(), &"b".repeat(64), &mut rb).unwrap();
            let store = MemoryStore::default();
            let chain = FakeChain::new();
            assert_eq!(a.cancel(&mut rb, &store).await, Err(Error::Identity));
            assert_eq!(a.deadline(&mut rb, &store).await, Err(Error::Identity));
            assert_eq!(
                a.submit_once(&mut rb, &chain, &store).await.err(),
                Some(Error::Identity)
            );
            assert_eq!(
                a.observe_once(&mut rb, &chain, &store).await.err(),
                Some(Error::Identity)
            );
            assert_eq!(
                rb.private_journal().unwrap()["writes"]["claims/used"]["value"],
                "43"
            );
            assert_eq!(rb.public_status()["phase"], "prepared");
            assert!(store.saved.borrow().is_empty());
            assert!(chain.sent.borrow().is_empty());
            a.cancel(&mut ra, &store).await.unwrap();
            assert_eq!(ra.public_status()["phase"], "cancelled");
            assert_eq!(rb.public_status()["phase"], "prepared");
        });
    }
    #[test]
    fn public_reference_derives_native_identity_and_checks_deployment_state() {
        let bound = bound();
        let native: SealedTransaction = tagged_deserialize(bound.bytes()).unwrap();
        let Transaction::Standard(stx) = &native else {
            panic!("standard")
        };
        let intent = stx.intents.get(&CONTRACT_SEGMENT).unwrap();
        let Some(ContractAction::Deploy(deploy)) = intent.actions.iter_deref().next() else {
            panic!("deploy")
        };
        let state = encode(&deploy.initial_state).unwrap();
        let reference =
            PublicTransactionReference::from_bytes(policy(), bound.bytes(), 20, &state).unwrap();
        assert_eq!(reference.transaction_id(), bound.transaction_id());
        assert_eq!(reference.contract_address(), bound.contract_address());
        assert_eq!(reference.event(), ContractEvent::Deploy);
        let mut receipt = receipt(&bound);
        receipt.height = 21;
        receipt.finalized_height = 21;
        receipt.finalized_hash.clone_from(&receipt.block_hash);
        receipt.contract_state.clone_from(&state);
        reference.check_receipt(&receipt).unwrap();
        receipt.secondary_states.insert("f".repeat(64), vec![9]);
        assert_eq!(reference.check_receipt(&receipt), Err(Error::Receipt));
        #[cfg(feature = "localnet")]
        assert!(reference.development_submission_view().is_ok());
        refused(
            PublicTransactionReference::from_bytes(policy(), bound.bytes(), 20, &[1, 2, 3]),
            "Receipt",
        );
        let mut trailing = bound.bytes().to_vec();
        trailing.push(0);
        refused(
            PublicTransactionReference::from_bytes(policy(), &trailing, 20, &state),
            "InvalidTransaction",
        );
        refused(
            PublicTransactionReference::from_bytes(policy(), bound.bytes(), u64::MAX, &state),
            "InvalidTransaction",
        );
        let mut wrong = policy();
        wrong.network_id = "other".into();
        refused(
            PublicTransactionReference::from_bytes(wrong, bound.bytes(), 20, &state),
            "Network",
        );
    }

    #[test]
    fn public_reference_from_bytes_enforces_unplanned_state_cap_for_calls() {
        let transaction = synthetic_public_call_transaction();
        assert!(
            PublicTransactionReference::from_bytes(policy(), &transaction, 20, &[1, 2, 3]).is_ok()
        );

        let oversized_state = vec![0; MAX_REFERENCE_STATE + 1];
        assert!(matches!(
            PublicTransactionReference::from_bytes(policy(), &transaction, 20, &oversized_state),
            Err(Error::InvalidTransaction)
        ));
    }

    #[test]
    fn public_composed_reference_checks_two_ordered_calls_and_exact_receipt_state() {
        let recorded = &recorded_composition::COMPOSITION;
        let transaction = recorded.transaction.as_slice();
        let receipt = &recorded.receipt;
        let after = receipt.height - 1;
        let [caller, callee] =
            [&recorded.caller, &recorded.callee].map(|address| hex::decode(address).unwrap());
        let expected = [
            (
                caller.as_slice(),
                &b"claim"[..],
                receipt.contract_state.as_slice(),
            ),
            (
                callee.as_slice(),
                &b"advance"[..],
                receipt.secondary_states[&recorded.callee].as_slice(),
            ),
        ];
        let reference = recorded.reference(recorded.policy(), after).unwrap();
        assert_eq!(reference.transaction_id(), receipt.transaction_id);
        assert_eq!(reference.contract_address(), recorded.caller);
        assert_eq!(
            reference.bound_view().contract_event_counts(),
            [(recorded.caller.clone(), 1), (recorded.callee.clone(), 1)].into()
        );
        reference.check_receipt(receipt).unwrap();
        #[cfg(feature = "localnet")]
        assert!(reference.development_submission_view().is_err());

        let mut wrong_state = receipt.clone();
        wrong_state.contract_state[0] ^= 1;
        assert_eq!(reference.check_receipt(&wrong_state), Err(Error::Receipt));
        let mut crossed_state = receipt.clone();
        crossed_state
            .secondary_states
            .insert(hex::encode(&callee), receipt.contract_state.clone());
        assert_eq!(reference.check_receipt(&crossed_state), Err(Error::Receipt));
        let refusal = |bytes: &[u8], after_height, expected_calls| {
            PublicTransactionReference::from_composed_calls(
                recorded.policy(),
                bytes,
                after_height,
                expected_calls,
            )
            .err()
        };
        assert_eq!(
            refusal(transaction, after, [expected[1], expected[0]]),
            Some(Error::Identity)
        );
        let wrong_address = [0; 32];
        assert_eq!(
            refusal(
                transaction,
                after,
                [
                    (wrong_address.as_slice(), expected[0].1, expected[0].2),
                    expected[1],
                ]
            ),
            Some(Error::Identity)
        );
        assert_eq!(
            refusal(
                transaction,
                after,
                [(expected[0].0, &b"wrong"[..], expected[0].2), expected[1]]
            ),
            Some(Error::Identity)
        );
        let mut wrong_action: SealedTransaction = tagged_deserialize(transaction).unwrap();
        let Transaction::Standard(stx) = &mut wrong_action else {
            panic!("standard transaction")
        };
        let mut intent = (*stx.intents.get(&CONTRACT_SEGMENT).unwrap()).clone();
        let mut actions: Vec<_> = intent.actions.iter_deref().cloned().collect();
        actions[0] = ContractAction::Deploy(Sp::new(ContractDeploy {
            initial_state: ContractState::<Db>::default(),
            nonce: HashOutput([9; 32]),
        }));
        intent.actions = actions.into();
        stx.intents = stx.intents.insert(CONTRACT_SEGMENT, intent);
        assert_eq!(
            refusal(&encode(&wrong_action).unwrap(), after, expected),
            Some(Error::InvalidTransaction)
        );
        assert_eq!(
            refusal(
                transaction,
                after,
                [expected[0], (expected[0].0, expected[1].1, expected[1].2),]
            ),
            Some(Error::Identity)
        );
        assert_eq!(
            refusal(
                transaction,
                after,
                [(&caller[..31], expected[0].1, expected[0].2), expected[1]]
            ),
            Some(Error::Identity)
        );
        let state_above_generic_limit = vec![0; crate::native_ffi::MAX_BYTES + 1];
        let expanded_calls = [
            (
                expected[0].0,
                expected[0].1,
                state_above_generic_limit.as_slice(),
            ),
            expected[1],
        ];
        refused(
            PublicTransactionReference::from_composed_calls(
                recorded.policy(),
                transaction,
                after,
                expanded_calls,
            ),
            "InvalidTransaction",
        );
        assert_eq!(
            refusal(bound().bytes(), 20, expected),
            Some(Error::InvalidTransaction)
        );
        let oversized_state = vec![0; MAX_STATE + 1];
        assert_eq!(
            refusal(
                transaction,
                after,
                [
                    (expected[0].0, expected[0].1, &oversized_state),
                    expected[1],
                ]
            ),
            Some(Error::InvalidTransaction)
        );
        refused(
            PublicTransactionReference::from_bytes(
                recorded.policy(),
                transaction,
                after,
                &receipt.contract_state,
            ),
            "InvalidTransaction",
        );
    }
}
