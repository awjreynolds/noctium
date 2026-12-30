//! Host-authorized native transaction submission and private-journal recovery.
//! Node finality reports and durable storage are explicit host trust boundaries.
pub(crate) use crate::sha256::canonical_hash;
use crate::sha256::digest as hash;
use crate::{
    Db,
    chain_parameters::price_calls_alike,
    funding::{CONTRACT_SEGMENT, SealedTransaction, UnsealedTransaction, admissible_actions},
    host,
    host::private_json::{Private, private_json_bytes},
    lifecycle::{Event, Lifecycle, Phase},
    proof::ProvedNativeIntent,
};
use crate::{
    chain_view::encode,
    client_error::{Result, require},
};
pub use crate::{
    chain_view::{
        CallOrigin, ChainIdentity, ContractEvent, FinalizedReceipt, Inclusion, NetworkPolicy,
        Snapshot,
    },
    client_error::Error,
};
use ledger::{
    semantics::{TransactionContext, TransactionResult},
    structure::{
        ContractAction, Intent, LedgerState, PedersenDowngradeable, ProofMarker, Signature,
        StandardTransaction, Transaction, UnshieldedOffer,
    },
    verify::WellFormedStrictness,
};
use onchain_runtime::ops::Op;
use serde::{Deserialize, Serialize};
use serialize::{Serializable, tagged_deserialize};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use transient_crypto::commitment::{Pedersen, PureGeneratorPedersen};
use zeroize::{Zeroize, Zeroizing};

const MAX_TRANSACTION: usize = 4 * 1024 * 1024;
const MAX_STATE: usize = crate::primitives::MAX_CONTRACT_STATE_BYTES;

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
fn body<T: Serializable>(value: &T) -> Result<Vec<u8>> {
    let mut out = Vec::new();
    Serializable::serialize(value, &mut out).map_err(|_| Error::InvalidTransaction)?;
    Ok(out)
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
    fn check_inclusion(
        &self,
        inclusion: &Inclusion,
    ) -> std::result::Result<(), ReceiptCheckReason> {
        self.data
            .policy
            .check(&inclusion.chain)
            .map_err(|error| match error {
                Error::Policy => ReceiptCheckReason::ChainPolicy,
                _ => ReceiptCheckReason::ChainIdentity,
            })?;
        if inclusion.height <= self.data.after_height
            || inclusion.height > inclusion.finalized_height
        {
            return Err(ReceiptCheckReason::InclusionHeight);
        }
        // A transaction observed at the finalized height names the finalized block itself.
        // When finality has advanced, inclusion and head hashes identify different blocks.
        if (inclusion.height == inclusion.finalized_height)
            != (inclusion.block_hash == inclusion.finalized_hash)
        {
            return Err(ReceiptCheckReason::FinalityIdentity);
        }
        if !canonical_hash(&inclusion.block_hash) || !canonical_hash(&inclusion.finalized_hash) {
            return Err(ReceiptCheckReason::TransactionIdentity);
        }
        Ok(())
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

impl BoundTransaction {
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
        let (address, event) = validate_contract_origin(contract, &offer, &snapshot)?;
        let funded = fund_contract(contract, &offer, &snapshot, &policy, funding).await?;
        validate_funded_contract(contract, offer, &funded, &policy)?;
        let approved = approve_funded(funded, &snapshot, &policy, signer).await?;
        let guaranteed = apply_guaranteed(&approved, &snapshot)?;
        let checkpoint = checkpoint_prefix(&approved, &guaranteed, &address)?;
        let predicted = apply_fallible(guaranteed, &snapshot)?;
        let (expected_state, call_counts, secondary_states) =
            predicted_states(contract, &address, &predicted)?;
        let transaction = encode(&approved)
            .map_err(|error| prepare_gate_error(error, "bound_transaction_encode"))?;
        require(
            transaction.len() <= MAX_TRANSACTION && expected_state.len() <= MAX_STATE,
            Error::InvalidTransaction,
        )
        .map_err(|error| prepare_gate_error(error, "bound_size_limit"))?;
        let signed = match &approved {
            Transaction::Standard(signed) => signed,
            _ => return Err(Error::Identity),
        };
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
}

fn require_current_state(
    snapshot: &Snapshot,
    address: &coin_structure::contract::ContractAddress,
    proved: &[u8],
) -> Result<()> {
    let current = snapshot
        .state
        .contract
        .get(address)
        .map(encode)
        .transpose()?;
    require(current.as_deref() == Some(proved), Error::StaleState)
}

fn validate_contract_origin(
    contract: &ProvedNativeIntent,
    offer: &ContractFunding<'_>,
    snapshot: &Snapshot,
) -> Result<(coin_structure::contract::ContractAddress, ContractEvent)> {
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
    match offer {
        ContractFunding::Offerless => {
            require(event != ContractEvent::Call, Error::InvalidTransaction)
                .map_err(|error| prepare_gate_error(error, "call_without_origin"))?;
        }
        ContractFunding::ProvedCall(origin)
        | ContractFunding::UnshieldedCaller(origin)
        | ContractFunding::UnshieldedMint(origin) => {
            require(event == ContractEvent::Call, Error::InvalidTransaction)
                .map_err(|error| prepare_gate_error(error, "origin_without_call"))?;
            require(
                price_calls_alike(origin.chain_parameters, &snapshot.state.parameters),
                Error::ChainParametersChanged,
            )?;
            for call in contract.calls() {
                let proved = origin.states.get(&call.address).ok_or(Error::StaleState)?;
                require_current_state(snapshot, &call.address, proved)?;
            }
        }
        #[cfg(feature = "localnet")]
        ContractFunding::Shielded(shielded) => {
            require(
                price_calls_alike(&shielded.chain_parameters, &snapshot.state.parameters),
                Error::ChainParametersChanged,
            )?;
            for (address, proved) in &shielded.proved_from {
                require_current_state(snapshot, address, proved)?;
            }
        }
        #[cfg(all(test, feature = "localnet"))]
        ContractFunding::SyntheticUnshielded => {}
    }
    Ok((address, event))
}

async fn fund_contract(
    contract: &ProvedNativeIntent,
    offer: &ContractFunding<'_>,
    snapshot: &Snapshot,
    policy: &NetworkPolicy,
    funding: &impl FundingAdapter,
) -> Result<UnsealedTransaction> {
    let funded = match offer {
        ContractFunding::UnshieldedCaller(_) => {
            crate::unshielded_caller::validate_guaranteed_caller_offer(snapshot, contract)
                .map_err(|_| prepare_gate_error(Error::InvalidTransaction, "caller_offer"))?;
            funding
                .fund_unshielded_caller(contract, snapshot, policy)
                .await
        }
        ContractFunding::UnshieldedMint(_) => {
            crate::unshielded_mint::validate_user_output_offer(contract)
                .map_err(|_| prepare_gate_error(Error::InvalidTransaction, "mint_offer"))?;
            funding.fund(contract, snapshot, policy).await
        }
        #[cfg(all(test, feature = "localnet"))]
        ContractFunding::SyntheticUnshielded => funding.fund(contract, snapshot, policy).await,
        _ => {
            require(
                contract.guaranteed_unshielded_offer.is_none(),
                Error::InvalidTransaction,
            )
            .map_err(|error| prepare_gate_error(error, "unexpected_offer"))?;
            funding.fund(contract, snapshot, policy).await
        }
    };
    funded.map_err(|_| Error::Funding)
}

fn validate_funded_contract(
    contract: &ProvedNativeIntent,
    offer: ContractFunding<'_>,
    funded: &UnsealedTransaction,
    policy: &NetworkPolicy,
) -> Result<()> {
    let Transaction::Standard(funded_stx) = funded else {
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
    validate_funded_offers(funded_stx, offer)?;
    validate_funding_segments(funded_stx)
}

fn validate_funded_offers(
    funded: &ledger::structure::StandardTransaction<
        Signature,
        ProofMarker,
        transient_crypto::commitment::PedersenRandomness,
        Db,
    >,
    offer: ContractFunding<'_>,
) -> Result<()> {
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
            body(&funded.guaranteed_coins)
                .map_err(|error| prepare_gate_error(error, "funded_guaranteed_offer_encode"))?
                == body(&guaranteed.map(storage::arena::Sp::new))
                    .map_err(|error| prepare_gate_error(error, "shielded_offer_encode"))?
                && body(&funded.fallible_coins)
                    .map_err(|error| prepare_gate_error(error, "funded_fallible_offer_encode"))?
                    == body(&fallible_coins)
                        .map_err(|error| prepare_gate_error(error, "shielded_offer_encode"))?
        }
        _ => funded.guaranteed_coins.is_none() && funded.fallible_coins.is_empty(),
    };
    require(
        offers_match && funded.intents.iter().take(3).count() <= 2,
        Error::Funding,
    )
}

fn validate_funding_segments(
    funded: &ledger::structure::StandardTransaction<
        Signature,
        ProofMarker,
        transient_crypto::commitment::PedersenRandomness,
        Db,
    >,
) -> Result<()> {
    for item in funded.intents.iter() {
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
    Ok(())
}

async fn approve_funded(
    funded: UnsealedTransaction,
    snapshot: &Snapshot,
    policy: &NetworkPolicy,
    signer: &impl SigningAdapter,
) -> Result<SealedTransaction> {
    check_before_signing(&funded, snapshot, policy)?;
    let funded_stx = match &funded {
        Transaction::Standard(funded_stx) => funded_stx,
        _ => return Err(Error::Funding),
    };
    let approved = signer
        .approve_and_sign(&funded, snapshot, policy)
        .await
        .map_err(|_| Error::Approval)?;
    let signed = match &approved {
        Transaction::Standard(signed) => signed,
        _ => return Err(Error::AlteredTransaction),
    };
    validate_signed_contract(funded_stx, signed, policy)?;
    validate_signed_fees(&approved, signed, snapshot, policy)?;
    Ok(approved)
}

fn validate_signed_contract(
    funded: &ledger::structure::StandardTransaction<
        Signature,
        ProofMarker,
        transient_crypto::commitment::PedersenRandomness,
        Db,
    >,
    signed: &ledger::structure::StandardTransaction<
        Signature,
        ProofMarker,
        PureGeneratorPedersen,
        Db,
    >,
    policy: &NetworkPolicy,
) -> Result<()> {
    require(
        signed.network_id == policy.network_id
            && signed.intents.iter().take(3).count() == funded.intents.iter().take(3).count(),
        Error::AlteredTransaction,
    )?;
    for item in funded.intents.iter() {
        let signed_intent = signed
            .intents
            .get(&*item.0)
            .ok_or(Error::AlteredTransaction)?;
        require(
            encode(&public_intent(&*item.1).erase_signatures())
                .map_err(|error| prepare_gate_error(error, "funded_public_intent_encode"))?
                == encode(&public_intent(&*signed_intent).erase_signatures())
                    .map_err(|error| prepare_gate_error(error, "signed_public_intent_encode"))?,
            Error::AlteredTransaction,
        )?;
    }
    require(
        body(&funded.guaranteed_coins)
            .map_err(|error| prepare_gate_error(error, "funded_guaranteed_offer_encode"))?
            == body(&signed.guaranteed_coins)
                .map_err(|error| prepare_gate_error(error, "signed_guaranteed_offer_encode"))?
            && body(&funded.fallible_coins)
                .map_err(|error| prepare_gate_error(error, "funded_fallible_offer_encode"))?
                == body(&signed.fallible_coins)
                    .map_err(|error| prepare_gate_error(error, "signed_fallible_offer_encode"))?,
        Error::AlteredTransaction,
    )
}

fn validate_signed_fees(
    approved: &SealedTransaction,
    signed: &ledger::structure::StandardTransaction<
        Signature,
        ProofMarker,
        PureGeneratorPedersen,
        Db,
    >,
    snapshot: &Snapshot,
    policy: &NetworkPolicy,
) -> Result<()> {
    let fees = approved
        .fees_with_margin(&snapshot.state.parameters, 0)
        .map_err(|_| Error::Parameters)?;
    let spent = dust_spent(signed)?;
    require(spent >= fees && spent <= policy.max_dust, Error::Funding)
}

fn apply_guaranteed(
    approved: &SealedTransaction,
    snapshot: &Snapshot,
) -> Result<ledger::semantics::GuaranteedApplyResult<Db>> {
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
    snapshot
        .state
        .apply_guaranteed_only(verified, &context)
        .map_err(|_| prepare_gate_error(Error::InvalidTransaction, "apply_guaranteed"))
}

fn apply_fallible(
    guaranteed: ledger::semantics::GuaranteedApplyResult<Db>,
    snapshot: &Snapshot,
) -> Result<LedgerState<Db>> {
    let context = TransactionContext {
        ref_state: snapshot.state.clone(),
        block_context: snapshot.block.clone(),
        whitelist: None,
    };
    let (predicted, outcome) = guaranteed.apply_fallible(&context);
    require(
        matches!(outcome, TransactionResult::Success(_)),
        Error::InvalidTransaction,
    )
    .map_err(|error| prepare_gate_error(error, "apply_fallible"))?;
    Ok(predicted)
}

fn checkpoint_prefix(
    approved: &SealedTransaction,
    guaranteed: &LedgerState<Db>,
    address: &coin_structure::contract::ContractAddress,
) -> Result<Option<CheckpointPrefix>> {
    checkpoint_call(approved)
        .map(|(_, entrypoint, segments)| {
            let state = guaranteed.contract.get(address).ok_or_else(|| {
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
        .transpose()
}

type CallCounts = BTreeMap<String, usize>;
type StateBytes = BTreeMap<String, Vec<u8>>;

fn predicted_states(
    contract: &ProvedNativeIntent,
    address: &coin_structure::contract::ContractAddress,
    predicted: &LedgerState<Db>,
) -> Result<(Vec<u8>, CallCounts, StateBytes)> {
    let predicted_state = predicted
        .contract
        .get(address)
        .ok_or_else(|| prepare_gate_error(Error::InvalidTransaction, "predicted_state_missing"))?;
    let expected_state = encode(predicted_state)
        .map_err(|error| prepare_gate_error(error, "predicted_state_encode"))?;
    let (call_counts, secondary_states) =
        secondary_states(contract, address, predicted, &expected_state)?;
    Ok((expected_state, call_counts, secondary_states))
}

fn secondary_states(
    contract: &ProvedNativeIntent,
    address: &coin_structure::contract::ContractAddress,
    predicted: &LedgerState<Db>,
    expected_state: &[u8],
) -> Result<(CallCounts, StateBytes)> {
    let mut call_counts = BTreeMap::new();
    let mut secondary_states = BTreeMap::new();
    let mut state_bytes = expected_state.len();
    if contract.actions.len() > 1 {
        for call in contract.calls() {
            let encoded = hex::encode(call.address.0.0);
            let count = call_counts.entry(encoded.clone()).or_insert(0);
            *count += 1;
            if *count == 1 && call.address != *address {
                let state = predicted.contract.get(&call.address).ok_or_else(|| {
                    prepare_gate_error(Error::InvalidTransaction, "secondary_state_missing")
                })?;
                let bytes = encode(state)
                    .map_err(|error| prepare_gate_error(error, "secondary_state_encode"))?;
                state_bytes = state_bytes.checked_add(bytes.len()).ok_or_else(|| {
                    prepare_gate_error(Error::InvalidTransaction, "secondary_state_size_overflow")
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
    Ok((call_counts, secondary_states))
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
    fn of_version(version: u32) -> Option<Self> {
        [
            Self::Single,
            Self::ComposedCallee,
            Self::PairCaller,
            Self::PairCallee,
        ]
        .into_iter()
        .find(|kind| kind.version() == version)
    }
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
pub use outcome::{Absence, CheckpointEvidence, ObservationReport, OutcomeEvidence};

#[cfg(test)]
pub(crate) mod tests;

mod public_reference;
pub use public_reference::PublicTransactionReference;
mod attempt;
pub use attempt::SubmissionAttempt;
#[cfg(test)]
use attempt::journal_valid;
