//! Opt-in host adapter. Every endpoint, network policy, deadline and wallet seed is explicit.
mod codec;
mod contract_state;
mod error;
mod headers;
mod image;
#[path = "localnet_store.rs"]
pub mod journal;
mod metadata;
mod node;
#[cfg(test)]
mod observation_tests;
mod observed;
mod proof_cache;
mod replay;
mod rpc;
mod shielded_call;
#[cfg(test)]
pub(crate) mod stub_node;
#[cfg(test)]
mod tests;

use crate::client::{
    Absence, BoundTransaction, CheckpointEvidence, FinalizedReceipt, Inclusion, NetworkPolicy,
    Observation, ObservationReport, OutcomeEvidence, PartialReceipt, ReceiptCheckReason, Snapshot,
};
use base_crypto::{hash::HashOutput, time::Timestamp};
use codec::{hash_text, hex_bytes, native_decode};
use coin_structure::contract::ContractAddress;
pub use contract_state::FinalizedContractState;
pub use error::{Error, WitnessPreparationError};
use error::{Result, check};
use headers::{block_number, check_observed_head, validate_finalized_tip, validate_parent};
pub use image::DEVELOPMENT_GENESIS;
pub use metadata::Metadata;
use metadata::{field, midnight_events, scale_bytes, took_effect, variant};
pub use node::Node;
pub use observed::{ObservedInclusion, ObservedSnapshot};
pub use proof_cache::ProofCache;
use replay::{PartialReplay, ReplayTransaction, cache_matches};
pub use rpc::Rpc;
use scale_value::Value as ScaleValue;
use serde_json::{Value as Json, json};
use std::{cell::RefCell, collections::BTreeMap};

impl Node {
    /// Public auditing reuses receipt verification without creating a submitting attempt.
    pub fn observe_public_reference(
        &self,
        reference: &crate::client::PublicTransactionReference,
    ) -> Result<Option<crate::client::FinalizedReceipt>> {
        self.finalized_receipt(&reference.bound_view())
    }
    /// Submit the exact bytes already sealed by the development host's approval service.
    pub async fn submit_development_reference(
        &self,
        reference: &crate::client::PublicTransactionReference,
        approved: &crate::funding::SealedTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        use crate::client::HostFailure;

        if self.policy.genesis != DEVELOPMENT_GENESIS {
            return Err(HostFailure);
        }
        let bound = reference.development_submission_view()?;
        let mut sealed = Vec::new();
        serialize::tagged_serialize(approved, &mut sealed).map_err(|_| HostFailure)?;
        if bound.policy() != &self.policy || bound.bytes() != sealed.as_slice() {
            return Err(HostFailure);
        }
        crate::client::ChainAdapter::submit(self, &bound).await
    }
    pub fn observed_snapshot(&self) -> Result<ObservedSnapshot> {
        Ok(ObservedSnapshot {
            observer: self.observer.clone(),
            snapshot: self.sync()?,
        })
    }

    pub async fn observe_attempt_once(
        &self,
        attempt: &mut crate::client::SubmissionAttempt,
        runtime: &mut crate::host::Runtime,
        store: &impl crate::client::JournalStore,
    ) -> std::result::Result<
        Option<crate::client::ObservedReceipt<ObservedInclusion>>,
        crate::client::Error,
    > {
        use crate::client::ObservedReceipt;
        Ok(match attempt.observe_once(runtime, self, store).await? {
            Some(ObservedReceipt::Full(receipt)) => {
                let inclusion = ObservedInclusion {
                    observer: self.observer.clone(),
                    receipt: std::sync::Arc::new(receipt),
                };
                attempt.saved_inclusion = Some(inclusion.clone());
                Some(ObservedReceipt::Full(inclusion))
            }
            Some(ObservedReceipt::Partial(receipt)) => Some(ObservedReceipt::Partial(receipt)),
            None => None,
        })
    }

    /// Prepare a completed typed witness against this node's verified finalized snapshot.
    /// The caller cannot supply a clock value or a replacement block context.
    pub fn prepare_contract_witness_proof(
        &self,
        execution: &mut crate::witness_execution::WitnessExecution,
        rng: &mut (impl rand::Rng + rand::CryptoRng),
    ) -> std::result::Result<crate::witness_execution::WitnessProof, WitnessPreparationError> {
        let snapshot = self.sync().map_err(WitnessPreparationError::Node)?;
        execution
            .prepare_contract_proof_with_snapshot(&snapshot, &self.policy, rng)
            .map_err(WitnessPreparationError::Witness)
    }

    /// Observe a bound transaction at one canonical finalized block. `None` means that it can
    /// still land. Every other outcome without a complete receipt is an error, so that a caller
    /// never waits for a transaction that another one already carried into a block.
    pub fn finalized_receipt(
        &self,
        transaction: &BoundTransaction,
    ) -> Result<Option<FinalizedReceipt>> {
        match self.finalized_report(transaction)? {
            ObservationReport::Pending => Ok(None),
            ObservationReport::Finalized(receipt) => Ok(Some(receipt)),
            ObservationReport::Outcome(OutcomeEvidence::Superseded { receipt }) => transaction
                .check_receipt_detailed(&receipt)
                .map(|()| Some(receipt))
                .map_err(Error::ReceiptRejected),
            ObservationReport::Partial(_) | ObservationReport::Outcome(_) => Err(Error::Replay),
        }
    }
    /// Report a public transaction to a client in another process, with the evidence that the
    /// client checks. A report for a bare reference never holds a checkpoint result.
    pub fn report_public_reference(
        &self,
        reference: &crate::client::PublicTransactionReference,
    ) -> Result<ObservationReport> {
        self.finalized_report(&reference.bound_view())
    }
    fn finalized_observation(&self, transaction: &BoundTransaction) -> Result<Observation> {
        Ok(match self.finalized_report(transaction)? {
            ObservationReport::Pending => Observation::Pending,
            ObservationReport::Finalized(receipt) => Observation::Finalized(receipt),
            ObservationReport::Partial(receipt) => Observation::Partial(receipt),
            ObservationReport::Outcome(evidence) => transaction
                .check_outcome(&evidence)
                .map_err(|_| Error::Replay)?,
        })
    }
    /// Read the finalized blocks after the attempt's snapshot, up to the head or the first block
    /// that is too late for the attempt. Block times never decrease on one chain, so no later block
    /// can hold the attempt. A runtime upgrade after that block does not matter to this adapter,
    /// but an adapter that connects after the upgrade cannot observe the attempt at all.
    fn finalized_report(&self, transaction: &BoundTransaction) -> Result<ObservationReport> {
        let head = hash_text(&self.rpc.call("chain_getFinalizedHead", json!([]))?)?;
        let header = self
            .rpc
            .call("chain_getHeader", json!([format!("0x{head}")]))?;
        let height = block_number(&header)?;
        let known = self
            .cache
            .borrow()
            .as_ref()
            .map(|cache| (cache.height, cache.hash.clone()));
        check_observed_head(known, height, &head)?;
        let after = transaction.after_height();
        // The scan requires the same runtime code in every block that it reads.
        let first = if height > after {
            hash_text(&self.rpc.call("chain_getBlockHash", json!([after + 1]))?)?
        } else {
            head.clone()
        };
        let chain = self.rpc.chain_identity(&first, &self.policy.profile)?;
        transaction
            .policy()
            .check(&chain)
            .map_err(|_| Error::Network)?;
        self.check_runtime(&first)?;
        let expected = self.metadata.extrinsic(transaction.bytes())?;
        let last_time = transaction.last_block_time().map_err(|_| Error::State)?;
        let limit = height.min(after.saturating_add(self.max_replay_blocks));
        let mut previous = None;
        let mut exact = None;
        let mut search = IntentSearch::default();
        let mut expired = None;
        'scan: for numbers in ((after + 1)..=limit).collect::<Vec<_>>().chunks(40) {
            for (number, scanned) in numbers.iter().zip(self.scan_blocks(numbers)?) {
                let ScannedBlock {
                    hash,
                    block,
                    events,
                } = scanned?;
                check(
                    block_number(&block["block"]["header"])? == *number,
                    Error::Replay,
                )?;
                let parent = hash_text(&block["block"]["header"]["parentHash"])?;
                validate_parent(previous.as_deref(), &parent)?;
                previous = Some(hash.clone());
                let extrinsics = block["block"]["extrinsics"]
                    .as_array()
                    .ok_or(Error::Response)?;
                let inclusion = Inclusion {
                    chain: chain.clone(),
                    block_hash: hash.clone(),
                    height: *number,
                    finalized_hash: head.clone(),
                    finalized_height: height,
                };
                let applied =
                    self.exact_inclusion(transaction, &inclusion, extrinsics, &events, &expected)?;
                if let Some(report) = applied {
                    check(exact.replace(report).is_none(), Error::Replay)?;
                } else if exact.is_none() {
                    self.look_for_intent(&inclusion, extrinsics, &events, transaction, &mut search);
                }
                let time = self.block_time(extrinsics).map(|time| time.to_secs());
                if let Some(block_time) = time.filter(|time| *time > last_time) {
                    expired = Some(Absence {
                        chain: chain.clone(),
                        after_height: after,
                        finalized_hash: hash,
                        finalized_height: *number,
                        block_time,
                    });
                    break 'scan;
                }
            }
        }
        let last = match &expired {
            Some(absence) => absence.finalized_height,
            None => limit,
        };
        check(expired.is_some() || last == height, Error::Limit)?;
        if last == height {
            validate_finalized_tip(previous.as_deref(), &head)?;
        }
        settle_scan(exact, search, expired)
    }

    /// Classify the applied copy of the exact transaction in one block, if there is one.
    fn exact_inclusion(
        &self,
        transaction: &BoundTransaction,
        inclusion: &Inclusion,
        extrinsics: &[Json],
        events: &Json,
        expected: &[u8],
    ) -> Result<Option<ObservationReport>> {
        let copies = exact_copies(extrinsics, expected);
        if copies.is_empty() {
            return Ok(None);
        }
        let events = self.metadata.events(&hex_bytes(events)?)?;
        let Some(index) = applied_copy(&events, &copies)? else {
            return Ok(None);
        };
        self.classify_inclusion(transaction, inclusion.clone(), index, &events, expected)
            .map(Some)
    }

    /// The time that a block's ledger context has, in whole seconds. `None` when it is unreadable.
    fn block_time(&self, extrinsics: &[Json]) -> Option<Timestamp> {
        let (time, _) = self.transactions(extrinsics, None, false).ok()?;
        (time > Timestamp::from_secs(0)).then_some(time)
    }

    /// Fetch canonical blocks and their events by number. A block of another runtime is an error at
    /// its own place, because a scan can end before it.
    fn scan_blocks(&self, numbers: &[u64]) -> Result<Vec<Result<ScannedBlock>>> {
        let mut queries = Vec::new();
        for number in numbers {
            queries.push(("chain_getBlockHash".into(), json!([number])));
        }
        let hashes = self
            .rpc
            .batch(&queries)?
            .iter()
            .map(hash_text)
            .collect::<Result<Vec<_>>>()?;
        let mut queries = Vec::new();
        for hash in &hashes {
            queries.push(("chain_getBlock".into(), json!([format!("0x{hash}")])));
            queries.push((
                "state_getStorage".into(),
                json!([
                    "0x26aa394eea5630e07c48ae0c9558cef780d41e5e16056765bc8461851072c9d7",
                    format!("0x{hash}")
                ]),
            ));
            queries.push((
                "state_getStorageHash".into(),
                json!(["0x3a636f6465", format!("0x{hash}")]),
            ));
        }
        let rows = self.rpc.batch(&queries)?;
        let mut blocks = Vec::new();
        for (hash, rows) in hashes.into_iter().zip(rows.as_chunks::<3>().0) {
            let same_runtime = hash_text(&rows[2])? == self.runtime_code;
            blocks.push(check(same_runtime, Error::Metadata).map(|()| ScannedBlock {
                hash,
                block: rows[0].clone(),
                events: rows[1].clone(),
            }));
        }
        Ok(blocks)
    }

    /// Classify an applied copy of the exact transaction from its events and the block's states.
    fn classify_inclusion(
        &self,
        transaction: &BoundTransaction,
        inclusion: Inclusion,
        index: usize,
        events: &ScaleValue<u32>,
        extrinsic: &[u8],
    ) -> Result<ObservationReport> {
        let partial = check_outcome_events(transaction, events, index)?;
        let mut secondary_states = BTreeMap::new();
        for address in transaction.secondary_states().keys() {
            let state = self.contract_state_at(address, &inclusion.block_hash)?;
            secondary_states.insert(address.clone(), state);
        }
        use blake2::Digest;
        let digest = blake2::Blake2b::<blake2::digest::consts::U32>::digest(extrinsic);
        let receipt = FinalizedReceipt {
            chain: self
                .rpc
                .chain_identity(&inclusion.block_hash, &self.policy.profile)?,
            contract_state: self
                .contract_state_at(transaction.contract_address(), &inclusion.block_hash)?,
            block_hash: inclusion.block_hash,
            height: inclusion.height,
            finalized_hash: inclusion.finalized_hash,
            finalized_height: inclusion.finalized_height,
            extrinsic_hash: hex::encode(digest),
            extrinsic_index: index as u32,
            transaction_id: transaction.transaction_id().into(),
            intent_id: transaction.intent_id().into(),
            contract_address: transaction.contract_address().into(),
            event: transaction.event(),
            secondary_states,
        };
        if !partial {
            return applied_report(transaction, receipt);
        }
        let Some(entrypoint) = transaction.checkpoint_entrypoint() else {
            return Ok(ObservationReport::Outcome(OutcomeEvidence::FailedInPart {
                receipt,
                checkpoint: None,
            }));
        };
        let (segments, after_transaction) = self.replay_partial(transaction, &receipt)?;
        let partial = PartialReceipt {
            receipt,
            segments,
            entrypoint: entrypoint.to_vec(),
        };
        let classified = transaction
            .classify_partial(partial.clone(), &after_transaction)
            .map_err(|_| Error::Response)?;
        if let Observation::Partial(receipt) = classified {
            return Ok(ObservationReport::Partial(receipt));
        }
        Ok(ObservationReport::Outcome(OutcomeEvidence::FailedInPart {
            receipt: partial.receipt,
            checkpoint: Some(CheckpointEvidence {
                segments: partial.segments,
                entrypoint: partial.entrypoint,
                after_transaction,
            }),
        }))
    }

    /// The outcome event carries the transaction hash only. Replay the exact signed bytes in the
    /// canonical block to recover the segment results and the state directly after them.
    fn replay_partial(
        &self,
        transaction: &BoundTransaction,
        receipt: &FinalizedReceipt,
    ) -> Result<(BTreeMap<u16, bool>, Vec<u8>)> {
        let address = ContractAddress(HashOutput(
            hex::decode(transaction.contract_address())
                .map_err(|_| Error::Response)?
                .try_into()
                .map_err(|_| Error::Response)?,
        ));
        let mut replay = PartialReplay {
            transaction: transaction.bytes(),
            address,
            partial: true,
            result: None,
            #[cfg(test)]
            logs: None,
        };
        let mut cache = self
            .cache
            .borrow()
            .as_ref()
            .filter(|cache| cache.height < receipt.height)
            .cloned();
        self.replay_to(&receipt.block_hash, &mut cache, Some(&mut replay))?;
        replay.result.ok_or(Error::Replay)
    }

    /// Look in one block for transactions that carry the contract intent.
    fn look_for_intent(
        &self,
        inclusion: &Inclusion,
        extrinsics: &[Json],
        events: &Json,
        transaction: &BoundTransaction,
        search: &mut IntentSearch,
    ) {
        let events = match hex_bytes(events).and_then(|events| self.metadata.events(&events)) {
            Ok(events) => events,
            Err(error) => return search.note(Err(error)),
        };
        for (index, encoded) in extrinsics.iter().enumerate() {
            search.note(self.carried_intent(inclusion, index, encoded, &events, transaction));
        }
    }

    fn carried_intent(
        &self,
        inclusion: &Inclusion,
        index: usize,
        encoded: &Json,
        events: &ScaleValue<u32>,
        transaction: &BoundTransaction,
    ) -> Result<CarriedIntent> {
        let (_, native) = self.transactions(std::slice::from_ref(encoded), None, false)?;
        let [ReplayTransaction::Native(native)] = native.as_slice() else {
            // Another call or a signed extrinsic can carry an unread ledger transaction. It matters
            // only when the ledger reported an outcome for it.
            check(!took_effect(events, index)?, Error::Metadata)?;
            return Ok(CarriedIntent::No);
        };
        if !transaction.intent_is_in(&native_decode(native)?) {
            return Ok(CarriedIntent::No);
        }
        if took_effect(events, index)? {
            Ok(CarriedIntent::Applied(Box::new(OutcomeEvidence::Merged {
                transaction: hex::encode(native),
                inclusion: inclusion.clone(),
            })))
        } else {
            Ok(CarriedIntent::NotApplied)
        }
    }
}

/// One canonical block as the node returned it. Its events are still encoded.
struct ScannedBlock {
    hash: String,
    block: Json,
    events: Json,
}

/// Whether one extrinsic carries the contract intent, and whether the ledger applied it.
enum CarriedIntent {
    No,
    NotApplied,
    Applied(Box<OutcomeEvidence>),
}

/// The search for the contract intent in transactions other than an applied exact copy.
#[derive(Default)]
struct IntentSearch {
    merged: Option<OutcomeEvidence>,
    not_applied: bool,
    failure: Option<Error>,
}
impl IntentSearch {
    /// Add one extrinsic's result. An applied match is conclusive. The first failure remains
    /// otherwise, because an extrinsic that did not decode could hold the intent.
    fn note(&mut self, next: Result<CarriedIntent>) {
        match next {
            Ok(CarriedIntent::No) => {}
            Ok(CarriedIntent::NotApplied) => self.not_applied = true,
            Ok(CarriedIntent::Applied(evidence)) => self.merged = Some(*evidence),
            Err(error) => {
                self.failure.get_or_insert(error);
            }
        }
    }
}

fn exact_copies(extrinsics: &[Json], expected: &[u8]) -> Vec<usize> {
    let mut copies = Vec::new();
    for (index, encoded) in extrinsics.iter().enumerate() {
        if hex_bytes(encoded).is_ok_and(|bytes| bytes == expected) {
            copies.push(index);
        }
    }
    copies
}

/// Select the copy that the ledger applied. A copy without `TxApplied` or `TxPartialSuccess`
/// changed no ledger state, so it is no inclusion, exactly as for a merged intent. Skipping it is
/// safe because the attempt stays pending: the same bytes may still be applied in a later block,
/// and ledger replay protection keeps them from being applied twice.
fn applied_copy(events: &ScaleValue<u32>, copies: &[usize]) -> Result<Option<usize>> {
    let mut applied = None;
    for &index in copies {
        if took_effect(events, index)? {
            check(applied.replace(index).is_none(), Error::Replay)?;
        }
    }
    Ok(applied)
}

/// An applied copy of the exact transaction settles the attempt. Other transactions, including
/// ones that this build cannot decode, matter only when there is no such copy. `expired` ends the
/// attempt only when every scanned extrinsic was read and none of them carries the intent.
fn settle_scan(
    exact: Option<ObservationReport>,
    search: IntentSearch,
    expired: Option<Absence>,
) -> Result<ObservationReport> {
    if let Some(report) = exact {
        return Ok(report);
    }
    if let Some(evidence) = search.merged {
        return Ok(ObservationReport::Outcome(evidence));
    }
    if let Some(error) = search.failure {
        return Err(error);
    }
    Ok(match expired {
        Some(absence) if !search.not_applied => {
            ObservationReport::Outcome(OutcomeEvidence::Expired { absence })
        }
        _ => ObservationReport::Pending,
    })
}

/// Check the pallet events of an applied transaction. Returns whether it succeeded only in part.
fn check_outcome_events(
    transaction: &BoundTransaction,
    events: &ScaleValue<u32>,
    index: usize,
) -> Result<bool> {
    let mut partial = None;
    let mut contract = transaction.contract_event_counts();
    for event in midnight_events(events, index)? {
        let (name, _) = variant(event)?;
        if name == "TxRejected" {
            return Err(Error::Replay);
        }
        if !matches!(
            name,
            "TxApplied" | "TxPartialSuccess" | "ContractCall" | "ContractDeploy"
        ) {
            continue;
        }
        let tx_hash = scale_bytes(field(event, "tx_hash").ok_or(Error::Metadata)?)?;
        check(
            hex::encode(tx_hash) == transaction.transaction_id(),
            Error::Response,
        )?;
        if matches!(name, "TxApplied" | "TxPartialSuccess") {
            check(
                partial.replace(name == "TxPartialSuccess").is_none(),
                Error::Replay,
            )?;
            continue;
        }
        let expected_event = match transaction.event() {
            crate::client::ContractEvent::Deploy => "ContractDeploy",
            crate::client::ContractEvent::Call => "ContractCall",
            crate::client::ContractEvent::Maintain => return Err(Error::Replay),
        };
        check(name == expected_event, Error::Response)?;
        let address: coin_structure::contract::ContractAddress = native_decode(&scale_bytes(
            field(event, "contract_address").ok_or(Error::Metadata)?,
        )?)?;
        let count = contract
            .get_mut(&hex::encode(address.0.0))
            .filter(|count| **count > 0)
            .ok_or(Error::Response)?;
        *count -= 1;
    }
    let partial = partial.ok_or(Error::Replay)?;
    if !partial {
        check(contract.values().all(|&count| count == 0), Error::Replay)?;
    }
    Ok(partial)
}

// Pool refusal after an unknown broadcast does not establish absence of ledger effects.
fn pool_submission(
    code: Option<i64>,
    observe: impl FnOnce() -> Result<Observation>,
) -> crate::client::Submission {
    let landed = || {
        matches!(
            observe(),
            Ok(Observation::Finalized(_) | Observation::Partial(_))
        )
    };
    if code == Some(1013) || (matches!(code, Some(1010..=1016)) && landed()) {
        crate::client::Submission::Broadcast
    } else {
        crate::client::Submission::Uncertain
    }
}

impl crate::client::ChainAdapter for Node {
    async fn snapshot(&self) -> std::result::Result<Snapshot, crate::client::HostFailure> {
        self.sync().map_err(|_| crate::client::HostFailure)
    }
    async fn submit(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Submission, crate::client::HostFailure> {
        use crate::client::{HostFailure, Submission};
        let at = hash_text(
            &self
                .rpc
                .call("chain_getFinalizedHead", json!([]))
                .map_err(|_| HostFailure)?,
        )
        .map_err(|_| HostFailure)?;
        self.policy
            .check(
                &self
                    .rpc
                    .chain_identity(&at, &self.policy.profile)
                    .map_err(|_| HostFailure)?,
            )
            .map_err(|_| HostFailure)?;
        self.check_runtime(&at).map_err(|_| HostFailure)?;
        let metadata = self.rpc.metadata(&at).map_err(|_| HostFailure)?;
        let extrinsic = metadata
            .extrinsic(transaction.bytes())
            .map_err(|_| HostFailure)?;
        let response = match self.rpc.send(&json!({"jsonrpc":"2.0","id":1,"method":"author_submitExtrinsic","params":[format!("0x{}",hex::encode(&extrinsic))]})) { Ok(response) => response, Err(_) => return Ok(Submission::Uncertain) };
        if response["id"] != 1 || response["jsonrpc"] != "2.0" {
            return Ok(Submission::Uncertain);
        }
        if let Some(error) = response.get("error") {
            let code = error["code"].as_i64();
            return Ok(pool_submission(code, || {
                self.finalized_observation(transaction)
            }));
        }
        use blake2::Digest;
        let expected = hex::encode(blake2::Blake2b::<blake2::digest::consts::U32>::digest(
            &extrinsic,
        ));
        if hash_text(&response["result"]).ok().as_deref() == Some(expected.as_str()) {
            Ok(Submission::Broadcast)
        } else {
            Ok(Submission::Uncertain)
        }
    }
    async fn observe(
        &self,
        transaction: &crate::client::BoundTransaction,
    ) -> std::result::Result<crate::client::Observation, crate::client::HostFailure> {
        self.finalized_observation(transaction)
            .map_err(|_| crate::client::HostFailure)
    }
}

/// Every other receipt check has already passed when only a contract state differs, and the
/// transaction applied in full. The node reads each state at the end of the block, after any later
/// transaction in it.
fn applied_report(
    transaction: &BoundTransaction,
    receipt: FinalizedReceipt,
) -> Result<ObservationReport> {
    match transaction.check_receipt_detailed(&receipt) {
        Ok(()) => Ok(ObservationReport::Finalized(receipt)),
        Err(ReceiptCheckReason::PrimaryState | ReceiptCheckReason::SecondaryState) => {
            Ok(ObservationReport::Outcome(OutcomeEvidence::Superseded {
                receipt,
            }))
        }
        Err(reason) => Err(Error::ReceiptRejected(reason)),
    }
}

pub struct DevelopmentFunding<'a> {
    node: &'a Node,
    material: &'a crate::funding::DustMaterial,
    parameters: &'a crate::proof::TrustedParameters,
    policy: crate::funding::FeePolicy,
    rng: RefCell<Option<rand::rngs::StdRng>>,
    shielded: Option<shielded_call::ProvedOffers>,
}
impl<'a> DevelopmentFunding<'a> {
    pub fn new(
        node: &'a Node,
        material: &'a crate::funding::DustMaterial,
        parameters: &'a crate::proof::TrustedParameters,
        policy: crate::funding::FeePolicy,
        rng: rand::rngs::StdRng,
    ) -> Self {
        Self {
            node,
            material,
            parameters,
            policy,
            rng: RefCell::new(Some(rng)),
            shielded: None,
        }
    }
}
impl crate::client::FundingAdapter for DevelopmentFunding<'_> {
    async fn fund(
        &self,
        contract: &crate::proof::ProvedNativeIntent,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::UnsealedTransaction, crate::client::HostFailure> {
        use crate::client::HostFailure;
        policy.check(&snapshot.chain).map_err(|_| HostFailure)?;
        if *policy != self.node.policy {
            return Err(HostFailure);
        }
        let settle_mint = contract.guaranteed_unshielded_offer.is_some();
        if settle_mint {
            if self.shielded.is_some() {
                return Err(HostFailure);
            }
            crate::unshielded_mint::validate_user_output_offer(contract)
                .map_err(|_| HostFailure)?;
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
        let rng = self.rng.borrow_mut().take().ok_or(HostFailure)?;
        let wallet = crate::funding::DustFunding::new(secret, state);
        let funded = if let Some(shielded) = &self.shielded {
            wallet
                .fund_shielded_offers(
                    contract,
                    shielded.offers.clone(),
                    shielded.randomness,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        } else if settle_mint {
            wallet
                .fund_unshielded_mint(
                    contract,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        } else {
            wallet
                .fund(
                    contract,
                    &policy.network_id,
                    &snapshot.state.parameters,
                    self.material,
                    self.parameters,
                    snapshot.block.tblock,
                    self.policy,
                    rng,
                )
                .await
        }
        .map_err(|_| HostFailure)?;
        Ok(funded.native().clone())
    }

    async fn fund_unshielded_caller(
        &self,
        contract: &crate::proof::ProvedNativeIntent,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::UnsealedTransaction, crate::client::HostFailure> {
        use crate::client::HostFailure;

        if self.shielded.is_some() {
            return Err(HostFailure);
        }
        policy.check(&snapshot.chain).map_err(|_| HostFailure)?;
        if *policy != self.node.policy {
            return Err(HostFailure);
        }
        crate::unshielded_caller::validate_guaranteed_caller_offer(snapshot, contract)
            .map_err(|_| HostFailure)?;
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
        let rng = self.rng.borrow_mut().take().ok_or(HostFailure)?;
        let wallet = crate::funding::DustFunding::new(secret, state);
        let funded = wallet
            .fund_unshielded_caller(
                contract,
                snapshot,
                &policy.network_id,
                &snapshot.state.parameters,
                self.material,
                self.parameters,
                snapshot.block.tblock,
                self.policy,
                rng,
            )
            .await
            .map_err(|_| HostFailure)?;
        Ok(funded.native().clone())
    }
}
/// The caller supplies an explicit approval function and a fresh entropy owner.
pub struct ExplicitSeal<F> {
    approve: F,
    rng: RefCell<Option<rand::rngs::StdRng>>,
    unshielded_caller_key: Option<ledger::structure::SigningKey>,
}
impl<F> ExplicitSeal<F> {
    pub fn new(approve: F, rng: rand::rngs::StdRng) -> Self {
        Self {
            approve,
            rng: RefCell::new(Some(rng)),
            unshielded_caller_key: None,
        }
    }

    /// Opt in to signing the snapshot-checked contract caller offer after approval.
    pub fn with_unshielded_caller_key(mut self, key: ledger::structure::SigningKey) -> Self {
        self.unshielded_caller_key = Some(key);
        self
    }
}

fn sign_guaranteed_caller_offer(
    transaction: &mut crate::funding::UnsealedTransaction,
    snapshot: &Snapshot,
    key: &ledger::structure::SigningKey,
    rng: &mut rand::rngs::StdRng,
) -> std::result::Result<(), crate::client::HostFailure> {
    use crate::funding::CONTRACT_SEGMENT;
    use ledger::structure::Transaction;

    let Transaction::Standard(standard) = transaction else {
        return Err(crate::client::HostFailure);
    };
    let mut contract = (*standard
        .intents
        .get(&CONTRACT_SEGMENT)
        .ok_or(crate::client::HostFailure)?)
    .clone();
    crate::unshielded_caller::validate_guaranteed_caller_offer(snapshot, &contract)
        .map_err(|_| crate::client::HostFailure)?;
    let signature_count = contract
        .guaranteed_unshielded_offer
        .as_deref()
        .ok_or(crate::client::HostFailure)?
        .inputs
        .len();
    let signing_keys = vec![key.clone(); signature_count];
    contract = contract
        .sign(rng, CONTRACT_SEGMENT, &signing_keys, &[], &[])
        .map_err(|_| crate::client::HostFailure)?;
    standard.intents = standard.intents.insert(CONTRACT_SEGMENT, contract);
    Ok(())
}

impl<F: Fn(&crate::funding::UnsealedTransaction, &NetworkPolicy) -> bool>
    crate::client::SigningAdapter for ExplicitSeal<F>
{
    async fn approve_and_sign(
        &self,
        transaction: &crate::funding::UnsealedTransaction,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<crate::funding::SealedTransaction, crate::client::HostFailure> {
        policy
            .check(&snapshot.chain)
            .map_err(|_| crate::client::HostFailure)?;
        if !(self.approve)(transaction, policy) {
            return Err(crate::client::HostFailure);
        }
        let mut rng = self
            .rng
            .borrow_mut()
            .take()
            .ok_or(crate::client::HostFailure)?;
        let mut transaction = transaction.clone();
        if let Some(key) = &self.unshielded_caller_key {
            sign_guaranteed_caller_offer(&mut transaction, snapshot, key, &mut rng)?;
        }
        Ok(transaction.seal(rng))
    }
}
