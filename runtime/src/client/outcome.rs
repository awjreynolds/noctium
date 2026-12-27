//! Outcomes of a submitted attempt that have no acceptable receipt, and the evidence for them.
use super::{
    BoundTransaction, CONTRACT_SEGMENT, ChainIdentity, Error, FinalizedReceipt, Observation,
    PartialReceipt, ReceiptCheckReason, Result, canonical_hash, encode, require,
};
use crate::{Db, funding::SealedTransaction};
use ledger::structure::{ContractAction, ProofMarker, Signature, StandardTransaction, Transaction};
use onchain_runtime::state::ContractState;
use serde::{Deserialize, Serialize};
use serialize::tagged_deserialize;
use std::collections::BTreeMap;
use transient_crypto::commitment::PureGeneratorPedersen;

type SealedStandard = StandardTransaction<Signature, ProofMarker, PureGeneratorPedersen, Db>;

/// Clock error, in seconds, that the development runtime gives every block's ledger context.
pub(crate) const BLOCK_TIME_ERROR: u32 = 30;
/// How far, in seconds, a relayed block time may be ahead of the host clock: the block time error
/// plus 30 seconds for the host clock itself.
pub(crate) const HOST_CLOCK_TOLERANCE: u64 = 60;
/// No block time in seconds is this large before the year 5138. One in milliseconds is.
const MAX_BLOCK_TIME: u64 = 100_000_000_000;

/// A finalized block that holds a transaction, as the chain reported it.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Inclusion {
    pub chain: ChainIdentity,
    pub block_hash: String,
    pub height: u64,
    pub finalized_hash: String,
    pub finalized_height: u64,
}

/// A finalized range without the attempt. The reporter read every block after `after_height` up to
/// the finalized block that this names. It decoded every transaction and found neither the exact
/// bytes nor the contract intent. `block_time` is the time of the last block in whole seconds.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub struct Absence {
    pub chain: ChainIdentity,
    pub after_height: u64,
    pub finalized_hash: String,
    pub finalized_height: u64,
    pub block_time: u64,
}

/// A final outcome without an acceptable receipt. The client checks each one against its bound
/// transaction. It cannot check that the reported blocks are final, or that an absence is true.
#[derive(Clone, Serialize)]
#[serde(
    tag = "status",
    rename_all = "camelCase",
    rename_all_fields = "camelCase"
)]
pub enum OutcomeEvidence {
    /// The attempt expired. Only the client's own adapter can end an attempt with this.
    Expired {
        absence: Absence,
    },
    /// An applied transaction with other bytes. `transaction` is its hex.
    Merged {
        transaction: String,
        inclusion: Inclusion,
    },
    Superseded {
        receipt: FinalizedReceipt,
    },
    /// `checkpoint` is present exactly when the call has a checkpoint. It has no wire form, because
    /// a client cannot check another process's replay.
    FailedInPart {
        receipt: FinalizedReceipt,
        #[serde(skip)]
        checkpoint: Option<CheckpointEvidence>,
    },
}

/// The replayed segment results of a call with a checkpoint, and its state directly after them.
#[derive(Clone)]
pub struct CheckpointEvidence {
    pub(crate) segments: BTreeMap<u16, bool>,
    pub(crate) entrypoint: Vec<u8>,
    pub(crate) after_transaction: Vec<u8>,
}

/// Everything that one observation of the finalized chain can report.
#[derive(Clone)]
pub enum ObservationReport {
    Pending,
    Finalized(FinalizedReceipt),
    Partial(PartialReceipt),
    Outcome(OutcomeEvidence),
}

impl BoundTransaction {
    /// Check evidence from an untyped relay. `host_time` is the client's own clock in whole seconds.
    ///
    /// The client cannot check that an absence is true, so a relayed expiry is only a report. The
    /// transaction may still land, and a later exact receipt decides.
    pub(crate) fn check_relayed_outcome(
        &self,
        evidence: &OutcomeEvidence,
        host_time: u64,
    ) -> Result<Observation> {
        match evidence {
            OutcomeEvidence::Expired { absence } => {
                require(
                    absence.block_time <= host_time.saturating_add(HOST_CLOCK_TOLERANCE),
                    Error::Receipt,
                )?;
                self.check_absence(absence)?;
                Ok(Observation::ReportedExpired)
            }
            // These states describe a full success, which contradicts the reported failure.
            OutcomeEvidence::FailedInPart { receipt, .. }
                if receipt.contract_state == self.data.expected_state
                    && receipt.secondary_states == self.data.secondary_states =>
            {
                Err(Error::Receipt)
            }
            _ => self.check_outcome(evidence),
        }
    }

    /// Check evidence from the client's own chain adapter before anything acts on it.
    pub(crate) fn check_outcome(&self, evidence: &OutcomeEvidence) -> Result<Observation> {
        match evidence {
            OutcomeEvidence::Expired { absence } => {
                self.check_absence(absence)?;
                Ok(Observation::Rejected)
            }
            OutcomeEvidence::Merged {
                transaction,
                inclusion,
            } => {
                self.check_inclusion(inclusion)
                    .map_err(ReceiptCheckReason::client_error)?;
                self.check_merged(transaction)?;
                Ok(Observation::Merged)
            }
            OutcomeEvidence::Superseded { receipt } => {
                self.check_superseded(receipt)?;
                Ok(Observation::Superseded)
            }
            OutcomeEvidence::FailedInPart {
                receipt,
                checkpoint,
            } => {
                self.check_failed_in_part(receipt, checkpoint.as_ref())?;
                Ok(Observation::FailedInPart)
            }
        }
    }

    /// A call with a checkpoint can also succeed in part. Its receipt alone cannot tell.
    fn check_failed_in_part(
        &self,
        receipt: &FinalizedReceipt,
        checkpoint: Option<&CheckpointEvidence>,
    ) -> Result<()> {
        let Some(checkpoint) = checkpoint else {
            require(self.data.checkpoint.is_none(), Error::Receipt)?;
            return self
                .check_receipt_identity_detailed(receipt)
                .map_err(ReceiptCheckReason::client_error);
        };
        let partial = PartialReceipt {
            receipt: receipt.clone(),
            segments: checkpoint.segments.clone(),
            entrypoint: checkpoint.entrypoint.clone(),
        };
        match self.classify_partial(partial, &checkpoint.after_transaction)? {
            Observation::FailedInPart => Ok(()),
            _ => Err(Error::Receipt),
        }
    }

    fn check_absence(&self, absence: &Absence) -> Result<()> {
        self.data.policy.check(&absence.chain)?;
        require(
            absence.after_height == self.data.after_height
                && absence.finalized_height > absence.after_height
                && canonical_hash(&absence.finalized_hash)
                && absence.block_time <= MAX_BLOCK_TIME
                && self.expired_at(absence.block_time)?,
            Error::Receipt,
        )
    }

    fn check_merged(&self, transaction: &str) -> Result<()> {
        let bytes = hex::decode(transaction).map_err(|_| Error::Receipt)?;
        let merged = tagged_deserialize(bytes.as_slice()).map_err(|_| Error::Receipt)?;
        require(
            encode(&merged)? == bytes && bytes != self.bytes() && self.intent_is_in(&merged),
            Error::Receipt,
        )
    }

    /// Exactly a contract state may differ from the prediction. Each reported one must decode.
    fn check_superseded(&self, receipt: &FinalizedReceipt) -> Result<()> {
        match self.check_receipt_detailed(receipt) {
            Err(ReceiptCheckReason::PrimaryState | ReceiptCheckReason::SecondaryState) => {}
            Err(other) => return Err(other.client_error()),
            Ok(()) => return Err(Error::Receipt),
        }
        let mut states = receipt.secondary_states.values();
        let decodes =
            |bytes: &Vec<u8>| tagged_deserialize::<ContractState<Db>>(bytes.as_slice()).is_ok();
        require(
            receipt
                .secondary_states
                .keys()
                .eq(self.data.secondary_states.keys())
                && decodes(&receipt.contract_state)
                && states.all(decodes),
            Error::Receipt,
        )
    }

    /// Whether no block at or after `block_time` can accept the contract intent.
    pub(crate) fn expired_at(&self, block_time: u64) -> Result<bool> {
        Ok(block_time > self.last_block_time()?)
    }

    /// The latest block time that can still accept the contract intent, in whole seconds. The
    /// pinned ledger refuses the intent in every block with `ttl < tblock`, without any tolerance
    /// (`ttl_check_weak` and `ReplayProtectionState::apply_member`). The block time error is an
    /// extra margin.
    pub(crate) fn last_block_time(&self) -> Result<u64> {
        let sealed = self.sealed()?;
        let contract = sealed.intents.get(&CONTRACT_SEGMENT);
        let ttl = contract.ok_or(Error::InvalidTransaction)?.ttl.to_secs();
        Ok(ttl.saturating_add(BLOCK_TIME_ERROR.into()))
    }

    /// Whether the transaction has a guaranteed part besides its fee: a call before its checkpoint,
    /// or a token movement. The ledger applies that part of every transaction that it includes,
    /// also when the rest fails.
    pub fn has_guaranteed_part(&self) -> Result<bool> {
        let sealed = self.sealed()?;
        let in_intent = sealed.intents.iter().any(|item| {
            let intent = &item.1;
            intent.guaranteed_unshielded_offer.is_some()
                || intent.actions.iter_deref().any(|action| match action {
                    ContractAction::Call(call) => call
                        .guaranteed_transcript
                        .as_ref()
                        .is_some_and(|transcript| !transcript.program.is_empty()),
                    // The ledger applies these in the fallible part only.
                    ContractAction::Deploy(_) | ContractAction::Maintain(_) => false,
                })
        });
        Ok(sealed.guaranteed_coins.is_some() || in_intent)
    }

    fn sealed(&self) -> Result<SealedStandard> {
        let sealed: SealedTransaction =
            tagged_deserialize(self.bytes()).map_err(|_| Error::InvalidTransaction)?;
        let Transaction::Standard(sealed) = sealed else {
            return Err(Error::InvalidTransaction);
        };
        Ok(sealed)
    }

    /// Find this transaction's contract intent in another one. Anyone can merge two sealed
    /// transactions. That keeps every intent and changes the bytes and the transaction hash.
    pub(crate) fn intent_is_in(&self, other: &SealedTransaction) -> bool {
        let Transaction::Standard(other) = other else {
            return false;
        };
        other.intents.iter().any(|item| {
            let intent = item.1.erase_proofs().erase_signatures();
            hex::encode(intent.intent_hash(CONTRACT_SEGMENT).0.0) == self.data.intent_id
        })
    }

    pub(super) fn check_inclusion(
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
}
