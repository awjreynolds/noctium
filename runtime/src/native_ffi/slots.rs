use crate::{
    artifacts,
    proof::{PreparedProof, TrustedParameters},
    witness_execution::{WitnessExecution, WitnessProof, WitnessProvedCall},
};
use coin_structure::contract::ContractAddress;
use ledger::structure::LedgerState;
use onchain_runtime::state::EntryPointBuf;
use std::{
    path::PathBuf,
    sync::{Arc, Mutex},
};
use transient_crypto::curve::Fr;
use zeroize::Zeroizing;

pub(super) enum Phase {
    Pending,
    Complete(Vec<u8>),
    Cancelled,
}

pub(super) struct Session {
    pub(super) prepared: Option<Arc<PreparedProof>>,
    pub(super) parameters: Option<Arc<TrustedParameters>>,
    pub(super) payload: Zeroizing<Vec<u8>>,
    pub(super) request_id: u64,
    pub(super) capability: String,
    pub(super) manifest: String,
    pub(super) max_response: usize,
    pub(super) phase: Phase,
    pub(super) local_started: bool,
    pub(super) proved: Option<crate::proof::ProvedIntent>,
    pub(super) deployment: Option<crate::proof::ProvedNativeIntent>,
    pub(super) client_started: [bool; 2],
    pub(super) source_runtime: Option<crate::host::Runtime>,
    pub(super) witness_context: Option<u64>,
}

pub(super) struct TargetContext {
    pub(super) bundle_directory: PathBuf,
    pub(super) target: Arc<crate::proof::WitnessTarget>,
    pub(super) reservation: Option<ProofReservation>,
}

pub(super) struct CompositionOwner {
    pub(super) bundle: artifacts::VerifiedBundle,
    pub(super) parameters: TrustedParameters,
    pub(super) entry_point: EntryPointBuf,
    pub(super) circuit: crate::CheckedCircuit,
    pub(super) execution: crate::Execution,
    pub(super) snapshot: LedgerState<crate::Db>,
    pub(super) address: ContractAddress,
    pub(super) communication_commitment_rand: Fr,
    pub(super) ttl: u64,
    pub(super) proved: bool,
}

pub(super) struct CompositionOwnerSlot {
    pub(super) owner: Arc<Mutex<CompositionOwner>>,
    pub(super) busy: bool,
}

pub(super) struct ContractTargetSlot {
    pub(super) target: Arc<crate::proof::WitnessContractTarget>,
    #[cfg(feature = "localnet")]
    pub(super) journal_directory: PathBuf,
    pub(super) busy: bool,
    pub(super) deployment_started: bool,
}

pub(super) struct ContractStateSlot {
    pub(super) current: Option<crate::proof::CurrentStateContext>,
    pub(super) busy: bool,
}

pub(super) struct ContractWitness {
    pub(super) target_token: u64,
    pub(super) target: Arc<crate::proof::WitnessContractTarget>,
    pub(super) execution: Option<WitnessExecution>,
    pub(super) proof: Option<WitnessProof>,
    pub(super) proved_call: Option<WitnessProvedCall>,
    pub(super) parameters: Option<TrustedParameters>,
}

pub(super) struct ContractWitnessSlot {
    pub(super) witness: Option<ContractWitness>,
    pub(super) busy: bool,
    pub(super) target_token: u64,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ProofReservation {
    pub(super) session: u64,
    pub(super) request_id: u64,
}

pub(super) struct Private {
    pub(super) bytes: Zeroizing<Vec<u8>>,
    pub(super) owner: u64,
}

// Phase-B tokens carry typed Rust service objects, never caller-claimed receipt fields.
#[derive(Clone)]
pub(crate) struct ServiceRequest {
    pub owner: u64,
    pub request: Arc<crate::native_client::Request>,
}

pub(super) struct ServiceResponse {
    pub(super) owner: u64,
    pub(super) request_id: u64,
    pub(super) value: Option<crate::native_client::ServiceReply>,
    pub(super) retry: bool,
}

pub struct PendingCall {
    pub proved: crate::proof::ProvedIntent,
    pub policy: crate::client::NetworkPolicy,
    pub height: u64,
    pub block: String,
    pub(super) summary: Vec<u8>,
    pub(super) outputs: Zeroizing<Vec<u8>>,
}
