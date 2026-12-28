//! Native proof ABI phase A plus explicit owned client tasks for phase B.
//! No foreign callback, stack frame or borrowed buffer survives an ABI call.
use crate::{
    abi_guard::{guard, guard_on_caller_stack, state_decode_status},
    artifacts,
    assembly::{CheckedNativeCall, CompositionOffer},
    proof::{CompositionDraft, CompositionMaterial, LocalProver, PreparedProof, TrustedParameters},
    witness_execution::{WitnessExecution, WitnessProof, WitnessProvedCall},
};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::LedgerState;
use onchain_runtime::{
    context::QueryContext,
    state::{ContractState, EntryPointBuf},
};
use rand::{Rng, SeedableRng, rngs::StdRng};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use serialize::{Deserializable, Serializable, Tagged, tagged_deserialize, tagged_serialize};
#[cfg(feature = "localnet")]
use std::time::Duration;
use std::{
    collections::BTreeMap,
    path::PathBuf,
    sync::{Arc, LockResult, Mutex, MutexGuard, OnceLock, PoisonError},
};
use storage::arena::Sp;
use transient_crypto::curve::Fr;
use zeroize::{Zeroize, Zeroizing};

pub const OK: i32 = 0;
pub const INVALID_ARGUMENT: i32 = 1;
pub const INVALID_HANDLE: i32 = 2;
pub const INVALID_STATE: i32 = 3;
pub const INVALID_RESPONSE: i32 = 4;
pub const LIMIT: i32 = 5;
pub const INTERNAL: i32 = 6;
pub const BUFFER_TOO_SMALL: i32 = 7;
/// The bytes given as the chain's current ledger parameters are empty or malformed.
pub const INVALID_CHAIN_PARAMETERS: i32 = 8;
pub const MISSING_INTENT_SHA256: i32 = 9;
pub const INTENT_SHA256_MISMATCH: i32 = 10;
// Real retained claim: 456,374 private request bytes, 3,852 response bytes, 4,433 attached bytes.
pub const MAX_BYTES: usize = 1_048_576;
/// Maximum tagged ContractState snapshot accepted at native and proof boundaries.
/// The admission test measures 1 MiB of raw OpaqueBytes across FAB map chunks plus
/// tagged state metadata at 1,053,037 bytes. Plan schema has a separate 1 MiB limit.
pub const MAX_CONTRACT_STATE_BYTES: usize = 2 * 1_048_576;
const MAX_DESCRIPTOR: usize = 65_536;
const MAX_RECOVERY_CONTEXT: usize = 1_200_000;
const MAX_SESSIONS: usize = 8;
const MAX_RESULTS: usize = 64;
const MAX_PRIVATE: usize = 16;
const MAX_WORK: usize = 2;
const OPERATION: &str = "native.prove.v1";

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Begin {
    abi_version: u32,
    profile: String,
    bundle_directory: PathBuf,
    trusted_manifest_sha256: String,
    proof_parameters_sha256: String,
    k: u8,
    ttl: u64,
    proof_service_capability: String,
    max_response_bytes: usize,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct WitnessTargetBegin {
    abi_version: u32,
    profile: String,
    bundle_directory: PathBuf,
    trusted_manifest_sha256: String,
    proof_parameters_sha256: String,
    k: u8,
    ttl: u64,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct WitnessProofBegin {
    abi_version: u32,
    profile: String,
    trusted_manifest_sha256: String,
    proof_parameters_sha256: String,
    k: u8,
    ttl: u64,
    proof_service_capability: String,
    max_response_bytes: usize,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct CompositionOwnerBegin {
    abi_version: u32,
    profile: String,
    bundle_directory: PathBuf,
    trusted_manifest_sha256: String,
    proof_parameters_sha256: String,
    k: u8,
    ttl: u64,
    network_id: String,
    contract_address: String,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ContractBundleBegin {
    bundle_directory: PathBuf,
    trusted_manifest_sha256: String,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ContractTargetBegin {
    abi_version: u32,
    profile: String,
    ttl: u64,
    journal_directory: PathBuf,
    operations: Vec<ContractBundleBegin>,
}
#[cfg(feature = "localnet")]
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct StagedVerifierRestore {
    prior: ContractBundleBegin,
    bootstrap_key_hex: String,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ContractCallBegin {
    abi_version: u32,
    operation: String,
    k: u8,
    ttl: u64,
    proof_parameters_sha256: String,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Reply {
    abi_version: u32,
    request_id: u64,
    operation: String,
    capability: String,
    profile: String,
}
enum Phase {
    Pending,
    Complete(Vec<u8>),
    Cancelled,
}
struct Session {
    prepared: Option<Arc<PreparedProof>>,
    parameters: Option<Arc<TrustedParameters>>,
    payload: Zeroizing<Vec<u8>>,
    request_id: u64,
    capability: String,
    manifest: String,
    max_response: usize,
    phase: Phase,
    local_started: bool,
    proved: Option<crate::proof::ProvedIntent>,
    deployment: Option<crate::proof::ProvedNativeIntent>,
    client_started: [bool; 2],
    source_runtime: Option<crate::host::Runtime>,
    witness_context: Option<u64>,
}
struct TargetContext {
    bundle_directory: PathBuf,
    target: Arc<crate::proof::WitnessTarget>,
    reservation: Option<ProofReservation>,
}
struct CompositionOwner {
    bundle: artifacts::VerifiedBundle,
    parameters: TrustedParameters,
    entry_point: EntryPointBuf,
    circuit: crate::CheckedCircuit,
    execution: crate::Execution,
    snapshot: LedgerState<crate::Db>,
    address: ContractAddress,
    communication_commitment_rand: Fr,
    ttl: u64,
    proved: bool,
}
struct CompositionOwnerSlot {
    owner: Arc<Mutex<CompositionOwner>>,
    busy: bool,
}
struct ContractTargetSlot {
    target: Arc<crate::proof::WitnessContractTarget>,
    #[cfg(feature = "localnet")]
    journal_directory: PathBuf,
    busy: bool,
    deployment_started: bool,
}
struct ContractStateSlot {
    current: Option<crate::proof::CurrentStateContext>,
    busy: bool,
}
struct ContractWitness {
    target_token: u64,
    target: Arc<crate::proof::WitnessContractTarget>,
    execution: Option<WitnessExecution>,
    proof: Option<WitnessProof>,
    proved_call: Option<WitnessProvedCall>,
    parameters: Option<TrustedParameters>,
}
struct ContractWitnessSlot {
    witness: Option<ContractWitness>,
    busy: bool,
    target_token: u64,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct ProofReservation {
    session: u64,
    request_id: u64,
}
struct Private {
    bytes: Zeroizing<Vec<u8>>,
    owner: u64,
}
mod typed_call;
pub use typed_call::{PendingCall, noctium_native_prepare_call, take_prepared_call};

struct Registry {
    typed_calls: BTreeMap<u64, PendingCall>,
    next: u64,
    sessions: BTreeMap<u64, Session>,
    targets: BTreeMap<u64, TargetContext>,
    composition_owners: BTreeMap<u64, CompositionOwnerSlot>,
    contract_targets: BTreeMap<u64, ContractTargetSlot>,
    contract_states: BTreeMap<u64, ContractStateSlot>,
    contract_witnesses: BTreeMap<u64, ContractWitnessSlot>,
    contract_client_targets: BTreeMap<u64, Arc<crate::proof::WitnessContractTarget>>,
    results: BTreeMap<u64, Vec<u8>>,
    private: BTreeMap<u64, Private>,
    active_work: usize,
    clients: BTreeMap<u64, Option<crate::native_client::Driver>>,
    requests: BTreeMap<u64, ServiceRequest>,
    replies: BTreeMap<u64, ServiceResponse>,
}
impl Default for Registry {
    fn default() -> Self {
        Self {
            next: 1 << 62,
            typed_calls: BTreeMap::new(),
            sessions: BTreeMap::new(),
            targets: BTreeMap::new(),
            composition_owners: BTreeMap::new(),
            contract_targets: BTreeMap::new(),
            contract_states: BTreeMap::new(),
            contract_witnesses: BTreeMap::new(),
            contract_client_targets: BTreeMap::new(),
            results: BTreeMap::new(),
            private: BTreeMap::new(),
            active_work: 0,
            clients: BTreeMap::new(),
            requests: BTreeMap::new(),
            replies: BTreeMap::new(),
        }
    }
}
static REGISTRY: OnceLock<Mutex<Registry>> = OnceLock::new();
fn lock() -> LockResult<MutexGuard<'static, Registry>> {
    REGISTRY
        .get_or_init(|| Mutex::new(Registry::default()))
        .lock()
}
fn registry<T>(f: impl FnOnce(&mut Registry) -> Result<T, i32>) -> Result<T, i32> {
    f(&mut *lock().map_err(|_| INTERNAL)?)
}
/// Release a handle even after a panic poisoned the registry. Removal needs no other invariant,
/// and refusing it would keep private bytes and slots until the process ends.
fn release<T>(f: impl FnOnce(&mut Registry) -> Result<T, i32>) -> Result<T, i32> {
    f(&mut lock().unwrap_or_else(PoisonError::into_inner))
}
impl Registry {
    fn token(&mut self) -> Result<u64, i32> {
        self.next = self
            .next
            .checked_add(1)
            .filter(|n| *n < 1 << 63)
            .ok_or(LIMIT)?;
        Ok(self.next)
    }
    fn result(&mut self, bytes: Vec<u8>) -> Result<u64, i32> {
        if bytes.len() > MAX_BYTES || self.results.len() >= MAX_RESULTS {
            return Err(LIMIT);
        }
        let token = self.token()?;
        self.results.insert(token, bytes);
        Ok(token)
    }
    fn revoke_private(&mut self, owner: u64) {
        self.private.retain(|_, p| p.owner != owner);
    }
    fn live_contexts(&self) -> usize {
        self.sessions.len()
            + self.typed_calls.len()
            + self.clients.len()
            + self.targets.len()
            + self.composition_owners.len()
            + self.contract_targets.len()
            + self.contract_states.len()
            + self.contract_witnesses.len()
    }
}
// Work outlives cancellation of its session. Its resource slot ends only when the call returns.
pub(crate) struct Work;
impl Work {
    pub(crate) fn reserve() -> Result<Self, i32> {
        registry(|r| {
            if r.active_work >= MAX_WORK {
                return Err(LIMIT);
            }
            r.active_work += 1;
            Ok(Self)
        })
    }
}

struct ResultRegistration {
    token: u64,
    committed: bool,
}
impl ResultRegistration {
    fn reserve() -> Result<Self, i32> {
        registry(|r| {
            if r.results.len() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.results.insert(token, Vec::new());
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    fn commit(mut self, bytes: Vec<u8>) -> Result<u64, i32> {
        if bytes.len() > MAX_BYTES {
            return Err(LIMIT);
        }
        registry(|r| {
            let result = r.results.get_mut(&self.token).ok_or(INTERNAL)?;
            if !result.is_empty() {
                return Err(INTERNAL);
            }
            *result = bytes;
            Ok(())
        })?;
        self.committed = true;
        Ok(self.token)
    }
}
impl Drop for ResultRegistration {
    fn drop(&mut self) {
        if !self.committed {
            let _ = release(|r| {
                r.results.remove(&self.token).ok_or(INTERNAL)?;
                Ok(())
            });
        }
    }
}
impl Drop for Work {
    fn drop(&mut self) {
        let _ = release(|r| {
            r.active_work -= 1;
            Ok(())
        });
    }
}
pub(crate) unsafe fn output(pointer: *mut u64) -> Result<(), i32> {
    if pointer.is_null() {
        return Err(INVALID_ARGUMENT);
    }
    unsafe {
        pointer.write(0);
    }
    Ok(())
}
pub(crate) unsafe fn input<'a>(
    pointer: *const u8,
    length: usize,
    max: usize,
) -> Result<&'a [u8], i32> {
    if pointer.is_null() || length == 0 {
        return Err(INVALID_ARGUMENT);
    }
    if length > max || length > isize::MAX as usize {
        return Err(LIMIT);
    }
    Ok(unsafe { std::slice::from_raw_parts(pointer, length) })
}
/// The current ledger parameters, exactly as the caller read them from the chain.
unsafe fn chain_input(
    p: *const u8,
    len: usize,
) -> Result<ledger::structure::LedgerParameters, i32> {
    if len == 0 || len > MAX_BYTES {
        return Err(INVALID_CHAIN_PARAMETERS);
    }
    crate::chain_parameters::decode_chain_parameters(unsafe { input(p, len, MAX_BYTES)? })
        .map_err(|_| INVALID_CHAIN_PARAMETERS)
}

/// # Safety
/// The pointer must reference readable memory of the stated length until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_check_chain_parameters(
    chain_parameters: *const u8,
    chain_parameters_len: usize,
) -> i32 {
    guard(|| unsafe { chain_input(chain_parameters, chain_parameters_len) }.map(drop))
}
pub(crate) unsafe fn entropy(pointer: *const u8, length: usize) -> Result<StdRng, i32> {
    if length != 32 {
        return Err(INVALID_ARGUMENT);
    }
    let bytes = unsafe { input(pointer, length, 32)? };
    let mut seed = [0u8; 32];
    seed.copy_from_slice(bytes);
    let rng = StdRng::from_seed(seed);
    seed.zeroize();
    Ok(rng)
}
fn proof_result(
    proved: &crate::proof::ProvedIntent,
    deployment: Option<&crate::proof::ProvedNativeIntent>,
) -> Result<Vec<u8>, i32> {
    let public = proved.public_serialized().map_err(|_| INTERNAL)?;
    let deployment_digest = deployment
        .map(crate::native_client::intent_sha256)
        .transpose()
        .map_err(|_| INTERNAL)?;
    encoded(json!({
        "abiVersion":1,"status":"proved","profile":crate::profile::NAME,
        "intentSha256":artifacts::digest(proved.serialized()),"deploymentIntentSha256":deployment_digest,
        "publicIntentHex":hex::encode(&public),"publicIntentSha256":artifacts::digest(&public),
        "intentEncoding":"public-pedersen-commitment","funded":false,"submitted":false
    }))
}

fn encoded(value: serde_json::Value) -> Result<Vec<u8>, i32> {
    serde_json::to_vec(&value).map_err(|_| INTERNAL)
}
fn pending(session: &Session) -> Result<(), i32> {
    if matches!(session.phase, Phase::Pending) {
        Ok(())
    } else {
        Err(INVALID_STATE)
    }
}

fn decode_tagged<T>(bytes: &[u8]) -> Result<T, i32>
where
    T: Deserializable + Serializable + Tagged,
{
    let mut reader = bytes;
    let decoded = tagged_deserialize(&mut reader).map_err(|error| state_decode_status(&error))?;
    if !reader.is_empty() {
        return Err(INVALID_ARGUMENT);
    }
    let mut encoded = Vec::new();
    tagged_serialize(&decoded, &mut encoded).map_err(|_| INVALID_ARGUMENT)?;
    if encoded != bytes {
        return Err(INVALID_ARGUMENT);
    }
    Ok(decoded)
}

struct CompositionOwnerReservation(u64);
impl CompositionOwnerReservation {
    fn reserve(token: u64) -> Result<(Self, Arc<Mutex<CompositionOwner>>), i32> {
        let owner = registry(|r| {
            let slot = r.composition_owners.get_mut(&token).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            slot.busy = true;
            Ok(Arc::clone(&slot.owner))
        })?;
        Ok((Self(token), owner))
    }
}
impl Drop for CompositionOwnerReservation {
    fn drop(&mut self) {
        let _ = release(|r| {
            let slot = r.composition_owners.get_mut(&self.0).ok_or(INTERNAL)?;
            slot.busy = false;
            Ok(())
        });
    }
}

struct ContractTargetReservation {
    token: u64,
    target: Arc<crate::proof::WitnessContractTarget>,
    #[cfg(feature = "localnet")]
    journal_directory: PathBuf,
    deployment_started: bool,
}
impl ContractTargetReservation {
    fn reserve(token: u64) -> Result<Self, i32> {
        registry(|r| {
            let slot = r.contract_targets.get_mut(&token).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            slot.busy = true;
            Ok(Self {
                token,
                target: Arc::clone(&slot.target),
                #[cfg(feature = "localnet")]
                journal_directory: slot.journal_directory.clone(),
                deployment_started: slot.deployment_started,
            })
        })
    }
}
impl Drop for ContractTargetReservation {
    fn drop(&mut self) {
        let _ = release(|r| {
            let slot = r.contract_targets.get_mut(&self.token).ok_or(INTERNAL)?;
            slot.busy = false;
            Ok(())
        });
    }
}

struct ContractStateReservation {
    token: u64,
    current: Option<crate::proof::CurrentStateContext>,
    replaced: bool,
}
impl ContractStateReservation {
    fn reserve(token: u64) -> Result<Self, i32> {
        registry(|r| {
            let slot = r.contract_states.get_mut(&token).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            let current = slot.current.take().ok_or(INVALID_STATE)?;
            slot.busy = true;
            Ok(Self {
                token,
                current: Some(current),
                replaced: false,
            })
        })
    }

    fn current(&self) -> Result<&crate::proof::CurrentStateContext, i32> {
        self.current.as_ref().ok_or(INVALID_STATE)
    }

    fn consume(&mut self) {
        self.current.take();
    }
}
impl Drop for ContractStateReservation {
    fn drop(&mut self) {
        if self.replaced {
            return;
        }
        let current = self.current.take();
        let _ = release(|r| {
            if let Some(current) = current {
                let slot = r.contract_states.get_mut(&self.token).ok_or(INTERNAL)?;
                slot.current = Some(current);
                slot.busy = false;
            } else {
                r.contract_states.remove(&self.token).ok_or(INTERNAL)?;
            }
            Ok(())
        });
    }
}

struct ContractStateRegistration {
    token: u64,
    committed: bool,
}
impl ContractStateRegistration {
    fn reserve() -> Result<Self, i32> {
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.contract_states.insert(
                token,
                ContractStateSlot {
                    current: None,
                    busy: true,
                },
            );
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    fn reserve_replacing_witness(witness: u64) -> Result<Self, i32> {
        registry(|r| {
            let owner = r.contract_witnesses.get(&witness).ok_or(INVALID_HANDLE)?;
            if !owner.busy || owner.witness.is_some() {
                return Err(INVALID_STATE);
            }
            if r.live_contexts() > MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.contract_states.insert(
                token,
                ContractStateSlot {
                    current: None,
                    busy: true,
                },
            );
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    fn commit(mut self, current: crate::proof::CurrentStateContext) -> Result<u64, i32> {
        registry(|r| {
            let slot = r.contract_states.get_mut(&self.token).ok_or(INTERNAL)?;
            if !slot.busy || slot.current.is_some() {
                return Err(INTERNAL);
            }
            slot.current = Some(current);
            slot.busy = false;
            Ok(())
        })?;
        self.committed = true;
        Ok(self.token)
    }
}
impl Drop for ContractStateRegistration {
    fn drop(&mut self) {
        if !self.committed {
            let _ = release(|r| {
                r.contract_states.remove(&self.token).ok_or(INTERNAL)?;
                Ok(())
            });
        }
    }
}

struct ContractWitnessRegistration {
    token: u64,
    committed: bool,
}
impl ContractWitnessRegistration {
    fn reserve(state: u64, target: u64) -> Result<Self, i32> {
        registry(|r| {
            let state_slot = r.contract_states.get(&state).ok_or(INVALID_HANDLE)?;
            if !state_slot.busy || state_slot.current.is_some() {
                return Err(INVALID_STATE);
            }
            // The witness replaces this reserved state context when begin commits.
            if r.live_contexts() > MAX_SESSIONS {
                return Err(LIMIT);
            }
            let target_slot = r.contract_targets.get(&target).ok_or(INVALID_HANDLE)?;
            if !target_slot.busy {
                return Err(INVALID_STATE);
            }
            let token = r.token()?;
            r.contract_witnesses.insert(
                token,
                ContractWitnessSlot {
                    witness: None,
                    busy: true,
                    target_token: target,
                },
            );
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    fn commit(
        mut self,
        state: &mut ContractStateReservation,
        witness: &mut Option<ContractWitness>,
    ) -> Result<u64, i32> {
        let result = registry(|r| {
            let state_slot = r.contract_states.get(&state.token).ok_or(INVALID_HANDLE)?;
            if !state_slot.busy || state_slot.current.is_some() {
                return Err(INVALID_STATE);
            }
            let slot = r.contract_witnesses.get_mut(&self.token).ok_or(INTERNAL)?;
            if !slot.busy
                || slot.witness.is_some()
                || slot.target_token != witness.as_ref().ok_or(INTERNAL)?.target_token
            {
                return Err(INTERNAL);
            }
            r.contract_states.remove(&state.token);
            slot.witness = witness.take();
            slot.busy = false;
            Ok(())
        });
        match result {
            Ok(()) => {
                state.replaced = true;
                self.committed = true;
                Ok(self.token)
            }
            Err(code) => Err(code),
        }
    }
}
impl Drop for ContractWitnessRegistration {
    fn drop(&mut self) {
        if !self.committed {
            let _ = release(|r| {
                r.contract_witnesses.remove(&self.token).ok_or(INTERNAL)?;
                Ok(())
            });
        }
    }
}

struct ContractWitnessLease {
    token: u64,
    witness: Option<ContractWitness>,
    finished: bool,
}
impl ContractWitnessLease {
    fn reserve(token: u64) -> Result<Self, i32> {
        registry(|r| {
            let slot = r.contract_witnesses.get_mut(&token).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            if slot.witness.is_none() {
                return Err(INVALID_STATE);
            }
            let witness = slot.witness.take();
            slot.busy = true;
            Ok(Self {
                token,
                witness,
                finished: false,
            })
        })
    }

    fn witness(&mut self) -> Result<&mut ContractWitness, i32> {
        self.witness.as_mut().ok_or(INVALID_STATE)
    }

    fn finish(mut self) -> Result<(), i32> {
        registry(|r| {
            let slot = r
                .contract_witnesses
                .get(&self.token)
                .ok_or(INVALID_HANDLE)?;
            if !slot.busy || slot.witness.is_some() {
                return Err(INVALID_STATE);
            }
            r.contract_witnesses.remove(&self.token).ok_or(INTERNAL)?;
            r.revoke_private(self.token);
            Ok(())
        })?;
        self.finished = true;
        drop(self.witness.take());
        Ok(())
    }
}
impl Drop for ContractWitnessLease {
    fn drop(&mut self) {
        if self.finished {
            return;
        }
        if let Some(witness) = self.witness.take() {
            let _ = release(|r| {
                let slot = r.contract_witnesses.get_mut(&self.token).ok_or(INTERNAL)?;
                slot.witness = Some(witness);
                slot.busy = false;
                Ok(())
            });
        }
    }
}

struct ContractClientRegistration {
    token: u64,
    committed: bool,
}
impl ContractClientRegistration {
    fn reserve() -> Result<Self, i32> {
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.clients.insert(token, None);
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    fn reserve_replacing_witness(witness: u64) -> Result<Self, i32> {
        registry(|r| {
            let owner = r.contract_witnesses.get(&witness).ok_or(INVALID_HANDLE)?;
            if !owner.busy || owner.witness.is_some() {
                return Err(INVALID_STATE);
            }
            if r.live_contexts() > MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.clients.insert(token, None);
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    fn commit(
        mut self,
        driver: crate::native_client::Driver,
        target_token: u64,
        target: Arc<crate::proof::WitnessContractTarget>,
        deployment_start: bool,
    ) -> Result<u64, i32> {
        registry(|r| {
            if !r.clients.contains_key(&self.token) {
                return Err(INTERNAL);
            }
            if deployment_start {
                let slot = r
                    .contract_targets
                    .get(&target_token)
                    .ok_or(INVALID_HANDLE)?;
                if !slot.busy || slot.deployment_started {
                    return Err(INVALID_STATE);
                }
            }
            *r.clients.get_mut(&self.token).ok_or(INTERNAL)? = Some(driver);
            r.contract_client_targets.insert(self.token, target);
            if deployment_start {
                r.contract_targets
                    .get_mut(&target_token)
                    .ok_or(INTERNAL)?
                    .deployment_started = true;
            }
            Ok(())
        })?;
        self.committed = true;
        Ok(self.token)
    }
}
impl Drop for ContractClientRegistration {
    fn drop(&mut self) {
        if !self.committed {
            let _ = release(|r| {
                r.clients.remove(&self.token).ok_or(INTERNAL)?;
                Ok(())
            });
        }
    }
}

struct NativePrivateInputs(BTreeMap<String, Json>);
impl Drop for NativePrivateInputs {
    fn drop(&mut self) {
        for value in self.0.values_mut() {
            crate::host::private_json::wipe_json(value);
        }
    }
}

/// # Safety
/// Every input pointer must reference immutable bytes until return. The state and
/// parameter snapshots come from the host's authenticated chain observation.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_composition_owner_begin(
    descriptor: *const u8,
    descriptor_len: usize,
    inputs: *const u8,
    inputs_len: usize,
    contract_state: *const u8,
    contract_state_len: usize,
    chain_parameters: *const u8,
    chain_parameters_len: usize,
    proof_parameters: *const u8,
    proof_parameters_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_owner: *mut u64,
    out_offer: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            output(out_owner)?;
            output(out_offer)?;
        }
        let begin: CompositionOwnerBegin =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1
            || begin.profile != crate::profile::NAME
            || begin.bundle_directory.as_os_str().len() > 4096
            || begin.ttl == 0
            || begin.network_id.is_empty()
            || begin.network_id.len() > 128
            || begin.contract_address.len() != 64
            || !begin
                .contract_address
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            || !(1..=crate::circuit_keys::MAX_K).contains(&begin.k)
        {
            return Err(INVALID_ARGUMENT);
        }
        let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
        let _work = Work::reserve()?;
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                Err(LIMIT)
            } else {
                Ok(())
            }
        })?;

        let bundle = artifacts::verify(
            &begin.bundle_directory,
            Some(&begin.trusted_manifest_sha256),
        )
        .map_err(bundle_status)?;
        if bundle.manifest().profile != begin.profile {
            return Err(INVALID_ARGUMENT);
        }
        let parameters = TrustedParameters::from_bytes(
            unsafe {
                input(
                    proof_parameters,
                    proof_parameters_len,
                    TrustedParameters::MAX_BYTES,
                )?
            },
            begin.k,
            &begin.proof_parameters_sha256,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        let plan: crate::Plan = serde_json::from_slice(
            bundle
                .file(artifacts::Role::Plan)
                .map_err(|_| INVALID_ARGUMENT)?,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        let circuit = crate::load_circuit(
            bundle
                .file(artifacts::Role::Circuit)
                .map_err(|_| INVALID_ARGUMENT)?,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        let k = bundle.key_size().map_err(bundle_status)?.k;
        if parameters.k() != begin.k
            || k != begin.k
            || !circuit.do_communications_commitment
            || plan.entrypoint.is_empty()
            || !crate::profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref())
        {
            return Err(INVALID_ARGUMENT);
        }

        let address_bytes: [u8; 32] = hex::decode(&begin.contract_address)
            .map_err(|_| INVALID_ARGUMENT)?
            .try_into()
            .map_err(|_| INVALID_ARGUMENT)?;
        let address = ContractAddress(HashOutput(address_bytes));
        let state: ContractState<crate::Db> = decode_tagged(unsafe {
            input(contract_state, contract_state_len, MAX_CONTRACT_STATE_BYTES)?
        })?;
        let entry = EntryPointBuf(plan.entrypoint.as_bytes().to_vec());
        bundle.check_keys(&parameters).map_err(bundle_status)?;
        if !bundle
            .installed_in(&state, &entry)
            .map_err(|_| INVALID_ARGUMENT)?
        {
            return Err(INVALID_ARGUMENT);
        }
        let mut snapshot = LedgerState::<crate::Db>::new(begin.network_id);
        snapshot.parameters = Sp::new(chain_parameters);
        snapshot.contract = snapshot.contract.insert(address, state.clone());

        let mut rng = unsafe { entropy(coins, coins_len)? };
        let mut source_inputs: BTreeMap<String, Json> =
            serde_json::from_slice(unsafe { input(inputs, inputs_len, MAX_BYTES)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        let execution = crate::prepare(
            &plan,
            &source_inputs,
            &state.data,
            &snapshot.parameters,
            address,
        );
        for value in source_inputs.values_mut() {
            crate::host::private_json::wipe_json(value);
        }
        drop(source_inputs);
        let execution = execution.map_err(|_| INVALID_ARGUMENT)?;

        let communication_commitment_rand = rng.r#gen();
        let checked = CheckedNativeCall {
            execution: &execution,
            circuit: &circuit,
            initial_context: QueryContext::new(state.data.clone(), address),
            entry_point: entry.clone(),
            communication_commitment_rand,
        };
        let offer = CompositionOffer::public_bytes(
            &checked
                .composition_offer(&snapshot.parameters)
                .map_err(|_| INVALID_ARGUMENT)?,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        if offer.len() > MAX_BYTES {
            return Err(LIMIT);
        }
        let owner = CompositionOwner {
            bundle,
            parameters,
            entry_point: entry,
            circuit,
            execution,
            snapshot,
            address,
            communication_commitment_rand,
            ttl: begin.ttl,
            proved: false,
        };
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let owner_token = r.token()?;
            let offer_token = r.result(offer)?;
            r.composition_owners.insert(
                owner_token,
                CompositionOwnerSlot {
                    owner: Arc::new(Mutex::new(owner)),
                    busy: false,
                },
            );
            unsafe {
                out_owner.write(owner_token);
                out_offer.write(offer_token);
            }
            Ok(())
        })
    })
}

/// # Safety
/// Draft bytes and entropy must remain readable until return. A successful owner
/// proof consumes this context; a rejected draft or slot leaves it available to retry.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_composition_owner_prove(
    owner: u64,
    draft: *const u8,
    draft_len: usize,
    slot: usize,
    coins: *const u8,
    coins_len: usize,
    out_proof: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_proof)? };
        let draft = unsafe { input(draft, draft_len, crate::composition_wire::MAX_DRAFT_BYTES)? };
        let rng = unsafe { entropy(coins, coins_len)? };
        let _work = Work::reserve()?;
        let owner_token = owner;
        let (_reservation, owner_arc) = CompositionOwnerReservation::reserve(owner_token)?;
        let mut owner = owner_arc.lock().map_err(|_| INTERNAL)?;
        if owner.proved {
            return Err(INVALID_STATE);
        }
        let draft = CompositionDraft::from_public_bytes(draft, &owner.snapshot)
            .map_err(|_| INVALID_RESPONSE)?;
        if draft.ttl() != owner.ttl {
            return Err(INVALID_RESPONSE);
        }
        let state = owner
            .snapshot
            .contract
            .get(&owner.address)
            .ok_or(INTERNAL)?;
        let call = CheckedNativeCall {
            execution: &owner.execution,
            circuit: &owner.circuit,
            initial_context: QueryContext::new(state.data.clone(), owner.address),
            entry_point: owner.entry_point.clone(),
            communication_commitment_rand: owner.communication_commitment_rand,
        };
        let proof = block_on(draft.prove_call(
            slot,
            &call,
            &owner.snapshot,
            &CompositionMaterial {
                bundle: &owner.bundle,
                parameters: &owner.parameters,
            },
            rng,
        ))
        .map_err(|_| INVALID_RESPONSE)?;
        if proof.len() > MAX_BYTES {
            return Err(LIMIT);
        }
        let proof_token = registry(|r| {
            let slot = r
                .composition_owners
                .get(&owner_token)
                .ok_or(INVALID_HANDLE)?;
            if !slot.busy {
                return Err(INTERNAL);
            }
            r.result(proof)
        })?;
        owner.proved = true;
        unsafe { out_proof.write(proof_token) };
        Ok(())
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_composition_owner_free(owner: u64) -> i32 {
    guard(|| {
        release(|r| {
            let slot = r.composition_owners.get(&owner).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            r.composition_owners.remove(&owner).ok_or(INVALID_HANDLE)?;
            Ok(())
        })
    })
}

pub(crate) fn native_target_context_snapshot(
    token: u64,
) -> Result<crate::control::AuthenticatedNativeTarget, i32> {
    let _work = Work::reserve()?;
    let (directory, target) = registry(|r| {
        let context = r.targets.get(&token).ok_or(INVALID_HANDLE)?;
        if context.reservation.is_some() {
            return Err(INVALID_STATE);
        }
        Ok((
            context.bundle_directory.clone(),
            Arc::clone(&context.target),
        ))
    })?;
    let bundle =
        artifacts::verify(&directory, Some(target.manifest_sha256())).map_err(bundle_status)?;
    target
        .authenticated_control_target(token, &bundle)
        .map_err(|_| INVALID_ARGUMENT)
}

/// # Safety
/// All buffers must remain valid until return. State is private initial contract state.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_witness_target_begin(
    descriptor: *const u8,
    descriptor_len: usize,
    state_config: *const u8,
    state_config_len: usize,
    parameters: *const u8,
    parameters_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_context: *mut u64,
    out_result: *mut u64,
) -> i32 {
    guard_open(|| {
        unsafe {
            output(out_context)?;
            output(out_result)?;
        }
        let begin: WitnessTargetBegin =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1
            || begin.profile != crate::profile::NAME
            || begin.bundle_directory.as_os_str().len() > 4096
            || begin.ttl == 0
        {
            return Err(INVALID_ARGUMENT);
        }
        let _work = Work::reserve()?;
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                Err(LIMIT)
            } else {
                Ok(())
            }
        })?;
        let bundle = artifacts::verify(
            &begin.bundle_directory,
            Some(&begin.trusted_manifest_sha256),
        )
        .map_err(bundle_status)?;
        let parameters = TrustedParameters::from_bytes(
            unsafe { input(parameters, parameters_len, TrustedParameters::MAX_BYTES)? },
            begin.k,
            &begin.proof_parameters_sha256,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        let mut rng = unsafe { entropy(coins, coins_len)? };
        let target = Arc::new(
            crate::proof::WitnessTarget::from_state_config(
                &bundle,
                unsafe { input(state_config, state_config_len, MAX_BYTES)? },
                &parameters,
                begin.ttl,
                &mut rng,
            )
            .map_err(proof_status)?,
        );
        let result = encoded(json!({
            "abiVersion": 1,
            "status": "target_ready",
            "profile": crate::profile::NAME,
            "manifestSha256": target.manifest_sha256(),
            "contractAddress": target.contract_address(),
            "entrypoint": target.entrypoint(),
            "ttl": begin.ttl
        }))?;
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let context = r.token()?;
            let result = r.result(result)?;
            r.targets.insert(
                context,
                TargetContext {
                    bundle_directory: begin.bundle_directory,
                    target,
                    reservation: None,
                },
            );
            unsafe {
                out_context.write(context);
                out_result.write(result);
            }
            Ok(())
        })
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_target_context_free(token: u64) -> i32 {
    guard(|| {
        release(|r| {
            if r.targets
                .get(&token)
                .ok_or(INVALID_HANDLE)?
                .reservation
                .is_some()
            {
                return Err(INVALID_STATE);
            }
            r.targets.remove(&token).ok_or(INVALID_HANDLE)?;
            Ok(())
        })
    })
}

fn limit_or_invalid(limit: bool) -> i32 {
    if limit { LIMIT } else { INVALID_ARGUMENT }
}

thread_local! {
    static BUNDLE_REASON: std::cell::Cell<&'static str> = const { std::cell::Cell::new("") };
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
#[doc = "# Safety\nA non-null output must be writable for capacity bytes and must not overlap the reason text."]
pub unsafe extern "C" fn noctium_native_bundle_reason(out: *mut u8, capacity: usize) -> usize {
    let code = BUNDLE_REASON.get().as_bytes();
    if out.is_null() || capacity < code.len() {
        return 0;
    }
    unsafe { std::ptr::copy_nonoverlapping(code.as_ptr(), out, code.len()) };
    code.len()
}

fn guard_open(operation: impl FnOnce() -> Result<(), i32>) -> i32 {
    let mut reason = "";
    let status = guard(|| {
        BUNDLE_REASON.set("");
        let result = operation();
        reason = BUNDLE_REASON.get();
        result
    });
    BUNDLE_REASON.set(reason);
    status
}

fn bundle_status(error: artifacts::BundleError) -> i32 {
    BUNDLE_REASON.set(error.code);
    limit_or_invalid(error.is_limit())
}

fn proof_status(error: crate::proof::Error) -> i32 {
    limit_or_invalid(error.is_limit())
}

pub(crate) fn request_payload(
    prepared: &PreparedProof,
    parameters: &TrustedParameters,
    max_response_bytes: usize,
) -> Result<Zeroizing<Vec<u8>>, i32> {
    prepared
        .private_request_payload(parameters, max_response_bytes)
        .map_err(proof_status)
}

/// # Safety
/// Descriptor, SRS and entropy buffers must remain valid until return. Private inputs stay in
/// the completed Control session and are read only after bundle and SRS validation.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_begin_from_witness(
    descriptor: *const u8,
    descriptor_len: usize,
    target_context: u64,
    control_session: u64,
    chain_parameters: *const u8,
    chain_parameters_len: usize,
    parameters: *const u8,
    parameters_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_session: *mut u64,
) -> i32 {
    guard_open(|| {
        unsafe { output(out_session)? };
        let begin: WitnessProofBegin =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1
            || begin.profile != crate::profile::NAME
            || begin.max_response_bytes == 0
            || begin.max_response_bytes > MAX_BYTES
            || begin.proof_service_capability.is_empty()
            || begin.proof_service_capability.len() > 128
            || !begin
                .proof_service_capability
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
        {
            return Err(INVALID_ARGUMENT);
        }
        let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
        let _work = Work::reserve()?;
        let (directory, target) = registry(|r| {
            if r.live_contexts() > MAX_SESSIONS {
                return Err(LIMIT);
            }
            let context = r.targets.get(&target_context).ok_or(INVALID_HANDLE)?;
            if context.reservation.is_some() {
                return Err(INVALID_STATE);
            }
            Ok((
                context.bundle_directory.clone(),
                Arc::clone(&context.target),
            ))
        })?;
        if !target.context_matches(&begin.trusted_manifest_sha256, &begin.profile, begin.ttl)
            || target.k() != begin.k
        {
            return Err(INVALID_ARGUMENT);
        }
        let bundle = artifacts::verify(&directory, Some(&begin.trusted_manifest_sha256))
            .map_err(bundle_status)?;
        let parameters = Arc::new(
            TrustedParameters::from_bytes(
                unsafe { input(parameters, parameters_len, TrustedParameters::MAX_BYTES)? },
                begin.k,
                &begin.proof_parameters_sha256,
            )
            .map_err(|_| INVALID_ARGUMENT)?,
        );
        if parameters.sha256() != target.proof_parameters_sha256() {
            return Err(INVALID_ARGUMENT);
        }
        let authenticated_target = target
            .authenticated_control_target(target_context, &bundle)
            .map_err(|_| INVALID_ARGUMENT)?;
        let mut rng = unsafe { entropy(coins, coins_len)? };
        let mut inputs = crate::control_ffi::peek_completed_invocation(
            control_session,
            target_context,
            &authenticated_target.contract_address,
            &authenticated_target.entrypoint,
            &authenticated_target.control_plan,
            &authenticated_target.binding_bytes,
            &authenticated_target.relation,
        )?;
        let expected_inputs = inputs.try_clone_accounted().map_err(|_| LIMIT)?;
        let prepared = Arc::new(
            PreparedProof::from_witness_inputs(
                &bundle,
                &target,
                std::mem::take(&mut inputs.values),
                &chain_parameters,
                begin.ttl,
                &mut rng,
            )
            .map_err(proof_status)?,
        );
        let (call_address, call_entrypoint) =
            prepared.call_target().map_err(|_| INVALID_ARGUMENT)?;
        if call_address != authenticated_target.contract_address
            || call_entrypoint != authenticated_target.entrypoint
        {
            return Err(INVALID_ARGUMENT);
        }
        let payload = request_payload(&prepared, &parameters, begin.max_response_bytes)?;
        let deployment = prepared
            .deployment_intent()
            .map(crate::native_client::proofless_deployment)
            .transpose()
            .map_err(|_| INVALID_ARGUMENT)?;
        let reservation = registry(|r| {
            if r.live_contexts() > MAX_SESSIONS {
                return Err(LIMIT);
            }
            let context = r.targets.get(&target_context).ok_or(INVALID_HANDLE)?;
            if !Arc::ptr_eq(&context.target, &target) || context.reservation.is_some() {
                return Err(INVALID_STATE);
            }
            // The target occupies the slot that the proof session will replace. Reserve
            // both opaque IDs now so no capacity failure can happen after Control take.
            let reservation = ProofReservation {
                session: r.token()?,
                request_id: r.token()?,
            };
            r.targets
                .get_mut(&target_context)
                .ok_or(INVALID_HANDLE)?
                .reservation = Some(reservation);
            Ok(reservation)
        })?;

        // Do not hold the native registry mutex while Control takes its own registry lock.
        // The target reservation blocks free, concurrent proof begins and new Control starts.
        let completed = match crate::control_ffi::take_completed_invocation(
            control_session,
            target_context,
            &authenticated_target.control_plan,
            &authenticated_target.binding_bytes,
            &authenticated_target.relation,
            &expected_inputs,
            &authenticated_target.contract_address,
            &authenticated_target.entrypoint,
        ) {
            Ok(completed) => completed,
            Err(error) => {
                registry(|r| {
                    let context = r.targets.get_mut(&target_context).ok_or(INTERNAL)?;
                    if context.reservation != Some(reservation) {
                        return Err(INTERNAL);
                    }
                    context.reservation = None;
                    Ok(())
                })?;
                return Err(error);
            }
        };
        let crate::control::CompletedInvocation {
            context_id,
            mut inputs,
            runtime,
        } = completed;
        for value in inputs.values_mut() {
            crate::host::private_json::wipe_json(value);
        }
        registry(|r| {
            let context = r.targets.get(&target_context).ok_or(INTERNAL)?;
            if !Arc::ptr_eq(&context.target, &target) || context.reservation != Some(reservation) {
                return Err(INTERNAL);
            }
            r.targets.remove(&target_context);
            r.sessions.insert(
                reservation.session,
                Session {
                    prepared: Some(prepared),
                    parameters: Some(parameters),
                    payload,
                    request_id: reservation.request_id,
                    capability: begin.proof_service_capability,
                    manifest: begin.trusted_manifest_sha256,
                    max_response: begin.max_response_bytes,
                    phase: Phase::Pending,
                    local_started: false,
                    proved: None,
                    deployment,
                    client_started: [false; 2],
                    source_runtime: Some(runtime),
                    witness_context: Some(context_id),
                },
            );
            unsafe { out_session.write(reservation.session) };
            Ok(())
        })
    })
}

/// # Safety
/// Every pointer must reference the stated readable/writable memory until return. Entropy is 32 fresh secret bytes.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_begin(
    descriptor: *const u8,
    descriptor_len: usize,
    private_config: *const u8,
    private_len: usize,
    chain_parameters: *const u8,
    chain_parameters_len: usize,
    parameters: *const u8,
    parameters_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_session: *mut u64,
) -> i32 {
    guard_open(|| {
        unsafe {
            output(out_session)?;
        }
        let begin: Begin =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1
            || begin.profile != crate::profile::NAME
            || begin.bundle_directory.as_os_str().len() > 4096
            || begin.proof_service_capability.is_empty()
            || begin.proof_service_capability.len() > 128
            || !begin
                .proof_service_capability
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b"._-".contains(&b))
            || begin.max_response_bytes == 0
            || begin.max_response_bytes > MAX_BYTES
        {
            return Err(INVALID_ARGUMENT);
        }
        let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
        let _work = Work::reserve()?;
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                Err(LIMIT)
            } else {
                Ok(())
            }
        })?;
        let bundle = artifacts::verify(
            &begin.bundle_directory,
            Some(&begin.trusted_manifest_sha256),
        )
        .map_err(bundle_status)?;
        let parameters = Arc::new(
            TrustedParameters::from_bytes(
                unsafe { input(parameters, parameters_len, TrustedParameters::MAX_BYTES)? },
                begin.k,
                &begin.proof_parameters_sha256,
            )
            .map_err(|_| INVALID_ARGUMENT)?,
        );
        bundle.check_keys(&*parameters).map_err(bundle_status)?;
        let mut rng = unsafe { entropy(coins, coins_len)? };
        // Retained public artifacts and SRS authenticate before private configuration is read.
        let prepared = Arc::new(
            PreparedProof::from_config(
                &bundle,
                unsafe { input(private_config, private_len, MAX_BYTES)? },
                &chain_parameters,
                begin.ttl,
                &mut rng,
            )
            .map_err(proof_status)?,
        );
        let payload = request_payload(&prepared, &parameters, begin.max_response_bytes)?;
        let deployment = prepared
            .deployment_intent()
            .map(crate::native_client::proofless_deployment)
            .transpose()
            .map_err(|_| INVALID_ARGUMENT)?;
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            let request_id = r.token()?;
            r.sessions.insert(
                token,
                Session {
                    prepared: Some(prepared),
                    parameters: Some(parameters),
                    payload,
                    request_id,
                    capability: begin.proof_service_capability,
                    manifest: begin.trusted_manifest_sha256,
                    max_response: begin.max_response_bytes,
                    phase: Phase::Pending,
                    local_started: false,
                    proved: None,
                    deployment,
                    client_started: [false; 2],
                    source_runtime: None,
                    witness_context: None,
                },
            );
            unsafe {
                out_session.write(token);
            }
            Ok(())
        })
    })
}
/// # Safety
/// out_result must reference a writable token. Request metadata is host-private transport.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_advance(session: u64, out_result: *mut u64) -> i32 {
    guard(|| {
        unsafe {
            output(out_result)?;
        }
        registry(|r| {
            if let Some(call) = r.typed_calls.get(&session) {
                let result = r.result(call.summary.clone())?;
                unsafe { out_result.write(result) };
                return Ok(());
            }
            let s = r.sessions.get(&session).ok_or(INVALID_HANDLE)?;
            let bytes = match &s.phase {
                Phase::Pending => encoded(
                    json!({"abiVersion":1,"status":"need_proof","requestId":s.request_id,
                    "operation":OPERATION,"capability":s.capability,"profile":crate::profile::NAME,
                    "encoding":"midnight-prove-v2","privatePayloadBytes":s.payload.len(),"maxResponseBytes":s.max_response,
                    "k":s.prepared.as_ref().ok_or(INTERNAL)?.k(),"srsSha256":s.parameters.as_ref().ok_or(INTERNAL)?.sha256(),
                    "sourceManifestSha256":s.manifest}),
                )?,
                Phase::Complete(bytes) => bytes.clone(),
                Phase::Cancelled => return Err(INVALID_STATE),
            };
            let token = r.result(bytes)?;
            unsafe {
                out_result.write(token);
            }
            Ok(())
        })
    })
}
/// # Safety
/// out_payload must reference a writable token. The returned token grants explicit private service access.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_private_request(
    session: u64,
    out_payload: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            output(out_payload)?;
        }
        registry(|r| {
            if r.private.len() >= MAX_PRIVATE {
                return Err(LIMIT);
            }
            let source = if let Some(call) = r.typed_calls.get(&session) {
                &call.outputs
            } else {
                let s = r.sessions.get(&session).ok_or(INVALID_HANDLE)?;
                pending(s)?;
                &s.payload
            };
            let mut bytes = Zeroizing::new(Vec::new());
            bytes.try_reserve_exact(source.len()).map_err(|_| LIMIT)?;
            bytes.extend_from_slice(source);
            let token = r.token()?;
            r.private.insert(
                token,
                Private {
                    bytes,
                    owner: session,
                },
            );
            unsafe {
                out_payload.write(token);
            }
            Ok(())
        })
    })
}
/// # Safety
/// Reply metadata/proof must remain readable until return. No asynchronous work survives return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_resume(
    session: u64,
    metadata: *const u8,
    metadata_len: usize,
    response: *const u8,
    response_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            output(out_result)?;
        }
        let reply: Reply =
            serde_json::from_slice(unsafe { input(metadata, metadata_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_RESPONSE)?;
        let _work = Work::reserve()?;
        let (prepared, params, max, deployment) = registry(|r| {
            if r.results.len() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let s = r.sessions.get(&session).ok_or(INVALID_HANDLE)?;
            pending(s)?;
            if reply.abi_version != 1
                || reply.request_id != s.request_id
                || reply.operation != OPERATION
                || reply.capability != s.capability
                || reply.profile != crate::profile::NAME
            {
                return Err(INVALID_RESPONSE);
            }
            Ok((
                s.prepared.as_ref().ok_or(INTERNAL)?.clone(),
                s.parameters.as_ref().ok_or(INTERNAL)?.clone(),
                s.max_response,
                s.deployment.clone(),
            ))
        })?;
        let response = unsafe { input(response, response_len, max)? };
        let proved = block_on(prepared.attach_response(&params, response, max))
            .map_err(|_| INVALID_RESPONSE)?;
        let bytes = proof_result(&proved, deployment.as_ref())?;
        registry(|r| {
            let s = r.sessions.get(&session).ok_or(INVALID_STATE)?;
            pending(s)?;
            if s.request_id != reply.request_id {
                return Err(INVALID_RESPONSE);
            }
            let token = r.result(bytes.clone())?;
            let s = r.sessions.get_mut(&session).ok_or(INTERNAL)?;
            s.phase = Phase::Complete(bytes);
            s.proved = Some(proved);
            s.payload.zeroize();
            s.prepared = None;
            s.parameters = None;
            r.revoke_private(session);
            unsafe {
                out_result.write(token);
            }
            Ok(())
        })
    })
}
/// # Safety
/// Fresh 32-byte host entropy and out_response must remain valid until return. This call performs CPU work.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_local_prove(
    payload: u64,
    coins: *const u8,
    coins_len: usize,
    out_response: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            output(out_response)?;
        }
        let rng = unsafe { entropy(coins, coins_len)? };
        let _work = Work::reserve()?;
        let (owner, request, prepared, params, max) = registry(|r| {
            if r.results.len() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let owner = r.private.get(&payload).ok_or(INVALID_HANDLE)?.owner;
            let s = r.sessions.get_mut(&owner).ok_or(INVALID_HANDLE)?;
            pending(s)?;
            if s.local_started {
                return Err(INVALID_STATE);
            }
            s.local_started = true;
            Ok((
                owner,
                s.request_id,
                s.prepared.as_ref().ok_or(INTERNAL)?.clone(),
                s.parameters.as_ref().ok_or(INTERNAL)?.clone(),
                s.max_response,
            ))
        })?;
        let response =
            block_on(prepared.local_response(&params, max, rng)).map_err(|_| INVALID_RESPONSE)?;
        registry(|r| {
            let s = r.sessions.get(&owner).ok_or(INVALID_STATE)?;
            pending(s)?;
            if s.request_id != request {
                return Err(INVALID_STATE);
            }
            let token = r.result(response)?;
            unsafe {
                out_response.write(token);
            }
            Ok(())
        })
    })
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_cancel(session: u64) -> i32 {
    guard(|| {
        registry(|r| {
            let s = r.sessions.get_mut(&session).ok_or(INVALID_HANDLE)?;
            pending(s)?;
            s.phase = Phase::Cancelled;
            s.payload.zeroize();
            s.prepared = None;
            s.parameters = None;
            s.source_runtime = None;
            s.witness_context = None;
            r.revoke_private(session);
            Ok(())
        })
    })
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_free(session: u64) -> i32 {
    guard(|| {
        release(|r| {
            if r.typed_calls.remove(&session).is_some() {
                r.revoke_private(session);
                return Ok(());
            }
            r.sessions.remove(&session).ok_or(INVALID_HANDLE)?;
            r.revoke_private(session);
            Ok(())
        })
    })
}
unsafe fn length(token: u64, out: *mut usize, private: bool) -> i32 {
    guard_on_caller_stack(|| {
        if out.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe {
            out.write(0);
        }
        registry(|r| {
            let bytes = if private {
                &*r.private.get(&token).ok_or(INVALID_HANDLE)?.bytes
            } else {
                r.results.get(&token).ok_or(INVALID_HANDLE)?
            };
            unsafe {
                out.write(bytes.len());
            }
            Ok(())
        })
    })
}
unsafe fn copy(
    token: u64,
    buffer: *mut u8,
    capacity: usize,
    written: *mut usize,
    private: bool,
) -> i32 {
    guard_on_caller_stack(|| {
        if written.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe {
            written.write(0);
        }
        if buffer.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        registry(|r| {
            let bytes = if private {
                &*r.private.get(&token).ok_or(INVALID_HANDLE)?.bytes
            } else {
                r.results.get(&token).ok_or(INVALID_HANDLE)?
            };
            if capacity < bytes.len() {
                return Err(BUFFER_TOO_SMALL);
            }
            unsafe {
                std::ptr::copy_nonoverlapping(bytes.as_ptr(), buffer, bytes.len());
                written.write(bytes.len());
            }
            Ok(())
        })
    })
}
fn free(token: u64, private: bool) -> i32 {
    guard_on_caller_stack(|| {
        release(|r| {
            if private {
                r.private.remove(&token).ok_or(INVALID_HANDLE)?;
            } else {
                r.results.remove(&token).ok_or(INVALID_HANDLE)?;
            }
            Ok(())
        })
    })
}
macro_rules! buffers {
    ($len:ident,$copy:ident,$free:ident,$private:expr) => {
        /// # Safety
        /// out must reference writable size_t memory.
        #[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
        pub unsafe extern "C" fn $len(token: u64, out: *mut usize) -> i32 {
            unsafe { length(token, out, $private) }
        }
        /// # Safety
        /// buffer must reference capacity writable bytes and written a writable size_t.
        #[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
        pub unsafe extern "C" fn $copy(
            token: u64,
            buffer: *mut u8,
            capacity: usize,
            written: *mut usize,
        ) -> i32 {
            unsafe { copy(token, buffer, capacity, written, $private) }
        }
        #[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
        pub extern "C" fn $free(token: u64) -> i32 {
            free(token, $private)
        }
    };
}
buffers!(
    noctium_native_result_length,
    noctium_native_result_copy,
    noctium_native_result_free,
    false
);
buffers!(
    noctium_native_private_length,
    noctium_native_private_copy,
    noctium_native_private_free,
    true
);

#[cfg(test)]
mod witness_status_tests;

#[cfg(test)]
pub(crate) mod tests {
    use super::*;

    #[test]
    fn bundle_reason_is_thread_local_and_cleared_before_parsing_the_next_descriptor() {
        let _turn = turn_with_the_work_slots();
        let reason = || {
            let mut bytes = [0; 64];
            let length = unsafe { noctium_native_bundle_reason(bytes.as_mut_ptr(), bytes.len()) };
            bytes[..length].to_vec()
        };
        let error = artifacts::BundleError {
            code: "invalid_abi",
            message: "internal details".into(),
        };
        assert_eq!(guard_open(|| Err(bundle_status(error))), INVALID_ARGUMENT);
        assert_eq!(reason(), b"invalid_abi");
        assert!(std::thread::spawn(reason).join().unwrap().is_empty());
        let mut byte = 42;
        assert_eq!(unsafe { noctium_native_bundle_reason(&mut byte, 1) }, 0);
        assert_eq!(byte, 42);
        let descriptor = serde_json::to_vec(&json!({
            "abiVersion": 1, "profile": crate::profile::NAME,
            "bundleDirectory": "absent-noctium-test-bundle",
            "trustedManifestSha256": "0".repeat(64), "proofParametersSha256": "0".repeat(64),
            "k": 9, "ttl": 1,
        }))
        .unwrap();
        let mut target = 0;
        let mut result = 0;
        let open = |data: &[u8], target: &mut u64, result: &mut u64| unsafe {
            noctium_native_witness_target_begin(
                data.as_ptr(),
                data.len(),
                data.as_ptr(),
                data.len(),
                data.as_ptr(),
                data.len(),
                data.as_ptr(),
                data.len(),
                target,
                result,
            )
        };
        assert_eq!(
            open(&descriptor, &mut target, &mut result),
            INVALID_ARGUMENT
        );
        assert_eq!(reason(), b"io_error");
        assert_eq!(open(b"{}", &mut target, &mut result), INVALID_ARGUMENT);
        assert!(reason().is_empty());
    }

    #[test]
    fn maintenance_submit_prepared_checked_clears_output_on_error() {
        let attempt = b"test-maintenance-attempt";
        let transaction = [b'0'; 63];
        let descriptor = b"{}";
        let context = b"{}";
        let mut client = u64::MAX;
        let result = unsafe {
            noctium_native_contract_maintenance_submit_prepared_checked(
                0,
                attempt.as_ptr(),
                attempt.len(),
                transaction.as_ptr(),
                transaction.len(),
                descriptor.as_ptr(),
                descriptor.len(),
                context.as_ptr(),
                context.len(),
                &mut client,
            )
        };

        #[cfg(feature = "localnet")]
        assert_eq!(result, INVALID_ARGUMENT);
        #[cfg(not(feature = "localnet"))]
        assert_eq!(result, INVALID_STATE);
        assert_eq!(client, 0);
    }

    #[test]
    fn maintenance_proposal_abi_checks_the_request_before_any_handle() {
        let ready = br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"lock"}}"#;
        let cases: [(&[u8], i32); 7] = [
            (ready, INVALID_HANDLE),
            (
                br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"replaceVerifier","operation":"a"}}"#,
                INVALID_HANDLE,
            ),
            (br#"{"abiVersion":2,"ttl":1800,"action":{"kind":"lock"}}"#, INVALID_ARGUMENT),
            (br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"rotate"}}"#, INVALID_ARGUMENT),
            (br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"replaceVerifier"}}"#, INVALID_ARGUMENT),
            (
                br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"lock","operation":"a"}}"#,
                INVALID_ARGUMENT,
            ),
            (br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"lock"},"key":"a"}"#, INVALID_ARGUMENT),
        ];
        let empty = b"{}";
        let entropy = [7u8; 32];
        for (request, status) in cases {
            let (mut proposal, mut client) = (u64::MAX, u64::MAX);
            // Tests share the runtime's two work slots, so wait while others hold them.
            let settled = |call: &mut dyn FnMut() -> i32| {
                loop {
                    match call() {
                        LIMIT => std::thread::yield_now(),
                        status => break status,
                    }
                }
            };
            let proposed = settled(&mut || unsafe {
                noctium_native_contract_maintenance_propose(
                    0,
                    0,
                    request.as_ptr(),
                    request.len(),
                    &mut proposal,
                )
            });
            let started = settled(&mut || unsafe {
                noctium_client_contract_maintenance_start(
                    0,
                    0,
                    request.as_ptr(),
                    request.len(),
                    empty.as_ptr(),
                    empty.len(),
                    empty.as_ptr(),
                    empty.len(),
                    empty.as_ptr(),
                    empty.len(),
                    entropy.as_ptr(),
                    entropy.len(),
                    &mut client,
                )
            });
            assert_eq!((proposed, started), (status, status));
            assert_eq!((proposal, client), (0, 0));
        }
    }

    #[cfg(feature = "localnet")]
    #[test]
    fn staged_restore_requires_a_canonical_tagged_bootstrap_key() {
        let key = base_crypto::schnorr::VerifyingKey::default();
        let mut tagged = Vec::new();
        tagged_serialize(&key, &mut tagged).unwrap();
        let encoded = hex::encode(&tagged);
        assert_eq!(decode_bootstrap_verifier(&encoded), Ok(key));
        assert_eq!(
            decode_bootstrap_verifier(&encoded.to_ascii_uppercase()),
            Err(INVALID_ARGUMENT)
        );
        assert_eq!(
            decode_bootstrap_verifier(&format!("{encoded}00")),
            Err(INVALID_ARGUMENT)
        );
        assert_eq!(
            decode_bootstrap_verifier(&hex::encode(&tagged[tagged.len() - 32..])),
            Err(INVALID_ARGUMENT)
        );
    }

    #[test]
    fn contract_state_limit_is_separate_from_generic_byte_limit() {
        assert_eq!(MAX_BYTES, 1_048_576);
        assert_eq!(MAX_CONTRACT_STATE_BYTES, 2_097_152);

        let accepted_state = vec![0; MAX_BYTES + 1];
        assert!(unsafe { input(accepted_state.as_ptr(), MAX_BYTES, MAX_BYTES) }.is_ok());
        assert!(matches!(
            unsafe { input(accepted_state.as_ptr(), accepted_state.len(), MAX_BYTES) },
            Err(LIMIT)
        ));
        assert!(
            unsafe {
                input(
                    accepted_state.as_ptr(),
                    accepted_state.len(),
                    MAX_CONTRACT_STATE_BYTES,
                )
            }
            .is_ok()
        );

        let oversized_state = vec![0; MAX_CONTRACT_STATE_BYTES + 1];
        assert!(matches!(
            unsafe {
                input(
                    oversized_state.as_ptr(),
                    oversized_state.len(),
                    MAX_CONTRACT_STATE_BYTES,
                )
            },
            Err(LIMIT)
        ));
    }

    pub(crate) fn turn_with_the_work_slots() -> MutexGuard<'static, ()> {
        static TURN: Mutex<()> = Mutex::new(());
        TURN.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn hold_every_work_slot() -> [Work; MAX_WORK] {
        std::array::from_fn(|_| Work::reserve().unwrap())
    }

    #[test]
    fn a_busy_runtime_changes_no_client_state() {
        let _turn = turn_with_the_work_slots();
        let driver = crate::native_client::tests::prepared_driver();
        let client = registry(|r| {
            let token = r.token()?;
            r.clients.insert(token, Some(driver));
            Ok(token)
        })
        .unwrap();
        let current = || {
            registry(|r| {
                let driver = r.clients[&client].as_ref().ok_or(INVALID_STATE)?;
                Ok((driver.status(), driver.request()))
            })
            .unwrap()
        };
        let submit =
            |out: &mut u64| unsafe { noctium_client_command(client, b"submit".as_ptr(), 6, out) };
        let (before, _) = current();
        assert_eq!(before["status"], "ready");
        let mut result = u64::MAX;
        let held = hold_every_work_slot();
        assert_eq!(
            unsafe { noctium_client_advance(client, &mut result) },
            LIMIT
        );
        assert_eq!(result, 0);
        assert_eq!(current().0, before);
        result = u64::MAX;
        assert_eq!(submit(&mut result), LIMIT);
        assert_eq!(result, 0);
        assert_eq!(current().0, before);
        drop(held);
        assert_eq!(submit(&mut result), OK);
        assert_eq!(noctium_native_result_free(result), OK);

        let pending = current().1.unwrap();
        assert_eq!(pending.operation, "chain.snapshot.v1");
        let mut request = 0;
        assert_eq!(unsafe { noctium_client_request(client, &mut request) }, OK);
        let (slot, dispatch) = ReplySlot::reserve(request).unwrap();
        assert!(dispatch.is_some());
        let mut duplicate = 0;
        assert_eq!(
            unsafe { noctium_client_service_failure(request, &mut duplicate) },
            INVALID_STATE
        );
        drop(slot);
        let snapshot = crate::native_client::tests::test_snapshot(pending.policy.clone());
        let reply = service_reply(
            request,
            crate::native_client::ServiceReply::Snapshot(snapshot),
        )
        .unwrap();
        let metadata = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "requestId": pending.id.to_string(),
            "operation": pending.operation,
            "capability": pending.capability,
            "schema": pending.schema,
            "profile": crate::profile::NAME,
        }))
        .unwrap();
        let resume = |out: &mut u64| unsafe {
            noctium_client_resume(client, metadata.as_ptr(), metadata.len(), reply, out)
        };
        let held = hold_every_work_slot();
        assert_eq!(resume(&mut result), LIMIT);
        assert_eq!(result, 0);
        assert_eq!(current().1.unwrap().id, pending.id);
        drop(held);
        assert_eq!(noctium_client_service_free(request), OK);
        assert_eq!(noctium_client_service_free(reply), OK);
        let mut retry = 0;
        assert_eq!(
            unsafe { noctium_client_request_or_reply(client, &mut request, &mut retry) },
            OK
        );
        assert_eq!((request, retry), (0, reply));
        assert_eq!(resume(&mut result), OK);
        assert_eq!(noctium_native_result_free(result), OK);
        assert_eq!(current().1.unwrap().operation, "journal.persist.v1");
        assert_eq!(noctium_client_service_free(reply), INVALID_HANDLE);
        assert_eq!(
            unsafe { noctium_client_request_or_reply(client, &mut request, &mut retry) },
            OK
        );
        assert_ne!(request, 0);
        assert_eq!(retry, 0);
        let mut journal_reply = 0;
        assert_eq!(
            unsafe { noctium_client_service_failure(request, &mut journal_reply) },
            OK
        );
        let pending = current().1.unwrap();
        let metadata = serde_json::to_vec(&json!({
            "abiVersion": 1, "requestId": pending.id.to_string(), "operation": pending.operation,
            "capability": pending.capability, "schema": pending.schema, "profile": crate::profile::NAME,
        })).unwrap();
        let resume = |reply, out: &mut u64| unsafe {
            noctium_client_resume(client, metadata.as_ptr(), metadata.len(), reply, out)
        };
        let mut held = Vec::new();
        for _ in 0..MAX_RESULTS {
            assert_eq!(unsafe { noctium_client_advance(client, &mut result) }, OK);
            held.push(result);
        }
        assert_eq!(resume(journal_reply, &mut result), LIMIT);
        assert_eq!(result, 0);
        assert_eq!(noctium_client_service_free(request), OK);
        assert_eq!(noctium_client_service_free(journal_reply), OK);
        assert_eq!(noctium_native_result_free(held.pop().unwrap()), OK);
        assert_eq!(unsafe { noctium_client_request(client, &mut request) }, OK);
        #[cfg(feature = "localnet")]
        {
            assert_eq!(
                unsafe {
                    crate::localnet_ffi::noctium_localnet_resolve(
                        0,
                        request,
                        0,
                        std::ptr::null(),
                        0,
                        &mut retry,
                    )
                },
                OK
            );
            assert_eq!(retry, journal_reply);
        }
        assert_eq!(
            unsafe { noctium_client_service_failure(request, &mut retry) },
            OK
        );
        assert_eq!(retry, journal_reply);
        assert_eq!(resume(retry, &mut result), OK);
        assert_eq!(noctium_native_result_free(result), OK);
        assert_eq!(noctium_client_service_free(retry), INVALID_HANDLE);
        for token in held {
            assert_eq!(noctium_native_result_free(token), OK);
        }
        registry(|r| {
            r.clients.remove(&client);
            client_revoke(r, client);
            Ok(())
        })
        .unwrap();
    }

    /// Run one test of this binary in a child process, so a poisoned registry stays there.
    pub(crate) fn in_child(name: &str) -> bool {
        const CHILD: &str = "NOCTIUM_POISONED_REGISTRY_CHILD";
        if std::env::var_os(CHILD).is_some() {
            return true;
        }
        let status = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", name])
            .env(CHILD, "1")
            .status()
            .unwrap();
        assert!(status.success());
        false
    }

    pub(crate) fn poison() {
        assert_eq!(guard(|| registry(|_| panic!("poison"))), INTERNAL);
        assert_eq!(registry(|_| Ok(())), Err(INTERNAL));
    }

    #[test]
    fn a_poisoned_registry_still_releases_handles() {
        if !in_child("native_ffi::tests::a_poisoned_registry_still_releases_handles") {
            return;
        }
        let (result, idle, submitting) = registry(|r| {
            let result = r.result(vec![1])?;
            let idle = r.token()?;
            r.clients
                .insert(idle, Some(crate::native_client::tests::settled_driver()));
            let submitting = r.token()?;
            let mut driver = crate::native_client::tests::prepared_driver();
            driver
                .command(crate::native_client::Command::Submit)
                .map_err(|_| INTERNAL)?;
            r.clients.insert(submitting, Some(driver));
            Ok((result, idle, submitting))
        })
        .unwrap();
        let lease = Work::reserve().unwrap();
        poison();
        assert_eq!(noctium_native_result_free(result), OK);
        assert_eq!(noctium_native_result_free(result), INVALID_HANDLE);
        // Release never skips the durable-record check.
        assert_eq!(noctium_client_detach(submitting), INVALID_STATE);
        assert_eq!(noctium_client_detach(idle), OK);
        assert_eq!(noctium_client_service_free(1), INVALID_HANDLE);
        drop(lease);
        let Err(poisoned) = REGISTRY.get().unwrap().lock() else {
            panic!("expected a poisoned registry")
        };
        assert_eq!(poisoned.into_inner().active_work, 0);
    }

    #[test]
    fn a_result_over_the_size_limit_or_the_free_places_is_refused() {
        let mut registry = Registry::default();
        let largest = registry.result(vec![1; MAX_BYTES]).unwrap();
        assert_eq!(registry.result(vec![1; MAX_BYTES + 1]), Err(LIMIT));
        assert_eq!(registry.results.len(), 1);
        for _ in 1..MAX_RESULTS {
            registry.result(vec![1]).unwrap();
        }
        assert_eq!(registry.result(vec![1]), Err(LIMIT));
        registry.results.remove(&largest).unwrap();
        assert!(registry.result(vec![1]).is_ok());
    }

    struct CompletedSession {
        source: u64,
        from_witness: bool,
        deployment: crate::proof::ProvedNativeIntent,
        descriptor: Vec<u8>,
        setup: Vec<u8>,
    }

    impl CompletedSession {
        fn start_client(&self, descriptor: &[u8], client: &mut u64) -> i32 {
            let (bytes, length) = (descriptor.as_ptr(), descriptor.len());
            let (setup, setup_length) = (self.setup.as_ptr(), self.setup.len());
            unsafe {
                if self.from_witness {
                    noctium_client_start_from_witness(self.source, bytes, length, client)
                } else {
                    noctium_client_start(self.source, 1, bytes, length, setup, setup_length, client)
                }
            }
        }

        fn remove(self) {
            registry(|r| {
                r.sessions.remove(&self.source);
                Ok(())
            })
            .unwrap();
        }
    }

    fn completed_session(from_witness: bool) -> CompletedSession {
        let proved = crate::native_client::tests::proved_session();
        let source = registry(|r| {
            let source = r.token()?;
            r.sessions.insert(
                source,
                Session {
                    prepared: None,
                    parameters: None,
                    payload: Zeroizing::new(Vec::new()),
                    request_id: source,
                    capability: "test".into(),
                    manifest: "0".repeat(64),
                    max_response: MAX_BYTES,
                    phase: Phase::Complete(Vec::new()),
                    local_started: true,
                    proved: Some(crate::proof::ProvedIntent::test_unbound(proved.call)),
                    deployment: Some(proved.deployment.clone()),
                    client_started: [false; 2],
                    source_runtime: from_witness.then_some(proved.runtime),
                    witness_context: from_witness.then_some(1),
                },
            );
            Ok(source)
        })
        .unwrap();
        CompletedSession {
            source,
            from_witness,
            deployment: proved.deployment,
            descriptor: proved.descriptor,
            setup: proved.setup,
        }
    }

    fn start_call(from_witness: bool) -> (u64, crate::proof::ProvedNativeIntent) {
        let session = completed_session(from_witness);
        let deployment = session.deployment.clone();
        let mut client = 0;
        assert_eq!(session.start_client(&session.descriptor, &mut client), OK);
        session.remove();
        (client, deployment)
    }

    #[test]
    fn a_client_start_needs_the_profile_of_the_library() {
        let _turn = turn_with_the_work_slots();
        for (from_witness, profile, expected) in [
            (false, crate::profile::NAME, OK),
            (false, "other-profile", INVALID_ARGUMENT),
            (true, crate::profile::NAME, OK),
            (true, "other-profile", INVALID_ARGUMENT),
        ] {
            let session = completed_session(from_witness);
            let mut descriptor: serde_json::Value =
                serde_json::from_slice(&session.descriptor).unwrap();
            assert_eq!(descriptor["policy"]["profile"], crate::profile::NAME);
            descriptor["policy"]["profile"] = json!(profile);
            let mut client = 99;
            let status = session.start_client(descriptor.to_string().as_bytes(), &mut client);
            session.remove();
            let started = registry(|r| Ok(r.clients.remove(&client).is_some())).unwrap();
            assert_eq!(
                (status, client != 0, started),
                (expected, expected == OK, expected == OK),
                "{profile}, from a witness: {from_witness}"
            );
        }
    }

    #[test]
    fn wallet_requests_bind_the_proof_result_and_refuse_crossed_replies_before_consumption() {
        let _turn = turn_with_the_work_slots();
        let session = completed_session(false);
        let proof: Json = registry(|r| {
            let s = &r.sessions[&session.source];
            let bytes = proof_result(s.proved.as_ref().unwrap(), s.deployment.as_ref())?;
            Ok(serde_json::from_slice(&bytes).unwrap())
        })
        .unwrap();
        let mut deployment = Vec::new();
        tagged_serialize(&session.deployment, &mut deployment).unwrap();
        assert_eq!(
            proof["deploymentIntentSha256"],
            artifacts::digest(&deployment)
        );
        assert_ne!(proof["intentSha256"], proof["deploymentIntentSha256"]);
        assert_ne!(proof["intentSha256"], proof["publicIntentSha256"]);
        let mut client = 0;
        assert_eq!(session.start_client(&session.descriptor, &mut client), OK);
        let mut result = 0;
        assert_eq!(
            unsafe { noctium_client_command(client, b"prepare".as_ptr(), 7, &mut result) },
            OK
        );
        assert_eq!(noctium_native_result_free(result), OK);
        let mut metadata = registry(|r| {
            let driver = r.clients.get_mut(&client).unwrap().as_mut().unwrap();
            assert_eq!(
                driver.answer_snapshot(&session.deployment, false),
                Some("funding.native.v1")
            );
            Ok(driver.status())
        })
        .unwrap();
        session.remove();
        assert_eq!(metadata["intentSha256"], proof["intentSha256"]);
        metadata.as_object_mut().unwrap().retain(|key, _| {
            matches!(
                key.as_str(),
                "abiVersion" | "requestId" | "operation" | "capability" | "schema" | "profile"
            )
        });
        let mut request = 0;
        assert_eq!(unsafe { noctium_client_request(client, &mut request) }, OK);
        let mut reply = 0;
        assert_eq!(
            unsafe { noctium_client_service_failure(request, &mut reply) },
            OK
        );
        for expected in [MISSING_INTENT_SHA256, INTENT_SHA256_MISMATCH, OK] {
            if expected == INTENT_SHA256_MISMATCH {
                metadata["intentSha256"] = proof["deploymentIntentSha256"].clone();
            } else if expected == OK {
                metadata["intentSha256"] = proof["intentSha256"].clone();
            }
            let bytes = serde_json::to_vec(&metadata).unwrap();
            assert_eq!(
                unsafe {
                    noctium_client_resume(client, bytes.as_ptr(), bytes.len(), reply, &mut result)
                },
                expected
            );
            assert_eq!(result != 0, expected == OK);
        }
        assert_eq!(noctium_native_result_free(result), OK);
        assert_eq!(noctium_client_detach(client), OK);
    }

    #[test]
    fn a_session_call_on_a_replaced_state_never_asks_the_wallet() {
        let _turn = turn_with_the_work_slots();
        for (from_witness, changed) in [(false, true), (false, false), (true, true), (true, false)]
        {
            let (client, deployment) = start_call(from_witness);
            let mut result = 0;
            let prepare = |out: &mut u64| unsafe {
                noctium_client_command(client, b"prepare".as_ptr(), 7, out)
            };
            assert_eq!(prepare(&mut result), OK);
            assert_eq!(noctium_native_result_free(result), OK);
            let (asked, status) = registry(|r| {
                let driver = r.clients.get_mut(&client).ok_or(INVALID_HANDLE)?;
                let driver = driver.as_mut().ok_or(INVALID_STATE)?;
                let asked = driver.answer_snapshot(&deployment, changed);
                let status = driver.status();
                r.clients.remove(&client);
                Ok((asked, status))
            })
            .unwrap();
            if changed {
                assert_eq!(asked, None);
                assert_eq!(status["error"], "noctium_client_StaleState");
            } else {
                assert_eq!(asked, Some("funding.native.v1"), "{status}");
            }
        }
    }

    #[test]
    fn live_work_slots_survive_cancellation_and_free_until_owned_work_returns() {
        let _turn = turn_with_the_work_slots();
        let first = Work::reserve().unwrap();
        let second = Work::reserve().unwrap();
        let (a, b) = registry(|r| {
            let a = r.token()?;
            let b = r.token()?;
            for id in [a, b] {
                r.sessions.insert(
                    id,
                    Session {
                        prepared: None,
                        parameters: None,
                        payload: Zeroizing::new(vec![7; 32]),
                        request_id: id,
                        capability: "test".into(),
                        manifest: "0".repeat(64),
                        max_response: MAX_BYTES,
                        phase: Phase::Pending,
                        local_started: true,
                        proved: None,
                        deployment: None,
                        client_started: [false; 2],
                        source_runtime: None,
                        witness_context: None,
                    },
                );
            }
            Ok((a, b))
        })
        .unwrap();
        assert_eq!(noctium_native_cancel(a), OK);
        assert_eq!(noctium_native_free(a), OK);
        assert_eq!(noctium_native_free(b), OK);
        assert!(matches!(Work::reserve(), Err(LIMIT)));
        drop(first);
        let replacement = Work::reserve().unwrap();
        assert!(matches!(Work::reserve(), Err(LIMIT)));
        drop(second);
        drop(replacement);
        assert_eq!(registry(|r| Ok(r.active_work)), Ok(0));
    }
}

// Phase-B tokens carry typed Rust service objects, never caller-claimed receipt fields.
#[derive(Clone)]
pub(crate) struct ServiceRequest {
    pub owner: u64,
    pub request: Arc<crate::native_client::Request>,
}
struct ServiceResponse {
    owner: u64,
    request_id: u64,
    value: Option<crate::native_client::ServiceReply>,
    retry: bool,
}
const MAX_SERVICES: usize = 16;
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ClientReply {
    #[serde(default)]
    intent_sha256: Json,
    abi_version: u32,
    request_id: String,
    operation: String,
    capability: String,
    schema: String,
    profile: String,
}
fn check_approval_digest(expected: Option<&str>, supplied: &Json) -> Result<(), i32> {
    match expected {
        Some(_) if supplied.is_null() => Err(MISSING_INTENT_SHA256),
        Some(expected) if supplied.as_str() != Some(expected) => Err(INTENT_SHA256_MISMATCH),
        None if !supplied.is_null() => Err(INVALID_RESPONSE),
        _ => Ok(()),
    }
}
fn client_revoke(r: &mut Registry, owner: u64) {
    r.requests.retain(|_, q| q.owner != owner);
    r.replies.retain(|_, q| q.owner != owner);
    r.revoke_private(owner);
}
struct ClientLease {
    token: u64,
    driver: Option<crate::native_client::Driver>,
}
impl ClientLease {
    fn take(token: u64) -> Result<Self, i32> {
        registry(|r| {
            let slot = r.clients.get_mut(&token).ok_or(INVALID_HANDLE)?;
            let driver = slot.take().ok_or(INVALID_STATE)?;
            Ok(Self {
                token,
                driver: Some(driver),
            })
        })
    }
    fn driver(&mut self) -> Result<&mut crate::native_client::Driver, i32> {
        self.driver.as_mut().ok_or(INTERNAL)
    }
}
impl Drop for ClientLease {
    fn drop(&mut self) {
        let value = self.driver.take();
        let _ = release(|r| {
            let slot = r.clients.get_mut(&self.token).ok_or(INTERNAL)?;
            *slot = value;
            Ok(())
        });
    }
}
/// Poll under a reservation that the caller made before it changed the client.
fn client_poll(token: u64, _work: &Work) -> Result<serde_json::Value, i32> {
    let mut lease = ClientLease::take(token)?;
    lease.driver()?.poll().map_err(|_| INVALID_STATE)?;
    let status = lease.driver()?.status();
    drop(lease);
    registry(|r| {
        if r.clients
            .get(&token)
            .and_then(Option::as_ref)
            .and_then(|d| d.request())
            .is_none()
        {
            client_revoke(r, token)
        }
        Ok(())
    })?;
    Ok(status)
}
/// The work and result slots of one client call. Reserve both before the call changes the client,
/// so that `LIMIT` always means that nothing happened and the same call can be repeated.
struct ClientCall {
    work: Work,
    result: ResultRegistration,
}
impl ClientCall {
    fn reserve() -> Result<Self, i32> {
        Ok(Self {
            work: Work::reserve()?,
            result: ResultRegistration::reserve()?,
        })
    }

    fn poll(self, client: u64, out: *mut u64) -> Result<(), i32> {
        let status = encoded(client_poll(client, &self.work)?)?;
        let token = self.result.commit(status)?;
        unsafe { out.write(token) }
        Ok(())
    }
}
fn service_request(r: &Registry, token: u64) -> Result<ServiceRequest, i32> {
    let q = r.requests.get(&token).ok_or(INVALID_HANDLE)?;
    let current = r
        .clients
        .get(&q.owner)
        .and_then(Option::as_ref)
        .and_then(|d| d.request())
        .ok_or(INVALID_STATE)?;
    if current.id != q.request.id {
        return Err(INVALID_STATE);
    }
    Ok(q.clone())
}

fn existing_reply(r: &Registry, owner: u64, id: u64) -> Result<Option<u64>, i32> {
    for (&token, response) in &r.replies {
        if response.owner == owner && response.request_id == id {
            return response
                .value
                .as_ref()
                .map(|_| Some(token))
                .ok_or(INVALID_STATE);
        }
    }
    Ok(None)
}

pub(crate) struct ReplySlot(u64);

impl Drop for ReplySlot {
    fn drop(&mut self) {
        let mut r = lock().unwrap_or_else(PoisonError::into_inner);
        if r.replies.get(&self.0).is_some_and(|q| q.value.is_none()) {
            r.replies.remove(&self.0);
        }
    }
}

impl ReplySlot {
    pub(crate) fn reserve(request: u64) -> Result<(Self, Option<ServiceRequest>), i32> {
        registry(|r| {
            let q = service_request(r, request)?;
            if let Some(token) = existing_reply(r, q.owner, q.request.id)? {
                return Ok((Self(token), None));
            }
            if r.replies.len() >= MAX_SERVICES {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.replies.insert(
                token,
                ServiceResponse {
                    owner: q.owner,
                    request_id: q.request.id,
                    value: None,
                    retry: false,
                },
            );
            Ok((Self(token), Some(q)))
        })
    }

    pub(crate) fn token(&self) -> u64 {
        self.0
    }

    pub(crate) fn commit(
        &self,
        q: &ServiceRequest,
        value: crate::native_client::ServiceReply,
    ) -> Result<(), i32> {
        if !q.request.accepts(&value) {
            return Err(INVALID_RESPONSE);
        }
        registry(|r| {
            r.replies.get_mut(&self.0).ok_or(INVALID_HANDLE)?.value = Some(value);
            Ok(())
        })
    }
}

fn service_reply(request: u64, value: crate::native_client::ServiceReply) -> Result<u64, i32> {
    let (slot, pending) = ReplySlot::reserve(request)?;
    if let Some(q) = pending {
        slot.commit(&q, value)?;
    }
    Ok(slot.token())
}
/// # Safety
/// All input/output pointers must remain valid until return. Setup is a separate private channel.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_start(
    source: u64,
    kind: u32,
    descriptor: *const u8,
    descriptor_len: usize,
    setup: *const u8,
    setup_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        if kind > 1 {
            return Err(INVALID_ARGUMENT);
        }
        let descriptor: crate::native_client::Descriptor =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        let setup = unsafe { input(setup, setup_len, MAX_BYTES)? };
        let _work = Work::reserve()?;
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let s = r.sessions.get(&source).ok_or(INVALID_HANDLE)?;
            if !matches!(s.phase, Phase::Complete(_)) || s.client_started[kind as usize] {
                return Err(INVALID_STATE);
            }
            if kind == 1 && s.source_runtime.is_some() {
                return Err(INVALID_STATE);
            }
            let proved = s.proved.as_ref().ok_or(INVALID_STATE)?;
            let Some(ledger::structure::ContractAction::Call(call)) =
                proved.native().actions.iter_deref().next()
            else {
                return Err(INTERNAL);
            };
            let deploy = s.deployment.as_ref().ok_or(INVALID_STATE)?;
            let contract = if kind == 0 {
                let Some(ledger::structure::ContractAction::Deploy(d)) =
                    deploy.actions.iter_deref().next()
                else {
                    return Err(INTERNAL);
                };
                if d.address() != call.address {
                    return Err(INTERNAL);
                }
                crate::native_client::Contract::Deployment {
                    intent: deploy.clone(),
                    entrypoint: String::from_utf8(call.entry_point.0.clone())
                        .map_err(|_| INTERNAL)?,
                }
            } else {
                crate::native_client::Contract::call(proved)
            };
            let proved_state = (kind == 1)
                .then(|| crate::native_client::proved_deployment_state(&contract, deploy))
                .transpose()
                .map_err(|_| INTERNAL)?;
            let mut driver = crate::native_client::Driver::start(descriptor, setup, contract)
                .map_err(|_| INVALID_ARGUMENT)?;
            if let Some(proved_state) = proved_state {
                driver
                    .require_deployed_state(proved_state)
                    .map_err(|_| INTERNAL)?;
            }
            let token = r.token()?;
            r.clients.insert(token, Some(driver));
            r.sessions.get_mut(&source).ok_or(INTERNAL)?.client_started[kind as usize] = true;
            unsafe { out_client.write(token) }
            Ok(())
        })
    })
}

/// # Safety
/// Descriptor and output buffers must remain valid until return. The owned source Runtime is
/// consumed only after target, descriptor and recovery-envelope checks succeed.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_start_from_witness(
    source: u64,
    descriptor: *const u8,
    descriptor_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        let descriptor: crate::native_client::Descriptor =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        let _work = Work::reserve()?;
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            let session = r.sessions.get_mut(&source).ok_or(INVALID_HANDLE)?;
            if !matches!(session.phase, Phase::Complete(_))
                || session.client_started[1]
                || session.witness_context.is_none()
            {
                return Err(INVALID_STATE);
            }
            let proved = session.proved.as_ref().ok_or(INVALID_STATE)?;
            let contract = crate::native_client::Contract::call(proved);
            let deployment = session.deployment.as_ref().ok_or(INVALID_STATE)?;
            let proved_state = crate::native_client::proved_deployment_state(&contract, deployment)
                .map_err(|_| INTERNAL)?;
            let mut driver = crate::native_client::Driver::start_with_runtime(
                descriptor,
                &mut session.source_runtime,
                contract,
            )
            .map_err(|_| INVALID_ARGUMENT)?;
            driver
                .require_deployed_state(proved_state)
                .map_err(|_| INTERNAL)?;
            session.client_started[1] = true;
            r.clients.insert(token, Some(driver));
            unsafe { out_client.write(token) };
            Ok(())
        })
    })
}
/// # Safety
/// Every input must remain readable until return and `out_client` must be writable.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_recover_checked(
    descriptor: *const u8,
    descriptor_len: usize,
    context: *const u8,
    context_len: usize,
    transaction_id: *const u8,
    transaction_id_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        let descriptor = unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? };
        let descriptor = serde_json::from_slice(descriptor).map_err(|_| INVALID_ARGUMENT)?;
        let context = unsafe { input(context, context_len, MAX_RECOVERY_CONTEXT)? };
        let transaction_id = unsafe { input(transaction_id, transaction_id_len, 64)? };
        let transaction_id = std::str::from_utf8(transaction_id).map_err(|_| INVALID_ARGUMENT)?;
        let driver =
            crate::native_client::Driver::recover_checked(descriptor, context, transaction_id);
        unsafe { register_recovery(driver, out_client) }
    })
}
/// # Safety
/// `out_client` must be writable.
unsafe fn register_recovery(
    driver: Result<crate::native_client::Driver, crate::client::Error>,
    out_client: *mut u64,
) -> Result<(), i32> {
    let driver = driver.map_err(|_| INVALID_ARGUMENT)?;
    registry(|r| {
        if r.live_contexts() >= MAX_SESSIONS {
            return Err(LIMIT);
        }
        let token = r.token()?;
        r.clients.insert(token, Some(driver));
        unsafe { out_client.write(token) }
        Ok(())
    })
}
/// # Safety
/// command bytes and writable output token must remain valid until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_command(
    client: u64,
    command: *const u8,
    command_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let command = std::str::from_utf8(unsafe { input(command, command_len, 32)? })
            .ok()
            .and_then(crate::native_client::Command::parse)
            .ok_or(INVALID_ARGUMENT)?;
        let call = ClientCall::reserve()?;
        {
            let mut lease = ClientLease::take(client)?;
            lease
                .driver()?
                .command(command)
                .map_err(|_| INVALID_STATE)?;
        }
        call.poll(client, out_result)
    })
}
/// # Safety
/// out_result must reference a writable token.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_advance(client: u64, out_result: *mut u64) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        ClientCall::reserve()?.poll(client, out_result)
    })
}
/// # Safety
/// out_request must reference a writable opaque service token.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_request(client: u64, out_request: *mut u64) -> i32 {
    unsafe { client_request(client, out_request, None) }
}

/// # Safety
/// Both outputs must be writable and distinct.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_request_or_reply(
    client: u64,
    out_request: *mut u64,
    out_reply: *mut u64,
) -> i32 {
    unsafe { client_request(client, out_request, Some(out_reply)) }
}

unsafe fn client_request(client: u64, out_request: *mut u64, out_reply: Option<*mut u64>) -> i32 {
    guard(|| {
        unsafe { output(out_request)? };
        if let Some(out) = out_reply {
            unsafe { output(out)? };
        }
        registry(|r| {
            let request = r
                .clients
                .get(&client)
                .ok_or(INVALID_HANDLE)?
                .as_ref()
                .ok_or(INVALID_STATE)?
                .request()
                .ok_or(INVALID_STATE)?;
            if let Some(out) = out_reply
                && let Some(token) = existing_reply(r, client, request.id)?
            {
                unsafe { out.write(token) }
                return Ok(());
            }
            if r.requests.len() >= MAX_SERVICES {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.requests.insert(
                token,
                ServiceRequest {
                    owner: client,
                    request,
                },
            );
            unsafe { out_request.write(token) }
            Ok(())
        })
    })
}
/// # Safety
/// Reply correlation metadata/output token must remain valid until return. Reply payload is a checked Rust token.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_resume(
    client: u64,
    metadata: *const u8,
    metadata_len: usize,
    reply: u64,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let m: ClientReply =
            serde_json::from_slice(unsafe { input(metadata, metadata_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_RESPONSE)?;
        let id = m
            .request_id
            .parse::<u64>()
            .ok()
            .filter(|v| v.to_string() == m.request_id && *v > 0)
            .ok_or(INVALID_RESPONSE)?;
        let call = ClientCall::reserve();
        registry(|r| {
            let d = r
                .clients
                .get(&client)
                .ok_or(INVALID_HANDLE)?
                .as_ref()
                .ok_or(INVALID_STATE)?;
            let q = d.request().ok_or(INVALID_STATE)?;
            let response = r.replies.get_mut(&reply).ok_or(INVALID_HANDLE)?;
            if m.abi_version != 1
                || m.profile != crate::profile::NAME
                || m.operation != q.operation
                || m.capability != q.capability
                || m.schema != q.schema
                || id != q.id
                || response.owner != client
                || response.request_id != id
                || !q.accepts(response.value.as_ref().ok_or(INVALID_STATE)?)
            {
                return Err(INVALID_RESPONSE);
            }
            check_approval_digest(q.approval_digest(), &m.intent_sha256)?;
            if let Err(code) = &call {
                if *code == LIMIT {
                    response.retry = true;
                }
                return Err(*code);
            }
            let value = r
                .replies
                .remove(&reply)
                .and_then(|q| q.value)
                .ok_or(INTERNAL)?;
            r.clients
                .get(&client)
                .and_then(Option::as_ref)
                .ok_or(INVALID_STATE)?
                .complete(id, value)
                .map_err(|_| INVALID_RESPONSE)?;
            client_revoke(r, client);
            Ok(())
        })?;
        call?.poll(client, out_result)
    })
}
/// # Safety
/// out_reply must reference writable memory. This explicitly reports a host service failure, never rejection evidence.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_service_failure(request: u64, out_reply: *mut u64) -> i32 {
    guard(|| {
        unsafe { output(out_reply)? };
        let token = service_reply(request, crate::native_client::ServiceReply::Failure)?;
        unsafe { out_reply.write(token) }
        Ok(())
    })
}
/// # Safety
/// out_payload must reference writable memory. This separate token contains private native bytes.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_private_request(
    request: u64,
    out_payload: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_payload)? };
        let _work = Work::reserve()?;
        let q = registry(|r| {
            if r.replies.len() >= MAX_SERVICES {
                return Err(LIMIT);
            }
            service_request(r, request)
        })?;
        let bytes = q.request.private_bytes().map_err(|_| INVALID_STATE)?;
        if bytes.len() > 32 * 1024 * 1024 {
            return Err(LIMIT);
        }
        registry(|r| {
            if r.private.len() >= MAX_PRIVATE {
                return Err(LIMIT);
            }
            let current = r
                .clients
                .get(&q.owner)
                .and_then(Option::as_ref)
                .and_then(|d| d.request())
                .ok_or(INVALID_STATE)?;
            if current.id != q.request.id {
                return Err(INVALID_STATE);
            }
            let token = r.token()?;
            r.private.insert(
                token,
                Private {
                    bytes,
                    owner: q.owner,
                },
            );
            unsafe { out_payload.write(token) }
            Ok(())
        })
    })
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_client_service_free(token: u64) -> i32 {
    guard(|| {
        release(|r| {
            if let Some(response) = r.replies.get(&token) {
                if response.retry {
                    return Ok(());
                }
                if response.value.is_none() {
                    return Err(INVALID_HANDLE);
                }
            }
            if r.requests.remove(&token).is_none() && r.replies.remove(&token).is_none() {
                return Err(INVALID_HANDLE);
            }
            Ok(())
        })
    })
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_client_detach(client: u64) -> i32 {
    guard(|| {
        release(|r| {
            let d = r
                .clients
                .get(&client)
                .ok_or(INVALID_HANDLE)?
                .as_ref()
                .ok_or(INVALID_STATE)?;
            if !d.detachable() {
                return Err(INVALID_STATE);
            }
            r.clients.remove(&client);
            r.contract_client_targets.remove(&client);
            client_revoke(r, client);
            Ok(())
        })
    })
}
unsafe fn client_bytes(client: u64, out: *mut u64, state: bool) -> i32 {
    guard(|| {
        unsafe { output(out)? };
        let lease = ClientLease::take(client)?;
        let d = lease.driver.as_ref().ok_or(INTERNAL)?;
        let bytes = if state {
            d.receipt_state()
        } else {
            d.transaction()
        }
        .map_err(|_| INVALID_STATE)?;
        if bytes.len()
            > if state {
                MAX_CONTRACT_STATE_BYTES
            } else {
                4 * MAX_BYTES
            }
        {
            return Err(LIMIT);
        }
        drop(lease);
        registry(|r| {
            if r.results.len() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.results.insert(token, bytes);
            unsafe { out.write(token) }
            Ok(())
        })
    })
}
/// # Safety
/// out_result must reference writable memory. Returns only sealed public native transaction bytes.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_transaction(client: u64, out_result: *mut u64) -> i32 {
    unsafe { client_bytes(client, out_result, false) }
}
/// # Safety
/// out_result must reference writable memory. Returns full checked finalized public contract state.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_receipt_state(client: u64, out_result: *mut u64) -> i32 {
    unsafe { client_bytes(client, out_result, true) }
}

/// # Safety
/// out_private must reference writable memory. The context contains private host data.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_recovery_context(
    client: u64,
    out_private: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_private)? };
        registry(|r| {
            if r.private.len() >= MAX_PRIVATE {
                return Err(LIMIT);
            }
            let token = r.token()?;
            let context = r
                .clients
                .get(&client)
                .ok_or(INVALID_HANDLE)?
                .as_ref()
                .and_then(crate::native_client::Driver::recovery_context)
                .ok_or(INVALID_STATE)?;
            if context.len() > MAX_RECOVERY_CONTEXT {
                return Err(LIMIT);
            }
            let bytes = Zeroizing::new(context.to_vec());
            r.private.insert(
                token,
                Private {
                    bytes,
                    owner: client,
                },
            );
            unsafe { out_private.write(token) };
            Ok(())
        })
    })
}

pub(crate) fn service_public_bytes(bytes: Vec<u8>) -> Result<u64, i32> {
    registry(|r| r.result(bytes))
}
pub(crate) fn service_private_bytes(owner: u64, bytes: Zeroizing<Vec<u8>>) -> Result<u64, i32> {
    registry(|r| {
        if bytes.len() > MAX_BYTES || r.private.len() >= MAX_PRIVATE {
            return Err(LIMIT);
        }
        let token = r.token()?;
        r.private.insert(token, Private { bytes, owner });
        Ok(token)
    })
}
pub(crate) fn service_private_revoke(owner: u64) {
    let _ = release(|r| {
        r.revoke_private(owner);
        Ok(())
    });
}

fn validate_contract_target_begin(begin: &ContractTargetBegin) -> Result<(), i32> {
    if begin.abi_version != 1
        || begin.profile != crate::profile::NAME
        || begin.ttl == 0
        || begin.operations.is_empty()
        || begin.operations.len() > artifacts::MAX_ENTRIES
        || begin.journal_directory.as_os_str().len() > 4096
        || !begin.journal_directory.is_absolute()
    {
        return Err(INVALID_ARGUMENT);
    }
    Ok(())
}

fn verify_contract_bundle(
    begin: &ContractBundleBegin,
    profile: &str,
) -> Result<artifacts::VerifiedBundle, i32> {
    if begin.bundle_directory.as_os_str().len() > 4096 {
        return Err(INVALID_ARGUMENT);
    }
    let bundle = artifacts::verify(
        &begin.bundle_directory,
        Some(&begin.trusted_manifest_sha256),
    )
    .map_err(bundle_status)?;
    if bundle.manifest().profile != profile {
        return Err(INVALID_ARGUMENT);
    }
    Ok(bundle)
}

fn verify_contract_bundle_set(
    begin: &ContractTargetBegin,
) -> Result<artifacts::ContractBundleSet, i32> {
    let mut bundles = Vec::with_capacity(begin.operations.len());
    for operation in &begin.operations {
        bundles.push(verify_contract_bundle(operation, &begin.profile)?);
    }
    artifacts::ContractBundleSet::new(bundles).map_err(bundle_status)
}

#[cfg(feature = "localnet")]
fn decode_bootstrap_verifier(key_hex: &str) -> Result<base_crypto::schnorr::VerifyingKey, i32> {
    if key_hex.bytes().any(|byte| byte.is_ascii_uppercase()) {
        return Err(INVALID_ARGUMENT);
    }
    let bytes = hex::decode(key_hex).map_err(|_| INVALID_ARGUMENT)?;
    decode_tagged(&bytes)
}

fn contract_target_metadata(
    target: &crate::proof::WitnessContractTarget,
    contract_name: &str,
    operations: &[String],
    ttl: u64,
) -> Result<Vec<u8>, i32> {
    encoded(json!({
        "abiVersion": 1,
        "status": "contract_target_ready",
        "profile": crate::profile::NAME,
        "contractName": contract_name,
        "contractSetIdentity": target.identity(),
        "contractAddress": target.contract_address(),
        "operations": operations,
        "ttl": ttl
    }))
}

fn contract_set_details(bundles: &artifacts::ContractBundleSet) -> (String, Vec<String>) {
    (
        bundles.contract_name().to_owned(),
        bundles
            .iter()
            .map(|(operation, _)| operation.to_owned())
            .collect(),
    )
}

/// # Safety
/// All byte channels must stay readable and immutable until return. `state_config` contains
/// private initial contract state. `coins` must contain 32 bytes of fresh host entropy.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_target_begin(
    descriptor: *const u8,
    descriptor_len: usize,
    state_config: *const u8,
    state_config_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_target: *mut u64,
    out_metadata: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            output(out_target)?;
            output(out_metadata)?;
        }
        let begin: ContractTargetBegin =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        validate_contract_target_begin(&begin)?;
        let _work = Work::reserve()?;
        let bundles = verify_contract_bundle_set(&begin)?;
        let (contract_name, operations) = contract_set_details(&bundles);
        let mut rng = unsafe { entropy(coins, coins_len)? };
        let target = crate::proof::WitnessContractTarget::from_state_config(
            bundles,
            unsafe { input(state_config, state_config_len, MAX_BYTES)? },
            begin.ttl,
            &mut rng,
        )
        .map_err(proof_status)?;
        let metadata = contract_target_metadata(&target, &contract_name, &operations, begin.ttl)?;
        let target = Arc::new(target);
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let target_token = r.token()?;
            let metadata_token = r.result(metadata)?;
            r.contract_targets.insert(
                target_token,
                ContractTargetSlot {
                    target,
                    #[cfg(feature = "localnet")]
                    journal_directory: begin.journal_directory,
                    busy: false,
                    deployment_started: false,
                },
            );
            unsafe {
                out_target.write(target_token);
                out_metadata.write(metadata_token);
            }
            Ok(())
        })
    })
}

#[cfg(feature = "localnet")]
fn check_deployment_checkpoint(
    transaction: &crate::client::BoundTransaction,
    policy: &crate::client::NetworkPolicy,
    transaction_id: &str,
    address: &str,
) -> Result<(), i32> {
    if transaction.event() != crate::client::ContractEvent::Deploy
        || transaction.policy() != policy
        || transaction.transaction_id() != transaction_id
        || transaction.contract_address() != address
    {
        return Err(INVALID_RESPONSE);
    }
    Ok(())
}

#[cfg(all(test, feature = "localnet"))]
#[test]
fn deployment_recovery_requires_the_checkpoint_transaction() {
    let (attempt, _) = crate::client::tests::prepared_driver_fixture();
    let tx = attempt.transaction();
    let check = |id| check_deployment_checkpoint(&tx, tx.policy(), id, tx.contract_address());
    assert_eq!(check(tx.transaction_id()), Ok(()));
    assert_eq!(check(&"f".repeat(64)), Err(INVALID_RESPONSE));
}

/// Restore a journaled deployment. A checked descriptor may supply the prior verifier bundle
/// and canonical lowercase hex of the tagged Schnorr public key used at staged deployment.
///
/// # Safety
/// Same buffers as target_begin plus a public SDK60 deployment attempt identity. The explicit
/// journal directory is host-authorized and contains the durable deployment attempt.
#[cfg(feature = "localnet")]
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_target_restore(
    descriptor: *const u8,
    descriptor_len: usize,
    state_config: *const u8,
    state_config_len: usize,
    coins: *const u8,
    coins_len: usize,
    deployment_attempt_id: *const u8,
    deployment_attempt_id_len: usize,
    out_target: *mut u64,
    out_metadata: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            output(out_target)?;
            output(out_metadata)?;
        }
        #[derive(Deserialize)]
        #[serde(rename_all = "camelCase", deny_unknown_fields)]
        struct CheckedRestore {
            target: ContractTargetBegin,
            client: crate::native_client::Descriptor,
            transaction_id: String,
            contract_address: String,
            staged_verifier: Option<StagedVerifierRestore>,
        }
        let checked: CheckedRestore =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        crate::native_client::Driver::validate_descriptor(&checked.client)
            .map_err(|_| INVALID_ARGUMENT)?;
        if !crate::client::canonical_hash(&checked.transaction_id)
            || !crate::client::canonical_hash(&checked.contract_address)
        {
            return Err(INVALID_ARGUMENT);
        }
        let begin = checked.target;
        let staged_verifier = checked.staged_verifier;
        validate_contract_target_begin(&begin)?;
        let attempt_id = std::str::from_utf8(unsafe {
            input(deployment_attempt_id, deployment_attempt_id_len, 256)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        let _work = Work::reserve()?;
        let bundles = verify_contract_bundle_set(&begin)?;
        let (contract_name, operations) = contract_set_details(&bundles);
        let mut rng = unsafe { entropy(coins, coins_len)? };
        let state_config = unsafe { input(state_config, state_config_len, MAX_BYTES)? };
        let target = if let Some(staged) = staged_verifier {
            let bootstrap_key = decode_bootstrap_verifier(&staged.bootstrap_key_hex)?;
            let prior = verify_contract_bundle(&staged.prior, &begin.profile)?;
            crate::proof::WitnessContractTarget::from_staged_verifier_replacement_config(
                bundles,
                &prior,
                state_config,
                bootstrap_key,
                begin.ttl,
                &mut rng,
            )
        } else {
            crate::proof::WitnessContractTarget::from_state_config(
                bundles,
                state_config,
                begin.ttl,
                &mut rng,
            )
        }
        .map_err(proof_status)?;
        let store = crate::localnet::journal::DirectoryJournal::new(
            &begin.journal_directory,
            Duration::from_secs(2),
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        // Check the same authoritative record used to reconstruct the deployment.
        let attempt = block_on(crate::client::SubmissionAttempt::recover(
            &store, attempt_id,
        ))
        .map_err(|_| INVALID_RESPONSE)?;
        check_deployment_checkpoint(
            &attempt.transaction(),
            &checked.client.policy,
            &checked.transaction_id,
            &checked.contract_address,
        )?;
        let target = target
            .restore_deployment(&attempt, begin.ttl, &mut rng)
            .map_err(|_| INVALID_RESPONSE)?;
        let metadata = contract_target_metadata(&target, &contract_name, &operations, begin.ttl)?;
        let target = Arc::new(target);
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let target_token = r.token()?;
            let metadata_token = r.result(metadata)?;
            r.contract_targets.insert(
                target_token,
                ContractTargetSlot {
                    target,
                    journal_directory: begin.journal_directory,
                    busy: false,
                    deployment_started: true,
                },
            );
            unsafe {
                out_target.write(target_token);
                out_metadata.write(metadata_token);
            }
            Ok(())
        })
    })
}

#[cfg(not(feature = "localnet"))]
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_target_restore(
    _descriptor: *const u8,
    _descriptor_len: usize,
    _state_config: *const u8,
    _state_config_len: usize,
    _coins: *const u8,
    _coins_len: usize,
    _deployment_attempt_id: *const u8,
    _deployment_attempt_id_len: usize,
    out_target: *mut u64,
    out_metadata: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            output(out_target)?;
            output(out_metadata)?;
        }
        Err(INVALID_STATE)
    })
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct KeyCheck {
    abi_version: u32,
    k: u8,
    proof_parameters_sha256: String,
}

/// Make every operation's keys again from its circuit and compare them with the bundles.
/// A deployment and a verifier replacement are refused with INVALID_STATE before this.
/// Parameters for the largest circuit serve the smaller ones.
///
/// # Safety
/// The descriptor and parameters must reference immutable bytes until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_target_check_keys(
    target: u64,
    descriptor: *const u8,
    descriptor_len: usize,
    parameters: *const u8,
    parameters_len: usize,
) -> i32 {
    guard(|| {
        let check: KeyCheck =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        if check.abi_version != 1 {
            return Err(INVALID_ARGUMENT);
        }
        let _work = Work::reserve()?;
        let parameters = TrustedParameters::from_bytes(
            unsafe { input(parameters, parameters_len, TrustedParameters::MAX_BYTES)? },
            check.k,
            &check.proof_parameters_sha256,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        ContractTargetReservation::reserve(target)?
            .target
            .check_keys(&parameters)
            .map_err(bundle_status)
    })
}

/// # Safety
/// `operation`, client descriptor and private setup buffers must remain valid until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_contract_deployment_start(
    target: u64,
    operation: *const u8,
    operation_len: usize,
    client_descriptor: *const u8,
    client_descriptor_len: usize,
    setup: *const u8,
    setup_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        let operation = std::str::from_utf8(unsafe { input(operation, operation_len, 256)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        let descriptor =
            unsafe { input(client_descriptor, client_descriptor_len, MAX_DESCRIPTOR)? };
        let setup = unsafe { input(setup, setup_len, MAX_BYTES)? };
        let _work = Work::reserve()?;
        let target_reservation = ContractTargetReservation::reserve(target)?;
        if target_reservation.deployment_started {
            return Err(INVALID_STATE);
        }
        let registration = ContractClientRegistration::reserve()?;
        let client = target_reservation
            .target
            .start_deployment_client(operation, descriptor, setup)
            .map_err(|error| unchecked_keys(&error).unwrap_or(INVALID_ARGUMENT))?;
        let client_token = registration.commit(
            client.into_driver(),
            target,
            Arc::clone(&target_reservation.target),
            true,
        )?;
        unsafe { out_client.write(client_token) };
        Ok(())
    })
}

fn unchecked_keys(error: &crate::witness_execution::Error) -> Option<i32> {
    (*error == crate::witness_execution::Error::Proof(crate::proof::Error::KeysNotChecked))
        .then_some(INVALID_STATE)
}

fn maintenance_request(bytes: &[u8]) -> Result<crate::proof::MaintenanceRequest, i32> {
    crate::proof::MaintenanceRequest::parse(bytes).map_err(|_| INVALID_ARGUMENT)
}

/// Describe an unsigned maintenance update for the exact held contract state.
/// The state token stays with the caller.
///
/// # Safety
/// The request must reference immutable bytes and the output writable memory until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_maintenance_propose(
    target: u64,
    state: u64,
    request: *const u8,
    request_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let request = maintenance_request(unsafe { input(request, request_len, MAX_DESCRIPTOR)? })?;
        let _work = Work::reserve()?;
        let target = ContractTargetReservation::reserve(target)?;
        let current = ContractStateReservation::reserve(state)?;
        let summary = target
            .target
            .propose_maintenance(current.current()?, &request)
            .and_then(|proposal| proposal.summary())
            .map_err(|error| {
                unchecked_keys(&crate::witness_execution::Error::Proof(error))
                    .unwrap_or(INVALID_RESPONSE)
            })?;
        let token = registry(|r| r.result(encoded(summary)?))?;
        unsafe { out_result.write(token) };
        Ok(())
    })
}

/// Start a maintenance client from the owner's canonical tagged Schnorr signature.
/// The update is derived again from the held state. A refused signature keeps the token.
///
/// # Safety
/// Every input must reference immutable bytes and the output writable memory until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_contract_maintenance_start(
    target: u64,
    state: u64,
    request: *const u8,
    request_len: usize,
    signature: *const u8,
    signature_len: usize,
    client_descriptor: *const u8,
    client_descriptor_len: usize,
    setup: *const u8,
    setup_len: usize,
    entropy_ptr: *const u8,
    entropy_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        let request = maintenance_request(unsafe { input(request, request_len, MAX_DESCRIPTOR)? })?;
        let signature = unsafe { input(signature, signature_len, 1024)? };
        let descriptor =
            unsafe { input(client_descriptor, client_descriptor_len, MAX_DESCRIPTOR)? };
        let setup = unsafe { input(setup, setup_len, MAX_BYTES)? };
        let mut rng = unsafe { entropy(entropy_ptr, entropy_len)? };
        let _work = Work::reserve()?;
        let target_reservation = ContractTargetReservation::reserve(target)?;
        let mut current = ContractStateReservation::reserve(state)?;
        let registration = ContractClientRegistration::reserve()?;
        let client = target_reservation
            .target
            .start_authorized_maintenance_client(
                &mut current.current,
                &request,
                signature,
                descriptor,
                setup,
                &mut rng,
            )
            .map_err(|error| unchecked_keys(&error).unwrap_or(INVALID_RESPONSE))?;
        let client_token = registration.commit(
            client.into_driver(),
            target,
            Arc::clone(&target_reservation.target),
            false,
        )?;
        unsafe { out_client.write(client_token) };
        Ok(())
    })
}

/// # Safety
/// Output points to a writable u64. The SDK issues one state token only after finalized receipt
/// verification and durable compare-and-set completion.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_state_take(
    client: u64,
    out_state: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_state)? };
        let _work = Work::reserve()?;
        registry(|r| {
            if !r.clients.contains_key(&client) {
                return Err(INVALID_HANDLE);
            }
            if !r.contract_client_targets.contains_key(&client) {
                return Err(INVALID_STATE);
            }
            Ok(())
        })?;
        let registration = ContractStateRegistration::reserve()?;
        let mut lease = ClientLease::take(client)?;
        let current = lease
            .driver()?
            .current_state_context()
            .map_err(|_| INVALID_STATE)?;
        drop(lease);
        let state_token = registration.commit(current)?;
        unsafe { out_state.write(state_token) };
        Ok(())
    })
}

fn contract_witness_error(error: crate::witness_execution::Error) -> i32 {
    match error {
        crate::witness_execution::Error::State => INVALID_STATE,
        crate::witness_execution::Error::ResourceLimit => LIMIT,
        _ => INVALID_RESPONSE,
    }
}

fn contract_witness_status(value: &Json) -> Json {
    match value["status"].as_str().unwrap_or("ready") {
        "need_host" => {
            let request = &value["request"];
            json!({"abiVersion":1,"status":"need_host","request":{
                "requestId":request["requestId"],
                "attemptId":request["attemptId"],
                "operation":request["operation"],
                "capability":request["capability"],
                "schema":request["schema"]
            }})
        }
        "completed" => json!({"abiVersion":1,"status":"completed"}),
        "failed" => json!({"abiVersion":1,"status":"failed"}),
        "cancelled" => json!({"abiVersion":1,"status":"cancelled"}),
        _ => json!({"abiVersion":1,"status":"ready"}),
    }
}

fn contract_witness_private(
    owner: u64,
    value: crate::witness_execution::PrivateJson,
) -> Result<u64, i32> {
    let bytes = Zeroizing::new(serde_json::to_vec(value.as_json()).map_err(|_| INTERNAL)?);
    if bytes.len() > MAX_BYTES {
        return Err(LIMIT);
    }
    service_private_bytes(owner, bytes)
}

/// # Safety
/// All byte channels must remain readable and immutable until return. Source inputs are parsed
/// only after the selected authenticated operation and its SRS have been checked.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_begin(
    target: u64,
    state: u64,
    call_descriptor: *const u8,
    call_descriptor_len: usize,
    inputs: *const u8,
    inputs_len: usize,
    host_context: *const u8,
    host_context_len: usize,
    chain_parameters: *const u8,
    chain_parameters_len: usize,
    srs: *const u8,
    srs_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_witness: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_witness)? };
        let begin: ContractCallBegin = serde_json::from_slice(unsafe {
            input(call_descriptor, call_descriptor_len, MAX_DESCRIPTOR)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1 || begin.operation.is_empty() || begin.ttl == 0 {
            return Err(INVALID_ARGUMENT);
        }
        let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
        let srs = unsafe { input(srs, srs_len, TrustedParameters::MAX_BYTES)? };
        let context: crate::host::Context =
            serde_json::from_slice(unsafe { input(host_context, host_context_len, MAX_BYTES)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        let _work = Work::reserve()?;
        let target_reservation = ContractTargetReservation::reserve(target)?;
        if !target_reservation.deployment_started {
            return Err(INVALID_STATE);
        }
        let parameters =
            TrustedParameters::from_bytes(srs, begin.k, &begin.proof_parameters_sha256)
                .map_err(|_| INVALID_ARGUMENT)?;
        let operation = target_reservation
            .target
            .operation(&begin.operation, &parameters, begin.ttl)
            .map_err(|_| INVALID_ARGUMENT)?;
        if !operation
            .bundle()
            .map_err(|_| INVALID_ARGUMENT)?
            .manifest()
            .entries
            .iter()
            .any(|entry| entry.role == artifacts::Role::WitnessControl)
        {
            return Err(INVALID_ARGUMENT);
        }
        let mut source_inputs = NativePrivateInputs(
            serde_json::from_slice(unsafe { input(inputs, inputs_len, MAX_BYTES)? })
                .map_err(|_| INVALID_ARGUMENT)?,
        );
        let mut current = ContractStateReservation::reserve(state)?;
        let registration = ContractWitnessRegistration::reserve(state, target)?;
        if coins_len != 32 {
            return Err(INVALID_ARGUMENT);
        }
        let _coins = unsafe { input(coins, coins_len, 32)? };
        let execution = WitnessExecution::begin_contract_operation(
            &operation,
            &mut current.current,
            std::mem::take(&mut source_inputs.0),
            context,
            &parameters,
            &chain_parameters,
        )
        .map_err(contract_witness_error)?;
        let mut witness = Some(ContractWitness {
            target_token: target,
            target: Arc::clone(&target_reservation.target),
            execution: Some(execution),
            proof: None,
            proved_call: None,
            parameters: Some(parameters),
        });
        let token = match registration.commit(&mut current, &mut witness) {
            Ok(token) => token,
            Err(code) => {
                if let Some(witness) = witness.as_mut()
                    && let Some(execution) = witness.execution.as_mut()
                    && let Ok((mut result, state)) = execution.cancel_contract_operation()
                {
                    crate::host::private_json::wipe_json(&mut result);
                    current.current = Some(state);
                }
                return Err(code);
            }
        };
        current.consume();
        unsafe { out_witness.write(token) };
        Ok(())
    })
}

/// # Safety
/// out_result must reference writable memory. The result contains only host scheduling status.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_advance(
    witness: u64,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        let status = {
            let owner = lease.witness()?;
            if let Some(execution) = owner.execution.as_mut() {
                let result = execution.advance().map_err(contract_witness_error)?;
                contract_witness_status(result.as_json())
            } else if let Some(proved) = &owner.proved_call {
                json!({"abiVersion":1,"status":"completed","intentSha256":proved.intent_sha256()})
            } else if owner.proof.is_some() {
                contract_witness_status(&json!({"status":"completed"}))
            } else {
                return Err(INVALID_STATE);
            }
        };
        let token = registry(|r| r.result(encoded(status)?))?;
        unsafe { out_result.write(token) };
        Ok(())
    })
}

/// # Safety
/// out_private must reference writable memory. Read it through the native private buffer API.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_private_request(
    witness: u64,
    out_private: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_private)? };
        let mut lease = ContractWitnessLease::reserve(witness)?;
        let request = lease
            .witness()?
            .execution
            .as_mut()
            .ok_or(INVALID_STATE)?
            .private_request()
            .map_err(contract_witness_error)?;
        let token = contract_witness_private(witness, request)?;
        unsafe { out_private.write(token) };
        Ok(())
    })
}

/// # Safety
/// The typed provider response must remain readable and immutable until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_resume(
    witness: u64,
    response: *const u8,
    response_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let response: crate::control::TypedResponse =
            serde_json::from_slice(unsafe { input(response, response_len, MAX_BYTES)? })
                .map_err(|_| INVALID_RESPONSE)?;
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        let ack = encoded(json!({"abiVersion":1,"status":"accepted"}))?;
        let result_registration = ResultRegistration::reserve()?;
        let execution = lease.witness()?.execution.as_mut().ok_or(INVALID_STATE)?;
        execution
            .resume_typed(response)
            .map_err(contract_witness_error)?;
        service_private_revoke(witness);
        let token = result_registration.commit(ack)?;
        unsafe { out_result.write(token) };
        Ok(())
    })
}

fn prove_contract_witness(lease: &mut ContractWitnessLease, mut rng: StdRng) -> Result<(), i32> {
    if lease.witness()?.proved_call.is_none() {
        if lease.witness()?.proof.is_none() {
            let execution = lease.witness()?.execution.as_mut().ok_or(INVALID_STATE)?;
            let proof = execution
                .prepare_contract_proof(&mut rng)
                .map_err(contract_witness_error)?;
            let owner = lease.witness()?;
            owner.execution = None;
            owner.proof = Some(proof);
        }
        let owner = lease.witness()?;
        let proof = owner.proof.as_mut().ok_or(INVALID_STATE)?;
        let parameters = owner.parameters.as_ref().ok_or(INVALID_STATE)?;
        let proved_call = block_on(proof.prove(
            &LocalProver::new(rng),
            parameters,
            MAX_BYTES,
            futures::future::pending(),
        ))
        .map_err(contract_witness_error)?;
        let owner = lease.witness()?;
        owner.proof = None;
        owner.parameters = None;
        owner.proved_call = Some(proved_call);
    }
    Ok(())
}

/// # Safety
/// Fresh entropy bytes must remain readable until return. The returned private token is owned
/// by the witness and is revoked by client startup or witness free.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_prove_result(
    witness: u64,
    coins: *const u8,
    coins_len: usize,
    out_private: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_private)? };
        let rng = unsafe { entropy(coins, coins_len)? };
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        prove_contract_witness(&mut lease, rng)?;
        let bytes = lease
            .witness()?
            .proved_call
            .as_ref()
            .ok_or(INVALID_STATE)?
            .private_call_result()
            .map_err(contract_witness_error)?;
        let token = service_private_bytes(witness, bytes)?;
        unsafe { out_private.write(token) };
        Ok(())
    })
}

/// # Safety
/// Descriptor and fresh entropy bytes must remain readable until return. Successful client
/// startup consumes this witness handle. Proof and client startup errors retain its retry phase.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_contract_witness_start(
    witness: u64,
    client_descriptor: *const u8,
    client_descriptor_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        let descriptor =
            unsafe { input(client_descriptor, client_descriptor_len, MAX_DESCRIPTOR)? };
        let rng = unsafe { entropy(coins, coins_len)? };
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        service_private_revoke(witness);
        let target_token = lease.witness()?.target_token;
        let target = Arc::clone(&lease.witness()?.target);
        let registration = ContractClientRegistration::reserve_replacing_witness(witness)?;
        prove_contract_witness(&mut lease, rng)?;
        let driver = lease
            .witness()?
            .proved_call
            .as_mut()
            .ok_or(INVALID_STATE)?
            .start_call_client(descriptor)
            .map_err(contract_witness_error)?
            .into_driver();
        let client = registration.commit(driver, target_token, target, false)?;
        lease.finish()?;
        unsafe { out_client.write(client) };
        Ok(())
    })
}

/// # Safety
/// out_state must reference writable memory. Cancellation returns the exact current state only
/// before proof preparation consumes it.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_cancel(
    witness: u64,
    out_state: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_state)? };
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        let registration = ContractStateRegistration::reserve_replacing_witness(witness)?;
        let execution = lease.witness()?.execution.as_mut().ok_or(INVALID_STATE)?;
        let (mut result, state) = execution
            .cancel_contract_operation()
            .map_err(contract_witness_error)?;
        crate::host::private_json::wipe_json(&mut result);
        let state_token = registration.commit(state)?;
        lease.finish()?;
        unsafe { out_state.write(state_token) };
        Ok(())
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_contract_witness_free(witness: u64) -> i32 {
    guard(|| ContractWitnessLease::reserve(witness)?.finish())
}

/// # Safety
/// All byte channels must remain readable and immutable until return. Private scalar inputs are
/// parsed only after the authenticated target and operation have been selected.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_client_contract_call_start(
    target: u64,
    state: u64,
    call_descriptor: *const u8,
    call_descriptor_len: usize,
    inputs: *const u8,
    inputs_len: usize,
    chain_parameters: *const u8,
    chain_parameters_len: usize,
    srs: *const u8,
    srs_len: usize,
    coins: *const u8,
    coins_len: usize,
    client_descriptor: *const u8,
    client_descriptor_len: usize,
    setup: *const u8,
    setup_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        let begin: ContractCallBegin = serde_json::from_slice(unsafe {
            input(call_descriptor, call_descriptor_len, MAX_DESCRIPTOR)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1 || begin.operation.is_empty() || begin.ttl == 0 {
            return Err(INVALID_ARGUMENT);
        }
        let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
        let srs = unsafe { input(srs, srs_len, TrustedParameters::MAX_BYTES)? };
        let descriptor =
            unsafe { input(client_descriptor, client_descriptor_len, MAX_DESCRIPTOR)? };
        let setup = unsafe { input(setup, setup_len, MAX_BYTES)? };
        let _work = Work::reserve()?;
        let target_reservation = ContractTargetReservation::reserve(target)?;
        if !target_reservation.deployment_started {
            return Err(INVALID_STATE);
        }
        let parameters =
            TrustedParameters::from_bytes(srs, begin.k, &begin.proof_parameters_sha256)
                .map_err(|_| INVALID_ARGUMENT)?;
        let operation = target_reservation
            .target
            .operation(&begin.operation, &parameters, begin.ttl)
            .map_err(|_| INVALID_ARGUMENT)?;
        if operation
            .bundle()
            .map_err(|_| INVALID_ARGUMENT)?
            .manifest()
            .entries
            .iter()
            .any(|entry| entry.role == artifacts::Role::WitnessControl)
        {
            return Err(INVALID_ARGUMENT);
        }
        let mut inputs = NativePrivateInputs(
            serde_json::from_slice(unsafe { input(inputs, inputs_len, MAX_BYTES)? })
                .map_err(|_| INVALID_ARGUMENT)?,
        );
        let mut current = ContractStateReservation::reserve(state)?;
        let registration = ContractClientRegistration::reserve()?;
        let mut rng = unsafe { entropy(coins, coins_len)? };
        let prepared = PreparedProof::from_contract_witness_inputs(
            &operation,
            current.current()?,
            std::mem::take(&mut inputs.0),
            &chain_parameters,
            &mut rng,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        let response = Zeroizing::new(
            block_on(prepared.local_response(&parameters, MAX_BYTES, &mut rng))
                .map_err(|_| INVALID_RESPONSE)?,
        );
        let proved = block_on(prepared.attach_response(&parameters, &response, MAX_BYTES))
            .map_err(|_| INVALID_RESPONSE)?;
        let mut proved = Some(proved);
        let client = target_reservation
            .target
            .start_call_client(&operation, &mut proved, descriptor, setup)
            .map_err(|_| INVALID_ARGUMENT)?;
        let client_token = registration.commit(
            client.into_driver(),
            target,
            Arc::clone(&target_reservation.target),
            false,
        )?;
        current.consume();
        unsafe { out_client.write(client_token) };
        Ok(())
    })
}

#[cfg(feature = "localnet")]
enum ContractJournalAction {
    RecoverCall(*const u8, usize),
    RecoverMaintenance(*const u8, usize),
    SubmitPreparedMaintenance(*const u8, usize),
}

#[cfg(feature = "localnet")]
#[allow(clippy::too_many_arguments)]
unsafe fn register_contract_client_from_journal(
    target: u64,
    attempt_id: *const u8,
    attempt_id_len: usize,
    action: ContractJournalAction,
    client_descriptor: *const u8,
    client_descriptor_len: usize,
    host_context: *const u8,
    host_context_len: usize,
    out_client: *mut u64,
) -> Result<(), i32> {
    unsafe { output(out_client)? };
    let attempt_id = std::str::from_utf8(unsafe { input(attempt_id, attempt_id_len, 256)? })
        .map_err(|_| INVALID_ARGUMENT)?;
    let (bytes, len) = match action {
        ContractJournalAction::RecoverCall(bytes, len)
        | ContractJournalAction::RecoverMaintenance(bytes, len)
        | ContractJournalAction::SubmitPreparedMaintenance(bytes, len) => (bytes, len),
    };
    if len != 64 {
        return Err(INVALID_ARGUMENT);
    }
    let expected_transaction =
        std::str::from_utf8(unsafe { input(bytes, len, 64)? }).map_err(|_| INVALID_ARGUMENT)?;
    let descriptor = unsafe { input(client_descriptor, client_descriptor_len, MAX_DESCRIPTOR)? };
    let context = unsafe { input(host_context, host_context_len, MAX_RECOVERY_CONTEXT)? };
    let _work = Work::reserve()?;
    let target_reservation = ContractTargetReservation::reserve(target)?;
    let registration = ContractClientRegistration::reserve()?;
    let store = crate::localnet::journal::DirectoryJournal::new(
        &target_reservation.journal_directory,
        Duration::from_secs(2),
    )
    .map_err(|_| INVALID_ARGUMENT)?;
    let client = match action {
        ContractJournalAction::RecoverCall(_, _) => {
            block_on(target_reservation.target.recover_call_client(
                &store,
                attempt_id,
                expected_transaction,
                descriptor,
                context,
            ))
        }
        ContractJournalAction::RecoverMaintenance(_, _) => {
            block_on(target_reservation.target.recover_maintenance_client(
                &store,
                attempt_id,
                expected_transaction,
                descriptor,
                context,
            ))
        }
        ContractJournalAction::SubmitPreparedMaintenance(_, _) => block_on(
            target_reservation
                .target
                .submit_prepared_maintenance_client(
                    &store,
                    attempt_id,
                    expected_transaction,
                    descriptor,
                    context,
                ),
        ),
    }
    .map_err(|_| INVALID_RESPONSE)?;
    let token = registration.commit(
        client.into_driver(),
        target,
        Arc::clone(&target_reservation.target),
        false,
    )?;
    unsafe { out_client.write(token) };
    Ok(())
}

/// Recover the call named by a trusted checkpoint transaction ID.
///
/// # Safety
/// Caller buffers and the output pointer must remain valid until return.
#[cfg(feature = "localnet")]
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_call_recover_checked(
    target: u64,
    call_attempt_id: *const u8,
    call_attempt_id_len: usize,
    transaction_id: *const u8,
    transaction_id_len: usize,
    client_descriptor: *const u8,
    client_descriptor_len: usize,
    host_context: *const u8,
    host_context_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| unsafe {
        register_contract_client_from_journal(
            target,
            call_attempt_id,
            call_attempt_id_len,
            ContractJournalAction::RecoverCall(transaction_id, transaction_id_len),
            client_descriptor,
            client_descriptor_len,
            host_context,
            host_context_len,
            out_client,
        )
    })
}

#[cfg(not(feature = "localnet"))]
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_call_recover_checked(
    _target: u64,
    _call_attempt_id: *const u8,
    _call_attempt_id_len: usize,
    _transaction_id: *const u8,
    _transaction_id_len: usize,
    _client_descriptor: *const u8,
    _client_descriptor_len: usize,
    _host_context: *const u8,
    _host_context_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        Err(INVALID_STATE)
    })
}

/// Recover the maintenance transaction named by a trusted checkpoint transaction ID.
///
/// # Safety
/// Caller buffers and the output pointer must remain valid until return.
#[cfg(feature = "localnet")]
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_maintenance_recover_checked(
    target: u64,
    maintenance_attempt_id: *const u8,
    maintenance_attempt_id_len: usize,
    transaction_id: *const u8,
    transaction_id_len: usize,
    client_descriptor: *const u8,
    client_descriptor_len: usize,
    host_context: *const u8,
    host_context_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| unsafe {
        register_contract_client_from_journal(
            target,
            maintenance_attempt_id,
            maintenance_attempt_id_len,
            ContractJournalAction::RecoverMaintenance(transaction_id, transaction_id_len),
            client_descriptor,
            client_descriptor_len,
            host_context,
            host_context_len,
            out_client,
        )
    })
}

#[cfg(not(feature = "localnet"))]
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_maintenance_recover_checked(
    _target: u64,
    _maintenance_attempt_id: *const u8,
    _maintenance_attempt_id_len: usize,
    _transaction_id: *const u8,
    _transaction_id_len: usize,
    _client_descriptor: *const u8,
    _client_descriptor_len: usize,
    _host_context: *const u8,
    _host_context_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        Err(INVALID_STATE)
    })
}

/// Open a submit-only client for the prepared maintenance transaction named by a trusted checkpoint.
///
/// # Safety
/// Caller buffers and the output pointer must remain valid until return.
#[cfg(feature = "localnet")]
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_maintenance_submit_prepared_checked(
    target: u64,
    maintenance_attempt_id: *const u8,
    maintenance_attempt_id_len: usize,
    transaction_id: *const u8,
    transaction_id_len: usize,
    client_descriptor: *const u8,
    client_descriptor_len: usize,
    host_context: *const u8,
    host_context_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| unsafe {
        register_contract_client_from_journal(
            target,
            maintenance_attempt_id,
            maintenance_attempt_id_len,
            ContractJournalAction::SubmitPreparedMaintenance(transaction_id, transaction_id_len),
            client_descriptor,
            client_descriptor_len,
            host_context,
            host_context_len,
            out_client,
        )
    })
}

/// # Safety
/// The output pointer must remain valid until return.
#[cfg(not(feature = "localnet"))]
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_maintenance_submit_prepared_checked(
    _target: u64,
    _maintenance_attempt_id: *const u8,
    _maintenance_attempt_id_len: usize,
    _transaction_id: *const u8,
    _transaction_id_len: usize,
    _client_descriptor: *const u8,
    _client_descriptor_len: usize,
    _host_context: *const u8,
    _host_context_len: usize,
    out_client: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_client)? };
        Err(INVALID_STATE)
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_contract_target_free(target: u64) -> i32 {
    guard(|| {
        release(|r| {
            if r.contract_witnesses
                .values()
                .any(|witness| witness.target_token == target)
            {
                return Err(INVALID_STATE);
            }
            if r.contract_targets.get(&target).ok_or(INVALID_HANDLE)?.busy {
                return Err(INVALID_STATE);
            }
            r.contract_targets.remove(&target).ok_or(INVALID_HANDLE)?;
            Ok(())
        })
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_contract_state_free(state: u64) -> i32 {
    guard(|| {
        release(|r| {
            if r.contract_states.get(&state).ok_or(INVALID_HANDLE)?.busy {
                return Err(INVALID_STATE);
            }
            r.contract_states.remove(&state).ok_or(INVALID_HANDLE)?;
            Ok(())
        })
    })
}
