//! Native proof ABI phase A plus explicit owned client tasks for phase B.
//! No foreign callback, stack frame or borrowed buffer survives an ABI call.

mod buffers;
mod client;
mod composition_owner;
mod contract_state;
mod contract_target;
mod contract_witness;
mod registry;
mod session;
mod slots;
mod status;
mod typed_call;
mod witness_target;

#[cfg(test)]
pub(crate) mod tests;
#[cfg(test)]
mod witness_status_tests;

#[cfg(feature = "localnet")]
pub(crate) use buffers::service_private_bytes;
pub(crate) use buffers::{entropy, input, output, service_private_revoke, service_public_bytes};
pub use buffers::{
    noctium_native_check_chain_parameters, noctium_native_private_copy,
    noctium_native_private_free, noctium_native_private_length, noctium_native_result_copy,
    noctium_native_result_free, noctium_native_result_length,
};
#[cfg(feature = "localnet")]
pub(crate) use client::ReplySlot;
pub use client::{
    noctium_client_advance, noctium_client_command, noctium_client_detach,
    noctium_client_private_request, noctium_client_receipt_state, noctium_client_recover_checked,
    noctium_client_recovery_context, noctium_client_request, noctium_client_request_or_reply,
    noctium_client_resume, noctium_client_service_failure, noctium_client_service_free,
    noctium_client_start, noctium_client_start_from_witness, noctium_client_transaction,
};
pub use composition_owner::{
    noctium_native_composition_owner_begin, noctium_native_composition_owner_free,
    noctium_native_composition_owner_prove,
};
pub use contract_state::{noctium_native_contract_state_free, noctium_native_contract_state_take};
pub use contract_target::{
    noctium_native_contract_target_begin, noctium_native_contract_target_check_keys,
    noctium_native_contract_target_free, noctium_native_contract_target_restore,
};
pub use contract_witness::{
    noctium_native_contract_witness_advance, noctium_native_contract_witness_begin,
    noctium_native_contract_witness_cancel, noctium_native_contract_witness_free,
    noctium_native_contract_witness_private_request, noctium_native_contract_witness_prove_result,
    noctium_native_contract_witness_resume,
};
pub(crate) use registry::Work;
#[cfg(test)]
pub(crate) use session::request_payload;
pub use session::{
    noctium_native_advance, noctium_native_begin, noctium_native_begin_from_witness,
    noctium_native_cancel, noctium_native_free, noctium_native_local_prove,
    noctium_native_private_request, noctium_native_resume,
};
pub use slots::PendingCall;
pub use status::{
    BUFFER_TOO_SMALL, INTENT_SHA256_MISMATCH, INTERNAL, INVALID_ARGUMENT, INVALID_CHAIN_PARAMETERS,
    INVALID_HANDLE, INVALID_RESPONSE, INVALID_STATE, LIMIT, MAX_BYTES, MAX_CONTRACT_STATE_BYTES,
    MISSING_INTENT_SHA256, OK, noctium_native_bundle_reason,
};
pub use typed_call::{noctium_native_prepare_call, take_prepared_call};
pub(crate) use witness_target::native_target_context_snapshot;
pub use witness_target::{noctium_native_target_context_free, noctium_native_witness_target_begin};

use crate::{
    abi_guard::guard,
    artifacts,
    proof::{PreparedProof, TrustedParameters},
};
use buffers::{NativePrivateInputs, chain_input, encoded};
use contract_state::ContractStateReservation;
use contract_target::ContractTargetReservation;
#[cfg(all(test, feature = "localnet"))]
use contract_target::check_deployment_checkpoint;
use contract_witness::{
    ContractCallBegin, ContractWitnessLease, contract_witness_error, prove_contract_witness,
};
use futures::executor::block_on;
use registry::{registry, release};
#[cfg(feature = "localnet")]
use status::MAX_RECOVERY_CONTEXT;
use status::{MAX_DESCRIPTOR, MAX_SESSIONS};
use std::sync::Arc;
#[cfg(feature = "localnet")]
use std::time::Duration;
use zeroize::Zeroizing;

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

#[cfg(all(test, feature = "localnet"))]
#[test]
fn deployment_recovery_requires_the_checkpoint_transaction() {
    let (attempt, _) = crate::client::tests::prepared_driver_fixture();
    let tx = attempt.transaction();
    let check = |id| check_deployment_checkpoint(&tx, tx.policy(), id, tx.contract_address());
    assert_eq!(check(tx.transaction_id()), Ok(()));
    assert_eq!(check(&"f".repeat(64)), Err(INVALID_RESPONSE));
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
