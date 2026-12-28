//! Native proof ABI phase A plus explicit owned client tasks for phase B.
//! No foreign callback, stack frame or borrowed buffer survives an ABI call.

mod buffers;
mod client;
mod composition_owner;
mod contract_client;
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

pub(crate) use buffers::{entropy, input, output, service_public_bytes};
pub use buffers::{
    noctium_native_check_chain_parameters, noctium_native_private_copy,
    noctium_native_private_free, noctium_native_private_length, noctium_native_result_copy,
    noctium_native_result_free, noctium_native_result_length,
};
#[cfg(feature = "localnet")]
pub(crate) use buffers::{service_private_bytes, service_private_revoke};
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
pub use contract_client::{
    noctium_client_contract_call_start, noctium_client_contract_deployment_start,
    noctium_client_contract_witness_start, noctium_native_contract_call_recover_checked,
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

use crate::abi_guard::guard;
use buffers::encoded;
use contract_client::{ContractClientRegistration, unchecked_keys};
#[cfg(feature = "localnet")]
use contract_client::{ContractJournalAction, register_contract_client_from_journal};
use contract_state::ContractStateReservation;
use contract_target::ContractTargetReservation;
#[cfg(all(test, feature = "localnet"))]
use contract_target::check_deployment_checkpoint;
use registry::registry;
use status::MAX_DESCRIPTOR;
use std::sync::Arc;

#[cfg(all(test, feature = "localnet"))]
#[test]
fn deployment_recovery_requires_the_checkpoint_transaction() {
    let (attempt, _) = crate::client::tests::prepared_driver_fixture();
    let tx = attempt.transaction();
    let check = |id| check_deployment_checkpoint(&tx, tx.policy(), id, tx.contract_address());
    assert_eq!(check(tx.transaction_id()), Ok(()));
    assert_eq!(check(&"f".repeat(64)), Err(INVALID_RESPONSE));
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
