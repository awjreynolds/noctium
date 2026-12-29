use super::buffers::{encoded, entropy, input, output};
use super::contract_client::{ContractClientRegistration, unchecked_keys};
#[cfg(feature = "localnet")]
use super::contract_client::{ContractJournalAction, register_contract_client_from_journal};
use super::contract_state::ContractStateReservation;
use super::contract_target::ContractTargetReservation;
use super::registry::{Work, registry};
#[cfg(not(feature = "localnet"))]
use super::status::INVALID_STATE;
use super::status::{INVALID_ARGUMENT, INVALID_RESPONSE, MAX_BYTES, MAX_DESCRIPTOR};
use crate::abi_guard::guard;
use std::sync::Arc;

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
    crate::abi_guard::ffi_guard!(guard; [request, out_result] => {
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
    crate::abi_guard::ffi_guard!(guard; [request, signature, client_descriptor, setup, entropy_ptr, out_client] => {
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
    crate::abi_guard::ffi_guard!(guard; [maintenance_attempt_id, transaction_id, client_descriptor, host_context, out_client] => unsafe {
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
    crate::abi_guard::ffi_guard!(guard; [out_client] => {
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
    crate::abi_guard::ffi_guard!(guard; [maintenance_attempt_id, transaction_id, client_descriptor, host_context, out_client] => unsafe {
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
    crate::abi_guard::ffi_guard!(guard; [out_client] => {
        unsafe { output(out_client)? };
        Err(INVALID_STATE)
    })
}
