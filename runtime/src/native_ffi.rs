//! Native proof ABI phase A plus explicit owned client tasks for phase B.
//! No foreign callback, stack frame or borrowed buffer survives an ABI call.

mod buffers;
mod client;
mod composition_owner;
mod contract_client;
mod contract_maintenance;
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
pub(crate) use buffers::{entropy, service_private_bytes, service_private_revoke};
pub(crate) use buffers::{input, output, service_public_bytes};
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
pub use contract_client::{
    noctium_client_contract_call_start, noctium_client_contract_deployment_start,
    noctium_client_contract_witness_start, noctium_native_contract_call_recover_checked,
};
pub use contract_maintenance::{
    noctium_client_contract_maintenance_start, noctium_native_contract_maintenance_propose,
    noctium_native_contract_maintenance_recover_checked,
    noctium_native_contract_maintenance_submit_prepared_checked,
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

#[cfg(all(test, feature = "localnet"))]
use contract_target::check_deployment_checkpoint;

#[cfg(all(test, feature = "localnet"))]
#[test]
fn deployment_recovery_requires_the_checkpoint_transaction() {
    let (attempt, _) = crate::client::tests::prepared_driver_fixture();
    let tx = attempt.transaction();
    let check = |id| check_deployment_checkpoint(&tx, tx.policy(), id, tx.contract_address());
    assert_eq!(check(tx.transaction_id()), Ok(()));
    assert_eq!(check(&"f".repeat(64)), Err(INVALID_RESPONSE));
}
