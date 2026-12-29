#[cfg(feature = "localnet")]
use super::buffers::decode_tagged;
use super::buffers::{encoded, entropy, input, output};
use super::registry::{Work, registry, release};
use super::slots::ContractTargetSlot;
#[cfg(feature = "localnet")]
use super::status::INVALID_RESPONSE;
use super::status::{
    INTERNAL, INVALID_ARGUMENT, INVALID_HANDLE, INVALID_STATE, LIMIT, MAX_BYTES, MAX_DESCRIPTOR,
    MAX_SESSIONS, bundle_status, proof_status,
};
use crate::{abi_guard::guard, artifacts, proof::TrustedParameters};
#[cfg(feature = "localnet")]
use futures::executor::block_on;
use serde::Deserialize;
use serde_json::json;
#[cfg(feature = "localnet")]
use std::time::Duration;
use std::{path::PathBuf, sync::Arc};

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

#[cfg(feature = "localnet")]
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct CheckedRestore {
    target: ContractTargetBegin,
    client: crate::native_client::Descriptor,
    transaction_id: String,
    contract_address: String,
    staged_verifier: Option<StagedVerifierRestore>,
}

pub(super) struct ContractTargetReservation {
    token: u64,
    pub(super) target: Arc<crate::proof::WitnessContractTarget>,
    #[cfg(feature = "localnet")]
    pub(super) journal_directory: PathBuf,
    pub(super) deployment_started: bool,
}

impl ContractTargetReservation {
    pub(super) fn reserve(token: u64) -> Result<Self, i32> {
        registry(|r| {
            let slot = r.contract_target_mut(token).ok_or(INVALID_HANDLE)?;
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
            let slot = r.contract_target_mut(self.token).ok_or(INTERNAL)?;
            slot.busy = false;
            Ok(())
        });
    }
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
pub(super) fn decode_bootstrap_verifier(
    key_hex: &str,
) -> Result<base_crypto::schnorr::VerifyingKey, i32> {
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
    crate::abi_guard::ffi_guard!(guard; [descriptor, state_config, coins, out_target, out_metadata] => {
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
            r.insert_contract_target(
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
pub(super) fn check_deployment_checkpoint(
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

#[cfg(feature = "localnet")]
fn restore_deployment_target(
    begin: ContractTargetBegin,
    staged_verifier: Option<StagedVerifierRestore>,
    policy: &crate::client::NetworkPolicy,
    transaction_id: &str,
    contract_address: &str,
    state_config: *const u8,
    state_config_len: usize,
    coins: *const u8,
    coins_len: usize,
    attempt_id: &str,
) -> Result<(crate::proof::WitnessContractTarget, Vec<u8>, PathBuf), i32> {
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
    let attempt = block_on(crate::client::SubmissionAttempt::recover(
        &store, attempt_id,
    ))
    .map_err(|_| INVALID_RESPONSE)?;
    check_deployment_checkpoint(
        &attempt.transaction(),
        policy,
        transaction_id,
        contract_address,
    )?;
    let target = target
        .restore_deployment(&attempt, begin.ttl, &mut rng)
        .map_err(|_| INVALID_RESPONSE)?;
    let metadata = contract_target_metadata(&target, &contract_name, &operations, begin.ttl)?;
    Ok((target, metadata, begin.journal_directory))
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
    crate::abi_guard::ffi_guard!(guard; [descriptor, state_config, coins, deployment_attempt_id, out_target, out_metadata] => {
        unsafe {
            output(out_target)?;
            output(out_metadata)?;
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
        let (target, metadata, journal_directory) = restore_deployment_target(
            begin,
            staged_verifier,
            &checked.client.policy,
            &checked.transaction_id,
            &checked.contract_address,
            state_config,
            state_config_len,
            coins,
            coins_len,
            attempt_id,
        )?;
        let target = Arc::new(target);
        registry(|registry| {
            if registry.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let target_token = registry.token()?;
            let metadata_token = registry.result(metadata)?;
            registry.insert_contract_target(
                target_token,
                ContractTargetSlot {
                    target,
                    journal_directory,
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
    crate::abi_guard::ffi_guard!(guard; [out_target, out_metadata] => {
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
    crate::abi_guard::ffi_guard!(guard; [descriptor, parameters] => {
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

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_contract_target_free(target: u64) -> i32 {
    guard(|| {
        release(|r| {
            if r.has_witness_for_target(target) {
                return Err(INVALID_STATE);
            }
            if r.contract_target(target).ok_or(INVALID_HANDLE)?.busy {
                return Err(INVALID_STATE);
            }
            r.remove_contract_target(target).ok_or(INVALID_HANDLE)?;
            Ok(())
        })
    })
}
