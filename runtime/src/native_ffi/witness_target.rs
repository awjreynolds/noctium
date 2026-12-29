use super::buffers::{encoded, entropy, input, output};
use super::registry::{Work, registry, release};
use super::slots::TargetContext;
use super::status::{
    INVALID_ARGUMENT, INVALID_HANDLE, INVALID_STATE, LIMIT, MAX_BYTES, MAX_DESCRIPTOR,
    MAX_SESSIONS, bundle_status, guard_open, proof_status,
};
use crate::{abi_guard::guard, artifacts, proof::TrustedParameters};
use serde::Deserialize;
use serde_json::json;
use std::{path::PathBuf, sync::Arc};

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

pub(crate) fn native_target_context_snapshot(
    token: u64,
) -> Result<crate::control::AuthenticatedNativeTarget, i32> {
    let _work = Work::reserve()?;
    let (directory, target) = registry(|r| {
        let context = r.target_context(token).ok_or(INVALID_HANDLE)?;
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
    crate::abi_guard::ffi_guard!(guard_open; [descriptor, state_config, parameters, coins, out_context, out_result] => {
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
            r.insert_target_context(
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
            if r.target_context(token)
                .ok_or(INVALID_HANDLE)?
                .reservation
                .is_some()
            {
                return Err(INVALID_STATE);
            }
            r.remove_target_context(token).ok_or(INVALID_HANDLE)?;
            Ok(())
        })
    })
}
