use super::buffers::{RawInput, chain_input, encoded, entropy, input, output};
use super::registry::{Work, registry, release};
use super::slots::{Phase, Private, ProofReservation, Session};
use super::status::{
    INTERNAL, INVALID_ARGUMENT, INVALID_HANDLE, INVALID_RESPONSE, INVALID_STATE, LIMIT, MAX_BYTES,
    MAX_DESCRIPTOR, MAX_PRIVATE, MAX_RESULTS, MAX_SESSIONS, OPERATION, bundle_status, guard_open,
    proof_status,
};
use crate::{
    abi_guard::guard,
    artifacts,
    proof::{PreparedProof, TrustedParameters},
};
use futures::executor::block_on;
use serde::Deserialize;
use serde_json::json;
use std::{path::PathBuf, sync::Arc};
use zeroize::{Zeroize, Zeroizing};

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
struct Reply {
    abi_version: u32,
    request_id: u64,
    operation: String,
    capability: String,
    profile: String,
}

pub(super) fn proof_result(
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

fn pending(session: &Session) -> Result<(), i32> {
    if matches!(session.phase, Phase::Pending) {
        Ok(())
    } else {
        Err(INVALID_STATE)
    }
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

struct WitnessPreparation {
    begin: WitnessProofBegin,
    target: Arc<crate::proof::WitnessTarget>,
    authenticated_target: crate::control::AuthenticatedNativeTarget,
    expected_inputs: crate::control::CompletedInputMap,
    prepared: Arc<PreparedProof>,
    parameters: Arc<TrustedParameters>,
    payload: Zeroizing<Vec<u8>>,
    deployment: Option<crate::proof::ProvedNativeIntent>,
}

unsafe fn parse_witness_begin(
    descriptor: *const u8,
    descriptor_len: usize,
    chain_parameters: *const u8,
    chain_parameters_len: usize,
) -> Result<(WitnessProofBegin, ledger::structure::LedgerParameters), i32> {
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
            .all(|byte| byte.is_ascii_alphanumeric() || b"._-".contains(&byte))
    {
        return Err(INVALID_ARGUMENT);
    }
    let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
    Ok((begin, chain_parameters))
}

fn prepare_witness_session(
    begin: WitnessProofBegin,
    target_context: u64,
    control_session: u64,
    chain_parameters: ledger::structure::LedgerParameters,
    parameters_bytes: RawInput,
    coins: RawInput,
) -> Result<WitnessPreparation, i32> {
    let (directory, target) = registry(|registry| {
        if registry.live_contexts() > MAX_SESSIONS {
            return Err(LIMIT);
        }
        let context = registry
            .target_context(target_context)
            .ok_or(INVALID_HANDLE)?;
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
            unsafe {
                input(
                    parameters_bytes.pointer,
                    parameters_bytes.length,
                    TrustedParameters::MAX_BYTES,
                )?
            },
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
    let mut rng = unsafe { entropy(coins.pointer, coins.length)? };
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
    let (call_address, call_entrypoint) = prepared.call_target().map_err(|_| INVALID_ARGUMENT)?;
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
    Ok(WitnessPreparation {
        begin,
        target,
        authenticated_target,
        expected_inputs,
        prepared,
        parameters,
        payload,
        deployment,
    })
}

fn reserve_witness_session(
    target_context: u64,
    target: &Arc<crate::proof::WitnessTarget>,
) -> Result<ProofReservation, i32> {
    registry(|registry| {
        if registry.live_contexts() > MAX_SESSIONS {
            return Err(LIMIT);
        }
        let context = registry
            .target_context(target_context)
            .ok_or(INVALID_HANDLE)?;
        if !Arc::ptr_eq(&context.target, target) || context.reservation.is_some() {
            return Err(INVALID_STATE);
        }
        let reservation = ProofReservation {
            session: registry.token()?,
            request_id: registry.token()?,
        };
        registry
            .target_context_mut(target_context)
            .ok_or(INVALID_HANDLE)?
            .reservation = Some(reservation);
        Ok(reservation)
    })
}

fn take_witness_invocation(
    preparation: &WitnessPreparation,
    target_context: u64,
    control_session: u64,
    reservation: ProofReservation,
) -> Result<crate::control::CompletedInvocation, i32> {
    match crate::control_ffi::take_completed_invocation(
        control_session,
        target_context,
        &preparation.authenticated_target.control_plan,
        &preparation.authenticated_target.binding_bytes,
        &preparation.authenticated_target.relation,
        &preparation.expected_inputs,
        &preparation.authenticated_target.contract_address,
        &preparation.authenticated_target.entrypoint,
    ) {
        Ok(completed) => Ok(completed),
        Err(error) => {
            registry(|registry| {
                let context = registry
                    .target_context_mut(target_context)
                    .ok_or(INTERNAL)?;
                if context.reservation != Some(reservation) {
                    return Err(INTERNAL);
                }
                context.reservation = None;
                Ok(())
            })?;
            Err(error)
        }
    }
}

unsafe fn register_witness_session(
    preparation: WitnessPreparation,
    target_context: u64,
    reservation: ProofReservation,
    completed: crate::control::CompletedInvocation,
    out_session: *mut u64,
) -> Result<(), i32> {
    let crate::control::CompletedInvocation {
        context_id,
        mut inputs,
        runtime,
    } = completed;
    for value in inputs.values_mut() {
        crate::host::private_json::wipe_json(value);
    }
    registry(|registry| {
        let context = registry.target_context(target_context).ok_or(INTERNAL)?;
        if !Arc::ptr_eq(&context.target, &preparation.target)
            || context.reservation != Some(reservation)
        {
            return Err(INTERNAL);
        }
        registry.remove_target_context(target_context);
        registry.insert_session(
            reservation.session,
            Session {
                prepared: Some(preparation.prepared),
                parameters: Some(preparation.parameters),
                payload: preparation.payload,
                request_id: reservation.request_id,
                capability: preparation.begin.proof_service_capability,
                manifest: preparation.begin.trusted_manifest_sha256,
                max_response: preparation.begin.max_response_bytes,
                phase: Phase::Pending,
                local_started: false,
                proved: None,
                deployment: preparation.deployment,
                client_started: [false; 2],
                source_runtime: Some(runtime),
                witness_context: Some(context_id),
            },
        );
        unsafe { out_session.write(reservation.session) };
        Ok(())
    })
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
    crate::abi_guard::ffi_guard!(guard_open; [descriptor, chain_parameters, parameters, coins, out_session] => {
        unsafe { output(out_session)? };
        let (begin, chain_parameters) = unsafe {
            parse_witness_begin(
                descriptor,
                descriptor_len,
                chain_parameters,
                chain_parameters_len,
            )?
        };
        let _work = Work::reserve()?;
        let preparation = prepare_witness_session(
            begin,
            target_context,
            control_session,
            chain_parameters,
            RawInput {
                pointer: parameters,
                length: parameters_len,
            },
            RawInput {
                pointer: coins,
                length: coins_len,
            },
        )?;
        let reservation = reserve_witness_session(target_context, &preparation.target)?;
        let completed =
            take_witness_invocation(&preparation, target_context, control_session, reservation)?;
        unsafe {
            register_witness_session(
                preparation,
                target_context,
                reservation,
                completed,
                out_session,
            )
        }
    })
}

struct PreparedNativeSession {
    begin: Begin,
    prepared: Arc<PreparedProof>,
    parameters: Arc<TrustedParameters>,
    payload: Zeroizing<Vec<u8>>,
    deployment: Option<crate::proof::ProvedNativeIntent>,
}

fn prepare_native_session(
    begin: Begin,
    chain_parameters: ledger::structure::LedgerParameters,
    private_config: RawInput,
    parameters_bytes: RawInput,
    coins: RawInput,
) -> Result<PreparedNativeSession, i32> {
    let bundle = artifacts::verify(
        &begin.bundle_directory,
        Some(&begin.trusted_manifest_sha256),
    )
    .map_err(bundle_status)?;
    let parameters = Arc::new(
        TrustedParameters::from_bytes(
            unsafe {
                input(
                    parameters_bytes.pointer,
                    parameters_bytes.length,
                    TrustedParameters::MAX_BYTES,
                )?
            },
            begin.k,
            &begin.proof_parameters_sha256,
        )
        .map_err(|_| INVALID_ARGUMENT)?,
    );
    bundle.check_keys(&*parameters).map_err(bundle_status)?;
    let mut rng = unsafe { entropy(coins.pointer, coins.length)? };
    let prepared = Arc::new(
        PreparedProof::from_config(
            &bundle,
            unsafe { input(private_config.pointer, private_config.length, MAX_BYTES)? },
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
    Ok(PreparedNativeSession {
        begin,
        prepared,
        parameters,
        payload,
        deployment,
    })
}

fn register_native_session(
    preparation: PreparedNativeSession,
    out_session: *mut u64,
) -> Result<(), i32> {
    registry(|registry| {
        if registry.live_contexts() >= MAX_SESSIONS {
            return Err(LIMIT);
        }
        let token = registry.token()?;
        let request_id = registry.token()?;
        registry.insert_session(
            token,
            Session {
                prepared: Some(preparation.prepared),
                parameters: Some(preparation.parameters),
                payload: preparation.payload,
                request_id,
                capability: preparation.begin.proof_service_capability,
                manifest: preparation.begin.trusted_manifest_sha256,
                max_response: preparation.begin.max_response_bytes,
                phase: Phase::Pending,
                local_started: false,
                proved: None,
                deployment: preparation.deployment,
                client_started: [false; 2],
                source_runtime: None,
                witness_context: None,
            },
        );
        unsafe { out_session.write(token) };
        Ok(())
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
    crate::abi_guard::ffi_guard!(guard_open; [descriptor, private_config, chain_parameters, parameters, coins, out_session] => {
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
                .all(|byte| byte.is_ascii_alphanumeric() || b"._-".contains(&byte))
            || begin.max_response_bytes == 0
            || begin.max_response_bytes > MAX_BYTES
        {
            return Err(INVALID_ARGUMENT);
        }
        let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
        let _work = Work::reserve()?;
        registry(|registry| {
            if registry.live_contexts() >= MAX_SESSIONS {
                Err(LIMIT)
            } else {
                Ok(())
            }
        })?;
        let preparation = prepare_native_session(
            begin,
            chain_parameters,
            RawInput {
                pointer: private_config,
                length: private_len,
            },
            RawInput {
                pointer: parameters,
                length: parameters_len,
            },
            RawInput {
                pointer: coins,
                length: coins_len,
            },
        )?;
        register_native_session(preparation, out_session)
    })
}

/// # Safety
/// out_result must reference a writable token. Request metadata is host-private transport.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_advance(session: u64, out_result: *mut u64) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [out_result] => {
        unsafe {
            output(out_result)?;
        }
        registry(|r| {
            if let Some(call) = r.typed_call(session) {
                let result = r.result(call.summary.clone())?;
                unsafe { out_result.write(result) };
                return Ok(());
            }
            let s = r.session(session).ok_or(INVALID_HANDLE)?;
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
    crate::abi_guard::ffi_guard!(guard; [out_payload] => {
        unsafe {
            output(out_payload)?;
        }
        registry(|r| {
            if r.private_buffer_count() >= MAX_PRIVATE {
                return Err(LIMIT);
            }
            let source = if let Some(call) = r.typed_call(session) {
                &call.outputs
            } else {
                let s = r.session(session).ok_or(INVALID_HANDLE)?;
                pending(s)?;
                &s.payload
            };
            let mut bytes = Zeroizing::new(Vec::new());
            bytes.try_reserve_exact(source.len()).map_err(|_| LIMIT)?;
            bytes.extend_from_slice(source);
            let token = r.token()?;
            r.insert_private_buffer(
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
    crate::abi_guard::ffi_guard!(guard; [metadata, response, out_result] => {
        unsafe {
            output(out_result)?;
        }
        let reply: Reply =
            serde_json::from_slice(unsafe { input(metadata, metadata_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_RESPONSE)?;
        let _work = Work::reserve()?;
        let (prepared, params, max, deployment) = registry(|r| {
            if r.result_buffer_count() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let s = r.session(session).ok_or(INVALID_HANDLE)?;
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
            let s = r.session(session).ok_or(INVALID_STATE)?;
            pending(s)?;
            if s.request_id != reply.request_id {
                return Err(INVALID_RESPONSE);
            }
            let token = r.result(bytes.clone())?;
            let s = r.session_mut(session).ok_or(INTERNAL)?;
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
    crate::abi_guard::ffi_guard!(guard; [coins, out_response] => {
        unsafe {
            output(out_response)?;
        }
        let rng = unsafe { entropy(coins, coins_len)? };
        let _work = Work::reserve()?;
        let (owner, request, prepared, params, max) = registry(|r| {
            if r.result_buffer_count() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let owner = r.private_buffer(payload).ok_or(INVALID_HANDLE)?.owner;
            let s = r.session_mut(owner).ok_or(INVALID_HANDLE)?;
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
            let s = r.session(owner).ok_or(INVALID_STATE)?;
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
            let s = r.session_mut(session).ok_or(INVALID_HANDLE)?;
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
            if r.remove_typed_call(session).is_some() {
                r.revoke_private(session);
                return Ok(());
            }
            r.remove_session(session).ok_or(INVALID_HANDLE)?;
            r.revoke_private(session);
            Ok(())
        })
    })
}
