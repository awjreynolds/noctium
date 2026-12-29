use super::buffers::{encoded, input, output};
use super::registry::{Registry, ResultRegistration, Work, lock, registry, release};
use super::slots::{Phase, Private, ServiceRequest, ServiceResponse};
use super::status::{
    INTENT_SHA256_MISMATCH, INTERNAL, INVALID_ARGUMENT, INVALID_HANDLE, INVALID_RESPONSE,
    INVALID_STATE, LIMIT, MAX_BYTES, MAX_CONTRACT_STATE_BYTES, MAX_DESCRIPTOR, MAX_PRIVATE,
    MAX_RECOVERY_CONTEXT, MAX_RESULTS, MAX_SESSIONS, MISSING_INTENT_SHA256,
};
use crate::abi_guard::guard;
use serde::Deserialize;
use serde_json::Value as Json;
use std::sync::PoisonError;
use zeroize::Zeroizing;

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

pub(super) fn client_revoke(r: &mut Registry, owner: u64) {
    r.revoke_requests(owner);
    r.revoke_replies(owner);
    r.revoke_private(owner);
}

pub(super) struct ClientLease {
    token: u64,
    driver: Option<crate::native_client::Driver>,
}

impl ClientLease {
    pub(super) fn take(token: u64) -> Result<Self, i32> {
        registry(|r| {
            let slot = r.client_mut(token).ok_or(INVALID_HANDLE)?;
            let driver = slot.take().ok_or(INVALID_STATE)?;
            Ok(Self {
                token,
                driver: Some(driver),
            })
        })
    }
    pub(super) fn driver(&mut self) -> Result<&mut crate::native_client::Driver, i32> {
        self.driver.as_mut().ok_or(INTERNAL)
    }
}

impl Drop for ClientLease {
    fn drop(&mut self) {
        let value = self.driver.take();
        let _ = release(|r| {
            let slot = r.client_mut(self.token).ok_or(INTERNAL)?;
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
        if r.client(token)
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
    let q = r.request(token).ok_or(INVALID_HANDLE)?;
    let current = r
        .client(q.owner)
        .and_then(Option::as_ref)
        .and_then(|d| d.request())
        .ok_or(INVALID_STATE)?;
    if current.id != q.request.id {
        return Err(INVALID_STATE);
    }
    Ok(q.clone())
}

fn existing_reply(r: &Registry, owner: u64, id: u64) -> Result<Option<u64>, i32> {
    for (&token, response) in r.replies() {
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
        if r.reply(self.0).is_some_and(|q| q.value.is_none()) {
            r.remove_reply(self.0);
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
            if r.reply_count() >= MAX_SERVICES {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.insert_reply(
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
            r.reply_mut(self.0).ok_or(INVALID_HANDLE)?.value = Some(value);
            Ok(())
        })
    }
}

pub(super) fn service_reply(
    request: u64,
    value: crate::native_client::ServiceReply,
) -> Result<u64, i32> {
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
    crate::abi_guard::ffi_guard!(guard; [descriptor, setup, out_client] => {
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
            let s = r.session(source).ok_or(INVALID_HANDLE)?;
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
            r.insert_client(token, Some(driver));
            r.session_mut(source).ok_or(INTERNAL)?.client_started[kind as usize] = true;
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
    crate::abi_guard::ffi_guard!(guard; [descriptor, out_client] => {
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
            let session = r.session_mut(source).ok_or(INVALID_HANDLE)?;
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
            r.insert_client(token, Some(driver));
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
    crate::abi_guard::ffi_guard!(guard; [descriptor, context, transaction_id, out_client] => {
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
        r.insert_client(token, Some(driver));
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
    crate::abi_guard::ffi_guard!(guard; [command, out_result] => {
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
    crate::abi_guard::ffi_guard!(guard; [out_result] => {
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
    crate::abi_guard::ffi_guard!(guard; [out_request, out_reply] => {
        unsafe { output(out_request)? };
        if let Some(out) = out_reply {
            unsafe { output(out)? };
        }
        registry(|r| {
            let request = r
                .client(client)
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
            if r.request_count() >= MAX_SERVICES {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.insert_request(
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
    crate::abi_guard::ffi_guard!(guard; [metadata, out_result] => {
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
                .client(client)
                .ok_or(INVALID_HANDLE)?
                .as_ref()
                .ok_or(INVALID_STATE)?;
            let q = d.request().ok_or(INVALID_STATE)?;
            let response = r.reply_mut(reply).ok_or(INVALID_HANDLE)?;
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
                .remove_reply(reply)
                .and_then(|q| q.value)
                .ok_or(INTERNAL)?;
            r.client(client)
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
    crate::abi_guard::ffi_guard!(guard; [out_reply] => {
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
    crate::abi_guard::ffi_guard!(guard; [out_payload] => {
        unsafe { output(out_payload)? };
        let _work = Work::reserve()?;
        let q = registry(|r| {
            if r.reply_count() >= MAX_SERVICES {
                return Err(LIMIT);
            }
            service_request(r, request)
        })?;
        let bytes = q.request.private_bytes().map_err(|_| INVALID_STATE)?;
        if bytes.len() > 32 * 1024 * 1024 {
            return Err(LIMIT);
        }
        registry(|r| {
            if r.private_buffer_count() >= MAX_PRIVATE {
                return Err(LIMIT);
            }
            let current = r
                .client(q.owner)
                .and_then(Option::as_ref)
                .and_then(|d| d.request())
                .ok_or(INVALID_STATE)?;
            if current.id != q.request.id {
                return Err(INVALID_STATE);
            }
            let token = r.token()?;
            r.insert_private_buffer(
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
            if let Some(response) = r.reply(token) {
                if response.retry {
                    return Ok(());
                }
                if response.value.is_none() {
                    return Err(INVALID_HANDLE);
                }
            }
            if r.remove_request(token).is_none() && r.remove_reply(token).is_none() {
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
                .client(client)
                .ok_or(INVALID_HANDLE)?
                .as_ref()
                .ok_or(INVALID_STATE)?;
            if !d.detachable() {
                return Err(INVALID_STATE);
            }
            r.remove_client(client);
            r.remove_contract_client_target(client);
            client_revoke(r, client);
            Ok(())
        })
    })
}

unsafe fn client_bytes(client: u64, out: *mut u64, state: bool) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [out] => {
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
            if r.result_buffer_count() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.insert_result_buffer(token, bytes);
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
    crate::abi_guard::ffi_guard!(guard; [out_private] => {
        unsafe { output(out_private)? };
        registry(|r| {
            if r.private_buffer_count() >= MAX_PRIVATE {
                return Err(LIMIT);
            }
            let token = r.token()?;
            let context = r
                .client(client)
                .ok_or(INVALID_HANDLE)?
                .as_ref()
                .and_then(crate::native_client::Driver::recovery_context)
                .ok_or(INVALID_STATE)?;
            if context.len() > MAX_RECOVERY_CONTEXT {
                return Err(LIMIT);
            }
            let bytes = Zeroizing::new(context.to_vec());
            r.insert_private_buffer(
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
