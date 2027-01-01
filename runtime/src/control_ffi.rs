//! Separate host-control C ABI. No native artifact, proof, signing or commit handle is accepted.
//! Ordinary status/request data belongs to the invocation controller and may reveal private
//! scheduling. It is not a contract log. DF-00 covers successful scalar return payloads only.
use crate::{
    abi_guard::{guard, guard_on_caller_stack},
    control::{MAX_BYTES, MAX_PLAN_TEXT_BYTES, Response, Session, TypedResponse},
    host,
    host::private_json::{Private, private_json_bytes, wipe_json},
};
use serde::Deserialize;
use serde_json::{Value as Json, json, value::RawValue};
use std::{
    collections::BTreeMap,
    sync::{LockResult, Mutex, MutexGuard, OnceLock, PoisonError},
};
use zeroize::Zeroize;

pub const OK: i32 = 0;
pub const INVALID_ARGUMENT: i32 = 1;
pub const INVALID_HANDLE: i32 = 2;
pub const INVALID_STATE: i32 = 3;
pub const INVALID_RESPONSE: i32 = 4;
pub const LIMIT: i32 = 5;
pub const INTERNAL: i32 = 6;
pub const BUFFER_TOO_SMALL: i32 = 7;
const MAX_SESSIONS: usize = 64;
const MAX_RESULTS: usize = 256;
const MAX_PRIVATE_RESULTS: usize = 64;
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Begin {
    abi_version: u32,
    plan: Box<RawValue>,
    inputs: Private<BTreeMap<String, Json>>,
    host_context: host::Context,
    #[serde(default)]
    trusted_binding_sha256: Option<String>,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct NativeTargetBegin {
    abi_version: u32,
    inputs: Private<BTreeMap<String, Json>>,
    host_context: host::Context,
}
struct Bytes {
    bytes: Vec<u8>,
    private: bool,
    _accounting: Vec<crate::control::AggregateReservation>,
}
impl Drop for Bytes {
    fn drop(&mut self) {
        if self.private {
            self.bytes.zeroize();
        }
    }
}
struct Registry {
    next: u64,
    sessions: BTreeMap<u64, Session>,
    results: BTreeMap<u64, Bytes>,
}
impl Default for Registry {
    fn default() -> Self {
        Self {
            next: 1 << 63,
            sessions: BTreeMap::new(),
            results: BTreeMap::new(),
        }
    }
}
static REGISTRY: OnceLock<Mutex<Registry>> = OnceLock::new();
fn lock() -> LockResult<MutexGuard<'static, Registry>> {
    REGISTRY
        .get_or_init(|| Mutex::new(Registry::default()))
        .lock()
}
fn with_registry<T>(f: impl FnOnce(&mut Registry) -> Result<T, i32>) -> Result<T, i32> {
    f(&mut *lock().map_err(|_| INTERNAL)?)
}
/// Release a handle even after a panic poisoned the registry. Removal needs no other invariant,
/// and refusing it would keep private bytes alive until the process ends.
fn release<T>(f: impl FnOnce(&mut Registry) -> Result<T, i32>) -> Result<T, i32> {
    f(&mut lock().unwrap_or_else(PoisonError::into_inner))
}
impl Registry {
    fn token(&mut self) -> Result<u64, i32> {
        self.next = self.next.checked_add(1).ok_or(LIMIT)?;
        Ok(self.next)
    }
    fn result(&mut self, value: Json, private: bool) -> Result<u64, i32> {
        self.result_accounted(value, private, Vec::new())
    }
    fn result_accounted(
        &mut self,
        mut value: Json,
        private: bool,
        accounting: Vec<crate::control::AggregateReservation>,
    ) -> Result<u64, i32> {
        if private && self.results.values().filter(|b| b.private).count() >= MAX_PRIVATE_RESULTS {
            wipe_json(&mut value);
            return Err(LIMIT);
        }
        if self.results.len() >= MAX_RESULTS {
            if private {
                wipe_json(&mut value);
            }
            return Err(LIMIT);
        }
        let encoded = private_json_bytes(&value);
        if private {
            wipe_json(&mut value);
        }
        let mut encoded = encoded.map_err(|_| INTERNAL)?;
        if encoded.len() > MAX_BYTES {
            return Err(LIMIT);
        }
        let bytes = std::mem::take(&mut *encoded);
        let bytes = Bytes {
            bytes,
            private,
            _accounting: accounting,
        };
        let token = self.token()?;
        self.results.insert(token, bytes);
        Ok(token)
    }
}
unsafe fn output(pointer: *mut u64) -> Result<(), i32> {
    if pointer.is_null() {
        return Err(INVALID_ARGUMENT);
    }
    unsafe { pointer.write(0) }
    Ok(())
}
unsafe fn input<'a>(pointer: *const u8, length: usize) -> Result<&'a [u8], i32> {
    unsafe { bounded_input(pointer, length, MAX_BYTES) }
}
unsafe fn bounded_input<'a>(
    pointer: *const u8,
    length: usize,
    maximum: usize,
) -> Result<&'a [u8], i32> {
    if pointer.is_null() || length == 0 {
        return Err(INVALID_ARGUMENT);
    }
    if length > maximum {
        return Err(LIMIT);
    }
    Ok(unsafe { std::slice::from_raw_parts(pointer, length) })
}

/// # Safety
/// Input must reference length readable bytes. Output must reference a writable uint64_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_begin(
    bytes: *const u8,
    length: usize,
    out_session: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [bytes, out_session] => {
        unsafe { output(out_session)? };
        let bytes = unsafe { bounded_input(bytes, length, MAX_PLAN_TEXT_BYTES)? };
        let begin: Begin = serde_json::from_slice(bytes).map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1 {
            return Err(INVALID_ARGUMENT);
        }
        let session = Session::from_json_with_binding_sha256(
            serde_json::from_str(begin.plan.get()).map_err(|_| INVALID_ARGUMENT)?,
            begin.inputs.take(),
            begin.host_context,
            begin.trusted_binding_sha256.as_deref(),
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        with_registry(|r| {
            if r.sessions.len() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.sessions.insert(token, session);
            unsafe { out_session.write(token) };
            Ok(())
        })
    })
}
/// # Safety
/// Plan and begin buffers must stay readable until return. The target token is process-local.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_begin_from_native_target(
    target_context: u64,
    plan: *const u8,
    plan_length: usize,
    begin: *const u8,
    begin_length: usize,
    out_session: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [plan, begin, out_session] => {
        unsafe { output(out_session)? };
        let plan_bytes = unsafe { bounded_input(plan, plan_length, MAX_PLAN_TEXT_BYTES)? };
        let begin: NativeTargetBegin =
            serde_json::from_slice(unsafe { input(begin, begin_length)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1 {
            return Err(INVALID_ARGUMENT);
        }
        let authenticated_target =
            crate::native_ffi::native_target_context_snapshot(target_context)?;
        let session = Session::from_authenticated_native_target(
            plan_bytes,
            begin.inputs.take(),
            begin.host_context,
            authenticated_target,
        )
        .map_err(|_| INVALID_ARGUMENT)?;
        with_registry(|r| {
            if r.sessions.len() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let token = r.token()?;
            r.sessions.insert(token, session);
            unsafe { out_session.write(token) };
            Ok(())
        })
    })
}
trait ActionValue {
    fn into_action_parts(self) -> (Json, Vec<crate::control::AggregateReservation>);
}
impl ActionValue for Json {
    fn into_action_parts(self) -> (Json, Vec<crate::control::AggregateReservation>) {
        (self, Vec::new())
    }
}
impl ActionValue for crate::control::AccountedJson {
    fn into_action_parts(self) -> (Json, Vec<crate::control::AggregateReservation>) {
        self.into_parts()
    }
}
fn action<T: ActionValue>(
    session: u64,
    out_result: *mut u64,
    operation: impl FnOnce(&mut Session) -> Result<T, i32> + Send,
    private: bool,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [out_result] => {
        unsafe { output(out_result)? };
        run_action(session, out_result, operation, private)
    })
}
/// Run one session operation behind a panic guard, after the caller cleared `out_result`.
fn run_action<T: ActionValue>(
    session: u64,
    out_result: *mut u64,
    operation: impl FnOnce(&mut Session) -> Result<T, i32>,
    private: bool,
) -> Result<(), i32> {
    with_registry(|r| {
        if r.results.len() >= MAX_RESULTS {
            return Err(LIMIT);
        }
        let value = operation(r.sessions.get_mut(&session).ok_or(INVALID_HANDLE)?)?;
        let (json, accounting) = value.into_action_parts();
        let token = r.result_accounted(json, private, accounting)?;
        unsafe { out_result.write(token) };
        Ok(())
    })
}
pub(crate) fn peek_completed_invocation(
    session: u64,
    context_id: u64,
    target: &str,
    entrypoint: &str,
    control_plan: &Json,
    binding_bytes: &[u8],
    actual_relation: &Json,
) -> Result<crate::control::CompletedInputMap, i32> {
    with_registry(|r| {
        r.sessions
            .get(&session)
            .ok_or(INVALID_HANDLE)?
            .peek_completed_invocation(
                context_id,
                target,
                entrypoint,
                control_plan,
                binding_bytes,
                actual_relation,
            )
            .map_err(|_| INVALID_STATE)
    })
}
#[expect(
    clippy::too_many_arguments,
    reason = "Forward the complete invocation identity and input bindings to the session"
)]
pub(crate) fn take_completed_invocation(
    session: u64,
    context_id: u64,
    control_plan: &Json,
    binding_bytes: &[u8],
    actual_relation: &Json,
    expected_inputs: &crate::control::CompletedInputMap,
    target: &str,
    entrypoint: &str,
) -> Result<crate::control::CompletedInvocation, i32> {
    with_registry(|r| {
        let mut source = r.sessions.remove(&session).ok_or(INVALID_HANDLE)?;
        match source.take_completed_invocation(
            context_id,
            control_plan,
            binding_bytes,
            actual_relation,
            expected_inputs,
            target,
            entrypoint,
        ) {
            Ok(invocation) => Ok(invocation),
            Err(_) => {
                r.sessions.insert(session, source);
                Err(INVALID_STATE)
            }
        }
    })
}
/// # Safety
/// out_result must reference a writable uint64_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_advance(session: u64, out_result: *mut u64) -> i32 {
    action(
        session,
        out_result,
        |s| s.advance_accounted().map_err(|_| INVALID_STATE),
        false,
    )
}
/// # Safety
/// Input and output pointers must satisfy the declared readable/writable lengths.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_resume(
    session: u64,
    bytes: *const u8,
    length: usize,
    out_result: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [bytes, out_result] => {
        unsafe { output(out_result)? };
        let response: Response = serde_json::from_slice(unsafe { input(bytes, length)? })
            .map_err(|_| INVALID_RESPONSE)?;
        with_registry(|r| {
            if r.results.len() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let value = r
                .sessions
                .get_mut(&session)
                .ok_or(INVALID_HANDLE)?
                .resume(response)
                .map_err(|_| INVALID_RESPONSE)?;
            let token = r.result(value, false)?;
            unsafe { out_result.write(token) };
            Ok(())
        })
    })
}
/// # Safety
/// Input and output pointers must satisfy the declared readable/writable lengths.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_resume_typed(
    session: u64,
    bytes: *const u8,
    length: usize,
    out_result: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [bytes, out_result] => {
        unsafe { output(out_result)? };
        let response: TypedResponse = serde_json::from_slice(unsafe { input(bytes, length)? })
            .map_err(|_| INVALID_RESPONSE)?;
        with_registry(|r| {
            if r.results.len() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            let value = r
                .sessions
                .get_mut(&session)
                .ok_or(INVALID_HANDLE)?
                .resume_typed(response)
                .map_err(|_| INVALID_RESPONSE)?;
            let token = r.result(value, false)?;
            unsafe { out_result.write(token) };
            Ok(())
        })
    })
}
/// # Safety
/// Input and output pointers must satisfy the declared readable/writable lengths.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_stage(
    session: u64,
    bytes: *const u8,
    length: usize,
    out_result: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [bytes, out_result] => {
        unsafe { output(out_result)? };
        let stage: host::Stage = serde_json::from_slice(unsafe { input(bytes, length)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        with_registry(|r| {
            if r.results.len() >= MAX_RESULTS {
                return Err(LIMIT);
            }
            r.sessions
                .get_mut(&session)
                .ok_or(INVALID_HANDLE)?
                .stage(stage)
                .map_err(|_| INVALID_RESPONSE)?;
            let token = r.result(json!({"abiVersion":1,"status":"ready"}), false)?;
            unsafe { out_result.write(token) };
            Ok(())
        })
    })
}
/// # Safety
/// out_result must reference a writable uint64_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_cancel(session: u64, out_result: *mut u64) -> i32 {
    action(
        session,
        out_result,
        |s| s.cancel().map_err(|_| INVALID_STATE),
        false,
    )
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_control_free(session: u64) -> i32 {
    guard(|| {
        release(|r| {
            r.sessions
                .remove(&session)
                .map(|_| ())
                .ok_or(INVALID_HANDLE)
        })
    })
}
/// # Safety
/// out_result must reference a writable uint64_t. The returned token is private.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_private_request(
    session: u64,
    out_result: *mut u64,
) -> i32 {
    action(
        session,
        out_result,
        |s| s.private_request_accounted().map_err(|_| INVALID_STATE),
        true,
    )
}
/// # Safety
/// The relation buffer and output token must remain valid until return. The returned snapshot is private.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_private_completion(
    session: u64,
    relation: *const u8,
    relation_length: usize,
    out_result: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [relation, out_result] => {
        unsafe { output(out_result)? };
        let relation: Json = serde_json::from_slice(unsafe { input(relation, relation_length)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        let complete = |s: &mut Session| {
            s.private_completion_accounted(&relation)
                .map_err(|_| INVALID_STATE)
        };
        run_action(session, out_result, complete, true)
    })
}
/// # Safety
/// out_result must reference a writable uint64_t. The returned token is private.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_private_trace(session: u64, out_result: *mut u64) -> i32 {
    action(session, out_result, |s| Ok(s.private_trace()), true)
}
unsafe fn length(token: u64, out_length: *mut usize, private: bool) -> i32 {
    guard_on_caller_stack(|| {
        if out_length.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe { out_length.write(0) };
        with_registry(|r| {
            let b = r
                .results
                .get(&token)
                .filter(|b| b.private == private)
                .ok_or(INVALID_HANDLE)?;
            unsafe { out_length.write(b.bytes.len()) };
            Ok(())
        })
    })
}
unsafe fn copy(
    token: u64,
    buffer: *mut u8,
    capacity: usize,
    out_written: *mut usize,
    private: bool,
) -> i32 {
    guard_on_caller_stack(|| {
        if out_written.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe { out_written.write(0) };
        if buffer.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        with_registry(|r| {
            let b = r
                .results
                .get(&token)
                .filter(|b| b.private == private)
                .ok_or(INVALID_HANDLE)?;
            if capacity < b.bytes.len() {
                return Err(BUFFER_TOO_SMALL);
            }
            unsafe {
                std::ptr::copy_nonoverlapping(b.bytes.as_ptr(), buffer, b.bytes.len());
                out_written.write(b.bytes.len())
            };
            Ok(())
        })
    })
}
fn free(token: u64, private: bool) -> i32 {
    guard_on_caller_stack(|| {
        release(|r| {
            if r.results.get(&token).is_none_or(|b| b.private != private) {
                return Err(INVALID_HANDLE);
            }
            r.results.remove(&token);
            Ok(())
        })
    })
}
/// # Safety
/// out_length must reference a writable size_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_result_length(token: u64, out_length: *mut usize) -> i32 {
    unsafe { length(token, out_length, false) }
}
/// # Safety
/// buffer must reference capacity writable bytes. out_written must reference a writable size_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_result_copy(
    token: u64,
    buffer: *mut u8,
    capacity: usize,
    out_written: *mut usize,
) -> i32 {
    unsafe { copy(token, buffer, capacity, out_written, false) }
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_control_result_free(token: u64) -> i32 {
    free(token, false)
}
/// # Safety
/// out_length must reference a writable size_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_private_length(token: u64, out_length: *mut usize) -> i32 {
    unsafe { length(token, out_length, true) }
}
/// # Safety
/// buffer must reference capacity writable bytes. out_written must reference a writable size_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_control_private_copy(
    token: u64,
    buffer: *mut u8,
    capacity: usize,
    out_written: *mut usize,
) -> i32 {
    unsafe { copy(token, buffer, capacity, out_written, true) }
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_control_private_free(token: u64) -> i32 {
    free(token, true)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_results_share_the_total_limit_and_release_their_slots() {
        let mut registry = Registry::default();
        let first = registry.result(Json::Null, true).unwrap();
        for _ in 1..64 {
            registry.result(Json::Null, true).unwrap();
        }
        assert_eq!(registry.result(Json::Null, true), Err(LIMIT));
        registry.results.remove(&first).unwrap();
        registry.result(Json::Null, true).unwrap();
        for _ in 64..MAX_RESULTS {
            registry.result(Json::Null, false).unwrap();
        }
        assert_eq!(registry.result(Json::Null, false), Err(LIMIT));
    }

    #[test]
    fn private_copy_accepts_exact_capacity_and_release_clears_length_on_error() {
        let token = with_registry(|r| r.result(Json::Null, true)).unwrap();
        let mut bytes = [0; 4];
        let mut length = 0;
        assert_eq!(
            unsafe {
                noctium_control_private_copy(token, bytes.as_mut_ptr(), bytes.len(), &mut length)
            },
            OK
        );
        assert_eq!((&bytes, length), (b"null", 4));
        assert_eq!(noctium_control_private_free(token), OK);
        assert_eq!(
            unsafe { noctium_control_private_length(token, &mut length) },
            INVALID_HANDLE
        );
        assert_eq!(length, 0);
    }

    #[test]
    fn exhausted_result_tokens_never_replace_a_live_result() {
        let mut registry = Registry {
            next: u64::MAX - 1,
            ..Registry::default()
        };
        assert_eq!(registry.result(Json::Null, false), Ok(u64::MAX));
        assert_eq!(registry.result(Json::Null, true), Err(LIMIT));
        assert!(!registry.results[&u64::MAX].private);
    }

    #[test]
    fn a_refused_private_completion_clears_its_output() {
        let relations: [(&[u8], usize, i32); 3] = [
            (b"{", 1, INVALID_ARGUMENT),
            (b"{}", 0, INVALID_ARGUMENT),
            (b"{}", MAX_BYTES + 1, LIMIT),
        ];
        for (relation, length, status) in relations {
            let mut result = u64::MAX;
            assert_eq!(
                unsafe {
                    noctium_control_private_completion(
                        u64::MAX,
                        relation.as_ptr(),
                        length,
                        &mut result,
                    )
                },
                status
            );
            assert_eq!(result, 0);
        }
        assert_eq!(
            unsafe {
                noctium_control_private_completion(
                    u64::MAX,
                    b"{}".as_ptr(),
                    2,
                    std::ptr::null_mut(),
                )
            },
            INVALID_ARGUMENT
        );
    }

    #[test]
    fn a_poisoned_registry_still_releases_results() {
        const CHILD: &str = "NOCTIUM_POISONED_REGISTRY_CHILD";
        if std::env::var_os(CHILD).is_none() {
            let status = std::process::Command::new(std::env::current_exe().unwrap())
                .args([
                    "--exact",
                    "control_ffi::tests::a_poisoned_registry_still_releases_results",
                ])
                .env(CHILD, "1")
                .status()
                .unwrap();
            assert!(status.success());
            return;
        }
        let (public, private) =
            with_registry(|r| Ok((r.result(json!({}), false)?, r.result(json!({}), true)?)))
                .unwrap();
        assert_eq!(guard(|| with_registry(|_| panic!("poison"))), INTERNAL);
        assert_eq!(with_registry(|_| Ok(())), Err(INTERNAL));
        assert_eq!(noctium_control_result_free(public), OK);
        assert_eq!(noctium_control_private_free(private), OK);
        assert_eq!(noctium_control_free(public), INVALID_HANDLE);
    }
}
