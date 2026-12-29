use crate::{abi_guard::guard, artifacts};

pub use crate::abi_guard::{
    BUFFER_TOO_SMALL, INTENT_SHA256_MISMATCH, INTERNAL, INVALID_ARGUMENT, INVALID_CHAIN_PARAMETERS,
    INVALID_HANDLE, INVALID_RESPONSE, INVALID_STATE, LIMIT, MISSING_INTENT_SHA256, OK,
};
pub use crate::primitives::{MAX_BYTES, MAX_CONTRACT_STATE_BYTES};

pub(super) const MAX_DESCRIPTOR: usize = 65_536;
pub(super) const MAX_RECOVERY_CONTEXT: usize = 1_200_000;
pub(super) const MAX_SESSIONS: usize = 8;
pub(super) const MAX_RESULTS: usize = 64;
pub(super) const MAX_PRIVATE: usize = 16;
pub(super) const MAX_WORK: usize = 2;
pub(super) const OPERATION: &str = "native.prove.v1";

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

pub(super) fn guard_open(operation: impl FnOnce() -> Result<(), i32> + Send) -> i32 {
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

pub(super) fn bundle_status(error: artifacts::BundleError) -> i32 {
    BUNDLE_REASON.set(error.code);
    limit_or_invalid(error.is_limit())
}

pub(super) fn proof_status(error: crate::proof::Error) -> i32 {
    limit_or_invalid(error.is_limit())
}
