use crate::{abi_guard::guard, artifacts};

pub const OK: i32 = 0;
pub const INVALID_ARGUMENT: i32 = 1;
pub const INVALID_HANDLE: i32 = 2;
pub const INVALID_STATE: i32 = 3;
pub const INVALID_RESPONSE: i32 = 4;
pub const LIMIT: i32 = 5;
pub const INTERNAL: i32 = 6;
pub const BUFFER_TOO_SMALL: i32 = 7;

/// The bytes given as the chain's current ledger parameters are empty or malformed.
pub const INVALID_CHAIN_PARAMETERS: i32 = 8;

pub const MISSING_INTENT_SHA256: i32 = 9;
pub const INTENT_SHA256_MISMATCH: i32 = 10;

// Real retained claim: 456,374 private request bytes, 3,852 response bytes, 4,433 attached bytes.
pub const MAX_BYTES: usize = 1_048_576;

/// Maximum tagged ContractState snapshot accepted at native and proof boundaries.
/// The admission test measures 1 MiB of raw OpaqueBytes across FAB map chunks plus
/// tagged state metadata at 1,053,037 bytes. Plan schema has a separate 1 MiB limit.
pub const MAX_CONTRACT_STATE_BYTES: usize = 2 * 1_048_576;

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

pub(super) fn guard_open(operation: impl FnOnce() -> Result<(), i32>) -> i32 {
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
