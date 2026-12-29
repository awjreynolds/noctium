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
use std::panic::{AssertUnwindSafe, catch_unwind};

pub(crate) fn guard_on_caller_stack(operation: impl FnOnce() -> Result<(), i32>) -> i32 {
    match catch_unwind(AssertUnwindSafe(operation)) {
        Ok(Ok(())) => OK,
        Ok(Err(code)) => code,
        Err(_) => INTERNAL,
    }
}

pub(crate) fn guard(operation: impl FnOnce() -> Result<(), i32> + Send) -> i32 {
    if cfg!(target_family = "wasm") {
        guard_on_caller_stack(operation)
    } else {
        on_stack_of(STATE_STACK_BYTES, operation)
    }
}

const STATE_STACK_BYTES: usize = 8 * 1024 * 1024;

pub(crate) struct FfiPointer<'a, T>(pub(crate) &'a T);

unsafe impl Send for FfiPointer<'_, *const u8> {}
unsafe impl Send for FfiPointer<'_, *mut u64> {}
unsafe impl Send for FfiPointer<'_, Option<*mut u64>> {}

impl<T: Copy> FfiPointer<'_, T> {
    pub(crate) fn into_raw(self) -> T {
        *self.0
    }
}

macro_rules! ffi_guard {
    ($guard:ident; [$($pointer:ident),+] => $body:expr) => {{
        $(let $pointer = $crate::abi_guard::FfiPointer(&$pointer);)+
        $guard(move || {
            $(let $pointer = $pointer.into_raw();)+
            $body
        })
    }};
}
pub(crate) use ffi_guard;

fn on_stack_of(bytes: usize, operation: impl FnOnce() -> Result<(), i32> + Send) -> i32 {
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(bytes)
            .spawn_scoped(scope, move || guard_on_caller_stack(operation))
            .map_or(INTERNAL, |worker| worker.join().unwrap_or(INTERNAL))
    })
}

/// Status for a contract state that did not decode: `LIMIT` when it nests deeper than the
/// decoder allows, `INVALID_ARGUMENT` for damaged bytes.
pub(crate) fn state_decode_status(error: &std::io::Error) -> i32 {
    let text = error.to_string();
    if text.contains("Reached recursion limit")
        || text.contains("exceeded recursion depth deserializing")
    {
        LIMIT
    } else {
        INVALID_ARGUMENT
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_worker_refuses_to_move_a_mutex_guard() {
        use std::io::Write;
        use std::process::{Command, Stdio};

        let mut compiler = Command::new("rustc")
            .current_dir(env!("CARGO_MANIFEST_DIR"))
            .args(["--edition=2024", "--emit=metadata", "-o", "-", "-"])
            .stdin(Stdio::piped())
            .stdout(Stdio::null())
            .stderr(Stdio::piped())
            .spawn()
            .unwrap();
        compiler
            .stdin
            .take()
            .unwrap()
            .write_all(
                br#"
            #[path = "src/abi_guard.rs"] mod abi_guard;
            fn main() {
                let lock = std::sync::Mutex::new(());
                let held = lock.lock().unwrap();
                abi_guard::guard(move || { drop(held); Ok(()) });
            }
        "#,
            )
            .unwrap();
        let output = compiler.wait_with_output().unwrap();
        let diagnostics = String::from_utf8(output.stderr).unwrap();
        assert!(!output.status.success(), "guard accepted a MutexGuard");
        for required in ["E0277", "MutexGuard", "Send", "abi_guard::guard"] {
            assert!(diagnostics.contains(required), "{diagnostics}");
        }
    }

    #[test]
    fn a_worker_returns_the_status_of_its_operation() {
        let caller = std::thread::current().id();
        let mut worker = None;
        assert_eq!(
            guard(|| {
                worker = Some(std::thread::current().id());
                Ok(())
            }),
            OK
        );
        assert!(worker.is_some_and(|worker| worker != caller));
        assert_eq!(guard(|| Err(LIMIT)), LIMIT);
        assert_eq!(guard(|| panic!("operation")), INTERNAL);
    }

    #[test]
    fn a_worker_that_cannot_start_is_an_internal_failure() {
        let mut started = false;
        assert_eq!(
            on_stack_of(isize::MAX as usize & !0xFFFF, || {
                started = true;
                Ok(())
            }),
            INTERNAL
        );
        assert!(!started);
    }

    #[test]
    fn only_a_depth_failure_is_a_limit() {
        for depth in [
            "Reached recursion limit",
            "exceeded recursion depth deserializing",
        ] {
            assert_eq!(state_decode_status(&std::io::Error::other(depth)), LIMIT);
        }
        assert_eq!(
            state_decode_status(&std::io::Error::other("unexpected tag")),
            INVALID_ARGUMENT
        );
    }
}
