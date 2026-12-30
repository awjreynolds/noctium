use super::registry::{registry, release};
use super::slots::Private;
use super::status::{
    BUFFER_TOO_SMALL, INTERNAL, INVALID_ARGUMENT, INVALID_CHAIN_PARAMETERS, INVALID_HANDLE, LIMIT,
    MAX_BYTES, MAX_PRIVATE,
};
use crate::abi_guard::{guard, guard_on_caller_stack, state_decode_status};
use rand::{SeedableRng, rngs::StdRng};
use serde_json::Value as Json;
use serialize::{Deserializable, Serializable, Tagged, tagged_deserialize, tagged_serialize};
use std::collections::BTreeMap;
use zeroize::{Zeroize, Zeroizing};

pub(crate) unsafe fn output(pointer: *mut u64) -> Result<(), i32> {
    if pointer.is_null() {
        return Err(INVALID_ARGUMENT);
    }
    unsafe {
        pointer.write(0);
    }
    Ok(())
}

#[derive(Clone, Copy)]
pub(super) struct RawInput {
    pub(super) pointer: *const u8,
    pub(super) length: usize,
}

pub(crate) unsafe fn input<'a>(
    pointer: *const u8,
    length: usize,
    max: usize,
) -> Result<&'a [u8], i32> {
    if pointer.is_null() || length == 0 {
        return Err(INVALID_ARGUMENT);
    }
    if length > max || length > isize::MAX as usize {
        return Err(LIMIT);
    }
    Ok(unsafe { std::slice::from_raw_parts(pointer, length) })
}

/// The current ledger parameters, exactly as the caller read them from the chain.
pub(super) unsafe fn chain_input(
    p: *const u8,
    len: usize,
) -> Result<ledger::structure::LedgerParameters, i32> {
    if len == 0 || len > MAX_BYTES {
        return Err(INVALID_CHAIN_PARAMETERS);
    }
    crate::chain_parameters::decode_chain_parameters(unsafe { input(p, len, MAX_BYTES)? })
        .map_err(|_| INVALID_CHAIN_PARAMETERS)
}

/// # Safety
/// The pointer must reference readable memory of the stated length until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_check_chain_parameters(
    chain_parameters: *const u8,
    chain_parameters_len: usize,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [chain_parameters] => unsafe { chain_input(chain_parameters, chain_parameters_len) }.map(drop))
}

pub(crate) unsafe fn entropy(pointer: *const u8, length: usize) -> Result<StdRng, i32> {
    if length != 32 {
        return Err(INVALID_ARGUMENT);
    }
    let bytes = unsafe { input(pointer, length, 32)? };
    let mut seed = [0u8; 32];
    seed.copy_from_slice(bytes);
    let rng = StdRng::from_seed(seed);
    seed.zeroize();
    Ok(rng)
}

pub(super) fn encoded(value: serde_json::Value) -> Result<Vec<u8>, i32> {
    serde_json::to_vec(&value).map_err(|_| INTERNAL)
}

pub(super) fn decode_tagged<T>(bytes: &[u8]) -> Result<T, i32>
where
    T: Deserializable + Serializable + Tagged,
{
    let mut reader = bytes;
    let decoded = tagged_deserialize(&mut reader).map_err(|error| state_decode_status(&error))?;
    if !reader.is_empty() {
        return Err(INVALID_ARGUMENT);
    }
    let mut encoded = Vec::new();
    tagged_serialize(&decoded, &mut encoded).map_err(|_| INVALID_ARGUMENT)?;
    if encoded != bytes {
        return Err(INVALID_ARGUMENT);
    }
    Ok(decoded)
}

pub(super) struct NativePrivateInputs(pub(super) BTreeMap<String, Json>);

impl Drop for NativePrivateInputs {
    fn drop(&mut self) {
        for value in self.0.values_mut() {
            crate::host::private_json::wipe_json(value);
        }
    }
}

unsafe fn length(token: u64, out: *mut usize, private: bool) -> i32 {
    guard_on_caller_stack(|| {
        if out.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe {
            out.write(0);
        }
        registry(|r| {
            let bytes = if private {
                &*r.private_buffer(token).ok_or(INVALID_HANDLE)?.bytes
            } else {
                r.result_buffer(token).ok_or(INVALID_HANDLE)?
            };
            unsafe {
                out.write(bytes.len());
            }
            Ok(())
        })
    })
}

pub(super) unsafe fn copy(
    token: u64,
    buffer: *mut u8,
    capacity: usize,
    written: *mut usize,
    private: bool,
) -> i32 {
    guard_on_caller_stack(|| {
        if written.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe {
            written.write(0);
        }
        if buffer.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        registry(|r| {
            let bytes = if private {
                &*r.private_buffer(token).ok_or(INVALID_HANDLE)?.bytes
            } else {
                r.result_buffer(token).ok_or(INVALID_HANDLE)?
            };
            if capacity < bytes.len() {
                return Err(BUFFER_TOO_SMALL);
            }
            unsafe {
                std::ptr::copy_nonoverlapping(bytes.as_ptr(), buffer, bytes.len());
                written.write(bytes.len());
            }
            Ok(())
        })
    })
}

fn free(token: u64, private: bool) -> i32 {
    guard_on_caller_stack(|| {
        release(|r| {
            if private {
                r.remove_private_buffer(token).ok_or(INVALID_HANDLE)?;
            } else {
                r.remove_result_buffer(token).ok_or(INVALID_HANDLE)?;
            }
            Ok(())
        })
    })
}

macro_rules! buffers {
    ($len:ident,$copy:ident,$free:ident,$private:expr) => {
        /// # Safety
        /// out must reference writable size_t memory.
        #[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
        pub unsafe extern "C" fn $len(token: u64, out: *mut usize) -> i32 {
            unsafe { length(token, out, $private) }
        }
        /// # Safety
        /// buffer must reference capacity writable bytes and written a writable size_t.
        #[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
        pub unsafe extern "C" fn $copy(
            token: u64,
            buffer: *mut u8,
            capacity: usize,
            written: *mut usize,
        ) -> i32 {
            unsafe { copy(token, buffer, capacity, written, $private) }
        }
        #[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
        pub extern "C" fn $free(token: u64) -> i32 {
            free(token, $private)
        }
    };
}

buffers!(
    noctium_native_result_length,
    noctium_native_result_copy,
    noctium_native_result_free,
    false
);

buffers!(
    noctium_native_private_length,
    noctium_native_private_copy,
    noctium_native_private_free,
    true
);

pub(crate) fn service_public_bytes(bytes: Vec<u8>) -> Result<u64, i32> {
    registry(|r| r.result(bytes))
}

pub(crate) fn service_private_bytes(owner: u64, bytes: Zeroizing<Vec<u8>>) -> Result<u64, i32> {
    registry(|r| {
        if bytes.len() > MAX_BYTES || r.private_buffer_count() >= MAX_PRIVATE {
            return Err(LIMIT);
        }
        let token = r.token()?;
        r.insert_private_buffer(token, Private { bytes, owner });
        Ok(token)
    })
}

pub(crate) fn service_private_revoke(owner: u64) {
    let _ = release(|r| {
        r.revoke_private(owner);
        Ok(())
    });
}
