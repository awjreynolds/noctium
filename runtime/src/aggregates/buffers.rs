use super::{MAX_TRANSPORT_BYTES, Schema};
use std::collections::BTreeMap;
use std::sync::{Mutex, OnceLock};
use zeroize::Zeroize;

// This buffer namespace is independent from session/public/private runtime tokens.
// Returned bytes contain caller values and must not be logged or published.
const OK: i32 = 0;
const INVALID_ARGUMENT: i32 = 1;
const INVALID_HANDLE: i32 = 2;
const LIMIT: i32 = 5;
const INTERNAL: i32 = 6;
const BUFFER_TOO_SMALL: i32 = 7;
const MAX_BUFFERS: usize = 64;
struct Buffers {
    next: u64,
    data: BTreeMap<u64, Vec<u8>>,
}
static BUFFERS: OnceLock<Mutex<Buffers>> = OnceLock::new();
fn buffers() -> std::sync::MutexGuard<'static, Buffers> {
    BUFFERS
        .get_or_init(|| {
            Mutex::new(Buffers {
                next: 0x4147_0000_0000_0001,
                data: BTreeMap::new(),
            })
        })
        .lock()
        .unwrap_or_else(|poison| poison.into_inner())
}
fn guard(operation: impl FnOnce() -> std::result::Result<(), i32>) -> i32 {
    match std::panic::catch_unwind(std::panic::AssertUnwindSafe(operation)) {
        Ok(Ok(())) => OK,
        Ok(Err(code)) => code,
        Err(_) => INTERNAL,
    }
}
unsafe fn bytes<'a>(pointer: *const u8, length: usize) -> std::result::Result<&'a [u8], i32> {
    if pointer.is_null() || length == 0 {
        return Err(INVALID_ARGUMENT);
    }
    if length > MAX_TRANSPORT_BYTES {
        return Err(LIMIT);
    }
    Ok(unsafe { std::slice::from_raw_parts(pointer, length) })
}
unsafe fn clear<T: Default>(pointer: *mut T) -> std::result::Result<(), i32> {
    if pointer.is_null() {
        return Err(INVALID_ARGUMENT);
    }
    unsafe {
        pointer.write(T::default());
    }
    Ok(())
}
fn store(mut value: Vec<u8>) -> std::result::Result<u64, i32> {
    let mut registry = buffers();
    if registry.data.len() >= MAX_BUFFERS {
        value.zeroize();
        return Err(LIMIT);
    }
    let token = registry.next;
    let Some(next) = registry.next.checked_add(1) else {
        value.zeroize();
        return Err(LIMIT);
    };
    registry.next = next;
    registry.data.insert(token, value);
    Ok(token)
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_aggregate_abi_version() -> u32 {
    1
}
/// # Safety
/// Borrowed inputs must be readable and output must be aligned writable storage, without overlap.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_aggregate_encode(
    schema: *const u8,
    schema_length: usize,
    value: *const u8,
    value_length: usize,
    out_buffer: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            clear(out_buffer)?;
        }
        let schema = Schema::from_json(unsafe { bytes(schema, schema_length)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        let wire = schema
            .encode_json_value(unsafe { bytes(value, value_length)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        let token = store(wire)?;
        unsafe {
            out_buffer.write(token);
        }
        Ok(())
    })
}
/// # Safety
/// Borrowed inputs must be readable and output must be aligned writable storage, without overlap.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_aggregate_decode(
    schema: *const u8,
    schema_length: usize,
    wire: *const u8,
    wire_length: usize,
    out_buffer: *mut u64,
) -> i32 {
    guard(|| {
        unsafe {
            clear(out_buffer)?;
        }
        let schema = Schema::from_json(unsafe { bytes(schema, schema_length)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        let json = schema
            .decode_wire(unsafe { bytes(wire, wire_length)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        let token = store(json)?;
        unsafe {
            out_buffer.write(token);
        }
        Ok(())
    })
}
/// # Safety
/// out_length must be aligned writable storage for one size_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_aggregate_buffer_length(
    token: u64,
    out_length: *mut usize,
) -> i32 {
    guard(|| {
        unsafe {
            clear(out_length)?;
        }
        let registry = buffers();
        let value = registry.data.get(&token).ok_or(INVALID_HANDLE)?;
        unsafe {
            out_length.write(value.len());
        }
        Ok(())
    })
}
/// # Safety
/// Output storage must be writable, aligned and nonoverlapping. No partial copies are performed.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_aggregate_buffer_copy(
    token: u64,
    destination: *mut u8,
    capacity: usize,
    out_written: *mut usize,
) -> i32 {
    guard(|| {
        unsafe {
            clear(out_written)?;
        }
        let registry = buffers();
        let value = registry.data.get(&token).ok_or(INVALID_HANDLE)?;
        if capacity < value.len() {
            return Err(BUFFER_TOO_SMALL);
        }
        if destination.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe {
            std::ptr::copy_nonoverlapping(value.as_ptr(), destination, value.len());
            out_written.write(value.len());
        }
        Ok(())
    })
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_aggregate_buffer_free(token: u64) -> i32 {
    guard(|| {
        let mut value = buffers().data.remove(&token).ok_or(INVALID_HANDLE)?;
        value.zeroize();
        Ok(())
    })
}
