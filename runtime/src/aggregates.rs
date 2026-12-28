//! Canonical composite schema/value transport. Compiler layout construction remains Lean.
use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigUint;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Mutex, OnceLock};
use zeroize::Zeroize;

pub const MAX_TRANSPORT_BYTES: usize = 1_048_576;
pub const MAX_LEAVES: usize = 4096;
pub use limits::MAX_NODES;
pub const MAX_SEQUENCE: usize = crate::scalars::MAX_BYTES_LENGTH;
pub(crate) const MAX_FAB_OPERANDS: usize = 4096;
pub const MAX_DECLARATIONS: usize = 1024;
// Each checked layout/value node has fewer than sixteen JSON metadata nodes.
// This bounds malformed syntax before semantic layout validation, without a depth cap.
const MAX_JSON_NODES: usize = 16 * MAX_NODES + 16;
pub const MAGIC: &[u8] = b"noctium:aggregate:value:v1:";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Counts {
    pub leaves: usize,
    pub expanded_nodes: usize,
    pub layout_nodes: usize,
}
impl Counts {
    fn check(self) -> Result<Self> {
        ensure!(
            self.leaves <= MAX_LEAVES
                && self.expanded_nodes <= MAX_NODES
                && self.layout_nodes <= MAX_NODES,
            "aggregate checked-layout resource limit exceeded"
        );
        Ok(self)
    }
}
#[derive(Clone, Debug)]
enum Leaf {
    Native,
    Bool,
    UInt(BigUint),
}
#[derive(Clone, Debug)]
struct Field {
    name: String,
    layout: usize,
}
#[derive(Clone, Debug)]
struct Variant {
    name: String,
    fields: Vec<Field>,
    leaves: usize,
}

#[derive(Debug)]
enum LayoutNode {
    Unit,
    Scalar(Leaf),
    Opaque(crate::ScalarType),
    Curve(crate::ScalarType),
    Tuple(Vec<usize>),
    Struct {
        id: String,
        fields: Vec<Field>,
    },
    Vector {
        length: usize,
        element: usize,
    },
    Bytes {
        length: usize,
    },
    Enum {
        id: String,
        variants: Vec<Variant>,
        payload: usize,
    },
}

#[derive(Debug)]
pub struct Schema {
    nodes: Vec<LayoutNode>,
    measures: Vec<Counts>,
    root: usize,
    fingerprint: String,
}

fn decimal(text: &str) -> Result<BigUint> {
    ensure!(
        !text.is_empty()
            && text.len() <= crate::MODULUS.len()
            && text.bytes().all(|b| b.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "expected canonical aggregate scalar decimal"
    );
    BigUint::parse_bytes(text.as_bytes(), 10)
        .ok_or_else(|| anyhow!("invalid aggregate scalar decimal"))
}
fn scalar_maximum(leaf: &Leaf) -> BigUint {
    match leaf {
        Leaf::Native => decimal(crate::MODULUS).expect("fixed modulus") - 1u8,
        Leaf::Bool => 1u8.into(),
        Leaf::UInt(max) => max.clone(),
    }
}

fn add(a: usize, b: usize) -> Result<usize> {
    a.checked_add(b)
        .ok_or_else(|| anyhow!("aggregate count overflow"))
}
fn curve_width(ty: &crate::ScalarType) -> Result<usize> {
    Ok(match ty {
        crate::ScalarType::JubjubScalar => 1,
        crate::ScalarType::JubjubPoint => 2,
        crate::ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => bail!("unsupported aggregate curve type"),
    })
}
fn curve_source_name(ty: &crate::ScalarType) -> Result<String> {
    Ok(match ty {
        crate::ScalarType::JubjubScalar => "JubjubScalar".to_owned(),
        crate::ScalarType::JubjubPoint => "JubjubPoint".to_owned(),
        crate::ScalarType::Foreign(ty) => ty.source_name().to_owned(),
        _ => bail!("unsupported aggregate curve type"),
    })
}

fn mul(a: usize, b: usize) -> Result<usize> {
    a.checked_mul(b)
        .ok_or_else(|| anyhow!("aggregate count overflow"))
}

impl Schema {

    pub fn fingerprint(&self) -> &str {
        &self.fingerprint
    }
    pub fn counts(&self) -> Counts {
        self.measures[self.root]
    }

    fn has_opaque_leaves(&self) -> bool {
        self.nodes
            .iter()
            .any(|node| matches!(node, LayoutNode::Opaque(_)))
    }

    fn require_numeric_wire(&self) -> Result<()> {
        ensure!(
            !self.has_opaque_leaves(),
            "opaque aggregate values require typed leaf transport"
        );
        Ok(())
    }

    pub(crate) fn uint_leaf_maximum(&self, path: &[String]) -> Result<&BigUint> {
        ensure!(!path.is_empty(), "aggregate UInt field path is empty");
        let mut layout = self.root;
        for segment in path {
            let LayoutNode::Struct { fields, .. } = &self.nodes[layout] else {
                bail!("aggregate UInt field path must select a struct field");
            };
            layout = fields
                .iter()
                .find(|field| &field.name == segment)
                .ok_or_else(|| anyhow!("aggregate UInt field path does not exist"))?
                .layout;
        }
        match &self.nodes[layout] {
            LayoutNode::Scalar(Leaf::UInt(maximum)) => Ok(maximum),
            _ => bail!("aggregate UInt field path does not end at a UInt leaf"),
        }
    }

}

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

pub(crate) mod limits;

#[cfg(test)]
mod tests;

#[cfg(feature = "localnet")]
pub(crate) use json::validate_call_arguments;

mod json;

mod layout;

pub(crate) use hash::FabHashField;

mod hash;

mod flatten;

mod merkle;

mod leaves;

mod source;

mod render;

mod wire;

mod returns;

pub use projection::{Projection,ProjectedValue};

mod projection;
