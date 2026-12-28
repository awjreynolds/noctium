//! Canonical composite schema/value transport. Compiler layout construction remains Lean.
use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigUint;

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

pub use projection::{ProjectedValue, Projection};

mod projection;

pub use buffers::{
    noctium_aggregate_abi_version, noctium_aggregate_buffer_copy, noctium_aggregate_buffer_free,
    noctium_aggregate_buffer_length, noctium_aggregate_decode, noctium_aggregate_encode,
};

mod buffers;
