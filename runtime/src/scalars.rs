//! ScalarPolicy.lean-compatible unsigned bounds and checked conversions.
use crate::MODULUS;
#[cfg(test)]
use crate::canonical_field;
use crate::foreign::ForeignType;
use crate::ledger_cell::{compressed_cell, fit_opaque_bytes, fit_text};
use anyhow::{Result, anyhow, ensure};
use base_crypto::fab::{AlignedValue, ValueAtom};
use num_bigint::BigUint;

pub const MAX_UINT_BITS: usize = 248;
// Logical sequence length and physical native work have separate bounds.
pub const MAX_BYTES_LENGTH: usize = 1 << 24;
pub const MAX_BYTEWISE_INPUT_LENGTH: usize = 34 * 31;
pub const MAX_PACKED_INPUT_LENGTH: usize = 31 * 2048;
pub const MAX_BYTE_SEQUENCE_OPERATION_LENGTH: usize = 31 * 4096;
pub const MAX_BYTE_INDEX_LENGTH: usize = MAX_BYTES_LENGTH;
pub(super) const MAX_BYTE_LITERAL_LENGTH: usize = crate::aggregates::limits::MAX_NODES;
pub(crate) use crate::primitives::MAX_BYTE_OPERATION_LENGTH;

pub(crate) fn check_binary_key(bytes: &[u8]) -> Result<()> {
    ensure!(
        bytes.last() != Some(&0),
        "binary key has trailing zero bytes"
    );
    fit_opaque_bytes(bytes.len())
}

pub(crate) fn binary_key_cell(bytes: &[u8]) -> Result<AlignedValue> {
    check_binary_key(bytes)?;
    Ok(compressed_cell(ValueAtom(bytes.to_vec())))
}

pub(crate) fn opaque_bytes_cell(bytes: &[u8]) -> Result<AlignedValue> {
    fit_opaque_bytes(bytes.len())?;
    let mut encoded = bytes.to_vec();
    if !encoded.is_empty() {
        encoded.push(1);
    }
    Ok(compressed_cell(ValueAtom(encoded)))
}

pub(crate) fn decode_opaque_bytes_atom(atom: &ValueAtom) -> Result<Vec<u8>> {
    if atom.0.is_empty() {
        return Ok(Vec::new());
    }
    ensure!(
        atom.0.len() >= 2 && atom.0.last() == Some(&1),
        "invalid opaque byte codec atom"
    );
    Ok(atom.0[..atom.0.len() - 1].to_vec())
}

pub(crate) fn check_opaque_string(text: &str) -> Result<()> {
    ensure!(
        !text.ends_with('\0'),
        "opaque string has trailing zero bytes"
    );
    fit_text(text.len())
}

pub(crate) fn opaque_string_cell(text: &str) -> Result<AlignedValue> {
    check_opaque_string(text)?;
    Ok(compressed_cell(ValueAtom(text.as_bytes().to_vec())))
}

pub fn max_uint() -> BigUint {
    (BigUint::from(1u8) << MAX_UINT_BITS) - 1u8
}

fn decimal(text: &str) -> Result<BigUint> {
    ensure!(
        !text.is_empty()
            && text.len() <= MODULUS.len()
            && text.bytes().all(|b| b.is_ascii_digit())
            && (text == "0" || !text.starts_with('0')),
        "expected canonical unsigned decimal string"
    );
    BigUint::parse_bytes(text.as_bytes(), 10).ok_or_else(|| anyhow!("invalid unsigned decimal"))
}
pub fn canonical_unsigned(text: &str, maximum: &BigUint) -> Result<BigUint> {
    ensure!(
        *maximum <= max_uint(),
        "unsigned type exceeds target maximum"
    );
    let value = decimal(text)?;
    ensure!(value <= *maximum, "unsigned value outside declared type");
    Ok(value)
}
pub(crate) fn maximum(text: &str) -> Result<BigUint> {
    let value = decimal(text)?;
    ensure!(value <= max_uint(), "unsigned type exceeds target maximum");
    Ok(value)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ScalarType {
    Native,
    Bool,
    UInt(BigUint),
    Bytes32,
    Bytes(usize),
    OpaqueBytes,
    OpaqueString,
    JubjubScalar,
    JubjubPoint,
    Foreign(ForeignType),
}

/// The bytes of the largest value of a UInt, and at least one. Ledger state and hash inputs both
/// use this width.
pub(crate) fn unsigned_byte_width(maximum: &BigUint) -> usize {
    maximum.to_bytes_le().len()
}

impl ScalarType {
    pub fn bytes_length(&self) -> Option<usize> {
        match self {
            Self::Bytes32 => Some(32),
            Self::Bytes(length) => Some(*length),
            _ => None,
        }
    }
    /// The byte width of a stored Bool or UInt. Other scalars keep the Field form.
    pub(crate) fn stored_width(&self) -> Option<usize> {
        match self {
            Self::Bool => Some(1),
            Self::UInt(maximum) => Some(unsigned_byte_width(maximum)),
            _ => None,
        }
    }
    pub(crate) fn call_return_fields(&self) -> usize {
        match self {
            Self::Bytes32 | Self::JubjubPoint => 2,
            Self::Bytes(length) => length.div_ceil(31),
            Self::Foreign(ty) => ty.native_type().encoded_len(),
            _ => 1,
        }
    }
    pub fn parse(text: &str) -> Result<Self> {
        if let Ok(ty) = ForeignType::parse_source_name(text) {
            return Ok(Self::Foreign(ty));
        }
        match text {
            "Native" => Ok(Self::Native),
            "Bool" => Ok(Self::Bool),
            "Bytes<32>" => Ok(Self::Bytes32),
            "OpaqueBytes" => Ok(Self::OpaqueBytes),
            "OpaqueString" => Ok(Self::OpaqueString),
            "JubjubScalar" => Ok(Self::JubjubScalar),
            "JubjubPoint" => Ok(Self::JubjubPoint),
            _ => {
                if let Some(length) = text
                    .strip_prefix("Bytes<")
                    .and_then(|s| s.strip_suffix('>'))
                {
                    ensure!(
                        !length.is_empty()
                            && length.len() <= 8
                            && length.bytes().all(|byte| byte.is_ascii_digit())
                            && (length == "0" || !length.starts_with('0')),
                        "expected canonical byte length"
                    );
                    let length: usize = length.parse()?;
                    ensure!(
                        length <= MAX_BYTES_LENGTH,
                        "byte length exceeds compiler limit"
                    );
                    return Ok(Self::Bytes(length));
                }
                let bound = text
                    .strip_prefix("UIntRange<")
                    .and_then(|s| s.strip_suffix('>'))
                    .ok_or_else(|| anyhow!("unsupported scalar type"))?;
                let exclusive = decimal(bound)?;
                ensure!(
                    exclusive > BigUint::from(0u8) && exclusive <= max_uint() + 1u8,
                    "unsigned exclusive bound outside target range"
                );
                Ok(Self::UInt(exclusive - 1u8))
            }
        }
    }
    pub(crate) fn validate(&self) -> Result<()> {
        if let Self::Bytes(length) = self {
            ensure!(
                *length <= MAX_BYTES_LENGTH,
                "byte length exceeds compiler limit"
            );
            ensure!(*length != 32, "use the canonical Bytes32 type for 32 bytes");
        }
        if let Self::UInt(maximum) = self {
            ensure!(
                *maximum <= max_uint(),
                "unsigned type exceeds target maximum"
            );
        }
        Ok(())
    }
}

#[cfg(test)]
mod opaque_codec_tests {
    use super::*;

    #[test]
    fn opaque_bytes_suffix_codec_preserves_empty_and_trailing_zero() {
        let atom = |bytes: &[u8]| opaque_bytes_cell(bytes).unwrap().value.0.remove(0);
        assert_eq!(atom(&[]).0, Vec::<u8>::new());
        assert_eq!(
            decode_opaque_bytes_atom(&ValueAtom(vec![])).unwrap(),
            Vec::<u8>::new()
        );
        let raw = [0, 255, 0];
        let atom = atom(&raw);
        assert_eq!(atom.0, vec![0, 255, 0, 1]);
        assert!(atom.is_in_normal_form());
        assert_eq!(decode_opaque_bytes_atom(&atom).unwrap(), raw);
        for bad in [vec![1], vec![0], vec![0, 255, 0], vec![0, 255, 2]] {
            crate::refusal::refused_in(
                format_args!("{bad:?}"),
                decode_opaque_bytes_atom(&ValueAtom(bad.clone())),
                "invalid opaque byte codec atom",
            );
        }
    }
}

#[test]
fn shared_field_boundaries() {
    let cases: Vec<serde_json::Value> =
        serde_json::from_str(include_str!("../../tests/boundaries/field.json")).unwrap();
    assert_eq!(cases.len(), 5);
    for row in cases {
        let text = row["text"].as_str().unwrap();
        let canonical = row["decimal"].as_bool().unwrap();
        if canonical {
            assert_eq!(decimal(text).unwrap().to_string(), text);
        } else {
            crate::refusal::refused_in(
                text,
                decimal(text),
                "expected canonical unsigned decimal string",
            );
        }
        if row["field"].as_bool().unwrap() {
            assert_eq!(crate::field_decimal(canonical_field(text).unwrap()), text);
        } else {
            let reason = if canonical {
                "Native input out of range"
            } else {
                "Native input must be a canonical decimal string"
            };
            crate::refusal::refused_in(text, canonical_field(text), reason);
        }
    }
}
