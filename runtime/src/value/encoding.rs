use crate::primitives::{field_decimal, field_value};
use crate::value::{Value, input_value, validate_storage_scalar_type};
use crate::{ScalarType, foreign, jubjub, scalars};
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use num_bigint::BigUint;
use serde_json::Value as Json;
use std::borrow::Cow;
use transient_crypto::curve::Fr;
use transient_crypto::fab::AlignedValueExt;

pub(crate) fn aligned_bytes(value: &Value) -> Result<AlignedValue> {
    value.validate()?;
    let Value::Bytes(bytes) = value else {
        bail!("expected bytes value")
    };
    Ok(AlignedValue {
        value: FabValue(vec![ValueAtom::from(bytes.as_slice())]),
        alignment: Alignment::singleton(AlignmentAtom::Bytes {
            length: bytes.len() as u32,
        }),
    })
}

pub(crate) fn aligned_opaque_bytes(value: &Value) -> Result<AlignedValue> {
    if let Value::BinaryKey(bytes) = value {
        return scalars::binary_key_cell(bytes);
    }
    let Value::OpaqueBytes(bytes) = value else {
        bail!("expected opaque bytes value")
    };
    scalars::opaque_bytes_cell(bytes)
}

pub(crate) fn aligned_opaque_string(value: &Value) -> Result<AlignedValue> {
    let Value::OpaqueString(text) = value else {
        bail!("expected opaque string value")
    };
    scalars::opaque_string_cell(text)
}

pub(crate) fn byte_alignment_length(alignment: &str) -> Result<Option<usize>> {
    if alignment == "bytes32" {
        return Ok(Some(32));
    }
    let Some(length) = alignment.strip_prefix("bytes:") else {
        return Ok(None);
    };
    ensure!(
        !length.is_empty()
            && length.bytes().all(|byte| byte.is_ascii_digit())
            && (length == "0" || !length.starts_with('0')),
        "noncanonical byte alignment length"
    );
    let length = length.parse::<usize>()?;
    ensure!(
        length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH && length != 32,
        "byte alignment length outside the source limit"
    );
    Ok(Some(length))
}
/// A Bool or UInt in the byte width of its type, little-endian.
pub(crate) fn aligned_number(value: &Value, width: usize) -> Result<AlignedValue> {
    let atom = ValueAtom(value.field_encoding()?.as_le_bytes()).normalize();
    ensure!(
        width > 0 && atom.0.len() <= width,
        "value does not fit its byte width"
    );
    Ok(AlignedValue {
        value: FabValue(vec![atom]),
        alignment: Alignment::singleton(AlignmentAtom::Bytes {
            length: width as u32,
        }),
    })
}

pub(crate) fn aligned(value: &Value, alignment: &str) -> Result<AlignedValue> {
    if let Some(length) = byte_alignment_length(alignment)? {
        return match value {
            Value::Bytes(bytes) => {
                ensure!(bytes.len() == length, "byte alignment length mismatch");
                aligned_bytes(value)
            }
            Value::Native(_) | Value::Bool(_) | Value::UInt { .. } => aligned_number(value, length),
            _ => bail!("byte alignment requires bytes or a number"),
        };
    }
    match alignment {
        "compress" => match value {
            Value::OpaqueBytes(_) | Value::BinaryKey(_) => aligned_opaque_bytes(value),
            Value::OpaqueString(_) => aligned_opaque_string(value),
            _ => bail!("Compress alignment requires an opaque byte or string value"),
        },
        "nativeFields" if matches!(value, Value::JubjubPoint(_)) => aligned_curve(value),
        "field" if matches!(value, Value::JubjubScalar(_)) => aligned_curve(value),
        "field" => Ok(field_value(value.field_encoding()?)),
        "foreign" => match value {
            Value::Foreign(_) => aligned_curve(value),
            _ => bail!("foreign alignment requires a foreign value"),
        },
        "bit" => Ok(AlignedValue {
            value: FabValue(vec![ValueAtom(if value.boolean()? {
                vec![1]
            } else {
                vec![]
            })]),
            alignment: Alignment::singleton(AlignmentAtom::Bytes { length: 1 }),
        }),
        "u64" => {
            let Value::UInt { number, maximum } = value else {
                bail!("counter alignment requires UInt64")
            };
            ensure!(
                *maximum == BigUint::from(u64::MAX),
                "counter alignment requires UInt64"
            );
            let number =
                u64::try_from(number.clone()).map_err(|_| anyhow!("counter value exceeds u64"))?;
            Ok(number.into())
        }
        _ => bail!("unsupported alignment"),
    }
}
/// The ledger alignment of each field of a curve value: a byte width, or none for a Field.
pub(crate) fn curve_field_widths(ty: &ScalarType) -> Result<Vec<Option<usize>>> {
    Ok(match ty {
        ScalarType::JubjubScalar => vec![None],
        ScalarType::JubjubPoint => vec![None, None],
        ScalarType::Foreign(ty) => ty.field_widths(),
        _ => bail!("unsupported curve alignment"),
    })
}

fn aligned_fab_curve_bytes(value: Fr, width: usize) -> Result<AlignedValue> {
    let bytes = BigUint::from_bytes_le(&value.as_le_bytes()).to_bytes_le();
    ensure!(
        bytes.len() <= width,
        "FAB curve limb exceeds its byte alignment"
    );
    AlignedValue::new(
        FabValue(vec![ValueAtom(bytes).normalize()]),
        Alignment::singleton(AlignmentAtom::Bytes {
            length: u32::try_from(width)?,
        }),
    )
    .ok_or_else(|| anyhow!("invalid FAB curve byte alignment"))
}

/// Encode a curve value as the ledger stores and hashes it.
pub(crate) fn aligned_curve(value: &Value) -> Result<AlignedValue> {
    value.validate()?;
    let fields = typed_scalar_fields(value)?;
    let widths = curve_field_widths(&value.scalar_type())?;
    ensure!(
        fields.len() == widths.len(),
        "curve alignment field count differs from native encoding"
    );
    let parts = fields
        .into_iter()
        .zip(widths)
        .map(|(field, width)| match width {
            None => Ok(field_value(field)),
            Some(width) => aligned_fab_curve_bytes(field, width),
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(AlignedValue::concat(&parts))
}
pub(crate) fn decode_map_key(value: &AlignedValue, name: &str, alignment: &str) -> Result<Value> {
    if name == "OpaqueBytes" {
        let [atom] = value.value.0.as_slice() else {
            bail!("invalid binary key atom count")
        };
        let key = Value::BinaryKey(atom.0.clone());
        ensure!(
            aligned_opaque_bytes(&key)? == *value,
            "binary key alignment mismatch"
        );
        return Ok(key);
    }
    decode_state_cell(value, name, alignment)
}
pub(crate) fn typed_scalar_schema_token(schema: &Json) -> Option<&str> {
    let name = schema.as_str()?;
    is_typed_scalar(&ScalarType::parse(name).ok()?).then_some(name)
}

pub(crate) fn is_typed_scalar(ty: &ScalarType) -> bool {
    matches!(
        ty,
        ScalarType::JubjubScalar | ScalarType::JubjubPoint | ScalarType::Foreign(_)
    )
}

pub(crate) fn typed_scalar_field_count(ty: &ScalarType) -> Result<usize> {
    Ok(match ty {
        ScalarType::JubjubScalar => 1,
        ScalarType::JubjubPoint => 2,
        ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => bail!("unsupported typed storage scalar"),
    })
}

pub(crate) fn typed_scalar_fields(value: &Value) -> Result<Vec<Fr>> {
    Ok(match value {
        Value::JubjubScalar(value) => vec![jubjub::scalar_native(*value)?],
        Value::JubjubPoint(value) => jubjub::coordinates(*value)?.to_vec(),
        Value::Foreign(value) => value.encode()?,
        _ => bail!("expected typed storage scalar"),
    })
}

pub(crate) fn decode_typed_scalar(ty: &ScalarType, fields: &[Fr]) -> Result<Value> {
    Ok(match ty {
        ScalarType::JubjubScalar => {
            ensure!(fields.len() == 1, "JubjubScalar storage requires one field");
            Value::JubjubScalar(jubjub::scalar(&field_decimal(fields[0]))?)
        }
        ScalarType::JubjubPoint => {
            ensure!(fields.len() == 2, "JubjubPoint storage requires two fields");
            Value::JubjubPoint(jubjub::point(fields[0], fields[1])?)
        }
        ScalarType::Foreign(ty) => Value::Foreign(foreign::ForeignValue::decode(*ty, fields)?),
        _ => bail!("unsupported typed storage scalar"),
    })
}

pub(crate) fn aligned_storage_cell(value: &Value) -> Result<AlignedValue> {
    match value {
        Value::Bytes(_) => aligned_bytes(value),
        Value::OpaqueBytes(_) | Value::BinaryKey(_) => aligned_opaque_bytes(value),
        Value::OpaqueString(_) => aligned_opaque_string(value),
        Value::JubjubScalar(_) | Value::JubjubPoint(_) => aligned_curve(value),
        Value::Foreign(_) => aligned_curve(value),
        _ => match value.scalar_type().stored_width() {
            Some(width) => aligned_number(value, width),
            None => aligned(value, "field"),
        },
    }
}

pub(crate) fn aligned_fields(fields: &[Fr]) -> AlignedValue {
    let fields: Vec<_> = fields.iter().copied().map(field_value).collect();
    AlignedValue::concat(fields.iter())
}
/// The alignment of a scalar in a Cell, a Map key or value, a Set or a List.
pub(crate) fn stored_alignment(ty: &ScalarType) -> Cow<'static, str> {
    match ty {
        ScalarType::Bytes32 => Cow::Borrowed("bytes32"),
        ScalarType::Bytes(length) => Cow::Owned(format!("bytes:{length}")),
        ScalarType::OpaqueBytes | ScalarType::OpaqueString => Cow::Borrowed("compress"),
        ScalarType::JubjubPoint => Cow::Borrowed("nativeFields"),
        ScalarType::Foreign(_) => Cow::Borrowed("foreign"),
        _ => match ty.stored_width() {
            Some(width) => Cow::Owned(format!("bytes:{width}")),
            None => Cow::Borrowed("field"),
        },
    }
}
pub(crate) fn decode_state_cell(value: &AlignedValue, ty: &str, alignment: &str) -> Result<Value> {
    ensure!(
        value.alignment.fits(&value.value),
        "state cell encoding mismatch"
    );
    let parsed = ScalarType::parse(ty)?;
    validate_storage_scalar_type(&parsed)?;
    let decoded = if matches!(parsed, ScalarType::OpaqueBytes | ScalarType::OpaqueString) {
        ensure!(
            alignment == "compress",
            "opaque read requires Compress alignment"
        );
        ensure!(
            value.alignment == Alignment::singleton(AlignmentAtom::Compress),
            "opaque state cell alignment mismatch"
        );
        ensure!(value.value.0.len() == 1, "invalid opaque atom count");
        let atom = &value.value.0[0];
        let decoded = if parsed == ScalarType::OpaqueBytes {
            Value::OpaqueBytes(scalars::decode_opaque_bytes_atom(atom)?)
        } else {
            Value::OpaqueString(String::from_utf8(atom.0.clone())?)
        };
        decoded.validate()?;
        decoded
    } else if let Some(length) = parsed.bytes_length() {
        ensure!(
            byte_alignment_length(alignment)? == Some(length),
            "byte state read alignment mismatch"
        );
        ensure!(
            value.alignment
                == Alignment::singleton(AlignmentAtom::Bytes {
                    length: length as u32,
                }),
            "byte state cell alignment mismatch"
        );
        ensure!(value.value.0.len() == 1, "invalid byte state atom count");
        let atom = value.value.0.first().expect("one atom checked");
        ensure!(atom.0.len() <= length, "byte state cell length mismatch");
        let mut bytes = atom.0.clone();
        bytes.resize(length, 0);
        Value::Bytes(bytes)
    } else {
        ensure!(
            matches!(alignment, "bit" | "u64") || alignment == stored_alignment(&parsed),
            "state read alignment differs from its type"
        );
        let mut fields = Vec::new();
        value.value_only_field_repr(&mut fields);
        match &parsed {
            ScalarType::Native => {
                ensure!(fields.len() == 1, "expected scalar state cell");
                Value::Native(fields[0])
            }
            ScalarType::Bool => {
                ensure!(fields.len() == 1, "expected scalar state cell");
                Value::Bool(
                    bool::try_from(fields[0]).map_err(|_| anyhow!("noncanonical state bool"))?,
                )
            }
            ScalarType::UInt(_) => {
                ensure!(fields.len() == 1, "expected scalar state cell");
                input_value(ty, &Json::String(field_decimal(fields[0])))?
            }
            ScalarType::Bytes32
            | ScalarType::Bytes(_)
            | ScalarType::OpaqueBytes
            | ScalarType::OpaqueString => {
                unreachable!("decoded above")
            }
            ScalarType::JubjubScalar | ScalarType::JubjubPoint => {
                decode_typed_scalar(&parsed, &fields)?
            }
            ScalarType::Foreign(_) => decode_typed_scalar(&parsed, &fields)?,
        }
    };
    let typed_scalar = matches!(
        &parsed,
        ScalarType::JubjubScalar | ScalarType::JubjubPoint | ScalarType::Foreign(_)
    );
    let encoded = if parsed == ScalarType::OpaqueBytes {
        aligned_opaque_bytes(&decoded)?
    } else if parsed == ScalarType::OpaqueString {
        aligned_opaque_string(&decoded)?
    } else if parsed.bytes_length().is_some() {
        aligned_bytes(&decoded)?
    } else if typed_scalar {
        aligned_storage_cell(&decoded)?
    } else {
        aligned(&decoded, alignment)?
    };
    ensure!(
        *value == encoded,
        "state cell alignment or encoding mismatch"
    );
    Ok(decoded)
}
pub(crate) fn aligned_call_returns(values: &[(String, Value)]) -> Result<AlignedValue> {
    aligned_call_values(values.iter().map(|(_, value)| value))
}

pub(crate) fn call_fields(value: &Value) -> Result<Vec<Fr>> {
    value.validate()?;
    let mut fields = Vec::new();
    match value {
        Value::Bytes(_) => aligned_bytes(value)?.value_only_field_repr(&mut fields),
        Value::OpaqueBytes(_) | Value::BinaryKey(_) => {
            aligned_opaque_bytes(value)?.value_only_field_repr(&mut fields)
        }
        Value::OpaqueString(_) => aligned_opaque_string(value)?.value_only_field_repr(&mut fields),
        Value::JubjubScalar(value) => fields.push(jubjub::scalar_native(*value)?),
        Value::JubjubPoint(value) => fields.extend(jubjub::coordinates(*value)?),
        Value::Foreign(value) => fields.extend(value.encode()?),
        _ => fields.push(value.field_encoding()?),
    }
    Ok(fields)
}

pub(crate) fn aligned_call_values<'a>(
    values: impl Iterator<Item = &'a Value>,
) -> Result<AlignedValue> {
    let mut fields = Vec::new();
    for value in values {
        fields.extend(call_fields(value)?);
    }
    ensure!(fields.len() <= 256, "too many native call payload fields");
    Ok(aligned_fields(&fields))
}

pub(crate) fn opaque_string(value: &Json) -> Result<AlignedValue> {
    let text = value
        .as_str()
        .ok_or_else(|| anyhow!("expected opaque UTF-8 string"))?;
    scalars::opaque_string_cell(text)
}

#[cfg(test)]
mod text_tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn texts_keep_midnights_bytes_and_circuit_values() {
        let rows: Vec<Json> =
            serde_json::from_str(include_str!("../../../tests/fixtures/opaque-texts.json"))
                .unwrap();
        assert_eq!(rows.len(), 15);
        for row in rows {
            let name = row["name"].as_str().unwrap();
            let text = json!({"kind": "opaqueString", "value": row["text"]});
            let value = input_value("OpaqueString", &text);
            let Some(stored) = row["stored"].as_str() else {
                crate::refusal::refused_in(name, value, "opaque string has trailing zero bytes");
                continue;
            };
            let value = value.unwrap();
            let cell = aligned_opaque_string(&value).unwrap();
            assert_eq!(cell.value.0.len(), 1, "{name}");
            assert_eq!(hex::encode(&cell.value.0[0].0), stored, "{name}");
            assert_eq!(
                cell.alignment,
                Alignment::singleton(AlignmentAtom::Compress)
            );
            let fields = call_fields(&value).unwrap();
            if let Some(circuit) = row["circuit"].as_str() {
                assert_eq!(field_decimal(fields[0]), circuit, "{name}");
            }
            let hash = field_decimal(transient_crypto::hash::transient_hash(&fields));
            assert_eq!(hash, row["hash"].as_str().unwrap(), "{name}");
        }
    }
}
