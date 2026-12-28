pub(crate) mod encoding;
use crate::primitives::canonical_field;
use crate::{ScalarType, canonical_unsigned, foreign, jubjub, scalars};
use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigUint;
use serde_json::Value as Json;
use std::borrow::Cow;
use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};

#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Native(Fr),
    Bool(bool),
    UInt { number: BigUint, maximum: BigUint },
    Bytes(Vec<u8>),
    OpaqueBytes(Vec<u8>),
    BinaryKey(Vec<u8>),
    OpaqueString(String),
    JubjubScalar(EmbeddedFr),
    JubjubPoint(EmbeddedGroupAffine),
    Foreign(foreign::ForeignValue),
}
impl Value {
    pub(crate) fn field(&self) -> Result<Fr> {
        match self {
            Self::Native(n) => Ok(*n),
            _ => bail!("expected Native value"),
        }
    }
    pub(crate) fn boolean(&self) -> Result<bool> {
        match self {
            Self::Bool(b) => Ok(*b),
            _ => bail!("expected Bool value"),
        }
    }
    pub(crate) fn jubjub_scalar(&self) -> Result<EmbeddedFr> {
        match self {
            Self::JubjubScalar(value) => Ok(*value),
            _ => bail!("expected JubjubScalar value"),
        }
    }
    pub(crate) fn jubjub_point(&self) -> Result<EmbeddedGroupAffine> {
        match self {
            Self::JubjubPoint(value) => Ok(*value),
            _ => bail!("expected JubjubPoint value"),
        }
    }
}
pub(crate) fn byte_projection_bindings(name: &str, length: usize) -> Result<Vec<(String, String)>> {
    ensure!(
        length <= scalars::MAX_BYTE_SEQUENCE_OPERATION_LENGTH,
        "byte length exceeds compiler limit"
    );
    let chunks = length.div_ceil(31);
    (0..chunks)
        .map(|index| {
            let remainder = length % 31;
            let width = if index == 0 && remainder != 0 {
                remainder
            } else {
                31
            };
            let exclusive = BigUint::from(1u8) << (width * 8);
            Ok((
                format!("_noctium_bytes_{name}_{index}"),
                format!("UIntRange<{}>", exclusive.to_str_radix(10)),
            ))
        })
        .collect()
}
pub(crate) fn validate_storage_scalar_type(ty: &ScalarType) -> Result<()> {
    ensure!(
        ty.bytes_length()
            .is_none_or(|length| length <= scalars::MAX_BYTE_OPERATION_LENGTH),
        "ledger byte type exceeds the storage limit"
    );
    Ok(())
}
pub(crate) fn record_type_name(ty: &ScalarType) -> Result<Cow<'static, str>> {
    Ok(match ty {
        ScalarType::Native => "Native".into(),
        ScalarType::Bool => "Bool".into(),
        ScalarType::Bytes32 => "Bytes<32>".into(),
        ScalarType::Bytes(length) => format!("Bytes<{length}>").into(),
        ScalarType::UInt(maximum) => format!("UIntRange<{}>", maximum + 1u8).into(),
        ScalarType::JubjubPoint => "JubjubPoint".into(),
        ScalarType::JubjubScalar => "JubjubScalar".into(),
        ScalarType::OpaqueBytes => "OpaqueBytes".into(),
        ScalarType::OpaqueString => "OpaqueString".into(),
        _ => bail!("unsupported mixed record field type"),
    })
}
pub(crate) fn inactive_read_value(ty: &str) -> Result<Value> {
    let ty = ScalarType::parse(ty)?;
    validate_storage_scalar_type(&ty)?;
    Ok(match ty {
        ScalarType::Native => Value::Native(Fr::from(0u64)),
        ScalarType::Bool => Value::Bool(false),
        ScalarType::UInt(maximum) => Value::UInt {
            number: BigUint::from(0u8),
            maximum,
        },
        ScalarType::Bytes32 => Value::Bytes(vec![0; 32]),
        ScalarType::Bytes(length) => Value::Bytes(vec![0; length]),
        ScalarType::OpaqueBytes => Value::OpaqueBytes(Vec::new()),
        ScalarType::OpaqueString => Value::OpaqueString(String::new()),
        ScalarType::JubjubScalar => Value::JubjubScalar(jubjub::scalar("0")?),
        ScalarType::JubjubPoint => {
            Value::JubjubPoint(jubjub::point(Fr::from(0u64), Fr::from(1u64))?)
        }
        ScalarType::Foreign(ty) => Value::Foreign(foreign::ForeignValue::zero(ty)?),
    })
}
pub(crate) fn input_value(ty: &str, json: &Json) -> Result<Value> {
    match ScalarType::parse(ty)? {
        ScalarType::Native => Ok(Value::Native(canonical_field(
            json.as_str()
                .ok_or_else(|| anyhow!("Native input requires decimal string"))?,
        )?)),
        ScalarType::Bool => Ok(Value::Bool(
            json.as_bool()
                .ok_or_else(|| anyhow!("Bool input requires boolean"))?,
        )),
        ScalarType::UInt(maximum) => Ok(Value::UInt {
            number: canonical_unsigned(
                json.as_str()
                    .ok_or_else(|| anyhow!("unsigned input requires decimal string"))?,
                &maximum,
            )?,
            maximum,
        }),
        bytes_type @ (ScalarType::Bytes32 | ScalarType::Bytes(_)) => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected bytes object"))?;
            ensure!(
                object.len() == 2 && object.get("kind").and_then(Json::as_str) == Some("bytes"),
                "invalid bytes object"
            );
            let values = object
                .get("values")
                .and_then(Json::as_array)
                .ok_or_else(|| anyhow!("expected bytes array"))?;
            ensure!(
                values.len() == bytes_type.bytes_length().unwrap(),
                "byte input length mismatch"
            );
            let bytes = values
                .iter()
                .map(|value| {
                    value
                        .as_u64()
                        .and_then(|value| u8::try_from(value).ok())
                        .ok_or_else(|| anyhow!("expected canonical byte integer"))
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(Value::Bytes(bytes))
        }
        ScalarType::OpaqueBytes => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected opaque byte object"))?;
            ensure!(
                object.len() == 2
                    && object.get("kind").and_then(Json::as_str) == Some("opaqueBytes"),
                "invalid opaque byte object"
            );
            let values = object
                .get("values")
                .and_then(Json::as_array)
                .ok_or_else(|| anyhow!("expected opaque byte array"))?;
            ensure!(
                values.len() <= scalars::MAX_OPAQUE_BYTES_LENGTH,
                "opaque byte value exceeds native limit"
            );
            let bytes = values
                .iter()
                .map(|value| {
                    value
                        .as_u64()
                        .and_then(|value| u8::try_from(value).ok())
                        .ok_or_else(|| anyhow!("expected canonical opaque byte integer"))
                })
                .collect::<Result<Vec<_>>>()?;
            let value = Value::OpaqueBytes(bytes);
            value.validate()?;
            Ok(value)
        }
        ScalarType::OpaqueString => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected opaque string object"))?;
            ensure!(
                object.len() == 2
                    && object.get("kind").and_then(Json::as_str) == Some("opaqueString"),
                "invalid opaque string object"
            );
            let text = object
                .get("value")
                .and_then(Json::as_str)
                .ok_or_else(|| anyhow!("expected opaque UTF-8 string value"))?;
            ensure!(
                text.len() <= scalars::MAX_OPAQUE_STRING_LENGTH,
                "opaque string exceeds byte limit"
            );
            let value = Value::OpaqueString(text.to_owned());
            value.validate()?;
            Ok(value)
        }
        ScalarType::JubjubScalar => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected JubjubScalar object"))?;
            ensure!(
                object.len() == 2
                    && object.get("kind").and_then(Json::as_str) == Some("jubjubScalar"),
                "invalid JubjubScalar object"
            );
            let value = object
                .get("value")
                .and_then(Json::as_str)
                .ok_or_else(|| anyhow!("JubjubScalar requires canonical decimal value"))?;
            Ok(Value::JubjubScalar(jubjub::scalar(value)?))
        }
        ScalarType::JubjubPoint => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected JubjubPoint object"))?;
            ensure!(
                object.len() == 3
                    && object.get("kind").and_then(Json::as_str) == Some("jubjubPoint"),
                "invalid JubjubPoint object"
            );
            let x = canonical_field(
                object
                    .get("x")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("JubjubPoint requires canonical x coordinate"))?,
            )?;
            let y = canonical_field(
                object
                    .get("y")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("JubjubPoint requires canonical y coordinate"))?,
            )?;
            Ok(Value::JubjubPoint(jubjub::point(x, y)?))
        }
        ScalarType::Foreign(ty) => {
            let object = json
                .as_object()
                .ok_or_else(|| anyhow!("expected foreign value object"))?;
            ensure!(
                object.len() == 3
                    && object.get("kind").and_then(Json::as_str) == Some("foreign")
                    && object.get("type").and_then(Json::as_str) == Some(ty.source_name()),
                "invalid foreign value object"
            );
            let values = object
                .get("bytes")
                .and_then(Json::as_array)
                .ok_or_else(|| anyhow!("expected foreign byte array"))?;
            ensure!(
                values.len() == ty.byte_len(),
                "foreign byte length mismatch"
            );
            let bytes = values
                .iter()
                .map(|value| {
                    value
                        .as_u64()
                        .and_then(|value| u8::try_from(value).ok())
                        .ok_or_else(|| anyhow!("expected canonical foreign byte"))
                })
                .collect::<Result<Vec<_>>>()?;
            Ok(Value::Foreign(foreign::ForeignValue::from_bytes(
                ty, &bytes,
            )?))
        }
    }
}
pub(crate) fn binary_key_value(value: Value) -> Result<Value> {
    if let Value::OpaqueBytes(bytes) = value {
        let key = Value::BinaryKey(bytes);
        key.validate()?;
        Ok(key)
    } else {
        Ok(value)
    }
}
