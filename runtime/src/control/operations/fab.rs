use super::super::descriptor::{list, text};
use super::super::types::byte_scalar_type;
use crate::{ScalarType, Value};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;

pub(in crate::control) fn fab_scalar_type(field: &crate::aggregates::FabHashField) -> ScalarType {
    use crate::aggregates::FabHashField;
    match field {
        FabHashField::Bytes(length) => byte_scalar_type(*length),
        FabHashField::Bool => ScalarType::Bool,
        FabHashField::UInt(maximum) | FabHashField::EnumTag { maximum, .. } => {
            ScalarType::UInt(maximum.clone())
        }
        FabHashField::Native => ScalarType::Native,
        FabHashField::Curve(ty) => ty.clone(),
    }
}

#[derive(Clone)]
pub(in crate::control) enum FabArgumentKind {
    Scalar,
    AggregateBytes { token: String, length: usize },
}

pub(in crate::control) fn aggregate_bytes_value(value: &Json, length: usize) -> Result<Value> {
    ensure!(
        text(value, "kind")? == "bytes",
        "control aggregate byte value"
    );
    let raw_bytes = list(value, "values")?;
    ensure!(raw_bytes.len() == length, "control aggregate byte length");
    let bytes = raw_bytes
        .iter()
        .map(|value| {
            value
                .as_u64()
                .filter(|byte| *byte <= u8::MAX as u64)
                .map(|byte| byte as u8)
                .ok_or_else(|| anyhow!("control aggregate byte out of range"))
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(Value::Bytes(bytes))
}

fn fab_curve_source_name(ty: &ScalarType) -> Result<String> {
    match ty {
        ScalarType::JubjubScalar => Ok("JubjubScalar".to_owned()),
        ScalarType::JubjubPoint => Ok("JubjubPoint".to_owned()),
        ScalarType::Foreign(ty) => Ok(ty.source_name().to_owned()),
        _ => bail!("unsupported FAB curve field type"),
    }
}

fn fab_input(field: &crate::aggregates::FabHashField, index: usize) -> Result<crate::FabHashInput> {
    use crate::aggregates::FabHashField;
    let value = || {
        Box::new(crate::Expr::Reference {
            name: index.to_string(),
        })
    };
    Ok(match field {
        FabHashField::Bytes(length) => crate::FabHashInput::Bytes {
            length: *length,
            value: value(),
        },
        FabHashField::Bool => crate::FabHashInput::Bool { value: value() },
        FabHashField::UInt(maximum) => crate::FabHashInput::Uint {
            maximum: maximum.to_str_radix(10),
            value: value(),
        },
        FabHashField::EnumTag { id, maximum } => crate::FabHashInput::EnumTag {
            id: id.clone(),
            maximum: maximum.to_str_radix(10),
            value: value(),
        },
        FabHashField::Native => crate::FabHashInput::Native { value: value() },
        FabHashField::Curve(ty) => crate::FabHashInput::Curve {
            ty: fab_curve_source_name(ty)?,
            value: value(),
        },
    })
}

pub(in crate::control) fn fab_hash_to_curve_operation(
    schema: Json,
    fields: &[crate::aggregates::FabHashField],
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let encoded_fields = fields
        .iter()
        .try_fold(0usize, |count, field| {
            count.checked_add(field.encoded_field_count())
        })
        .ok_or_else(|| anyhow!("control FAB hash-to-curve field count overflow"))?;
    ensure!(
        encoded_fields <= crate::MAX_HASH_TO_CURVE_FIELDS,
        "control FAB hash-to-curve field limit"
    );
    let parameters = fields.iter().map(fab_scalar_type).collect();
    let values = fields
        .iter()
        .enumerate()
        .map(|(index, field)| fab_input(field, index))
        .collect::<Result<Vec<_>>>()?;
    Ok((
        parameters,
        ScalarType::JubjubPoint,
        crate::Expr::HashToCurveFab { schema, values },
    ))
}

pub(in crate::control) fn fab_digest_operation(
    operation: &str,
    schema: Json,
    fields: &[crate::aggregates::FabHashField],
) -> Result<(Vec<ScalarType>, ScalarType, crate::Expr)> {
    let parameters = fields.iter().map(fab_scalar_type).collect::<Vec<_>>();
    let values = fields
        .iter()
        .enumerate()
        .map(|(index, field)| fab_input(field, index))
        .collect::<Result<Vec<_>>>()?;
    match operation {
        "persistentHash" => Ok((
            parameters,
            ScalarType::Bytes32,
            crate::Expr::PersistentHashFab { schema, values },
        )),
        "sha512" => Ok((
            parameters,
            ScalarType::Bytes(64),
            crate::Expr::Sha512Fab { schema, values },
        )),
        "keccak256" => Ok((
            parameters,
            ScalarType::Bytes32,
            crate::Expr::Keccak256Fab { schema, values },
        )),
        _ => bail!("unsupported control FAB digest operation"),
    }
}
