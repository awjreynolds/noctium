use crate::expression::evaluate::evaluate;
use crate::expression::{Environment, Expr};
use crate::ledger_schema::records::{CheckedRecordSchema, checked_root_cell_record_schema};
use crate::primitives::field_decimal;
use crate::value::encoding::{
    aligned_storage_cell, decode_map_key, decode_state_cell, stored_alignment,
};
use crate::value::{Value, inactive_read_value, input_value, record_type_name};
use anyhow::{Result, anyhow, ensure};
use base_crypto::fab::{AlignedValue, Value as FabValue};
use serde_json::Value as Json;

pub(crate) fn validate_record_values(schema: &CheckedRecordSchema, values: &[Value]) -> Result<()> {
    ensure!(
        values.len() == schema.fields.len(),
        "record field count mismatch"
    );
    for (field, value) in schema.fields.iter().zip(values) {
        ensure!(
            value.scalar_type() == field.ty,
            "record field type mismatch"
        );
        value.validate()?;
    }
    if let Some(aggregate) = &schema.aggregate {
        let mut leaves = Vec::with_capacity(aggregate.counts().leaves);
        for value in values {
            match value {
                Value::Bool(value) => leaves.push(Json::Bool(*value)),
                Value::UInt { number, .. } => leaves.push(Json::String(number.to_str_radix(10))),
                Value::Bytes(bytes) => leaves.extend(
                    bytes
                        .iter()
                        .map(|byte| Json::String(u64::from(*byte).to_string())),
                ),
                _ => leaves.push(Json::String(field_decimal(value.field()?))),
            }
        }
        ensure!(
            leaves.len() == aggregate.counts().leaves,
            "aggregate record leaf count mismatch"
        );
        aggregate.from_leaf_json(&leaves)?;
    }
    Ok(())
}
pub(crate) fn record_values_from_json(
    schema: &CheckedRecordSchema,
    json: &Json,
) -> Result<Vec<Value>> {
    let values = if let Some(aggregate) = &schema.aggregate {
        let leaves = aggregate.flatten_leaves_json(&serde_json::to_vec(json)?)?;
        ensure!(
            leaves.len() == aggregate.counts().leaves,
            "aggregate record leaf count mismatch"
        );
        let mut offset = 0usize;
        let mut values = Vec::with_capacity(schema.fields.len());
        for field in &schema.fields {
            let width = field.ty.bytes_length().unwrap_or(1);
            let end = offset
                .checked_add(width)
                .ok_or_else(|| anyhow!("aggregate record leaf count overflow"))?;
            let field_leaves = leaves
                .get(offset..end)
                .ok_or_else(|| anyhow!("aggregate record leaf count mismatch"))?;
            let value = if field.ty.bytes_length().is_some() {
                let bytes = field_leaves
                    .iter()
                    .map(|leaf| {
                        leaf.as_str()
                            .and_then(|value| value.parse::<u8>().ok())
                            .ok_or_else(|| anyhow!("aggregate record byte leaf is invalid"))
                    })
                    .collect::<Result<Vec<_>>>()?;
                Value::Bytes(bytes)
            } else {
                input_value(record_type_name(&field.ty)?.as_ref(), &field_leaves[0])?
            };
            values.push(value);
            offset = end;
        }
        ensure!(
            offset == leaves.len(),
            "aggregate record leaf count mismatch"
        );
        values
    } else {
        let object = json
            .as_object()
            .ok_or_else(|| anyhow!("mixed record value must be an object"))?;
        ensure!(
            object.len() == schema.fields.len(),
            "mixed record value field count mismatch"
        );
        schema
            .fields
            .iter()
            .map(|field| {
                let name = field
                    .name
                    .as_deref()
                    .ok_or_else(|| anyhow!("mixed record field lacks a name"))?;
                let value = object
                    .get(name)
                    .ok_or_else(|| anyhow!("mixed record value is missing a field"))?;
                input_value(record_type_name(&field.ty)?.as_ref(), value)
            })
            .collect::<Result<Vec<_>>>()?
    };
    validate_record_values(schema, &values)?;
    Ok(values)
}

pub(crate) fn record_values_from_expressions(
    schema: &CheckedRecordSchema,
    expressions: &[Expr],
    env: &Environment,
) -> Result<Vec<Value>> {
    ensure!(
        expressions.len() == schema.fields.len(),
        "record expression count mismatch"
    );
    let values = expressions
        .iter()
        .map(|expression| evaluate(expression, env))
        .collect::<Result<Vec<_>>>()?;
    validate_record_values(schema, &values)?;
    Ok(values)
}

pub(crate) fn aligned_record_value(
    schema: &CheckedRecordSchema,
    values: &[Value],
) -> Result<AlignedValue> {
    validate_record_values(schema, values)?;
    let parts = values
        .iter()
        .map(aligned_storage_cell)
        .collect::<Result<Vec<_>>>()?;
    Ok(AlignedValue::concat(parts.iter()))
}
pub(crate) fn decode_record_value(
    schema: &CheckedRecordSchema,
    value: &AlignedValue,
) -> Result<Vec<Value>> {
    decode_record_parts(schema, value, decode_state_cell)
}

pub(crate) fn decode_record_key(
    schema: &CheckedRecordSchema,
    value: &AlignedValue,
) -> Result<Vec<Value>> {
    decode_record_parts(schema, value, decode_map_key)
}

fn decode_record_parts(
    schema: &CheckedRecordSchema,
    value: &AlignedValue,
    decode: fn(&AlignedValue, &str, &str) -> Result<Value>,
) -> Result<Vec<Value>> {
    let defaults = schema
        .fields
        .iter()
        .map(|field| inactive_read_value(record_type_name(&field.ty)?.as_ref()))
        .collect::<Result<Vec<_>>>()?;
    let templates = defaults
        .iter()
        .map(aligned_storage_cell)
        .collect::<Result<Vec<_>>>()?;
    let expected = AlignedValue::concat(templates.iter());
    ensure!(
        value.alignment == expected.alignment && value.value.0.len() == expected.value.0.len(),
        "record cell alignment mismatch"
    );
    ensure!(
        value.alignment.fits(&value.value),
        "record cell encoding mismatch"
    );
    let mut offset: usize = 0;
    let mut values = Vec::with_capacity(schema.fields.len());
    for (field, template) in schema.fields.iter().zip(templates) {
        let end = offset
            .checked_add(template.value.0.len())
            .ok_or_else(|| anyhow!("record atom count overflow"))?;
        let part = AlignedValue {
            value: FabValue(value.value.0[offset..end].to_vec()),
            alignment: template.alignment,
        };
        offset = end;
        values.push(decode(
            &part,
            record_type_name(&field.ty)?.as_ref(),
            &stored_alignment(&field.ty),
        )?);
    }
    ensure!(
        offset == value.value.0.len(),
        "record cell atom count mismatch"
    );
    validate_record_values(schema, &values)?;
    Ok(values)
}

pub(crate) fn default_record_value(schema: &Json) -> Result<Json> {
    let schema = checked_root_cell_record_schema(schema)?;
    if let Some(aggregate) = schema.aggregate {
        let leaves = aggregate
            .leaf_types()?
            .into_iter()
            .map(|ty| {
                if ty == "Bool" {
                    Json::Bool(false)
                } else {
                    Json::String("0".into())
                }
            })
            .collect::<Vec<_>>();
        return Ok(serde_json::from_slice(&aggregate.from_leaf_json(&leaves)?)?);
    }
    let fields = schema
        .fields
        .into_iter()
        .map(|field| {
            let name = field
                .name
                .ok_or_else(|| anyhow!("mixed record field lacks a name"))?;
            let value = inactive_read_value(record_type_name(&field.ty)?.as_ref())?.public_json();
            Ok((name, value))
        })
        .collect::<Result<serde_json::Map<_, _>>>()?;
    Ok(Json::Object(fields))
}
