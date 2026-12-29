use super::super::descriptor::{canonical_index, field, list, shape, text};
use super::impact_inputs::impact_ledger_read_inputs;
use crate::ScalarType;
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;
use std::collections::BTreeSet;

fn expression_references(value: &Json, expected: &str) -> bool {
    match value {
        Json::Array(values) => values
            .iter()
            .any(|value| expression_references(value, expected)),
        Json::Object(values) => {
            (values.get("tag").and_then(Json::as_str) == Some("reference")
                && values.get("name").and_then(Json::as_str) == Some(expected))
                || values
                    .values()
                    .any(|value| expression_references(value, expected))
        }
        _ => false,
    }
}

fn unwrap_guarded_operation(mut operation: &Json) -> &Json {
    while operation.get("op").and_then(Json::as_str) == Some("guarded") {
        let Some(inner) = operation.get("operation") else {
            break;
        };
        operation = inner;
    }
    operation
}

fn typed_scalar_field_count(ty: &ScalarType) -> Option<usize> {
    match ty {
        ScalarType::JubjubScalar => Some(1),
        ScalarType::JubjubPoint => Some(2),
        ScalarType::Foreign(ty) => Some(ty.native_type().encoded_len()),
        _ => None,
    }
}

fn public_source_read_prologue_len(impact_plan: &Json) -> Result<usize> {
    let inputs = list(field(impact_plan, "circuit")?, "inputs")?;
    let reads = list(impact_plan, "reads")?;
    let mut count = 0usize;
    for input in inputs {
        shape(input, &["name", "type", "visibility"], false)?;
        if text(input, "visibility")? != "public" {
            continue;
        }
        let width = match ScalarType::parse(text(input, "type")?)? {
            ScalarType::Bytes(0) => 0,
            ScalarType::JubjubScalar => 1,
            ScalarType::JubjubPoint => 2,
            ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
            _ => 1,
        };
        count = count
            .checked_add(width)
            .ok_or_else(|| anyhow!("Impact public input prologue overflow"))?;
        ensure!(
            count <= reads.len(),
            "Impact plan is missing its public input prologue"
        );
    }
    Ok(count)
}

pub(in crate::control) fn validate_native_ledger_boundaries(
    binding: &Json,
    impact_plan: &Json,
) -> Result<()> {
    let Some(rows) = binding.get("ledgerCalls") else {
        return Ok(());
    };
    let operations = list(impact_plan, "operations")?;
    let reads = list(impact_plan, "reads")?;
    let source_input_names = list(field(impact_plan, "circuit")?, "inputs")?
        .iter()
        .map(|input| Ok(text(input, "name")?.to_owned()))
        .collect::<Result<BTreeSet<_>>>()?;
    let ledger_inputs = match binding.get("ledgerInputs") {
        Some(value) => value
            .as_array()
            .map(Vec::as_slice)
            .ok_or_else(|| anyhow!("invalid native ledger input list"))?,
        None => &[],
    };
    for row in rows
        .as_array()
        .ok_or_else(|| anyhow!("invalid native ledger call list"))?
    {
        let end = field(row, "operationEnd")?
            .as_u64()
            .and_then(|value| usize::try_from(value).ok())
            .ok_or_else(|| anyhow!("invalid native ledger operation boundary"))?;
        ensure!(
            end <= operations.len(),
            "native ledger operation boundary exceeds plan"
        );
        let operation = unwrap_guarded_operation(
            operations
                .get(end - 1)
                .ok_or_else(|| anyhow!("native ledger operation boundary is empty"))?,
        );
        match field(row, "read")? {
            Json::String(read) => {
                let read_matches = reads
                    .iter()
                    .enumerate()
                    .filter(|(_, descriptor)| {
                        descriptor.get("name").and_then(Json::as_str) == Some(read.as_str())
                    })
                    .collect::<Vec<_>>();
                ensure!(
                    read_matches.len() == 1,
                    "native ledger read is absent or duplicated in selected plan"
                );
                let (read_index, read_descriptor) = read_matches[0];
                let ordinal = canonical_index(text(row, "ordinal")?)?;
                let call = list(binding, "calls")?
                    .get(ordinal)
                    .ok_or_else(|| anyhow!("native ledger call ordinal is unknown"))?;
                let signature_name = text(call, "name")?;
                let signature = list(binding, "signatures")?
                    .iter()
                    .find(|signature| {
                        signature.get("name").and_then(Json::as_str) == Some(signature_name)
                    })
                    .ok_or_else(|| anyhow!("native ledger signature is absent"))?;
                let signature_result = text(signature, "resultType")?;
                let result_scalar = ScalarType::parse(signature_result)?;
                let operation_kind = operation.get("op").and_then(Json::as_str);
                let operation_reads_root = match (&result_scalar, operation_kind) {
                    (ScalarType::JubjubScalar | ScalarType::JubjubPoint, Some("popeqFields")) => {
                        field(operation, "schema")?.as_str() == Some(signature_result)
                            && typed_scalar_field_count(&result_scalar).is_some_and(|count| {
                                operation
                                    .get("expressions")
                                    .and_then(Json::as_array)
                                    .is_some_and(|expressions| {
                                        expressions.len() == count
                                            && expressions.iter().all(|expression| {
                                                expression_references(expression, read)
                                            })
                                    })
                            })
                    }
                    (ScalarType::Foreign(_), Some("popeqFields")) => {
                        field(operation, "schema")?.as_str() == Some(signature_result)
                            && typed_scalar_field_count(&result_scalar).is_some_and(|count| {
                                operation
                                    .get("expressions")
                                    .and_then(Json::as_array)
                                    .is_some_and(|expressions| {
                                        expressions.len() == count
                                            && expressions.iter().all(|expression| {
                                                expression_references(expression, read)
                                            })
                                    })
                            })
                    }
                    (ScalarType::JubjubScalar | ScalarType::JubjubPoint, Some("popeq")) => false,
                    (ScalarType::Foreign(_), Some("popeq")) => false,
                    (_, Some("popeq")) => operation
                        .get("expression")
                        .is_some_and(|expression| expression_references(expression, read)),
                    _ => false,
                };
                let ledger_read_inputs = impact_ledger_read_inputs(read_descriptor)?;
                ensure!(
                    !source_input_names.contains(read)
                        && read_index >= public_source_read_prologue_len(impact_plan)?
                        && read_descriptor.get("components").is_none()
                        && read_descriptor.get("schema").is_none()
                        && read_descriptor.get("type") == signature.get("resultType")
                        && operation_reads_root
                        && ledger_read_inputs.iter().all(|expected| {
                            ledger_inputs.iter().any(|actual| actual == expected)
                        }),
                    "native ledger read does not match its selected typed state read"
                );
            }
            Json::Null => ensure!(
                operation.get("op").and_then(Json::as_str) == Some("insert"),
                "native ledger write boundary does not end at a write"
            ),
            _ => bail!("invalid native ledger read name"),
        }
    }
    Ok(())
}
