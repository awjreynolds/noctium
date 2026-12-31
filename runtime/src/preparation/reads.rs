use crate::expression::{Environment, Expr};
use crate::ledger_schema::records::{CheckedRecordSchema, record_projection_bindings};
use crate::plan::{Plan, Read};
use crate::primitives::field_decimal;
use crate::value::encoding::aligned_bytes;
use crate::value::{
    Value, byte_projection_bindings, inactive_read_value, input_value, record_type_name,
};
use crate::{ScalarType, jubjub, scalars};
use anyhow::{Result, anyhow, bail, ensure};
use coin_structure::coin::PublicAddress;
use coin_structure::contract::ContractAddress;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use transient_crypto::fab::AlignedValueExt;

/// Returns the harmless value of each field of a record.
pub(super) fn inactive_record_values(schema: &CheckedRecordSchema) -> Result<Vec<Value>> {
    schema
        .fields
        .iter()
        .map(|field| inactive_read_value(record_type_name(&field.ty)?.as_ref()))
        .collect()
}

pub(super) fn bind_record_values(
    read: &Read,
    schema: &CheckedRecordSchema,
    values: &[Value],
    env: &mut Environment,
) -> Result<Vec<String>> {
    ensure!(
        read.components.len() == schema.fields.len() && values.len() == schema.fields.len(),
        "record binding field count mismatch"
    );
    let mut produced = Vec::new();
    for ((component, field), value) in read.components.iter().zip(&schema.fields).zip(values) {
        ensure!(
            ScalarType::parse(&component.ty)? == field.ty && value.scalar_type() == field.ty,
            "record binding type mismatch"
        );
        ensure!(
            !env.contains_key(&component.name),
            "record component shadows an existing value"
        );
        env.insert(component.name.clone(), value.clone());
        produced.push(component.name.clone());

        let projections = record_projection_bindings(&component.name, &field.ty)?;
        if projections.is_empty() {
            continue;
        }
        let mut encoded = Vec::new();
        match value {
            Value::Bytes(_) => aligned_bytes(value)?.value_only_field_repr(&mut encoded),
            Value::JubjubPoint(point) => encoded.extend(jubjub::coordinates(*point)?),
            _ => bail!("record projection type mismatch"),
        }
        ensure!(
            projections.len() == encoded.len(),
            "record projection field count mismatch"
        );
        for ((name, ty), field_value) in projections.into_iter().zip(encoded) {
            ensure!(
                !env.contains_key(&name),
                "record projection shadows an existing value"
            );
            env.insert(
                name.clone(),
                input_value(&ty, &Json::String(field_decimal(field_value)))?,
            );
            produced.push(name);
        }
    }
    Ok(produced)
}
pub(super) fn record_component_names(
    read: &Read,
    expressions: &[Expr],
    schema: &Json,
    checked: &CheckedRecordSchema,
) -> Result<()> {
    ensure!(
        read.ty == "Composite"
            && read.schema.as_ref() == Some(schema)
            && read.components.len() == checked.fields.len()
            && expressions.len() == read.components.len()
            && read.projections.is_none(),
        "record read schema mismatch"
    );
    let mut names = BTreeSet::new();
    for ((component, field), expression) in
        read.components.iter().zip(&checked.fields).zip(expressions)
    {
        let component_type = ScalarType::parse(&component.ty)?;
        let expected_name = checked
            .aggregate
            .as_ref()
            .and(field.name.as_ref())
            .map(|name| format!("{}_{}", read.name, name));
        ensure!(
            component_type == field.ty
                && component.ty == record_type_name(&field.ty)?.as_ref()
                && expected_name
                    .as_deref()
                    .is_none_or(|expected| component.name == expected)
                && names.insert(component.name.as_str()),
            "invalid record read component"
        );
        ensure!(
            matches!(expression, Expr::Reference { name } if name == &component.name),
            "record read expression differs from source component"
        );
    }
    Ok(())
}

pub(super) fn validate_byte_read_projections(read: &Read, ty: &ScalarType) -> Result<()> {
    let length = ty
        .bytes_length()
        .ok_or_else(|| anyhow!("byte read requires a byte scalar"))?;
    ensure!(
        length <= scalars::MAX_BYTE_OPERATION_LENGTH,
        "byte read exceeds the storage limit"
    );
    ensure!(
        read.schema.is_none() && read.components.is_empty(),
        "byte read has record projections"
    );
    let expected = byte_projection_bindings(&read.name, length)?;
    let projections = read
        .projections
        .as_ref()
        .ok_or_else(|| anyhow!("byte read is missing its projections"))?;
    ensure!(
        projections.len() == expected.len()
            && projections
                .iter()
                .zip(expected)
                .all(|(actual, (name, ty))| actual.name == name && actual.ty == ty),
        "byte read projections differ from its declared length"
    );
    Ok(())
}

fn validate_jubjub_point_read_projections(read: &Read) -> Result<()> {
    ensure!(
        read.schema.is_none() && read.components.is_empty(),
        "JubjubPoint read has record metadata"
    );
    let projections = read
        .projections
        .as_ref()
        .ok_or_else(|| anyhow!("JubjubPoint read is missing its projections"))?;
    ensure!(
        projections.len() == 2
            && projections.iter().enumerate().all(|(index, projection)| {
                projection.name == format!("_noctium_jubjub_read_{}_{}", read.name, index)
                    && projection.ty == "Native"
            }),
        "JubjubPoint read projections differ from its coordinates"
    );
    Ok(())
}

pub(super) fn bind_list_scalar_read(
    read: &Read,
    expression: &Expr,
    ty_name: &str,
    guard: Option<&Expr>,
    active: bool,
    value: Value,
    env: &mut Environment,
) -> Result<PreparationRead> {
    let ty = ScalarType::parse(ty_name)?;
    ensure!(
        matches!(expression, Expr::Reference { name } if name == &read.name)
            && read.ty == ty_name
            && read.guard.as_ref() == guard
            && read.components.is_empty()
            && read.schema.is_none()
            && value.scalar_type() == ty,
        "scalar List read schema mismatch"
    );
    value.validate()?;
    ensure!(
        !env.contains_key(&read.name),
        "scalar List read shadows an existing value"
    );
    env.insert(read.name.clone(), value.clone());
    let mut produced = vec![read.name.clone()];

    let projections = if ty.bytes_length().is_some() {
        validate_byte_read_projections(read, &ty)?;
        byte_projection_bindings(&read.name, ty.bytes_length().unwrap())?
    } else if ty == ScalarType::JubjubPoint {
        validate_jubjub_point_read_projections(read)?;
        (0..2)
            .map(|index| {
                (
                    format!("_noctium_jubjub_read_{}_{}", read.name, index),
                    "Native".to_owned(),
                )
            })
            .collect()
    } else {
        ensure!(
            read.projections.is_none(),
            "scalar List read has unexpected projections"
        );
        Vec::new()
    };

    if !projections.is_empty() {
        let encoded = match &value {
            Value::Bytes(_) => {
                let mut fields = Vec::new();
                aligned_bytes(&value)?.value_only_field_repr(&mut fields);
                fields
            }
            Value::JubjubPoint(point) => jubjub::coordinates(*point)?.to_vec(),
            _ => bail!("scalar List projection type mismatch"),
        };
        ensure!(
            projections.len() == encoded.len(),
            "scalar List projection field count mismatch"
        );
        for ((name, projection_ty), field) in projections.into_iter().zip(encoded) {
            ensure!(
                !env.contains_key(&name),
                "scalar List projection shadows an existing value"
            );
            env.insert(
                name.clone(),
                input_value(&projection_ty, &Json::String(field_decimal(field)))?,
            );
            produced.push(name);
        }
    }

    Ok(read_event(read, active, env, produced))
}
#[derive(Clone, Debug)]
pub struct PreparationRead {
    pub name: String,
    pub active: bool,
    /// Only bindings declared by this read and currently produced by native preparation.
    pub values: BTreeMap<String, Value>,
}
pub(super) fn consume_contract_caller_reads(
    plan: &Plan,
    index: &mut usize,
    guard: Option<&Expr>,
) -> Result<()> {
    let start = *index;
    for field in 0..5 {
        let read = plan
            .reads
            .get(start + field)
            .ok_or_else(|| anyhow!("missing contract caller transcript field"))?;
        ensure!(
            read.name == format!("_noctium_contract_caller_{start}_{field}")
                && read.ty == "Native"
                && read.guard.as_ref() == guard
                && read.components.is_empty()
                && read.projections.is_none()
                && read.schema.is_none(),
            "invalid contract caller transcript field"
        );
    }
    *index += 5;
    Ok(())
}

pub(super) fn bind_caller_reads(
    plan: &Plan,
    index: &mut usize,
    guard: Option<&Expr>,
    destinations: [&str; 4],
    active: bool,
    caller: Option<PublicAddress>,
    env: &mut Environment,
) -> Result<PreparationRead> {
    let zero = [0; 32];
    let (contract, user) = match caller {
        Some(PublicAddress::Contract(address)) => (address.0.0, zero),
        Some(PublicAddress::User(address)) => (zero, address.0.0),
        None => (zero, zero),
    };
    let returned = [
        Value::Bool(caller.is_some()),
        Value::Bool(matches!(caller, Some(PublicAddress::Contract(_)))),
        Value::Bytes(contract.to_vec()),
        Value::Bytes(user.to_vec()),
    ];
    let mut values = BTreeMap::new();
    for (destination, value) in destinations.into_iter().zip(returned) {
        let read = plan
            .reads
            .get(*index)
            .ok_or_else(|| anyhow!("missing caller read"))?;
        ensure!(
            read.name == destination
                && ScalarType::parse(&read.ty)? == value.scalar_type()
                && read.guard.as_ref() == guard
                && !env.contains_key(destination),
            "caller read schema mismatch"
        );
        if matches!(value, Value::Bytes(_)) {
            validate_byte_read_projections(read, &ScalarType::Bytes32)?;
        } else {
            ensure!(
                read.schema.is_none() && read.components.is_empty() && read.projections.is_none(),
                "caller flag has unexpected read projections"
            );
        }
        env.insert(destination.to_owned(), value.clone());
        values.insert(destination.to_owned(), value);
        *index += 1;
    }
    Ok(PreparationRead {
        name: destinations[0].to_owned(),
        active,
        values,
    })
}
pub(super) fn bind_contract_address(
    read: Option<&Read>,
    guard: Option<&Expr>,
    destination: &str,
    address: Option<ContractAddress>,
    env: &mut Environment,
) -> Result<PreparationRead> {
    let read = read.ok_or_else(|| anyhow!("missing contract address read"))?;
    ensure!(
        read.name == destination
            && ScalarType::parse(&read.ty)? == ScalarType::Bytes32
            && read.guard.as_ref() == guard,
        "contract address read schema mismatch"
    );
    validate_byte_read_projections(read, &ScalarType::Bytes32)?;
    ensure!(
        !env.contains_key(destination),
        "contract address read shadows an existing value"
    );
    let value = Value::Bytes(address.map_or_else(|| vec![0; 32], |address| address.0.0.to_vec()));
    env.insert(destination.to_owned(), value);
    Ok(read_event(
        read,
        address.is_some(),
        env,
        vec![destination.to_owned()],
    ))
}

pub(super) fn read_event(
    read: &Read,
    active: bool,
    env: &Environment,
    produced: Vec<String>,
) -> PreparationRead {
    let mut declared = BTreeSet::from([read.name.clone()]);
    declared.extend(
        read.components
            .iter()
            .map(|component| component.name.clone()),
    );
    declared.extend(
        read.projections
            .iter()
            .flatten()
            .map(|projection| projection.name.clone()),
    );
    for component in &read.components {
        match component.ty.as_str() {
            "Bytes<32>" => declared
                .extend((0..2).map(|index| format!("_noctium_bytes_{}_{}", component.name, index))),
            "JubjubPoint" => declared.extend(
                (0..2).map(|index| format!("_noctium_jubjub_read_{}_{}", component.name, index)),
            ),
            _ => {}
        }
    }
    let values = produced
        .into_iter()
        .filter(|name| declared.contains(name))
        .filter_map(|name| env.get(&name).cloned().map(|value| (name, value)))
        .collect();
    PreparationRead {
        name: read.name.clone(),
        active,
        values,
    }
}

pub(super) fn bind_context_scalar(
    read: Option<&Read>,
    guard: Option<&Expr>,
    destination: &str,
    active: bool,
    value: Value,
    env: &mut Environment,
) -> Result<PreparationRead> {
    let read = read.ok_or_else(|| anyhow!("missing context scalar read"))?;
    ensure!(
        read.name == destination
            && ScalarType::parse(&read.ty)? == value.scalar_type()
            && read.guard.as_ref() == guard
            && read.components.is_empty()
            && read.projections.is_none()
            && read.schema.is_none()
            && !env.contains_key(destination),
        "context scalar read schema mismatch"
    );
    env.insert(destination.to_owned(), value);
    Ok(read_event(read, active, env, vec![destination.to_owned()]))
}
