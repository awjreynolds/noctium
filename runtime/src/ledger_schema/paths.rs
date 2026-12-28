use crate::ScalarType;
use crate::expression::Expr;
use crate::plan::{PathPart, Plan};
use crate::root_layout::root_depth;
use crate::value::encoding::stored_alignment;
use crate::value::{Value, validate_storage_scalar_type};
use anyhow::{Context, Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use serde_json::Value as Json;

/// The fields of each key of a path, from the root Array to the last map key.
pub(crate) fn path_key_field_counts(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Vec<usize>> {
    let types = map_path_key_types(plan, slot, keys.len())?;
    let mut counts = vec![3; root_depth(plan.state.len())];
    for (part, ty) in keys.iter().zip(types) {
        ensure!(
            part.alignment == stored_alignment(&ty).as_ref(),
            "map path key alignment mismatch"
        );
        counts.push(ledger_key_aligned_field_count(&ty));
    }
    Ok(counts)
}

pub(crate) fn path_field_count(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<usize> {
    Ok(1 + path_key_field_counts(plan, slot, keys)?
        .iter()
        .sum::<usize>())
}

/// The groups that open the parents of a path and push its last key.
pub(crate) fn last_key_field_counts(path: &[usize]) -> Vec<usize> {
    let (last, parents) = path.split_last().expect("a path has a root key");
    if parents.is_empty() {
        vec![2 + last]
    } else {
        vec![1 + parents.iter().sum::<usize>(), 2 + last]
    }
}

pub(crate) fn numbered_key(plan: &Plan, slot: u32) -> Result<Option<ScalarType>> {
    plan.state
        .get(slot as usize)
        .context("state slot out of range")?
        .kind
        .get("tree")
        .and_then(|s| s.get("numberedSet"))
        .map(ledger_key_type)
        .transpose()
}

pub(crate) fn counter_schema(plan: &Plan, slot: u32, depth: usize) -> Result<bool> {
    if numbered_key(plan, slot)?.is_some() {
        return Ok(depth == 1);
    }
    Ok(tree_schema_at_path(plan, slot, depth)?.get("counter") == Some(&Json::Bool(true)))
}

pub(crate) fn counter_path_field_count(plan: &Plan, slot: u32, keys: &[PathPart]) -> Result<usize> {
    let fields = path_field_count(plan, slot, keys)?;
    ensure!(
        counter_schema(plan, slot, keys.len())?,
        "counter comparison path schema mismatch"
    );
    Ok(fields)
}

pub(crate) fn validate_counter_adjustment_path<'a>(
    plan: &Plan,
    previous_index: Option<&'a (u32, Vec<AlignedValue>)>,
) -> Result<&'a (u32, Vec<AlignedValue>)> {
    let previous_index = previous_index
        .ok_or_else(|| anyhow!("counter adjustment requires a complete index path"))?;
    let (slot, keys) = previous_index;
    ensure!(
        counter_schema(plan, *slot, keys.len())?,
        "counter adjustment path schema mismatch"
    );
    Ok(previous_index)
}

pub(crate) fn ledger_key_type(value: &Json) -> Result<ScalarType> {
    let ty = ScalarType::parse(
        value
            .as_str()
            .ok_or_else(|| anyhow!("invalid ledger key schema"))?,
    )?;
    validate_storage_scalar_type(&ty)?;

    Ok(ty)
}

pub(crate) fn ledger_key_aligned_field_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::JubjubPoint => 5,
        ScalarType::Bytes32 => 4,
        ScalarType::Bytes(length) => 2 + length.div_ceil(31),
        ScalarType::Foreign(ty) => 1 + 2 * ty.native_type().encoded_len(),
        _ => 3,
    }
}

pub(crate) fn validate_ledger_key_value(ty: &ScalarType, value: &Value) -> Result<()> {
    validate_storage_scalar_type(ty)?;
    value.validate()?;
    // Impact projects Bool and UInt keys into Native fields. Check the
    // declared domain even when the expression has already been projected.
    match ty {
        ScalarType::Bool => {
            bool::try_from(value.field_encoding()?)
                .map_err(|_| anyhow!("noncanonical Bool map key"))?;
        }
        ScalarType::UInt(_) => {
            value
                .cast(ty)
                .context("map key outside declared UInt range")?;
        }
        ScalarType::Bytes(_)
        | ScalarType::Bytes32
        | ScalarType::OpaqueBytes
        | ScalarType::JubjubPoint
        | ScalarType::JubjubScalar
        | ScalarType::OpaqueString => {
            ensure!(value.scalar_type() == *ty, "map key type mismatch");
        }
        _ => {}
    }
    if matches!(ty, ScalarType::Foreign(_)) || matches!(value, Value::Foreign(_)) {
        ensure!(value.scalar_type() == *ty, "map key type mismatch");
    }
    Ok(())
}

pub(crate) fn foreign_key_projection<'a>(
    expressions: &'a [Expr],
    ty: &ScalarType,
) -> Result<&'a Expr> {
    let ScalarType::Foreign(ty) = ty else {
        bail!("foreign key projections require a foreign type")
    };
    ensure!(
        expressions.len() == ty.native_type().encoded_len(),
        "typed foreign key field count mismatch"
    );
    let mut source = None;
    for (expected_index, expression) in expressions.iter().enumerate() {
        let Expr::ForeignEncodedField { value, index } = expression else {
            bail!("foreign key fields must use canonical foreign projections")
        };
        ensure!(
            *index == expected_index,
            "foreign key projections are not in canonical order"
        );
        if let Some(source) = source {
            ensure!(
                value.as_ref() == source,
                "foreign key projections use different source values"
            );
        } else {
            source = Some(value.as_ref());
        }
    }
    source.ok_or_else(|| anyhow!("foreign key requires encoded fields"))
}

pub(crate) fn projected_key_type(
    plan: &Plan,
    slot: u32,
    parents: usize,
) -> Result<Option<ScalarType>> {
    let kind = &plan
        .state
        .get(slot as usize)
        .context("state slot out of range")?
        .kind;
    if parents == 1 && numbered_key(plan, slot)?.is_some() {
        return Ok(None);
    }
    let schema = if kind.get("tree").is_some() {
        tree_schema_at_path(plan, slot, parents)?
    } else {
        kind
    };
    let key = schema.get("set").or_else(|| schema.get("map")?.get(0));
    match key {
        Some(key)
            if matches!(
                key.as_str(),
                Some("OpaqueString" | "OpaqueBytes" | "JubjubPoint" | "JubjubScalar")
            ) =>
        {
            Ok(Some(ledger_key_type(key)?))
        }
        _ => Ok(None),
    }
}
pub(crate) fn map_key_type(plan: &Plan, slot: u32) -> Result<ScalarType> {
    map_path_key_types(plan, slot, 1)?
        .pop()
        .ok_or_else(|| anyhow!("invalid map key schema"))
}
fn scalar_storage_type_at_path(plan: &Plan, slot: u32, depth: usize) -> Result<ScalarType> {
    let state = plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?;
    let declared = if state.kind.get("tree").is_some() {
        tree_schema_at_path(plan, slot, depth)?
            .get("scalar")
            .and_then(Json::as_str)
            .ok_or_else(|| anyhow!("typed tree path does not select a scalar leaf"))?
    } else if let Some(ty) = state.kind.get("cell").and_then(Json::as_str) {
        ensure!(depth == 0, "typed cell path schema mismatch");
        ty
    } else if let Some(types) = state.kind.get("map").and_then(Json::as_array) {
        ensure!(
            depth == 1 && types.len() == 2,
            "typed map path schema mismatch"
        );
        types[1]
            .as_str()
            .ok_or_else(|| anyhow!("invalid map value schema"))?
    } else {
        bail!("typed ledger values require a scalar cell or map value")
    };
    let ty = ScalarType::parse(declared)?;
    validate_storage_scalar_type(&ty)?;
    Ok(ty)
}
pub(super) const MAX_OPAQUE_STRING_MAP_DEPTH: usize = 3;

pub(crate) fn validate_scalar_storage_type(
    plan: &Plan,
    slot: u32,
    depth: usize,
    ty: &ScalarType,
) -> Result<()> {
    ensure!(
        scalar_storage_type_at_path(plan, slot, depth)? == *ty,
        "typed ledger type differs from state schema"
    );
    if *ty == ScalarType::OpaqueString {
        let state = plan
            .state
            .get(slot as usize)
            .ok_or_else(|| anyhow!("state slot out of range"))?;
        if state.kind.get("cell").and_then(Json::as_str) == Some("OpaqueString") {
            ensure!(depth == 0, "OpaqueString Cell path schema mismatch");
        } else {
            ensure!(
                (1..=MAX_OPAQUE_STRING_MAP_DEPTH).contains(&depth)
                    && state.kind.get("tree").is_some()
                    && map_path_key_types(plan, slot, depth)?
                        .iter()
                        .all(|key| *key == ScalarType::Bytes32),
                "OpaqueString requires a Bytes32-keyed Map leaf at depth one through three"
            );
        }
    }
    Ok(())
}
pub(crate) fn map_path_key_types(plan: &Plan, slot: u32, count: usize) -> Result<Vec<ScalarType>> {
    ensure!(count < 16, "map path exceeds native index limit");
    let state = plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?;
    if count == 0 {
        return Ok(Vec::new());
    }
    if let Some(key) = numbered_key(plan, slot)? {
        let index = ScalarType::parse("UIntRange<256>")?;
        return match count {
            1 => Ok(vec![index]),
            2 => Ok(vec![index, key]),
            _ => bail!("invalid NumberedSet path"),
        };
    }
    if let Some(mut schema) = state.kind.get("tree") {
        let mut types = Vec::with_capacity(count);
        for index in 0..count {
            if let Some(key) = schema.get("set") {
                ensure!(index + 1 == count, "a set key must end its path");
                types.push(ledger_key_type(key)?);
                break;
            }
            let parts = schema
                .get("map")
                .and_then(Json::as_array)
                .filter(|parts| parts.len() == 2)
                .ok_or_else(|| anyhow!("map path exceeds declared schema"))?;
            types.push(ledger_key_type(&parts[0])?);
            schema = &parts[1];
        }
        return Ok(types);
    }
    ensure!(count == 1, "scalar map has no nested path");
    let parts = state
        .kind
        .get("map")
        .and_then(Json::as_array)
        .filter(|parts| parts.len() == 2)
        .ok_or_else(|| anyhow!("invalid map key schema"))?;
    Ok(vec![ledger_key_type(&parts[0])?])
}
pub(super) fn tree_schema_at_path(plan: &Plan, slot: u32, depth: usize) -> Result<&Json> {
    let mut schema = plan
        .state
        .get(slot as usize)
        .and_then(|state| state.kind.get("tree"))
        .ok_or_else(|| anyhow!("record path requires tree state"))?;
    ensure!(depth < 16, "record path exceeds native index limit");
    for _ in 0..depth {
        schema = schema
            .get("map")
            .and_then(Json::as_array)
            .filter(|parts| parts.len() == 2)
            .and_then(|parts| parts.get(1))
            .ok_or_else(|| anyhow!("record path exceeds declared schema"))?;
    }
    Ok(schema)
}

pub(crate) fn list_element_schema_at_path(plan: &Plan, slot: u32, depth: usize) -> Result<&Json> {
    ensure!(depth <= 13, "list path exceeds native insertion depth");
    tree_schema_at_path(plan, slot, depth)?
        .get("list")
        .ok_or_else(|| anyhow!("path does not select a List"))
}
pub(crate) fn record_schema_at_path(plan: &Plan, slot: u32, depth: usize) -> Result<&Json> {
    tree_schema_at_path(plan, slot, depth)?
        .get("composite")
        .ok_or_else(|| anyhow!("path does not select a record"))
}
