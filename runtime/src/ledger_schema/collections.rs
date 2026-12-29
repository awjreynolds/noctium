use crate::ledger_schema::paths::{path_field_count, tree_schema_at_path};
use crate::ledger_schema::records::{is_record_schema, ordinary_record_key_schema};
use crate::plan::{PathPart, Plan};
use anyhow::{Result, anyhow, ensure};
use serde_json::Value as Json;

pub(crate) fn ordinary_record_set_schema(plan: &Plan, slot: u32) -> Option<&Json> {
    ordinary_record_key_schema(tree_schema_at_path(plan, slot, 0).ok()?.get("set")?)
}

fn ordinary_record_set_schema_at_path<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Option<&'a Json>> {
    ensure!(
        keys.len() + 1 < 16,
        "record Set path exceeds native insertion depth"
    );
    path_field_count(plan, slot, keys)?;
    let selected = tree_schema_at_path(plan, slot, keys.len())?;
    let Some(key) = selected.get("set") else {
        return Ok(None);
    };
    ordinary_record_key_schema(key)
        .map(Some)
        .ok_or_else(|| anyhow!("selected Set is not an ordinary record Set"))
}

pub(super) fn indexed_record_collection_schema<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Option<&'a Json>> {
    if !keys.is_empty() {
        let selected = tree_schema_at_path(plan, slot, keys.len())?;
        if selected.get("map").is_some() {
            return ordinary_record_map_schema_at_path(plan, slot, keys, false);
        }
        return ordinary_record_set_schema_at_path(plan, slot, keys);
    }
    Ok(record_collection_key_schema(plan, slot))
}

pub(super) fn ordinary_record_map_parts_at_path<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Option<&'a [Json]>> {
    path_field_count(plan, slot, keys)?;
    Ok(tree_schema_at_path(plan, slot, keys.len())?
        .get("map")
        .and_then(Json::as_array)
        .filter(|parts| parts.len() == 2)
        .map(Vec::as_slice))
}

pub(super) fn ordinary_record_map_schema_at_path<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
    scalar_value_only: bool,
) -> Result<Option<&'a Json>> {
    let Some(parts) = ordinary_record_map_parts_at_path(plan, slot, keys)? else {
        return Ok(None);
    };
    let value = parts[1]
        .as_object()
        .filter(|descriptor| descriptor.len() == 1);
    let Some(value) = value else {
        return Ok(None);
    };
    let scalar_value = value.get("scalar").and_then(Json::as_str).is_some();
    let record_value = value.get("composite").is_some_and(is_record_schema);
    if scalar_value || (!scalar_value_only && record_value) {
        Ok(ordinary_record_key_schema(&parts[0]))
    } else {
        Ok(None)
    }
}

pub(crate) fn ordinary_record_map_schema(plan: &Plan, slot: u32) -> Option<&Json> {
    ordinary_record_map_schema_at_path(plan, slot, &[], false)
        .ok()
        .flatten()
}

fn record_collection_key_schema(plan: &Plan, slot: u32) -> Option<&Json> {
    ordinary_record_set_schema(plan, slot).or_else(|| ordinary_record_map_schema(plan, slot))
}

pub(crate) fn record_removal_key_schema<'a>(
    plan: &'a Plan,
    slot: u32,
    keys: &[PathPart],
) -> Result<Option<&'a Json>> {
    if keys.is_empty() {
        return Ok(record_collection_key_schema(plan, slot));
    }
    if tree_schema_at_path(plan, slot, keys.len())?
        .get("map")
        .is_some()
    {
        ordinary_record_map_schema_at_path(plan, slot, keys, false)
    } else {
        ordinary_record_set_schema_at_path(plan, slot, keys)
    }
}
