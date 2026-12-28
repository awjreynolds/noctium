use crate::ScalarType;
use crate::ledger_schema::paths::{
    MAX_OPAQUE_STRING_MAP_DEPTH, ledger_key_type, list_element_schema_at_path, numbered_key,
    tree_schema_at_path,
};
use crate::ledger_schema::records::{
    checked_cell_record_schema, checked_list_record_schema, checked_record_key_schema,
    checked_root_cell_record_schema, checked_typed_record_schema, is_record_schema,
    ordinary_record_key_schema,
};
use crate::plan::{PathPart, Plan};
use crate::value::validate_storage_scalar_type;
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;

fn reject_unqualified_foreign_storage(ty: &ScalarType) -> Result<()> {
    ensure!(
        !matches!(ty, ScalarType::Foreign(_)),
        "foreign ledger storage is unsupported"
    );
    Ok(())
}
pub(crate) fn validate_tree_schema(
    schema: &Json,
    depth: usize,
    bytes32_parents: bool,
) -> Result<()> {
    ensure!(depth <= 16, "state tree exceeds native path limit");
    let fields = schema
        .as_object()
        .ok_or_else(|| anyhow!("invalid state tree schema"))?;
    if fields.contains_key("merkleTree") {
        ensure!(
            (1..=12).contains(&depth),
            "invalid nested MerkleTree path depth"
        );
        checked_merkle_tree_schema(schema)?;
        return Ok(());
    }
    ensure!(fields.len() == 1, "invalid state tree schema");
    validate_tree_fields(fields, depth, bytes32_parents)
}

fn validate_tree_fields(
    fields: &serde_json::Map<String, Json>,
    depth: usize,
    bytes32_parents: bool,
) -> Result<()> {
    if let Some(key) = fields.get("numberedSet") {
        ensure!(depth == 0, "NumberedSet requires a root declaration");
        ledger_key_type(key)?;
        return Ok(());
    }
    if fields.get("counter") == Some(&Json::Bool(true)) {
        return Ok(());
    }
    if let Some(element) = fields.get("list") {
        return validate_tree_list_schema(element, depth, bytes32_parents);
    }
    if let Some(ty) = fields.get("scalar").and_then(Json::as_str) {
        return validate_tree_scalar_schema(ty, depth, bytes32_parents);
    }
    if let Some(schema) = fields.get("composite") {
        return validate_tree_composite_schema(schema, depth);
    }
    if let Some(key) = fields.get("set") {
        return validate_tree_set_schema(key, depth);
    }
    let parts = fields
        .get("map")
        .and_then(Json::as_array)
        .filter(|parts| parts.len() == 2)
        .ok_or_else(|| anyhow!("invalid state tree map schema"))?;
    validate_tree_map_schema(parts, depth, bytes32_parents)
}

fn validate_tree_list_schema(element: &Json, depth: usize, bytes32_parents: bool) -> Result<()> {
    let parts = element
        .as_object()
        .ok_or_else(|| anyhow!("invalid list element schema"))?;
    ensure!(parts.len() == 1, "invalid list element schema");
    if let Some(ty) = parts.get("scalar").and_then(Json::as_str) {
        let ty = validate_tree_scalar_type(ty)?;
        ensure!(
            ty != ScalarType::OpaqueString || depth == 0 || (depth <= 2 && bytes32_parents),
            "OpaqueString Lists require a root or up to two Bytes32 Map keys"
        );
        return Ok(());
    }
    checked_list_record_schema(
        parts
            .get("composite")
            .ok_or_else(|| anyhow!("List requires a scalar or record element"))?,
    )?;
    Ok(())
}

fn validate_tree_scalar_schema(ty: &str, depth: usize, bytes32_parents: bool) -> Result<()> {
    ensure!(
        validate_tree_scalar_type(ty)? != ScalarType::OpaqueString
            || ((1..=MAX_OPAQUE_STRING_MAP_DEPTH).contains(&depth) && bytes32_parents),
        "OpaqueString requires a Bytes32-keyed Map leaf at depth one through three"
    );
    Ok(())
}

fn validate_tree_composite_schema(schema: &Json, depth: usize) -> Result<()> {
    if depth == 0 {
        checked_root_cell_record_schema(schema)?;
    } else if depth == 1 {
        checked_cell_record_schema(schema)?;
    } else {
        checked_typed_record_schema(schema)?;
    }
    Ok(())
}

fn validate_tree_set_schema(key: &Json, depth: usize) -> Result<()> {
    if let Some(record) = key
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("composite"))
    {
        ensure!(
            depth + 1 < 16,
            "record Set path exceeds native insertion depth"
        );
        checked_record_key_schema(record)?;
    } else {
        ledger_key_type(key)?;
    }
    Ok(())
}

fn validate_tree_map_schema(parts: &[Json], depth: usize, bytes32_parents: bool) -> Result<()> {
    if let Some(record) = ordinary_record_key_schema(&parts[0]) {
        validate_record_key_map_value(&parts[1])?;
        ensure!(
            depth + 2 < 16,
            "record-key Map insertion depth exceeds native insertion depth"
        );
        checked_record_key_schema(record)?;
        return validate_tree_schema(&parts[1], depth + 1, false);
    }
    let key_type = ledger_key_type(&parts[0])?;
    validate_tree_schema(
        &parts[1],
        depth + 1,
        bytes32_parents && key_type == ScalarType::Bytes32,
    )
}

fn validate_record_key_map_value(value: &Json) -> Result<()> {
    let value = value
        .as_object()
        .filter(|value| value.len() == 1)
        .ok_or_else(|| anyhow!("invalid record-key Map value schema"))?;
    let scalar_value_type = value.get("scalar").and_then(Json::as_str);
    if let Some(value_type) = scalar_value_type {
        ensure!(
            !matches!(value_type, "OpaqueBytes" | "OpaqueString"),
            "opaque Map values require a Bytes32 key"
        );
    } else if let Some(value_record) = value.get("composite") {
        ensure!(
            is_record_schema(value_record),
            "record-key Maps require an ordinary typed record value"
        );
        checked_cell_record_schema(value_record)?;
    } else {
        bail!("record-key Maps require a scalar or record value")
    }
    Ok(())
}

pub(super) fn validate_record_cell(plan: &Plan, slot: u32, operation_schema: &Json) -> Result<()> {
    let schema = tree_schema_at_path(plan, slot, 0)?;
    let record = schema
        .as_object()
        .filter(|object| object.len() == 1)
        .and_then(|object| object.get("composite"))
        .ok_or_else(|| anyhow!("record write requires a root composite Cell"))?;
    if plan.state[slot as usize].sealed {
        bail!("record Cell is sealed");
    }
    ensure!(
        record == operation_schema,
        "record Cell write differs from state schema"
    );
    checked_root_cell_record_schema(record)?;
    Ok(())
}

pub(crate) fn validate_tree_scalar_type(ty: &str) -> Result<ScalarType> {
    let ty = ScalarType::parse(ty)?;
    validate_storage_scalar_type(&ty)?;
    if !matches!(&ty, ScalarType::Foreign(_)) {
        reject_unqualified_foreign_storage(&ty)?;
    }
    Ok(ty)
}
pub(crate) fn checked_merkle_tree_schema(schema: &Json) -> Result<(u8, bool)> {
    let fields = schema
        .as_object()
        .ok_or_else(|| anyhow!("invalid MerkleTree schema"))?;
    let historic = match fields.get("historic") {
        None if fields.len() == 1 => false,
        Some(Json::Bool(historic)) if fields.len() == 2 => *historic,
        _ => bail!("invalid MerkleTree schema"),
    };
    let depth = fields
        .get("merkleTree")
        .and_then(Json::as_u64)
        .ok_or_else(|| anyhow!("invalid MerkleTree schema"))?;
    ensure!(
        (2..=32).contains(&depth),
        "MerkleTree depth must be between 2 and 32"
    );
    Ok((depth.try_into()?, historic))
}

pub(crate) fn ensure_merkle_tree_depth(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    depth: u8,
) -> Result<bool> {
    ensure!(keys.len() <= 12, "MerkleTree path exceeds 12 keys");
    let schema = if keys.is_empty() {
        &plan
            .state
            .get(slot as usize)
            .ok_or_else(|| anyhow!("state slot out of range"))?
            .kind
    } else {
        tree_schema_at_path(plan, slot, keys.len())?
    };
    let (declared_depth, historic) = checked_merkle_tree_schema(schema)?;
    ensure!(
        declared_depth == depth,
        "MerkleTree operation depth differs from state schema"
    );
    Ok(historic)
}

pub(crate) fn ensure_merkle_tree_reset_mode(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    depth: u8,
    empty_history: bool,
) -> Result<bool> {
    let historic = ensure_merkle_tree_depth(plan, slot, keys, depth)?;
    ensure!(
        !empty_history || (!keys.is_empty() && historic),
        "emptyHistory requires a nested historic MerkleTree"
    );
    Ok(historic)
}
/// Validate an operation's canonical scalar token or existing record schema against state.
/// `None` denotes the record wire form, `Some` denotes a scalar element.
pub(crate) fn list_operation_scalar_type(
    plan: &Plan,
    slot: u32,
    keys: &[PathPart],
    operation_schema: &Json,
) -> Result<Option<ScalarType>> {
    let element = list_element_schema_at_path(plan, slot, keys.len())?;
    if let Some(ty_name) = element.get("scalar").and_then(Json::as_str) {
        ensure!(
            operation_schema.as_str() == Some(ty_name),
            "List scalar operation differs from state schema"
        );
        return Ok(Some(validate_tree_scalar_type(ty_name)?));
    }
    let record = element
        .get("composite")
        .ok_or_else(|| anyhow!("List state requires a scalar or record element"))?;
    ensure!(
        operation_schema == record,
        "List record operation differs from state schema"
    );
    Ok(None)
}
pub(crate) fn validate_map_size_path(plan: &Plan, slot: u32, depth: usize) -> Result<()> {
    if numbered_key(plan, slot)?.is_some() {
        ensure!(depth == 1, "invalid NumberedSet map path");
        return Ok(());
    }
    let kind = &plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?
        .kind;
    let schema = match kind.get("tree") {
        Some(_) => tree_schema_at_path(plan, slot, depth)?,
        None => {
            ensure!(depth == 0, "scalar map size does not take a key");
            kind
        }
    };
    if let Some(key) = schema.get("set") {
        if let Some(record) = ordinary_record_key_schema(key) {
            checked_record_key_schema(record)?;
        } else {
            ledger_key_type(key)?;
        }
        return Ok(());
    }
    ensure!(
        schema
            .get("map")
            .and_then(Json::as_array)
            .is_some_and(|parts| parts.len() == 2),
        "size path must select a Map"
    );
    Ok(())
}
