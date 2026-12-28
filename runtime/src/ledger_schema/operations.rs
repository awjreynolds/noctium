use crate::ScalarType;
use crate::expression::Expr;
use crate::ledger_schema::collections::{
    indexed_record_collection_schema, ordinary_record_map_parts_at_path,
    ordinary_record_map_schema_at_path, record_removal_key_schema,
};
use crate::ledger_schema::paths::{
    foreign_key_projection, map_path_key_types, projected_key_type, tree_schema_at_path,
};
use crate::ledger_schema::records::{
    checked_list_record_schema, checked_record_key_schema, checked_record_schema,
    checked_root_cell_record_schema, checked_typed_record_schema, is_record_schema,
};
use crate::ledger_schema::trees::{list_operation_scalar_type, validate_record_cell};
use crate::plan::{Instruction, Plan, unguarded_operation};
use crate::value::encoding::{stored_alignment, typed_scalar_schema_token};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;

pub(crate) fn validate_typed_key_pushes(plan: &Plan) -> Result<()> {
    let mut previous_index = None;
    for operation in &plan.operations {
        let (instruction, guard) = match operation {
            Instruction::Guarded { guard, operation } => (operation.as_ref(), Some(guard)),
            operation => (operation, None),
        };
        match instruction {
            Instruction::Index {
                slot, key: None, ..
            } => previous_index = Some((*slot, 0, guard)),
            Instruction::IndexPath { slot, keys, .. } => {
                previous_index = Some((*slot, keys.len(), guard))
            }
            Instruction::Push {
                storage: false,
                expression,
                alignment,
            } => {
                if let Some((slot, parents, index_guard)) = previous_index.take()
                    && let Some(ty) = projected_key_type(plan, slot, parents)?
                {
                    ensure!(
                        index_guard == guard,
                        "typed key guard differs from its indexed path"
                    );
                    ensure!(
                        alignment == stored_alignment(&ty).as_ref(),
                        "typed key alignment mismatch"
                    );
                    ensure!(
                        (ty == ScalarType::JubjubScalar)
                            == matches!(expression, Expr::JubjubScalarToNative { .. }),
                        "scalar key differs from its indexed path"
                    );
                } else {
                    ensure!(
                        alignment != "nativeFields",
                        "point key requires an indexed path"
                    );
                }
            }
            Instruction::PushFields {
                storage: false,
                expressions,
                schema,
                ..
            } => {
                if let Some(name) = typed_scalar_schema_token(schema) {
                    let ty = ScalarType::parse(name)?;
                    if matches!(&ty, ScalarType::Foreign(_)) {
                        foreign_key_projection(expressions, &ty)?;
                        let (slot, parents, index_guard) =
                            previous_index.take().ok_or_else(|| {
                                anyhow!("foreign map key push requires an indexed path")
                            })?;
                        ensure!(
                            index_guard == guard,
                            "foreign map key guard differs from its indexed path"
                        );
                        let expected = map_path_key_types(plan, slot, parents + 1)?
                            .pop()
                            .ok_or_else(|| anyhow!("invalid foreign map key schema"))?;
                        ensure!(
                            expected == ty,
                            "foreign map key type differs from state schema"
                        );
                    } else {
                        previous_index = None;
                    }
                } else {
                    previous_index = None;
                }
            }
            _ => previous_index = None,
        }
    }
    Ok(())
}
pub(crate) fn validate_record_operation_schemas(plan: &Plan) -> Result<()> {
    for (index, operation) in plan.operations.iter().enumerate() {
        let (operation, guard) = unguarded_operation(operation);
        match operation {
            Instruction::PushFields {
                storage: false,
                schema,
                ..
            } if is_record_schema(schema) => {
                validate_record_key_push(plan, index, schema, guard)?;
            }
            Instruction::MapRemoveRecord {
                slot, keys, schema, ..
            } => validate_record_removal(plan, *slot, keys, schema)?,
            Instruction::IndexRecordPath {
                slot, schema, keys, ..
            } => validate_record_map_index(plan, index, *slot, keys, schema, guard)?,
            Instruction::PushFields {
                storage: true,
                schema,
                ..
            } if is_record_schema(schema) => {
                validate_record_write(plan, index, schema, guard)?;
            }
            Instruction::PopeqFields { schema, .. } if is_record_schema(schema) => {
                validate_record_read(plan, index, schema, guard)?;
            }
            Instruction::ListHead {
                slot,
                keys,
                schema,
                expressions,
            }
            | Instruction::ListPushFront {
                slot,
                keys,
                schema,
                expressions,
            } => validate_record_list_operation(plan, *slot, keys, schema, expressions)?,
            _ => {}
        }
    }
    Ok(())
}

fn validate_record_key_push(
    plan: &Plan,
    index: usize,
    schema: &Json,
    guard: Option<&Expr>,
) -> Result<()> {
    if let Some(previous) = index
        .checked_sub(1)
        .and_then(|previous| plan.operations.get(previous))
    {
        let (previous, path_guard) = unguarded_operation(previous);
        if let Instruction::IndexPath { slot, keys, .. } = previous {
            if let Some(expected) = indexed_record_collection_schema(plan, *slot, keys)? {
                ensure!(
                    expected == schema && path_guard == guard,
                    "record key differs from its indexed schema or guard"
                );
                checked_record_key_schema(schema)?;
                validate_nested_record_map_key_push(plan, index, *slot, keys, schema, guard)?;
                return Ok(());
            }
        }
    }
    checked_record_schema(schema)?;
    Ok(())
}

fn validate_nested_record_map_key_push(
    plan: &Plan,
    index: usize,
    slot: u32,
    keys: &[crate::plan::PathPart],
    schema: &Json,
    guard: Option<&Expr>,
) -> Result<()> {
    if keys.is_empty()
        || ordinary_record_map_schema_at_path(plan, slot, keys, true)? != Some(schema)
    {
        return Ok(());
    }
    if let Some((Instruction::Push { storage: true, .. }, value_guard)) =
        plan.operations.get(index + 1).map(unguarded_operation)
    {
        let (insert, insert_guard) = plan
            .operations
            .get(index + 2)
            .map(unguarded_operation)
            .ok_or_else(|| anyhow!("nested record Map write has no insertion"))?;
        ensure!(
            value_guard == guard
                && insert_guard == guard
                && matches!(insert, Instruction::Insert { n } if usize::from(*n) == keys.len() + 2),
            "nested record Map insertion depth or guard differs from its indexed path"
        );
    }
    Ok(())
}

fn validate_record_removal(
    plan: &Plan,
    slot: u32,
    keys: &[crate::plan::PathPart],
    schema: &Json,
) -> Result<()> {
    let expected = record_removal_key_schema(plan, slot, keys)?;
    ensure!(
        expected == Some(schema),
        "record key removal differs from state schema"
    );
    checked_record_key_schema(schema)?;
    Ok(())
}

fn validate_record_map_index(
    plan: &Plan,
    index: usize,
    slot: u32,
    keys: &[crate::plan::PathPart],
    schema: &Json,
    guard: Option<&Expr>,
) -> Result<()> {
    ensure!(
        ordinary_record_map_schema_at_path(plan, slot, keys, false)? == Some(schema),
        "record Map index differs from state schema"
    );
    let (read, read_guard) = plan
        .operations
        .get(index + 1)
        .map(unguarded_operation)
        .ok_or_else(|| anyhow!("record Map index is missing its read"))?;
    ensure!(
        matches!(
            read,
            Instruction::Popeq { .. } | Instruction::PopeqFields { .. }
        ) && read_guard == guard,
        "record Map index and read guards differ"
    );
    checked_record_key_schema(schema)?;
    validate_record_map_read_value(plan, slot, keys, read)
}

fn validate_record_map_read_value(
    plan: &Plan,
    slot: u32,
    keys: &[crate::plan::PathPart],
    read: &Instruction,
) -> Result<()> {
    let parts = ordinary_record_map_parts_at_path(plan, slot, keys)?
        .ok_or_else(|| anyhow!("record Map index differs from state schema"))?;
    let value = &parts[1];
    match read {
        Instruction::Popeq { .. } => ensure!(
            value.get("scalar").and_then(Json::as_str).is_some(),
            "record Map scalar read requires a scalar value"
        ),
        Instruction::PopeqFields { schema, .. } if is_record_schema(schema) => {
            ensure!(
                value.get("composite") == Some(schema),
                "record Map read differs from state schema"
            );
            checked_typed_record_schema(schema)?;
        }
        Instruction::PopeqFields { .. } => ensure!(
            value.get("scalar").and_then(Json::as_str).is_some(),
            "record Map typed read requires a scalar or record value"
        ),
        _ => unreachable!("record Map read kind was checked above"),
    }
    Ok(())
}

fn validate_record_write(
    plan: &Plan,
    index: usize,
    schema: &Json,
    guard: Option<&Expr>,
) -> Result<()> {
    let key_operation = index
        .checked_sub(1)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("record write has no final map key"))?;
    let (key_operation, key_guard) = unguarded_operation(key_operation);
    if let Some((Instruction::Insert { n: 1 }, insert_guard)) =
        plan.operations.get(index + 1).map(unguarded_operation)
    {
        validate_root_record_cell_write(
            plan,
            schema,
            guard,
            key_operation,
            key_guard,
            insert_guard,
        )?;
        return Ok(());
    }
    validate_typed_record_map_write(plan, index, schema, guard, key_operation, key_guard)
}

fn validate_root_record_cell_write(
    plan: &Plan,
    schema: &Json,
    guard: Option<&Expr>,
    key_operation: &Instruction,
    key_guard: Option<&Expr>,
    insert_guard: Option<&Expr>,
) -> Result<()> {
    ensure!(
        key_guard == guard && insert_guard == guard,
        "record Cell write guards differ"
    );
    let Instruction::Push {
        storage: false,
        expression: Expr::Constant { value },
        alignment,
    } = key_operation
    else {
        bail!("record Cell write requires a constant root slot");
    };
    let slot = value
        .parse::<u32>()
        .map_err(|_| anyhow!("invalid record Cell slot"))?;
    ensure!(
        alignment == "bytes:1" && value == &slot.to_string(),
        "record Cell slot must be a canonical byte"
    );
    validate_record_cell(plan, slot, schema)
}

fn validate_typed_record_map_write(
    plan: &Plan,
    index: usize,
    schema: &Json,
    guard: Option<&Expr>,
    key_operation: &Instruction,
    key_guard: Option<&Expr>,
) -> Result<()> {
    checked_typed_record_schema(schema)?;
    let path_operation = index
        .checked_sub(2)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("record write has no indexed map path"))?;
    let (path_operation, path_guard) = unguarded_operation(path_operation);
    ensure!(
        key_guard == guard && path_guard == guard,
        "record write guard differs from its indexed path"
    );
    ensure!(
        matches!(
            key_operation,
            Instruction::Push { storage: false, .. }
                | Instruction::PushFields { storage: false, .. }
        ),
        "record write has an invalid final map key"
    );
    let Instruction::IndexPath {
        slot,
        keys,
        push_path: true,
    } = path_operation
    else {
        bail!("record write has no indexed map path")
    };
    ensure!(
        tree_schema_at_path(plan, *slot, keys.len() + 1)?.get("composite") == Some(schema),
        "record write differs from state schema"
    );
    validate_record_map_insert_depth(plan, index, keys.len(), guard)
}

fn validate_record_map_insert_depth(
    plan: &Plan,
    index: usize,
    key_depth: usize,
    guard: Option<&Expr>,
) -> Result<()> {
    let (insert, insert_guard) = plan
        .operations
        .get(index + 1)
        .map(unguarded_operation)
        .ok_or_else(|| anyhow!("record write has no map insertion"))?;
    let expected_depth = key_depth + 2;
    ensure!(
        matches!(insert, Instruction::Insert { n } if usize::from(*n) == expected_depth)
            && insert_guard == guard,
        "record Map value insertion depth or guard differs from its indexed path"
    );
    Ok(())
}

fn validate_record_read(
    plan: &Plan,
    index: usize,
    schema: &Json,
    guard: Option<&Expr>,
) -> Result<()> {
    let path_operation = index
        .checked_sub(1)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("record read has no indexed path"))?;
    let (path_operation, path_guard) = unguarded_operation(path_operation);
    ensure!(
        path_guard == guard,
        "record read guard differs from its indexed path"
    );
    match path_operation {
        Instruction::IndexPath {
            slot,
            keys,
            push_path: false,
        } => validate_record_indexed_read(plan, *slot, keys, schema),
        Instruction::IndexRecordPath {
            slot,
            schema: key_schema,
            keys,
            ..
        } => validate_record_keyed_map_read(plan, *slot, keys, key_schema, schema),
        _ => bail!("record read has no indexed path"),
    }
}

fn validate_record_indexed_read(
    plan: &Plan,
    slot: u32,
    keys: &[crate::plan::PathPart],
    schema: &Json,
) -> Result<()> {
    if keys.is_empty() {
        checked_root_cell_record_schema(schema)?;
    } else {
        checked_typed_record_schema(schema)?;
    }
    ensure!(
        tree_schema_at_path(plan, slot, keys.len())?.get("composite") == Some(schema),
        "record read differs from state schema"
    );
    Ok(())
}

fn validate_record_keyed_map_read(
    plan: &Plan,
    slot: u32,
    keys: &[crate::plan::PathPart],
    key_schema: &Json,
    schema: &Json,
) -> Result<()> {
    ensure!(
        ordinary_record_map_schema_at_path(plan, slot, keys, false)? == Some(key_schema),
        "record Map read key differs from state schema"
    );
    ensure!(
        ordinary_record_map_parts_at_path(plan, slot, keys)?
            .as_ref()
            .and_then(|parts| parts[1].get("composite"))
            == Some(schema),
        "record Map read differs from state schema"
    );
    checked_typed_record_schema(schema)?;
    Ok(())
}

fn validate_record_list_operation(
    plan: &Plan,
    slot: u32,
    keys: &[crate::plan::PathPart],
    schema: &Json,
    expressions: &[Expr],
) -> Result<()> {
    if list_operation_scalar_type(plan, slot, keys, schema)?.is_some() {
        ensure!(
            expressions.len() == 1,
            "scalar List operation requires one expression"
        );
    } else {
        checked_list_record_schema(schema)?;
    }
    Ok(())
}
