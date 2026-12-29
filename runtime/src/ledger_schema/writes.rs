use crate::ScalarType;
use crate::expression::Expr;
use crate::ledger_schema::paths::{
    MAX_OPAQUE_STRING_MAP_DEPTH, map_path_key_types, validate_scalar_storage_type,
};
use crate::plan::{Instruction, Plan, unguarded_operation};
use crate::value::encoding::stored_alignment;
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;

pub(crate) fn skipped_index_path(
    plan: &Plan,
    read_index: usize,
    guard: &Expr,
) -> Option<(u32, usize)> {
    let Instruction::Guarded {
        guard: index_guard,
        operation,
    } = plan.operations.get(read_index.checked_sub(1)?)?
    else {
        return None;
    };
    if index_guard != guard {
        return None;
    }
    match operation.as_ref() {
        Instruction::Index { slot, key, .. } => Some((*slot, usize::from(key.is_some()))),
        Instruction::IndexPath { slot, keys, .. } => Some((*slot, keys.len())),
        _ => None,
    }
}

/// The field that a pushed key selects for a write to the root. Such a write pushes its
/// slot, then a value or an empty collection, and inserts one level.
pub(crate) fn root_write_slot(plan: &Plan, operation_index: usize) -> Option<u32> {
    let operation = |offset: usize| {
        plan.operations
            .get(operation_index + offset)
            .map(|operation| unguarded_operation(operation).0)
    };
    let Some(Instruction::Push {
        storage: false,
        expression: Expr::Constant { value },
        alignment,
    }) = operation(0)
    else {
        return None;
    };
    let inserted = match operation(2) {
        Some(Instruction::New) => operation(3),
        other => other,
    };
    if alignment != "bytes:1" || !matches!(inserted, Some(Instruction::Insert { n: 1 })) {
        return None;
    }
    value.parse().ok()
}

/// Whether an insertion of one level ends a write that names its field: a root write, or a
/// change of a root Counter, which opens the path of its field.
pub(crate) fn inserts_named_field(plan: &Plan, insert_index: usize) -> bool {
    let start = |distance: usize| insert_index.checked_sub(distance);
    let writes = [2, 3]
        .into_iter()
        .filter_map(start)
        .any(|index| root_write_slot(plan, index).is_some());
    let counter =
        start(2).is_some_and(
            |index| match unguarded_operation(&plan.operations[index]).0 {
                Instruction::Index {
                    push_path: true,
                    key: None,
                    ..
                } => true,
                Instruction::IndexPath {
                    push_path: true,
                    keys,
                    ..
                } => keys.is_empty(),
                _ => false,
            },
        );
    writes || counter
}

fn direct_root_storage_slot(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
) -> Result<Option<u32>> {
    let Some(insert_operation) = operation_index
        .checked_add(1)
        .and_then(|index| plan.operations.get(index))
    else {
        return Ok(None);
    };
    let (insert_operation, insert_guard) = unguarded_operation(insert_operation);
    if !matches!(insert_operation, Instruction::Insert { n: 1 }) {
        return Ok(None);
    }
    ensure!(
        insert_guard == guard,
        "Cell insertion guard differs from its write"
    );
    let Some(index_operation) = operation_index
        .checked_sub(1)
        .and_then(|index| plan.operations.get(index))
    else {
        return Ok(None);
    };
    let (index_operation, index_guard) = unguarded_operation(index_operation);
    let Instruction::Push {
        storage: false,
        expression: Expr::Constant { value },
        alignment,
    } = index_operation
    else {
        return Ok(None);
    };
    if alignment != "bytes:1" {
        return Ok(None);
    }
    ensure!(
        index_guard == guard,
        "Cell index guard differs from its write"
    );
    let slot = value
        .parse::<u32>()
        .map_err(|_| anyhow!("root Cell index is not a canonical slot"))?;
    Ok(Some(slot))
}

/// The declared type of the root Cell that this operation writes, if it writes one.
pub(crate) fn root_cell_type(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
) -> Result<Option<ScalarType>> {
    let Some(slot) = direct_root_storage_slot(plan, operation_index, guard)? else {
        return Ok(None);
    };
    let declaration = plan
        .state
        .get(slot as usize)
        .ok_or_else(|| anyhow!("state slot out of range"))?;
    let name = declaration.kind.get("cell").and_then(Json::as_str);
    name.map(ScalarType::parse).transpose()
}

/// Refuse a write whose stored form differs from the declared type of its root Cell.
pub(crate) fn validate_root_cell_write(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
    alignment: &str,
) -> Result<()> {
    if let Some(ty) = root_cell_type(plan, operation_index, guard)? {
        ensure!(
            alignment == stored_alignment(&ty)
                || ty == ScalarType::OpaqueBytes && alignment == "field",
            "Cell write alignment differs from the declared type"
        );
    }
    Ok(())
}

pub(crate) fn opaque_compressed_storage_path(
    plan: &Plan,
    operation_index: usize,
    guard: Option<&Expr>,
    ty: &ScalarType,
) -> Result<(u32, usize)> {
    let insert_operation = operation_index
        .checked_add(1)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("opaque write has no adjacent insertion"))?;
    let (insert_operation, insert_guard) = unguarded_operation(insert_operation);
    ensure!(
        insert_guard == guard,
        "opaque insertion guard differs from its write"
    );
    if matches!(insert_operation, Instruction::Insert { n: 1 }) {
        let slot = direct_root_storage_slot(plan, operation_index, guard)?
            .ok_or_else(|| anyhow!("opaque Cell write requires a constant root Cell slot"))?;
        ensure!(
            plan.state
                .get(slot as usize)
                .and_then(|state| state.kind.get("cell"))
                .and_then(Json::as_str)
                .is_some(),
            "opaque Cell write does not select a root Cell"
        );
        validate_scalar_storage_type(plan, slot, 0, ty)?;
        return Ok((slot, 0));
    }

    let key_operation = operation_index
        .checked_sub(1)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("opaque write has no indexed key push"))?;
    let (key_operation, key_guard) = unguarded_operation(key_operation);
    ensure!(
        key_guard == guard,
        "opaque key push guard differs from its write"
    );
    let Instruction::Push {
        storage: false,
        expression: _,
        alignment: key_alignment,
    } = key_operation
    else {
        bail!("opaque write requires an adjacent non-storage key push")
    };
    ensure!(
        key_alignment == "bytes32",
        "opaque map key push must use Bytes32 alignment"
    );

    let path_operation = operation_index
        .checked_sub(2)
        .and_then(|index| plan.operations.get(index))
        .ok_or_else(|| anyhow!("opaque write has no adjacent indexed path"))?;
    let (path_operation, path_guard) = unguarded_operation(path_operation);
    ensure!(
        path_guard == guard,
        "opaque indexed path guard differs from its write"
    );
    let Instruction::IndexPath {
        slot,
        push_path: true,
        keys,
    } = path_operation
    else {
        bail!("opaque write requires an adjacent indexed storage path")
    };
    let depth = keys.len() + 1;
    let max_depth = if *ty == ScalarType::OpaqueString {
        MAX_OPAQUE_STRING_MAP_DEPTH
    } else {
        2
    };
    ensure!(
        depth <= max_depth
            && map_path_key_types(plan, *slot, depth)?
                .iter()
                .all(|key| *key == ScalarType::Bytes32),
        "opaque storage requires a Bytes32-keyed Map path with depth at most {max_depth}"
    );
    ensure!(
        matches!(insert_operation, Instruction::Insert { n } if usize::from(*n) == depth + 1),
        "opaque Map value push must be followed by an insertion at its indexed depth"
    );
    validate_scalar_storage_type(plan, *slot, depth, ty)?;
    Ok((*slot, depth))
}
