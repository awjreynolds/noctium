use crate::ledger_schema::paths::numbered_key;
use crate::ledger_schema::record_values::decode_record_value;
use crate::ledger_schema::records::checked_list_record_schema;
use crate::ledger_schema::trees::validate_tree_scalar_type;
use crate::plan::Plan;
use crate::primitives::Db;
use crate::root_layout::root_field;
use crate::value::Value;
use crate::value::encoding::{decode_state_cell, stored_alignment};
use anyhow::{Context, Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use onchain_runtime::context::QueryContext;
use onchain_runtime::state::StateValue;
use serde_json::Value as Json;
use storage::arena::Sp;

pub(crate) fn read_state_value(
    plan: &Plan,
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
) -> Result<StateValue<Db>> {
    let mut cell =
        Sp::new(root_field(context.state.get_ref(), plan.state.len(), slot as usize)?.clone());
    for (depth, key) in keys.iter().enumerate() {
        cell = match &*cell {
            StateValue::Map(map) => map.get(key).ok_or_else(|| {
                anyhow!(crate::preparation_refusal::PreparationRefusal::MissingKey)
            })?,
            StateValue::Array(parts)
                if depth == 0 && parts.len() == 2 && numbered_key(plan, slot)?.is_some() =>
            {
                let index = if key == &AlignedValue::from(0u8) {
                    0
                } else {
                    ensure!(
                        key == &AlignedValue::from(1u8),
                        "invalid NumberedSet component"
                    );
                    1
                };
                Sp::new(
                    parts
                        .get(index)
                        .context("missing NumberedSet component")?
                        .clone(),
                )
            }
            _ => bail!("state path does not address a map"),
        };
    }
    Ok((*cell).clone())
}

pub(crate) fn read_state_aligned(
    plan: &Plan,
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
) -> Result<AlignedValue> {
    let StateValue::Cell(ref value) = read_state_value(plan, context, slot, keys)? else {
        bail!("expected state cell")
    };
    Ok((**value).clone())
}

pub(crate) fn read_state_cell(
    plan: &Plan,
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
    ty: &str,
    alignment: &str,
) -> Result<Value> {
    let stored = read_state_aligned(plan, context, slot, keys)?;
    decode_state_cell(&stored, ty, alignment)
}
pub(crate) fn native_list_value(
    plan: &Plan,
    context: &QueryContext<Db>,
    slot: u32,
    keys: &[AlignedValue],
    schema: &Json,
) -> Result<(u64, Option<AlignedValue>)> {
    let StateValue::Array(ref node) = read_state_value(plan, context, slot, keys)? else {
        bail!("expected native List array")
    };
    ensure!(node.len() == 3, "invalid native List node width");
    let StateValue::Cell(length) = node.get(2).unwrap() else {
        bail!("invalid List length cell")
    };
    let Value::UInt { number, .. } =
        decode_state_cell(length, "UIntRange<18446744073709551616>", "u64")?
    else {
        unreachable!()
    };
    let length = u64::try_from(number).map_err(|_| anyhow!("invalid List length"))?;
    if length == 0 {
        ensure!(
            matches!(node.get(0), Some(StateValue::Null))
                && matches!(node.get(1), Some(StateValue::Null)),
            "invalid empty List sentinel"
        );
        return Ok((0, None));
    }
    ensure!(
        matches!(node.get(1), Some(StateValue::Array(_))),
        "invalid List tail"
    );
    let StateValue::Cell(head) = node.get(0).unwrap() else {
        bail!("invalid List head cell")
    };
    if let Some(ty_name) = schema.get("scalar").and_then(Json::as_str) {
        let ty = validate_tree_scalar_type(ty_name)?;
        decode_state_cell(head, ty_name, &stored_alignment(&ty))?;
    } else {
        let checked = checked_list_record_schema(
            schema
                .get("composite")
                .ok_or_else(|| anyhow!("List state requires a scalar or record element"))?,
        )?;
        decode_record_value(&checked, head)?;
    }
    Ok((length, Some((**head).clone())))
}
