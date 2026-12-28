use crate::ScalarType;
use crate::ledger_schema::key_codec::{
    codec_marker_cell, stored_opaque_bytes, validate_opaque_bytes_codec,
};
use crate::ledger_schema::paths::ledger_key_type;
use crate::ledger_schema::record_values::{aligned_record_value, record_values_from_json};
use crate::ledger_schema::records::checked_root_cell_record_schema;
use crate::ledger_schema::trees::{checked_merkle_tree_schema, validate_tree_schema};
use crate::native_state::{empty_native_list, merkle_tree_default_state};
use crate::plan::Plan;
use crate::primitives::Db;
use crate::root_layout::{MAX_FIELDS, SEGMENT, join_root};
use crate::value::encoding;
use crate::value::encoding::{aligned, aligned_storage_cell};
use crate::value::{input_value, validate_storage_scalar_type};
use anyhow::{Result, anyhow, bail, ensure};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::Value as Json;
use std::collections::BTreeMap;
use storage::arena::Sp;

fn validate_initial_state(plan: &Plan, config: &BTreeMap<String, Json>) -> Result<()> {
    validate_opaque_bytes_codec(plan)?;
    ensure!(
        plan.state.len() <= MAX_FIELDS,
        "contract state has too many fields"
    );
    ensure!(
        !stored_opaque_bytes(&plan.state) || plan.state.len() < SEGMENT,
        "opaque byte state exceeds native root limit"
    );
    ensure!(
        config.len() == plan.state.len(),
        "initial state schema mismatch"
    );
    Ok(())
}
pub fn create_state(plan: &Plan, config: &BTreeMap<String, Json>) -> Result<ChargedState<Db>> {
    validate_initial_state(plan, config)?;
    let mut values = Vec::new();
    for d in &plan.state {
        let value = config
            .get(&d.name)
            .ok_or_else(|| anyhow!("missing initial state cell"))?;
        if d.kind.get("merkleTree").is_some() {
            let (depth, historic) = checked_merkle_tree_schema(&d.kind)?;
            ensure!(
                value.as_array().is_some_and(Vec::is_empty),
                "initial MerkleTree must be explicitly empty"
            );
            values.push(merkle_tree_default_state(depth, historic, false));
        } else if d.kind.get("opaqueString") == Some(&Json::Bool(true)) {
            values.push(StateValue::Cell(Sp::new(encoding::opaque_string(value)?)));
        } else if let Some(ty) = d.kind.get("cell").and_then(Json::as_str) {
            validate_storage_scalar_type(&ScalarType::parse(ty)?)?;
            let value = input_value(ty, value)?;
            values.push(StateValue::Cell(Sp::new(aligned_storage_cell(&value)?)));
        } else if let Some(types) = d.kind.get("map").and_then(Json::as_array) {
            ensure!(
                types.len() == 2
                    && types
                        .iter()
                        .all(|t| t.as_str().is_some_and(|t| ScalarType::parse(t).is_ok())),
                "unsupported map schema"
            );
            ledger_key_type(&types[0])?;
            let value_type = types[1]
                .as_str()
                .ok_or_else(|| anyhow!("invalid map value schema"))?;
            validate_storage_scalar_type(&ScalarType::parse(value_type)?)?;
            ensure!(
                value.as_array().is_some_and(|a| a.is_empty()),
                "initial map must be explicitly empty"
            );
            values.push(StateValue::Map(Default::default()));
        } else if let Some(schema) = d.kind.get("tree") {
            validate_tree_schema(schema, 0, true)?;
            if schema.get("numberedSet").is_some() {
                ensure!(
                    value.as_array().is_some_and(Vec::is_empty),
                    "initial NumberedSet must be empty"
                );
                values.push(StateValue::Array(
                    vec![
                        StateValue::Cell(Sp::new(0u64.into())),
                        StateValue::Map(Default::default()),
                    ]
                    .into(),
                ));
            } else if schema.get("list").is_some() {
                ensure!(
                    value.as_array().is_some_and(Vec::is_empty),
                    "initial list must be empty"
                );
                values.push(empty_native_list());
            } else if schema.get("counter") == Some(&Json::Bool(true)) {
                values.push(StateValue::Cell(Sp::new(aligned(
                    &input_value("UIntRange<18446744073709551616>", value)?,
                    "u64",
                )?)));
            } else if let Some(ty) = schema.get("scalar").and_then(Json::as_str) {
                values.push(StateValue::Cell(Sp::new(aligned_storage_cell(
                    &input_value(ty, value)?,
                )?)));
            } else if let Some(schema) = schema.get("composite") {
                let schema = checked_root_cell_record_schema(schema)?;
                let fields = record_values_from_json(&schema, value)?;
                values.push(StateValue::Cell(Sp::new(aligned_record_value(
                    &schema, &fields,
                )?)));
            } else {
                ensure!(
                    value.as_array().is_some_and(|items| items.is_empty()),
                    "initial map tree must be explicitly empty"
                );
                values.push(StateValue::Map(Default::default()));
            }
        } else {
            bail!("unsupported state kind");
        }
    }
    if stored_opaque_bytes(&plan.state) {
        values.push(codec_marker_cell(plan.opaque_bytes_codec.as_deref()));
    }
    let state = ChargedState::new(join_root(values));
    Ok(state)
}
