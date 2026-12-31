use crate::ledger_cell::in_field;
use crate::ledger_schema::key_codec::{stored_opaque_bytes, validate_opaque_bytes_codec};
use crate::ledger_schema::paths::{ledger_key_type, validate_ledger_key_value};
use crate::ledger_schema::record_values::{aligned_record_value, validate_record_values};
use crate::ledger_schema::records::{
    CheckedRecordSchema, checked_cell_record_schema, checked_list_record_schema,
    checked_root_cell_record_schema, checked_typed_record_schema,
};
use crate::ledger_schema::trees::validate_tree_schema;
use crate::native_state::empty_native_list;
use crate::root_layout::{MAX_FIELDS, join_root};
use crate::value::encoding::{aligned, aligned_storage_cell, stored_alignment};
use crate::value::{input_value, record_type_name, validate_storage_scalar_type};
use crate::{Db, Plan, ScalarType, constructor};
#[cfg(feature = "localnet")]
use crate::{
    root_layout,
    value::encoding::{decode_map_key, decode_state_cell},
};
use anyhow::{Context, Result, bail, ensure};
use base_crypto::fab::AlignedValue;
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::Value as Json;
use std::collections::BTreeMap;
use storage::arena::Sp;

fn rows(value: &Json) -> Result<&Vec<Json>> {
    value.as_array().context("expected replay array")
}

fn record(schema: CheckedRecordSchema, data: &Json) -> Result<AlignedValue> {
    let values = rows(data)?;
    ensure!(values.len() == schema.fields.len(), "replay record width");
    let fields = schema
        .fields
        .iter()
        .zip(values)
        .map(|(field, value)| input_value(record_type_name(&field.ty)?.as_ref(), value))
        .collect::<Result<Vec<_>>>()?;
    validate_record_values(&schema, &fields)?;
    aligned_record_value(&schema, &fields)
}

fn scalar(ty: &Json, data: &Json) -> Result<AlignedValue> {
    aligned_storage_cell(&input_value(
        ty.as_str().context("replay scalar type")?,
        data,
    )?)
}

#[cfg(feature = "localnet")]
fn scalar_json(value: &AlignedValue, ty: &str) -> Result<Json> {
    let parsed = ScalarType::parse(ty)?;
    Ok(decode_state_cell(value, ty, &stored_alignment(&parsed))?.public_json())
}

#[cfg(feature = "localnet")]
fn tree_json(schema: &Json, state: &StateValue<Db>, depth: usize) -> Result<Json> {
    ensure!(depth <= 16, "replay tree depth");
    if let Some(ty) = schema
        .as_str()
        .or_else(|| schema.get("scalar").and_then(Json::as_str))
    {
        let StateValue::Cell(value) = state else {
            bail!("expected replay scalar cell")
        };
        return scalar_json(value, ty);
    }
    if schema.get("counter") == Some(&Json::Bool(true)) {
        let StateValue::Cell(value) = state else {
            bail!("expected replay counter cell")
        };
        return scalar_json(value, "UIntRange<18446744073709551616>");
    }
    let (key_schema, child_schema) = if let Some(key) = schema.get("set") {
        (key, None)
    } else {
        let [key, value] = rows(&schema["map"])?.as_slice() else {
            bail!("unsupported replay tree")
        };
        (key, Some(value))
    };
    let StateValue::Map(map) = state else {
        bail!("expected replay Map")
    };
    let key_name = key_schema.as_str().context("expected scalar replay key")?;
    let key_type = ledger_key_type(key_schema)?;
    let mut entries = Vec::new();
    for entry in map.iter() {
        let (key, value) = &*entry;
        let key = decode_map_key(key, key_name, &stored_alignment(&key_type))?.public_json();
        let value = match child_schema {
            Some(child) => {
                if child.as_str().is_none() && child.get("scalar").is_none() {
                    bail!("unsupported replay map value")
                }
                tree_json(child, value, depth + 1)?
            }
            None => {
                ensure!(
                    matches!(&**value, StateValue::Null),
                    "invalid replay Set payload"
                );
                Json::Null
            }
        };
        entries.push(Json::Array(vec![key, value]));
    }
    entries.sort_by_cached_key(|pair| pair[0].to_string());
    Ok(Json::Array(entries))
}

fn tree(schema: &Json, data: &Json, depth: usize) -> Result<StateValue<Db>> {
    ensure!(depth <= 16, "replay tree depth");
    if schema.is_string() || schema.get("scalar").is_some() {
        return Ok(StateValue::Cell(Sp::new(scalar(
            schema.get("scalar").unwrap_or(schema),
            data,
        )?)));
    }
    if schema["counter"] == true {
        return Ok(StateValue::Cell(Sp::new(aligned(
            &input_value("UIntRange<18446744073709551616>", data)?,
            "u64",
        )?)));
    }
    if let Some(layout) = schema.get("composite") {
        let checked = match depth {
            0 => checked_root_cell_record_schema(layout)?,
            1 => checked_cell_record_schema(layout)?,
            _ => checked_typed_record_schema(layout)?,
        };
        return Ok(StateValue::Cell(Sp::new(record(checked, data)?)));
    }
    if let Some(element) = schema.get("list") {
        let mut list = [empty_native_list()];
        for entry in rows(data)?.iter().rev() {
            let head = if let Some(layout) = element.get("composite") {
                record(checked_list_record_schema(layout)?, entry)?
            } else {
                let [value] = rows(entry)?.as_slice() else {
                    bail!("replay list width")
                };
                scalar(&element["scalar"], value)?
            };
            constructor::push_list_head(&mut list, 0, head)?;
        }
        return Ok(list[0].clone());
    }
    let (key, child) = if let Some(key) = schema.get("set") {
        (key, None)
    } else {
        let [key, value] = rows(&schema["map"])?.as_slice() else {
            bail!("replay Map schema")
        };
        (key, Some(value))
    };
    let ty = ledger_key_type(key)?;
    let mut map = storage::storage::HashMap::new();
    for entry in rows(data)? {
        let [raw, value] = rows(entry)?.as_slice() else {
            bail!("replay Map entry")
        };
        let input = input_value(key.as_str().context("replay key type")?, raw)?;
        validate_ledger_key_value(&ty, &input)?;
        let key = aligned(&input, stored_alignment(&ty).as_ref())?;
        ensure!(map.get(&key).is_none(), "duplicate replay key");
        let payload = match child {
            Some(schema) => tree(schema, value, depth + 1)?,
            None => {
                ensure!(value.is_null(), "replay Set payload");
                StateValue::Null
            }
        };
        map = map.insert(key, payload);
    }
    Ok(StateValue::Map(map))
}

pub fn replay_state(plan: &Plan, fields: &BTreeMap<String, Json>) -> Result<ChargedState<Db>> {
    validate_opaque_bytes_codec(plan)?;
    ensure!(
        fields.len() == plan.state.len() && fields.len() <= MAX_FIELDS,
        "replay state width"
    );
    let mut slots = Vec::new();
    for decl in &plan.state {
        let data = fields.get(&decl.name).context("missing replay field")?;
        let schema = &decl.kind;
        if schema == &serde_json::json!({"opaqueString": true}) {
            slots.push(StateValue::Cell(Sp::new(in_field(
                &decl.name,
                scalar(&serde_json::json!("OpaqueString"), data),
            )?)));
        } else if let Some(ty) = schema.get("cell") {
            validate_storage_scalar_type(&ScalarType::parse(ty.as_str().context("cell type")?)?)?;
            slots.push(StateValue::Cell(Sp::new(in_field(
                &decl.name,
                scalar(ty, data),
            )?)));
        } else if let Some(root) = schema.get("tree") {
            validate_tree_schema(root, 0, true)?;
            slots.push(in_field(&decl.name, tree(root, data, 0))?);
        } else {
            ensure!(schema.get("map").is_some(), "unsupported replay state");
            slots.push(in_field(&decl.name, tree(schema, data, 0))?);
        }
    }
    ensure!(
        !stored_opaque_bytes(&plan.state),
        "unsupported replay: opaque bytes"
    );
    Ok(ChargedState::new(join_root(slots)))
}

#[cfg(feature = "localnet")]
pub fn ledger_fields(plan: &Plan, data: &ChargedState<Db>) -> Result<BTreeMap<String, Json>> {
    let slots = root_layout::split_root(data.get_ref(), plan.state.len())?;
    let mut fields = BTreeMap::new();
    for (field, slot) in plan.state.iter().zip(slots) {
        let value = if field.kind.get("cell").is_some()
            || field.kind == serde_json::json!({"opaqueString": true})
        {
            let StateValue::Cell(value) = &slot else {
                bail!("expected replay cell")
            };
            scalar_json(value, constructor::cell_type(field)?)?
        } else if let Some(schema) = field.kind.get("tree") {
            tree_json(schema, &slot, 0)?
        } else if field.kind.get("map").is_some() {
            tree_json(&field.kind, &slot, 0)?
        } else {
            bail!("unsupported replay state")
        };
        ensure!(
            fields.insert(field.name.clone(), value).is_none(),
            "duplicate ledger field"
        );
    }
    Ok(fields)
}

#[cfg(all(test, feature = "localnet"))]
mod tests {
    use super::*;
    use serde_json::json;

    fn bytes(value: u8) -> Json {
        json!({"kind":"bytes", "values":Vec::from([value; 32])})
    }

    #[test]
    fn finalized_fields_roundtrip_scalar_maps_sets_and_counters() -> Result<()> {
        let plan: Plan = serde_json::from_value(json!({
            "schemaVersion": 2,
            "entrypoint": "inspect",
            "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
            "state": [
                {"name":"title", "kind":{"opaqueString":true}, "sealed":true},
                {"name":"note", "kind":{"cell":"OpaqueString"}},
                {"name":"notes", "kind":{"tree":{"map":["Bytes<32>", {"scalar":"OpaqueString"}]}}},
                {"name":"amounts", "kind":{"map":["OpaqueString", "UIntRange<256>"]}},
                {"name":"balance", "kind":{"map":["Bytes<32>", "UIntRange<18446744073709551616>"]}},
                {"name":"members", "kind":{"tree":{"set":"Bytes<32>"}}},
                {"name":"supply", "kind":{"tree":{"counter":true}}}
            ],
            "operations": [],
            "reads": []
        }))?;
        let text = json!({"kind":"opaqueString", "value":"é\0😀"});
        let fields = BTreeMap::from([
            ("title".into(), text.clone()),
            ("note".into(), text.clone()),
            ("notes".into(), json!([[bytes(1), text]])),
            ("amounts".into(), json!([[text, "7"]])),
            ("balance".into(), json!([[bytes(1), "5"], [bytes(2), "12"]])),
            (
                "members".into(),
                json!([[bytes(1), null], [bytes(3), null]]),
            ),
            ("supply".into(), json!("17")),
        ]);
        let state = replay_state(&plan, &fields)?;
        let observed = ledger_fields(&plan, &state)?;
        assert_eq!(observed, fields);
        assert_eq!(replay_state(&plan, &observed)?.get_ref(), state.get_ref());
        Ok(())
    }
}
