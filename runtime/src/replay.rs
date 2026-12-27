use super::*;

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
        if let Some(ty) = schema.get("cell") {
            validate_storage_scalar_type(&ScalarType::parse(ty.as_str().context("cell type")?)?)?;
            slots.push(StateValue::Cell(Sp::new(scalar(ty, data)?)));
        } else if let Some(root) = schema.get("tree") {
            validate_tree_schema(root, 0, true)?;
            slots.push(tree(root, data, 0)?);
        } else {
            ensure!(schema.get("map").is_some(), "unsupported replay state");
            slots.push(tree(schema, data, 0)?);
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
    fn decode(value: &AlignedValue, ty: &Json) -> Result<Json> {
        let name = ty.as_str().context("expected scalar ledger field")?;
        let alignment = stored_alignment(&ScalarType::parse(name)?);
        Ok(decode_state_cell(value, name, &alignment)?.public_json())
    }

    let slots = root_layout::split_root(data.get_ref(), plan.state.len())?;
    let mut fields = BTreeMap::new();
    for (field, slot) in plan.state.iter().zip(slots) {
        let value = match &slot {
            StateValue::Cell(value) => decode(value, &field.kind["cell"])?,
            StateValue::Map(map) => {
                let [key_type, value_type] = rows(&field.kind["map"])?.as_slice() else {
                    bail!("expected scalar map")
                };
                let mut entries = Vec::new();
                for entry in map.iter() {
                    let (key, child) = &*entry;
                    let StateValue::Cell(value) = &**child else {
                        bail!("expected scalar map value")
                    };
                    let name = key_type.as_str().context("expected scalar map key")?;
                    let key =
                        decode_map_key(key, name, &stored_alignment(&ScalarType::parse(name)?))?;
                    entries.push(Json::Array(vec![
                        key.public_json(),
                        decode(value, value_type)?,
                    ]));
                }
                entries.sort_by_cached_key(|pair| pair[0].to_string());
                Json::Array(entries)
            }
            _ => bail!("expected scalar cell or map"),
        };
        ensure!(
            fields.insert(field.name.clone(), value).is_none(),
            "duplicate ledger field"
        );
    }
    Ok(fields)
}
