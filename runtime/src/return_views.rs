use crate::ScalarType;
use crate::aggregates::Schema;
use crate::expression::Environment;
use crate::expression::evaluate::evaluate;
use crate::plan::{Plan, ReturnView};
use crate::primitives::field_decimal;
use crate::value::Value;
use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigUint;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};

pub(crate) fn validate_return_views_specs<'a>(
    views: &[ReturnView],
    returns: impl IntoIterator<Item = (&'a str, &'a str, &'a str)>,
) -> Result<BTreeSet<String>> {
    ensure!(views.len() <= 256, "too many composite return views");
    let mut physical = BTreeMap::new();
    let mut logical_names = BTreeSet::new();
    let mut total_fields = 0usize;
    for (index, (name, ty, visibility)) in returns.into_iter().enumerate() {
        ensure!(
            visibility == "public" && !name.is_empty() && logical_names.insert(name),
            "invalid call return declaration"
        );
        let scalar = ScalarType::parse(ty)?;
        total_fields = total_fields
            .checked_add(scalar.call_return_fields())
            .ok_or_else(|| anyhow!("too many native call return fields"))?;
        ensure!(total_fields <= 256, "too many native call return fields");
        physical.insert(name, (index, ty));
    }

    let mut grouped = BTreeSet::new();
    for view in views {
        ensure!(
            !view.name.is_empty()
                && view.name.len() <= 4096
                && logical_names.insert(view.name.as_str())
                && view.fields.len() <= 256,
            "invalid or colliding composite return view"
        );
        let schema_bytes = serde_json::to_vec(&view.schema)?;
        let schema = Schema::from_json(&schema_bytes)?;
        let leaf_types = schema.leaf_types()?;
        let byte_ranges = schema.byte_leaf_ranges()?;
        let mut reduction = 0usize;
        let mut previous_end = None;
        let mut packed_names = BTreeSet::new();
        for packed in &view.packed_bytes_fields {
            ensure!(
                packed.byte_length > 0,
                "packed byte return range is outside its schema"
            );
            ensure!(
                packed.byte_length <= leaf_types.len() && packed.leaf_offset <= leaf_types.len(),
                "packed byte return range is outside its schema"
            );
            let packed_end = packed
                .leaf_offset
                .checked_add(packed.byte_length)
                .ok_or_else(|| anyhow!("packed byte return range overflows its schema"))?;
            ensure!(
                packed_end <= leaf_types.len(),
                "packed byte return range is outside its schema"
            );
            let chunks = packed.byte_length.div_ceil(31);
            let high_width = packed.byte_length - 31 * (chunks - 1);
            let expected_widths = std::iter::once(high_width)
                .chain(std::iter::repeat_n(31, chunks - 1))
                .collect::<Vec<_>>();
            ensure!(
                packed.chunk_widths == expected_widths
                    && packed.fields.len() == expected_widths.len(),
                "packed byte return has invalid FAB chunk widths"
            );
            ensure!(
                byte_ranges.contains(&(packed.leaf_offset, packed.byte_length)),
                "packed byte return range does not select byte leaves"
            );
            ensure!(
                previous_end.is_none_or(|end| end <= packed.leaf_offset),
                "packed byte returns overlap or are out of logical order"
            );
            previous_end = Some(packed_end);
            ensure!(
                packed
                    .fields
                    .iter()
                    .all(|field| packed_names.insert(field.as_str())),
                "packed byte return field is repeated"
            );
            let position = view
                .fields
                .iter()
                .position(|field| field == &packed.fields[0])
                .ok_or_else(|| anyhow!("packed byte return references a missing field"))?;
            ensure!(
                view.fields.get(position..position + packed.fields.len())
                    == Some(packed.fields.as_slice()),
                "packed byte return chunks must be contiguous"
            );
            reduction = reduction
                .checked_add(packed.byte_length - packed.fields.len())
                .ok_or_else(|| anyhow!("packed byte return reduction overflow"))?;
        }
        ensure!(
            reduction <= schema.counts().leaves
                && schema.counts().leaves - reduction == view.fields.len(),
            "composite return field count differs from its schema"
        );
        let packed = view
            .packed_bytes_fields
            .iter()
            .map(|field| (field.leaf_offset, field))
            .collect::<BTreeMap<_, _>>();
        let mut logical_index = 0usize;
        let mut physical_index = 0usize;
        let mut physical_types = BTreeMap::new();
        while logical_index < leaf_types.len() {
            if let Some(field) = packed.get(&logical_index) {
                ensure!(
                    view.fields
                        .get(physical_index..physical_index + field.fields.len())
                        == Some(field.fields.as_slice()),
                    "packed byte return fields do not follow logical schema order"
                );
                for name in &field.fields {
                    physical_types.insert(name.as_str(), "Native");
                }
                logical_index += field.byte_length;
                physical_index += field.fields.len();
            } else {
                let field = view
                    .fields
                    .get(physical_index)
                    .ok_or_else(|| anyhow!("composite return field is missing"))?;
                let expected_type = match leaf_types[logical_index].as_str() {
                    "OpaqueBytes" | "OpaqueString" => leaf_types[logical_index].as_str(),
                    _ => "Native",
                };
                physical_types.insert(field.as_str(), expected_type);
                logical_index += 1;
                physical_index += 1;
            }
        }
        ensure!(
            physical_index == view.fields.len(),
            "composite return mapping did not consume all physical fields"
        );
        let mut nominal_paths = BTreeSet::new();
        for nominal_field in &view.nominal_uint_fields {
            ensure!(
                !nominal_field.name.is_empty(),
                "missing nominal UInt return identity"
            );
            ensure!(
                nominal_paths.insert(nominal_field.path.as_slice()),
                "duplicate nominal UInt return field path"
            );
            let schema_maximum = schema.uint_leaf_maximum(&nominal_field.path)?;
            ensure!(
                schema_maximum.to_str_radix(10) == nominal_field.maximum,
                "nominal UInt return field maximum differs from its checked schema"
            );
        }
        let mut previous_index = None;
        for field in &view.fields {
            let (index, ty) = physical
                .get(field.as_str())
                .ok_or_else(|| anyhow!("composite return references an unknown field"))?;
            ensure!(
                physical_types.get(field.as_str()).copied() == Some(*ty)
                    && grouped.insert(field.clone()),
                "composite return field type differs from its qualified schema"
            );
            ensure!(
                previous_index.is_none_or(|previous| previous < *index),
                "composite return fields are out of order"
            );
            previous_index = Some(*index);
        }
    }
    Ok(grouped)
}

pub(crate) fn validate_return_views_json(plan: &Json) -> Result<()> {
    let views = match plan.get("returnViews") {
        None => Vec::new(),
        Some(value) => serde_json::from_value::<Vec<ReturnView>>(value.clone())?,
    };
    let returns = match plan.get("returns") {
        None => &[][..],
        Some(Json::Array(values)) => values.as_slice(),
        _ => bail!("invalid call return schema"),
    };
    let returns = returns
        .iter()
        .map(|output| {
            Ok((
                output["name"]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid call return name"))?,
                output["type"]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid call return type"))?,
                output["visibility"]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid call return visibility"))?,
            ))
        })
        .collect::<Result<Vec<_>>>()?;
    validate_return_views_specs(&views, returns)?;
    Ok(())
}
pub(crate) fn reconstruct_return_views(
    views: &[ReturnView],
    return_values: &[(String, Value)],
) -> Result<Vec<(String, Json)>> {
    let values: BTreeMap<_, _> = return_values
        .iter()
        .map(|(name, value)| (name.as_str(), value))
        .collect();
    views
        .iter()
        .map(|view| {
            let schema_bytes = serde_json::to_vec(&view.schema)?;
            let schema = Schema::from_json(&schema_bytes)?;
            let leaf_types = schema.leaf_types()?;
            let byte_ranges = schema.byte_leaf_ranges()?;
            let packed = view
                .packed_bytes_fields
                .iter()
                .map(|field| (field.leaf_offset, field))
                .collect::<BTreeMap<_, _>>();
            let mut physical_index = 0usize;
            let mut logical_index = 0usize;
            let mut leaves = Vec::with_capacity(leaf_types.len());
            while logical_index < leaf_types.len() {
                if let Some(packed) = packed.get(&logical_index) {
                    ensure!(
                        byte_ranges.contains(&(packed.leaf_offset, packed.byte_length)),
                        "packed return range does not select a checked Bytes field"
                    );
                    ensure!(
                        view.fields
                            .get(physical_index..physical_index + packed.fields.len())
                            == Some(packed.fields.as_slice()),
                        "packed return fields do not follow logical schema order"
                    );
                    let mut high_first_chunks = Vec::with_capacity(packed.fields.len());
                    for (field_name, width) in packed.fields.iter().zip(&packed.chunk_widths) {
                        let value = match values.get(field_name.as_str()).copied() {
                            Some(Value::Native(value)) => {
                                BigUint::parse_bytes(field_decimal(*value).as_bytes(), 10)
                                    .ok_or_else(|| anyhow!("invalid packed Native return"))?
                            }
                            Some(_) => bail!("packed composite return field is not Native"),
                            None => bail!("packed composite return field is missing"),
                        };
                        let exclusive = BigUint::from(1u8) << (width * 8);
                        ensure!(
                            value < exclusive,
                            "packed byte return chunk exceeds its declared width"
                        );
                        let mut bytes = value.to_bytes_le();
                        ensure!(
                            bytes.len() <= *width,
                            "packed byte return chunk is too wide"
                        );
                        bytes.resize(*width, 0);
                        high_first_chunks.push(bytes);
                    }
                    for byte in high_first_chunks.into_iter().rev().flatten() {
                        leaves.push(Json::String(byte.to_string()));
                    }
                    physical_index += packed.fields.len();
                    logical_index += packed.byte_length;
                } else {
                    let field_name = view
                        .fields
                        .get(physical_index)
                        .ok_or_else(|| anyhow!("composite return field is missing"))?;
                    let leaf = match (
                        leaf_types[logical_index].as_str(),
                        values.get(field_name.as_str()).copied(),
                    ) {
                        (
                            "OpaqueBytes",
                            Some(value @ (Value::OpaqueBytes(_) | Value::BinaryKey(_))),
                        )
                        | ("OpaqueString", Some(value @ Value::OpaqueString(_))) => {
                            value.public_json()
                        }
                        ("OpaqueBytes" | "OpaqueString", Some(_)) => {
                            bail!("opaque return type differs from its qualified schema")
                        }
                        (_, Some(Value::Native(value))) => Json::String(field_decimal(*value)),
                        (_, Some(_)) => bail!("composite return field is not Native"),
                        (_, None) => bail!("composite return field is missing"),
                    };
                    leaves.push(leaf);
                    physical_index += 1;
                    logical_index += 1;
                }
            }
            ensure!(
                physical_index == view.fields.len(),
                "composite return fields were not consumed"
            );
            ensure!(
                leaves.len() == leaf_types.len(),
                "composite return expansion count mismatch"
            );
            let encoded = schema.from_typed_return_leaves_json(&leaves)?;
            Ok((view.name.clone(), serde_json::from_slice(&encoded)?))
        })
        .collect()
}
pub(crate) fn validate_return_environment(plan: &Plan, env: &Environment) -> Result<()> {
    validate_return_views_specs(
        &plan.return_views,
        plan.returns.iter().map(|output| {
            (
                output.name.as_str(),
                output.ty.as_str(),
                output.visibility.as_str(),
            )
        }),
    )?;
    let mut names = BTreeSet::new();
    let mut return_values = Vec::with_capacity(plan.returns.len());
    for output in &plan.returns {
        ensure!(
            output.visibility == "public"
                && !output.name.is_empty()
                && names.insert(output.name.as_str()),
            "invalid call return declaration"
        );
        let ty = ScalarType::parse(&output.ty)?;
        let value = evaluate(&output.expression, env)?;
        ensure!(value.scalar_type() == ty, "call return type mismatch");
        value.validate()?;
        return_values.push((output.name.clone(), value));
    }
    reconstruct_return_views(&plan.return_views, &return_values)?;
    Ok(())
}
