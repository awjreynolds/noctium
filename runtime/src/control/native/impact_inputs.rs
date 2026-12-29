use super::super::descriptor::{field, list, name, shape, text};
use super::super::types::{supported_ledger_field_type, supported_ledger_read_type};
use crate::{ScalarType, scalars};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::{Value as Json, json};
use std::collections::BTreeSet;

fn expected_point_projection_bindings(name: &str) -> Vec<(String, String)> {
    (0..2)
        .map(|index| {
            (
                format!("_noctium_jubjub_read_{name}_{index}"),
                "Native".to_owned(),
            )
        })
        .collect()
}

fn checked_impact_projections(read: &Json, expected: &[(String, String)]) -> Result<Vec<Json>> {
    let object = read
        .as_object()
        .ok_or_else(|| anyhow!("invalid Impact projected read"))?;
    ensure!(
        object.contains_key("name")
            && object.contains_key("type")
            && object.contains_key("projections")
            && !object.contains_key("components")
            && !object.contains_key("schema")
            && object
                .keys()
                .all(|key| { ["name", "type", "guard", "projections"].contains(&key.as_str()) }),
        "invalid Impact projected read"
    );
    let projections = read
        .get("projections")
        .and_then(Json::as_array)
        .ok_or_else(|| anyhow!("invalid Impact read projections"))?;
    ensure!(
        projections.len() == expected.len(),
        "Impact read projection count mismatch"
    );
    let mut result = Vec::with_capacity(expected.len());
    for (projection, (expected_name, expected_type)) in projections.iter().zip(expected) {
        shape(projection, &["name", "type"], false)?;
        ensure!(
            text(projection, "name")? == expected_name
                && text(projection, "type")? == expected_type,
            "Impact read projection order or type mismatch"
        );
        result.push(json!({
            "name": expected_name,
            "type": expected_type,
            "visibility": "public"
        }));
    }
    Ok(result)
}

pub(super) fn impact_ledger_read_inputs(read: &Json) -> Result<Vec<Json>> {
    let read_name = name(text(read, "name")?)?;
    let read_type = text(read, "type")?;
    match ScalarType::parse(read_type)? {
        scalar @ (ScalarType::Bytes32 | ScalarType::Bytes(_)) => {
            let length = scalar
                .bytes_length()
                .expect("byte scalar type has a checked length");
            ensure!(
                length <= scalars::MAX_BYTE_OPERATION_LENGTH,
                "native ledger byte read exceeds the storage limit"
            );
            let expected = crate::value::byte_projection_bindings(&read_name, length)?;
            checked_impact_projections(read, &expected)
        }
        ScalarType::JubjubPoint => {
            let expected = expected_point_projection_bindings(&read_name);
            checked_impact_projections(read, &expected)
        }
        _ => {
            ensure!(
                read.get("projections").is_none()
                    && read.get("components").is_none()
                    && read.get("schema").is_none(),
                "native scalar ledger read has unexpected projections"
            );
            let mut names = BTreeSet::new();
            let mut expected = Vec::new();
            append_impact_ledger_input(read, true, 0, &mut names, &mut expected)?;
            Ok(expected)
        }
    }
}

fn append_impact_ledger_input(
    input: &Json,
    impact_read: bool,
    source_input_count: usize,
    names: &mut BTreeSet<String>,
    expected: &mut Vec<Json>,
) -> Result<()> {
    if impact_read {
        let object = input
            .as_object()
            .ok_or_else(|| anyhow!("invalid Impact ledger read"))?;
        ensure!(
            object.contains_key("name")
                && object.contains_key("type")
                && !object.contains_key("schema")
                && object.keys().all(|key| {
                    ["name", "type", "guard", "components", "projections"].contains(&key.as_str())
                }),
            "invalid Impact ledger read"
        );
    } else {
        shape(input, &["name", "type"], false)?;
    }
    let input_name = name(text(input, "name")?)?;
    let input_type = text(input, "type")?;
    let scalar = ScalarType::parse(input_type)?;
    let permitted_type = if impact_read {
        supported_ledger_read_type(&scalar)
    } else {
        supported_ledger_field_type(&scalar)
    };
    ensure!(permitted_type, "unsupported Impact ledger input type");
    ensure!(
        names.insert(input_name.clone()),
        "duplicate Impact ledger input"
    );
    ensure!(
        source_input_count
            .checked_add(expected.len())
            .is_some_and(|count| count < 4096),
        "native relation input limit"
    );
    expected.push(json!({
        "name": input_name,
        "type": input_type,
        "visibility": "public"
    }));
    Ok(())
}

fn matches_public_input_prologue(reads: &[Json], expected: &[(String, String)]) -> bool {
    expected.len() <= reads.len()
        && expected.iter().zip(reads).all(|((name, ty), read)| {
            read.get("components").is_none()
                && read.get("projections").is_none()
                && read.get("guard").is_none()
                && read.get("schema").is_none()
                && read.get("name").and_then(Json::as_str) == Some(name)
                && read.get("type").and_then(Json::as_str) == Some(ty)
        })
}

pub(in crate::control) fn expected_ledger_inputs(impact_plan: &Json) -> Result<Vec<Json>> {
    let source_inputs = list(field(impact_plan, "circuit")?, "inputs")?;
    let reads = list(impact_plan, "reads")?;
    let mut public_source_inputs = Vec::new();
    for input in source_inputs {
        shape(input, &["name", "type", "visibility"], false)?;
        match text(input, "visibility")? {
            "public" => {
                let input_name = text(input, "name")?;
                let input_type = text(input, "type")?;
                match ScalarType::parse(input_type)? {
                    ScalarType::Bytes(0) => {}
                    ScalarType::JubjubScalar => {
                        public_source_inputs.push((
                            format!("_noctium_jubjub_scalar_{input_name}"),
                            "Native".to_owned(),
                        ));
                    }
                    ScalarType::JubjubPoint => {
                        for index in 0..2 {
                            public_source_inputs.push((
                                format!("_noctium_jubjub_point_{input_name}_{index}"),
                                "Native".to_owned(),
                            ));
                        }
                    }
                    ScalarType::Foreign(foreign_type) => {
                        for index in 0..foreign_type.native_type().encoded_len() {
                            public_source_inputs.push((
                                format!("_noctium_foreign_{input_name}_{index}"),
                                "Native".to_owned(),
                            ));
                        }
                    }
                    _ => public_source_inputs.push((input_name.to_owned(), input_type.to_owned())),
                }
            }
            "private" => {}
            _ => bail!("invalid Impact source input visibility"),
        }
    }

    ensure!(
        matches_public_input_prologue(reads, &public_source_inputs),
        "Impact plan public input prologue mismatch"
    );

    let mut expected = Vec::new();
    let mut names = BTreeSet::new();
    for read in reads.iter().skip(public_source_inputs.len()) {
        let read_type = text(read, "type")?;
        let byte_length = match ScalarType::parse(read_type) {
            Ok(ScalarType::Bytes32) => Some(32),
            Ok(ScalarType::Bytes(length)) => Some(length),
            _ => None,
        };
        if let Some(length) = byte_length {
            ensure!(
                length <= scalars::MAX_BYTE_OPERATION_LENGTH,
                "Impact byte read exceeds the storage limit"
            );
            let projection_bindings =
                crate::value::byte_projection_bindings(text(read, "name")?, length)?;
            checked_impact_projections(read, &projection_bindings)?;
            for (expected_name, expected_type) in projection_bindings {
                append_impact_ledger_input(
                    &json!({"name": expected_name, "type": expected_type}),
                    false,
                    source_inputs.len(),
                    &mut names,
                    &mut expected,
                )?;
            }
            continue;
        }
        if matches!(ScalarType::parse(read_type), Ok(ScalarType::JubjubPoint)) {
            let projection_bindings = expected_point_projection_bindings(text(read, "name")?);
            checked_impact_projections(read, &projection_bindings)?;
            for (expected_name, expected_type) in projection_bindings {
                append_impact_ledger_input(
                    &json!({"name": expected_name, "type": expected_type}),
                    false,
                    source_inputs.len(),
                    &mut names,
                    &mut expected,
                )?;
            }
            continue;
        }
        ensure!(
            read.get("projections").is_none(),
            "non-byte Impact read has byte projections"
        );
        if let Some(components) = read.get("components") {
            let components = components
                .as_array()
                .ok_or_else(|| anyhow!("invalid Impact ledger read components"))?;
            if components.is_empty() {
                append_impact_ledger_input(
                    read,
                    true,
                    source_inputs.len(),
                    &mut names,
                    &mut expected,
                )?;
                continue;
            }
            for component in components {
                shape(component, &["name", "type"], false)?;
                let name = name(text(component, "name")?)?;
                let projections = match ScalarType::parse(text(component, "type")?)? {
                    ScalarType::Bytes32 => crate::value::byte_projection_bindings(&name, 32)?,
                    ScalarType::Bytes(length) => {
                        ensure!(
                            length <= scalars::MAX_BYTE_OPERATION_LENGTH,
                            "Impact component byte read exceeds the storage limit"
                        );
                        crate::value::byte_projection_bindings(&name, length)?
                    }
                    ScalarType::JubjubPoint => expected_point_projection_bindings(&name),
                    _ => {
                        append_impact_ledger_input(
                            component,
                            false,
                            source_inputs.len(),
                            &mut names,
                            &mut expected,
                        )?;
                        continue;
                    }
                };
                for (name, ty) in projections {
                    append_impact_ledger_input(
                        &json!({"name": name, "type": ty}),
                        false,
                        source_inputs.len(),
                        &mut names,
                        &mut expected,
                    )?;
                }
            }
        } else {
            append_impact_ledger_input(read, true, source_inputs.len(), &mut names, &mut expected)?;
        }
    }
    Ok(expected)
}
