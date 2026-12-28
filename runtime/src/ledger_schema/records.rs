use crate::value::{byte_projection_bindings, record_type_name, validate_storage_scalar_type};
use crate::{ScalarType, aggregates, scalars};
use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigUint;
use serde_json::Value as Json;
use std::collections::BTreeSet;

pub(crate) struct RecordField {
    pub(crate) name: Option<String>,
    pub(crate) ty: ScalarType,
}

pub(crate) struct CheckedRecordSchema {
    pub(crate) fields: Vec<RecordField>,
    pub(crate) aggregate: Option<aggregates::Schema>,
}

impl CheckedRecordSchema {
    fn alignment_atoms(&self) -> usize {
        self.fields
            .iter()
            .map(|field| {
                if field.ty == ScalarType::JubjubPoint {
                    2
                } else {
                    1
                }
            })
            .sum()
    }

    fn field_values(&self) -> usize {
        self.fields
            .iter()
            .map(|field| scalar_payload_field_count(&field.ty))
            .sum()
    }

    pub(crate) fn push_impact_width(&self) -> usize {
        3 + self.alignment_atoms() + self.field_values()
    }

    pub(crate) fn popeq_impact_width(&self) -> usize {
        2 + self.alignment_atoms() + self.field_values()
    }
}

pub(crate) fn record_projection_bindings(
    name: &str,
    ty: &ScalarType,
) -> Result<Vec<(String, String)>> {
    if let Some(length) = ty.bytes_length() {
        ensure!(
            length <= scalars::MAX_BYTE_OPERATION_LENGTH,
            "record byte field exceeds the storage limit"
        );
        return byte_projection_bindings(name, length);
    }
    Ok(match ty {
        ScalarType::JubjubPoint => (0..2)
            .map(|index| {
                (
                    format!("_noctium_jubjub_read_{name}_{index}"),
                    "Native".into(),
                )
            })
            .collect(),
        _ => Vec::new(),
    })
}
fn valid_record_identifier(value: &str, qualified: bool) -> bool {
    let segments = if qualified {
        value.split('.').collect::<Vec<_>>()
    } else {
        vec![value]
    };
    !segments.is_empty()
        && segments.iter().all(|segment| {
            let mut chars = segment.chars();
            chars
                .next()
                .is_some_and(|first| first == '_' || first.is_ascii_alphabetic())
                && chars.all(|ch| ch == '_' || ch.is_ascii_alphanumeric())
        })
}
fn nested_list_aggregate_fields(json: &Json) -> Result<Vec<RecordField>> {
    fn scalar_type(layout: &Json) -> Result<ScalarType> {
        ensure!(
            layout.get("kind").and_then(Json::as_str) == Some("scalar"),
            "nested List record fields must be Native, Bool, or bounded UInt scalars"
        );
        let leaf = layout
            .get("leaf")
            .ok_or_else(|| anyhow!("nested List record scalar is missing its leaf"))?;
        match leaf.get("kind").and_then(Json::as_str) {
            Some("native") => Ok(ScalarType::Native),
            Some("bool") => Ok(ScalarType::Bool),
            Some("uint") => {
                let maximum = leaf
                    .get("maximum")
                    .and_then(Json::as_str)
                    .ok_or_else(|| anyhow!("nested List UInt leaf is missing its maximum"))?;
                let maximum = BigUint::parse_bytes(maximum.as_bytes(), 10)
                    .ok_or_else(|| anyhow!("nested List UInt leaf has an invalid maximum"))?;
                ScalarType::parse(&format!("UIntRange<{}>", maximum + 1u8))
            }
            _ => bail!("nested List record fields must be Native, Bool, or bounded UInt scalars"),
        }
    }

    let layout = json
        .get("layout")
        .ok_or_else(|| anyhow!("aggregate List record is missing its layout"))?;
    ensure!(
        layout.get("kind").and_then(Json::as_str) == Some("struct"),
        "nested List record must have a struct root"
    );
    let fields = layout
        .get("fields")
        .and_then(Json::as_array)
        .ok_or_else(|| anyhow!("aggregate List record fields are missing"))?;
    let mut result = Vec::new();
    let mut has_nested_record = false;

    for field in fields {
        let child = field
            .get("layout")
            .ok_or_else(|| anyhow!("aggregate List record field is missing its layout"))?;
        match child.get("kind").and_then(Json::as_str) {
            Some("scalar") => result.push(RecordField {
                name: None,
                ty: scalar_type(child)?,
            }),
            Some("struct") => {
                has_nested_record = true;
                let nested_fields = child
                    .get("fields")
                    .and_then(Json::as_array)
                    .ok_or_else(|| anyhow!("nested List record fields are missing"))?;
                ensure!(
                    !nested_fields.is_empty(),
                    "nested List record must contain at least one field"
                );
                for nested_field in nested_fields {
                    let leaf = nested_field
                        .get("layout")
                        .ok_or_else(|| anyhow!("nested List record field is missing its layout"))?;
                    result.push(RecordField {
                        name: None,
                        ty: scalar_type(leaf)?,
                    });
                }
            }
            _ => bail!("nested List records support one level of Native/Bool/UInt fields"),
        }
    }

    ensure!(
        has_nested_record && !result.is_empty(),
        "List record extension requires one nested record with Native/Bool/UInt fields"
    );
    Ok(result)
}

fn nested_root_cell_field_name(field: &Json) -> Result<&str> {
    let name = field
        .get("name")
        .and_then(Json::as_str)
        .ok_or_else(|| anyhow!("nested Cell record field is missing its name"))?;
    ensure!(
        valid_record_identifier(name, false),
        "nested Cell record field has an invalid name"
    );
    Ok(name)
}

fn nested_root_cell_field_type(
    layout: &Json,
    leaf_types: &[String],
    offset: &mut usize,
) -> Result<ScalarType> {
    match layout.get("kind").and_then(Json::as_str) {
        Some("scalar") => {
            let leaf_type = leaf_types
                .get(*offset)
                .ok_or_else(|| anyhow!("nested Cell record leaf count mismatch"))?;
            *offset += 1;
            let ty = ScalarType::parse(leaf_type)?;
            ensure!(
                matches!(
                    ty,
                    ScalarType::Native | ScalarType::Bool | ScalarType::UInt(_)
                ),
                "nested Cell records support only Native, bounded UInt, and Bool scalar leaves"
            );
            Ok(ty)
        }
        Some("bytes") => {
            let length = layout
                .get("length")
                .and_then(Json::as_u64)
                .and_then(|length| usize::try_from(length).ok())
                .ok_or_else(|| anyhow!("nested Cell record byte length is missing"))?;
            ensure!(
                length <= scalars::MAX_BYTE_OPERATION_LENGTH,
                "nested Cell record byte field exceeds the storage limit"
            );
            let end = offset
                .checked_add(length)
                .ok_or_else(|| anyhow!("nested Cell record leaf count overflow"))?;
            ensure!(
                leaf_types
                    .get(*offset..end)
                    .is_some_and(|types| { types.iter().all(|leaf_type| leaf_type == "Native") }),
                "nested Cell record byte leaves differ from its layout"
            );
            *offset = end;
            Ok(if length == 32 {
                ScalarType::Bytes32
            } else {
                ScalarType::Bytes(length)
            })
        }
        _ => bail!("nested Cell records support one level of named scalar or Bytes fields"),
    }
}

fn nested_root_cell_aggregate_fields(
    json: &Json,
    schema: &aggregates::Schema,
) -> Result<Vec<RecordField>> {
    let layout = json
        .get("layout")
        .ok_or_else(|| anyhow!("nested Cell record is missing its layout"))?;
    ensure!(
        layout.get("kind").and_then(Json::as_str) == Some("struct"),
        "nested Cell record must have a struct root"
    );
    let fields = layout
        .get("fields")
        .and_then(Json::as_array)
        .ok_or_else(|| anyhow!("nested Cell record fields are missing"))?;
    let leaf_types = schema.leaf_types()?;
    let mut leaf_offset = 0usize;
    let mut record_fields = Vec::new();
    let mut has_nested_record = false;
    let mut names = BTreeSet::new();
    for field in fields {
        let root_name = nested_root_cell_field_name(field)?;
        let child = field
            .get("layout")
            .ok_or_else(|| anyhow!("nested Cell record field is missing its layout"))?;
        match child.get("kind").and_then(Json::as_str) {
            Some("scalar" | "bytes") => {
                ensure!(
                    names.insert(root_name.to_owned()),
                    "nested Cell record has colliding physical field names"
                );
                record_fields.push(RecordField {
                    name: Some(root_name.to_owned()),
                    ty: nested_root_cell_field_type(child, &leaf_types, &mut leaf_offset)?,
                });
            }
            Some("struct") => {
                has_nested_record = true;
                let nested_fields = child
                    .get("fields")
                    .and_then(Json::as_array)
                    .filter(|fields| !fields.is_empty())
                    .ok_or_else(|| anyhow!("nested Cell record must contain fields"))?;
                for nested_field in nested_fields {
                    let nested_name = nested_root_cell_field_name(nested_field)?;
                    let leaf = nested_field
                        .get("layout")
                        .ok_or_else(|| anyhow!("nested Cell record field is missing its layout"))?;
                    let physical_name = format!("{root_name}_{nested_name}");
                    ensure!(
                        names.insert(physical_name.clone()),
                        "nested Cell record has colliding physical field names"
                    );
                    record_fields.push(RecordField {
                        name: Some(physical_name),
                        ty: nested_root_cell_field_type(leaf, &leaf_types, &mut leaf_offset)?,
                    });
                }
            }
            _ => bail!("nested Cell records support one level of named scalar or Bytes fields"),
        }
    }
    ensure!(
        has_nested_record && !record_fields.is_empty(),
        "root Cell extension requires one nested record with scalar leaves"
    );
    ensure!(
        leaf_offset == leaf_types.len(),
        "nested Cell record leaf count mismatch"
    );
    Ok(record_fields)
}

pub(super) fn checked_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Legacy)
}

pub(crate) fn checked_record_key_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Key)
}

pub(crate) fn checked_typed_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Typed)
}

pub(crate) fn checked_cell_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::Cell)
}

pub(crate) fn checked_root_cell_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::RootCell)
}

pub(crate) fn checked_cell_operation_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    if json.get("schemaVersion").is_some() {
        return checked_root_cell_record_schema(json);
    }
    checked_cell_record_schema(json)
}

#[derive(Clone, Copy)]
enum RecordScope {
    Key,
    Legacy,
    Typed,
    List,
    Cell,
    RootCell,
}

pub(crate) fn checked_list_record_schema(json: &Json) -> Result<CheckedRecordSchema> {
    checked_record_schema_fields(json, RecordScope::List)
}

fn checked_record_schema_fields(json: &Json, scope: RecordScope) -> Result<CheckedRecordSchema> {
    if json.get("schemaVersion").is_some() {
        checked_aggregate_record_schema(json, scope)
    } else {
        checked_mixed_record_schema(json, scope)
    }
}

fn checked_aggregate_record_schema(json: &Json, scope: RecordScope) -> Result<CheckedRecordSchema> {
    let schema = aggregates::Schema::from_json(&serde_json::to_vec(json)?)?;
    ensure!(
        schema.counts().leaves > 0,
        "record requires nonempty scalar leaves"
    );
    let fields: Vec<RecordField> = if schema.native_field_only() {
        (0..schema.counts().leaves)
            .map(|_| RecordField {
                name: None,
                ty: ScalarType::Native,
            })
            .collect()
    } else {
        match scope {
            RecordScope::List => {
                let fields = nested_list_aggregate_fields(json)?;
                let leaf_types = schema.leaf_types()?;
                ensure!(
                    fields.len() == leaf_types.len(),
                    "nested List record leaf count mismatch"
                );
                for (field, leaf_type) in fields.iter().zip(leaf_types) {
                    ensure!(
                        record_type_name(&field.ty)?.as_ref() == leaf_type,
                        "nested List record leaf types differ from its layout"
                    );
                }
                fields
            }
            RecordScope::RootCell => nested_root_cell_aggregate_fields(json, &schema)?,
            _ => {
                bail!("record requires Native leaves or a nested Native/Bool/UInt List record")
            }
        }
    };
    Ok(CheckedRecordSchema {
        fields,
        aggregate: Some(schema),
    })
}

fn checked_mixed_record_schema(json: &Json, scope: RecordScope) -> Result<CheckedRecordSchema> {
    let object = json
        .as_object()
        .ok_or_else(|| anyhow!("invalid mixed record schema"))?;
    ensure!(
        object.len() == 2 && object.contains_key("id") && object.contains_key("fields"),
        "invalid mixed record schema"
    );
    let id = object
        .get("id")
        .and_then(Json::as_str)
        .ok_or_else(|| anyhow!("invalid mixed record identity"))?;
    ensure!(
        valid_record_identifier(id, true),
        "invalid mixed record identity"
    );
    let fields = object
        .get("fields")
        .and_then(Json::as_array)
        .filter(|fields| !fields.is_empty() && fields.len() <= aggregates::MAX_LEAVES)
        .ok_or_else(|| anyhow!("invalid mixed record fields"))?;
    let mut names = BTreeSet::new();
    let checked = fields
        .iter()
        .map(|field| checked_mixed_record_field(field, scope, &mut names))
        .collect::<Result<Vec<_>>>()?;
    Ok(CheckedRecordSchema {
        fields: checked,
        aggregate: None,
    })
}

fn checked_mixed_record_field(
    field: &Json,
    scope: RecordScope,
    names: &mut BTreeSet<String>,
) -> Result<RecordField> {
    let field = field
        .as_object()
        .ok_or_else(|| anyhow!("invalid mixed record field"))?;
    ensure!(
        field.len() == 2 && field.contains_key("name") && field.contains_key("type"),
        "invalid mixed record field"
    );
    let name = field
        .get("name")
        .and_then(Json::as_str)
        .ok_or_else(|| anyhow!("invalid mixed record field name"))?;
    ensure!(
        valid_record_identifier(name, false) && names.insert(name.to_owned()),
        "invalid or duplicate mixed record field name"
    );
    let ty_name = field
        .get("type")
        .and_then(Json::as_str)
        .ok_or_else(|| anyhow!("invalid mixed record field type"))?;
    let ty = ScalarType::parse(ty_name)?;
    if matches!(
        scope,
        RecordScope::Key | RecordScope::Typed | RecordScope::Cell
    ) {
        validate_storage_scalar_type(&ty)?;
    }
    let admitted = match &ty {
        ScalarType::Native | ScalarType::Bytes32 | ScalarType::JubjubPoint => true,
        ScalarType::JubjubScalar | ScalarType::OpaqueString | ScalarType::OpaqueBytes => {
            matches!(scope, RecordScope::Key)
        }
        ScalarType::Bool | ScalarType::UInt(_) => !matches!(scope, RecordScope::Legacy),
        ScalarType::Bytes(_) => matches!(
            scope,
            RecordScope::Key | RecordScope::Typed | RecordScope::Cell | RecordScope::RootCell
        ),
        _ => false,
    };
    ensure!(
        admitted && record_type_name(&ty)?.as_ref() == ty_name,
        "unsupported or noncanonical mixed record field type"
    );
    Ok(RecordField {
        name: Some(name.to_owned()),
        ty,
    })
}

pub(super) fn is_record_schema(schema: &Json) -> bool {
    schema.get("schemaVersion").is_some()
        || schema
            .as_object()
            .is_some_and(|object| object.contains_key("id") && object.contains_key("fields"))
}

pub(crate) fn ordinary_record_key_schema(key: &Json) -> Option<&Json> {
    let descriptor = key.as_object().filter(|object| object.len() == 1)?;
    descriptor.get("composite")
}
pub(crate) fn scalar_payload_field_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::Bytes32 => 2,
        ScalarType::Bytes(length) => length.div_ceil(31),
        ScalarType::JubjubPoint => 2,
        ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => 1,
    }
}
