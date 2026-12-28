//! Bounded native ABI for collection pages and paths in a pinned state snapshot.
use crate::value::encoding;
use crate::{
    Db, ScalarType, StateDecl, Value,
    abi_guard::{guard, state_decode_status},
    aggregates::Schema,
    artifacts,
    merkle::{
        MerkleTreeSnapshot, merkle_curve_leaf_hash, merkle_fab_leaf_hash, merkle_tree_at,
        merkle_tree_at_node, typed_state_path,
    },
    native_ffi::{
        self, INTERNAL, INVALID_ARGUMENT, LIMIT, MAX_BYTES, MAX_CONTRACT_STATE_BYTES, Work,
    },
    root_layout::{MAX_FIELDS, split_root},
    state_layout::StateLayout,
};
use base_crypto::fab::AlignedValue;
use onchain_runtime::state::{ContractState, StateValue};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use storage::arena::Sp;
use transient_crypto::merkle_tree::{MerklePathEntry, leaf_hash};

const MAX_REQUEST_BYTES: usize = 65_536;
const MAX_KEYS: usize = 12;
const MAX_OFFSET: usize = 1_048_576;
const MAX_PAGE_SIZE: usize = 64;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    abi_version: u32,
    plan_sha256: String,
    state_sha256: String,
    name: String,
    keys: Vec<Key>,
    #[serde(default, deserialize_with = "present")]
    offset: Option<usize>,
    #[serde(default, deserialize_with = "present")]
    limit: Option<usize>,
    #[serde(default, deserialize_with = "present")]
    merkle_path: Option<MerklePathRequest>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct MerklePathRequest {
    leaf: MerkleLeaf,
    #[serde(default, deserialize_with = "present")]
    index: Option<String>,
}

#[derive(Deserialize)]
#[serde(
    tag = "kind",
    rename_all = "camelCase",
    rename_all_fields = "camelCase",
    deny_unknown_fields
)]
enum MerkleLeaf {
    Field {
        value: String,
    },
    Structured {
        schema_json: String,
        value_json: String,
    },
    JubjubScalar {
        value: String,
    },
    JubjubPoint {
        x: String,
        y: String,
    },
    Foreign {
        #[serde(rename = "type")]
        ty: String,
        bytes: Vec<u8>,
    },
    Fab {
        value: AlignedValue,
    },
    Prehashed {
        value: [u8; 32],
    },
}

fn present<'de, D, T>(deserializer: D) -> Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(deserializer).map(Some)
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Key {
    #[serde(rename = "type")]
    ty: String,
    value: Json,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct SnapshotReadRequest {
    abi_version: u32,
    plan_sha256: String,
    state_sha256: String,
    name: String,
    keys: Vec<Key>,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct MapLookupRequest {
    abi_version: u32,
    plan_sha256: String,
    state_sha256: String,
    name: String,
    keys: Vec<Key>,
    key: Json,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ReadLayout {
    state_layout: StateLayout,
}

fn valid_digest(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

fn decode_state(bytes: &[u8]) -> Result<ContractState<Db>, i32> {
    let state: ContractState<Db> =
        tagged_deserialize(bytes).map_err(|error| state_decode_status(&error))?;
    let mut canonical = Vec::new();
    tagged_serialize(&state, &mut canonical).map_err(|_| INTERNAL)?;
    if canonical != bytes {
        return Err(INVALID_ARGUMENT);
    }
    Ok(state)
}

struct AdmittedSnapshot {
    plan: crate::Plan,
    state: ContractState<Db>,
    keys: Vec<Value>,
}

enum SnapshotRead {
    Collection,
    RootCell,
    MapLookup,
}

fn admit_snapshot<'a>(
    read: SnapshotRead,
    plan_bytes: &[u8],
    snapshot_bytes: &[u8],
    plan_sha256: &str,
    state_sha256: &str,
    keys: impl Iterator<Item = (&'a str, &'a Json)>,
) -> Result<AdmittedSnapshot, i32> {
    if artifacts::digest(plan_bytes) != plan_sha256
        || artifacts::digest(snapshot_bytes) != state_sha256
    {
        return Err(INVALID_ARGUMENT);
    }

    let layout: ReadLayout = serde_json::from_slice(plan_bytes).map_err(|_| INVALID_ARGUMENT)?;
    if !layout.state_layout.is_supported() {
        return Err(INVALID_ARGUMENT);
    }
    let plan: crate::Plan = serde_json::from_slice(plan_bytes).map_err(|_| INVALID_ARGUMENT)?;
    crate::environment::validate_environment_schema(&plan).map_err(|_| INVALID_ARGUMENT)?;
    if matches!(read, SnapshotRead::Collection) && !plan.circuit.shared_bindings.is_empty() {
        return Err(INVALID_ARGUMENT);
    }
    if plan.state.len() > MAX_FIELDS {
        return Err(LIMIT);
    }

    let keys = keys
        .map(|(ty, value)| crate::value::input_value(ty, value).map_err(|_| INVALID_ARGUMENT))
        .collect::<Result<Vec<_>, _>>()?;
    let state = decode_state(snapshot_bytes)?;
    if crate::ledger_schema::key_codec::validate_opaque_bytes_state(
        plan.opaque_bytes_codec.as_deref(),
        crate::ledger_schema::key_codec::stored_opaque_bytes(&plan.state),
        plan.state.len(),
        &state.data,
    )
    .is_err()
    {
        return Err(INVALID_ARGUMENT);
    }
    let entries = plan.state.len()
        + usize::from(crate::ledger_schema::key_codec::stored_opaque_bytes(
            &plan.state,
        ));
    split_root(state.data.get_ref(), entries).map_err(|_| INVALID_ARGUMENT)?;

    Ok(AdmittedSnapshot { plan, state, keys })
}

fn counter_value(node: &StateValue<Db>) -> Result<u64, i32> {
    let StateValue::Cell(value) = node else {
        return Err(INVALID_ARGUMENT);
    };
    let Value::UInt { number, .. } =
        encoding::decode_state_cell(value, "UIntRange<18446744073709551616>", "u64")
            .map_err(|_| INVALID_ARGUMENT)?
    else {
        return Err(INVALID_ARGUMENT);
    };
    u64::try_from(number).map_err(|_| INVALID_ARGUMENT)
}

pub(crate) fn root_cell_value(declaration: &StateDecl, node: &StateValue<Db>) -> Result<Json, i32> {
    let StateValue::Cell(value) = node else {
        return Err(INVALID_ARGUMENT);
    };
    let kind = declaration.kind.as_object().ok_or(INVALID_ARGUMENT)?;
    if kind.len() != 1 {
        return Err(INVALID_ARGUMENT);
    }

    if let Some(ty) = kind.get("cell").and_then(Json::as_str) {
        let parsed = crate::ScalarType::parse(ty).map_err(|_| INVALID_ARGUMENT)?;
        return encoding::decode_state_cell(value, ty, &encoding::stored_alignment(&parsed))
            .map(|value| value.public_json())
            .map_err(|_| INVALID_ARGUMENT);
    }

    if kind.get("opaqueString") == Some(&Json::Bool(true)) {
        return encoding::decode_state_cell(value, "OpaqueString", "compress")
            .map(|value| value.public_json())
            .map_err(|_| INVALID_ARGUMENT);
    }

    if let Some(tree) = kind.get("tree") {
        crate::ledger_schema::trees::validate_tree_schema(tree, 0, true)
            .map_err(|_| INVALID_ARGUMENT)?;
        let tree = tree
            .as_object()
            .filter(|tree| tree.len() == 1)
            .ok_or(INVALID_ARGUMENT)?;
        if let Some(ty) = tree.get("scalar").and_then(Json::as_str) {
            let parsed = crate::ledger_schema::trees::validate_tree_scalar_type(ty)
                .map_err(|_| INVALID_ARGUMENT)?;
            return encoding::decode_state_cell(value, ty, &encoding::stored_alignment(&parsed))
                .map(|value| value.public_json())
                .map_err(|_| INVALID_ARGUMENT);
        }
        if let Some(schema) = tree.get("composite") {
            let schema = crate::ledger_schema::records::checked_cell_record_schema(schema)
                .map_err(|_| INVALID_ARGUMENT)?;
            let values = crate::ledger_schema::record_values::decode_record_value(&schema, value)
                .map_err(|_| INVALID_ARGUMENT)?;
            return record_values_json(&schema, &values);
        }
    }

    Err(INVALID_ARGUMENT)
}

fn canonical_index(value: &str) -> Result<u64, i32> {
    let index = value.parse::<u64>().map_err(|_| INVALID_ARGUMENT)?;
    if index.to_string() != value {
        return Err(INVALID_ARGUMENT);
    }
    Ok(index)
}

fn merkle_leaf_hash(leaf: &MerkleLeaf) -> Result<[u8; 32], i32> {
    match leaf {
        MerkleLeaf::Field { value } => {
            let field = crate::canonical_field(value).map_err(|_| INVALID_ARGUMENT)?;
            Ok(leaf_hash(&field).0)
        }
        MerkleLeaf::Structured {
            schema_json,
            value_json,
        } => {
            let schema = Schema::from_json(schema_json.as_bytes()).map_err(|_| INVALID_ARGUMENT)?;
            schema
                .merkle_leaf_hash(value_json.as_bytes())
                .map_err(|_| INVALID_ARGUMENT)
        }
        MerkleLeaf::JubjubScalar { value } => {
            let value = crate::jubjub::scalar(value).map_err(|_| INVALID_ARGUMENT)?;
            merkle_curve_leaf_hash(&crate::Value::JubjubScalar(value)).map_err(|_| INVALID_ARGUMENT)
        }
        MerkleLeaf::JubjubPoint { x, y } => {
            let x = crate::canonical_field(x).map_err(|_| INVALID_ARGUMENT)?;
            let y = crate::canonical_field(y).map_err(|_| INVALID_ARGUMENT)?;
            let value = crate::jubjub::point(x, y).map_err(|_| INVALID_ARGUMENT)?;
            merkle_curve_leaf_hash(&crate::Value::JubjubPoint(value)).map_err(|_| INVALID_ARGUMENT)
        }
        MerkleLeaf::Foreign { ty, bytes } => {
            let ty =
                crate::foreign::ForeignType::parse_source_name(ty).map_err(|_| INVALID_ARGUMENT)?;
            let value = crate::foreign::ForeignValue::from_bytes(ty, bytes)
                .map_err(|_| INVALID_ARGUMENT)?;
            merkle_curve_leaf_hash(&crate::Value::Foreign(value)).map_err(|_| INVALID_ARGUMENT)
        }
        MerkleLeaf::Fab { value } => {
            merkle_fab_leaf_hash(value.clone()).map_err(|_| INVALID_ARGUMENT)
        }
        MerkleLeaf::Prehashed { value } => Ok(*value),
    }
}

fn path_steps(entries: &[MerklePathEntry]) -> Vec<Json> {
    entries
        .iter()
        .map(|entry| {
            serde_json::json!({
                "sibling": crate::field_decimal(entry.sibling.0),
                "goesLeft": entry.goes_left
            })
        })
        .collect()
}

fn merkle_path_result(
    snapshot: &MerkleTreeSnapshot,
    query: &MerklePathRequest,
) -> Result<Json, i32> {
    let view = snapshot.view().map_err(|_| INVALID_ARGUMENT)?;
    let hash = merkle_leaf_hash(&query.leaf)?;
    let (candidate_root, steps) = match query.index.as_deref() {
        Some(index) => {
            let path = snapshot
                .indexed_prehashed_path(canonical_index(index)?, hash)
                .map_err(|_| INVALID_ARGUMENT)?;
            (
                Some(crate::field_decimal(path.candidate_root)),
                Some(path_steps(&path.entries)),
            )
        }
        None => {
            let path = snapshot
                .find_prehashed_path(hash)
                .map_err(|_| INVALID_ARGUMENT)?;
            match path {
                Some(path) => (
                    Some(crate::field_decimal(path.root())),
                    Some(path_steps(path.entries())),
                ),
                None => (None, None),
            }
        }
    };
    Ok(serde_json::json!({
        "abiVersion": 1,
        "kind": "merklePath",
        "snapshotRoot": crate::field_decimal(view.root),
        "candidateRoot": candidate_root,
        "steps": steps
    }))
}

fn merkle_page(tree: &MerkleTreeSnapshot, offset: usize, limit: usize) -> Result<Json, i32> {
    let view = tree.view().map_err(|_| INVALID_ARGUMENT)?;
    let mut entries = Vec::new();
    let mut next_offset = None;
    let kind = if tree.is_historic() {
        let mut roots = tree.historic_roots().map_err(|_| INVALID_ARGUMENT)?;
        for _ in 0..offset {
            if roots
                .next()
                .transpose()
                .map_err(|_| INVALID_ARGUMENT)?
                .is_none()
            {
                break;
            }
        }
        for root in roots.by_ref().take(limit) {
            entries.push(crate::field_decimal(root.map_err(|_| INVALID_ARGUMENT)?));
        }
        if roots
            .next()
            .transpose()
            .map_err(|_| INVALID_ARGUMENT)?
            .is_some()
        {
            next_offset = Some(offset + entries.len());
        }
        "historicMerkleTree"
    } else {
        "merkleTree"
    };
    Ok(json!({
        "abiVersion": 1,
        "kind": kind,
        "root": crate::field_decimal(view.root),
        "firstFree": view.first_free.to_string(),
        "entries": entries,
        "nextOffset": next_offset
    }))
}

enum CollectionValueSchema {
    Scalar { ty: ScalarType, name: String },
    Record(crate::ledger_schema::records::CheckedRecordSchema),
}

enum CollectionSchema {
    Map {
        key: CollectionValueSchema,
        value: CollectionValueSchema,
    },
    Set {
        key: CollectionValueSchema,
    },
    List {
        element: CollectionValueSchema,
    },
}

fn collection_record_key_schema(
    key: &Json,
) -> Result<crate::ledger_schema::records::CheckedRecordSchema, i32> {
    let record =
        crate::ledger_schema::records::ordinary_record_key_schema(key).ok_or(INVALID_ARGUMENT)?;
    crate::ledger_schema::records::checked_record_key_schema(record).map_err(|_| INVALID_ARGUMENT)
}

fn numbered_entries<'a>(
    schema: &Json,
    state: &'a StateValue<Db>,
) -> Result<&'a StateValue<Db>, i32> {
    if schema.get("numberedSet").is_none() {
        return Ok(state);
    }
    let StateValue::Array(parts) = state else {
        return Err(INVALID_ARGUMENT);
    };
    let Some(StateValue::Cell(counter)) = parts.get(0) else {
        return Err(INVALID_ARGUMENT);
    };
    encoding::decode_state_cell(counter, "UIntRange<18446744073709551616>", "u64")
        .map_err(|_| INVALID_ARGUMENT)?;
    if parts.len() != 2 {
        return Err(INVALID_ARGUMENT);
    }
    parts.get(1).ok_or(INVALID_ARGUMENT)
}

fn collection_schema(schema: &Json) -> Result<Option<CollectionSchema>, i32> {
    if let Some(key) = schema.get("numberedSet") {
        crate::ledger_schema::trees::validate_tree_schema(schema, 0, true)
            .map_err(|_| INVALID_ARGUMENT)?;
        return collection_schema(&json!({"map":[key,"UIntRange<18446744073709551616>"]}));
    }
    if let Some(set) = schema.get("set") {
        let key = if let Some(key_name) = set.as_str() {
            let key_name = key_name.to_owned();
            let ty = crate::ledger_schema::paths::ledger_key_type(&Json::String(key_name.clone()))
                .map_err(|_| INVALID_ARGUMENT)?;
            CollectionValueSchema::Scalar { ty, name: key_name }
        } else {
            CollectionValueSchema::Record(collection_record_key_schema(set)?)
        };
        return Ok(Some(CollectionSchema::Set { key }));
    }
    if let Some(map) = schema.get("map") {
        let fields = map
            .as_array()
            .filter(|fields| fields.len() == 2)
            .ok_or(INVALID_ARGUMENT)?;
        let key = if let Some(key_name) = fields[0].as_str() {
            let key_name = key_name.to_owned();
            let ty = crate::ledger_schema::paths::ledger_key_type(&Json::String(key_name.clone()))
                .map_err(|_| INVALID_ARGUMENT)?;
            CollectionValueSchema::Scalar { ty, name: key_name }
        } else {
            CollectionValueSchema::Record(collection_record_key_schema(&fields[0])?)
        };
        let value = if let Some(name) = fields[1].as_str() {
            CollectionValueSchema::Scalar {
                ty: ScalarType::parse(name).map_err(|_| INVALID_ARGUMENT)?,
                name: name.to_owned(),
            }
        } else {
            let descriptor = fields[1]
                .as_object()
                .filter(|fields| fields.len() == 1)
                .ok_or(INVALID_ARGUMENT)?;
            if let Some(name) = descriptor.get("scalar").and_then(Json::as_str) {
                CollectionValueSchema::Scalar {
                    ty: crate::ledger_schema::trees::validate_tree_scalar_type(name)
                        .map_err(|_| INVALID_ARGUMENT)?,
                    name: name.to_owned(),
                }
            } else {
                let record = descriptor.get("composite").ok_or(INVALID_ARGUMENT)?;
                CollectionValueSchema::Record(
                    crate::ledger_schema::records::checked_typed_record_schema(record)
                        .map_err(|_| INVALID_ARGUMENT)?,
                )
            }
        };
        return Ok(Some(CollectionSchema::Map { key, value }));
    }
    if let Some(list) = schema.get("list") {
        let element = list
            .as_object()
            .filter(|fields| fields.len() == 1)
            .ok_or(INVALID_ARGUMENT)?;
        let element = if let Some(name) = element.get("scalar").and_then(Json::as_str) {
            CollectionValueSchema::Scalar {
                ty: crate::ledger_schema::trees::validate_tree_scalar_type(name)
                    .map_err(|_| INVALID_ARGUMENT)?,
                name: name.to_owned(),
            }
        } else {
            let record = element.get("composite").ok_or(INVALID_ARGUMENT)?;
            CollectionValueSchema::Record(
                crate::ledger_schema::records::checked_list_record_schema(record)
                    .map_err(|_| INVALID_ARGUMENT)?,
            )
        };
        return Ok(Some(CollectionSchema::List { element }));
    }
    Ok(None)
}

fn validate_collection_value(
    value: &AlignedValue,
    schema: &CollectionValueSchema,
) -> Result<(), i32> {
    match schema {
        CollectionValueSchema::Scalar { ty, name } => {
            encoding::decode_state_cell(value, name, &encoding::stored_alignment(ty))
                .map(|_| ())
                .map_err(|_| INVALID_ARGUMENT)
        }
        CollectionValueSchema::Record(schema) => {
            let values = crate::ledger_schema::record_values::decode_record_value(schema, value)
                .map_err(|_| INVALID_ARGUMENT)?;
            if schema.aggregate.is_some() {
                record_values_json(schema, &values)?;
            }
            Ok(())
        }
    }
}

fn collection_value_json(
    value: &AlignedValue,
    schema: &CollectionValueSchema,
) -> Result<Json, i32> {
    match schema {
        CollectionValueSchema::Scalar { ty, name } => {
            encoding::decode_state_cell(value, name, &encoding::stored_alignment(ty))
                .map(|value| value.public_json())
                .map_err(|_| INVALID_ARGUMENT)
        }
        CollectionValueSchema::Record(record_schema) => {
            let values =
                crate::ledger_schema::record_values::decode_record_value(record_schema, value)
                    .map_err(|_| INVALID_ARGUMENT)?;
            record_values_json(record_schema, &values)
        }
    }
}

fn collection_map_key(key: &CollectionValueSchema, value: &Json) -> Result<AlignedValue, i32> {
    match key {
        CollectionValueSchema::Scalar { ty, name } => {
            let value = crate::value::input_value(name, value).map_err(|_| INVALID_ARGUMENT)?;
            let value = crate::value::binary_key_value(value).map_err(|_| INVALID_ARGUMENT)?;
            crate::value::encoding::aligned(&value, encoding::stored_alignment(ty).as_ref())
                .map_err(|_| INVALID_ARGUMENT)
        }
        CollectionValueSchema::Record(schema) => {
            let values =
                crate::ledger_schema::record_values::record_values_from_json(schema, value)
                    .map_err(|_| INVALID_ARGUMENT)?;
            let values = values
                .into_iter()
                .map(crate::value::binary_key_value)
                .collect::<anyhow::Result<Vec<_>>>()
                .map_err(|_| INVALID_ARGUMENT)?;
            crate::ledger_schema::record_values::aligned_record_value(schema, &values)
                .map_err(|_| INVALID_ARGUMENT)
        }
    }
}

fn collection_map_lookup(
    selected: &StateValue<Db>,
    key_schema: &CollectionValueSchema,
    value_schema: &CollectionValueSchema,
    key: &Json,
) -> Result<Json, i32> {
    let lookup_key = collection_map_key(key_schema, key)?;
    let StateValue::Map(map) = selected else {
        return Err(INVALID_ARGUMENT);
    };
    if let Some(value) = map.get(&lookup_key) {
        let StateValue::Cell(value) = &*value else {
            return Err(INVALID_ARGUMENT);
        };
        Ok(json!({
            "abiVersion": 1,
            "kind": "mapLookup",
            "found": true,
            "value": collection_value_json(value, value_schema)?
        }))
    } else {
        Ok(json!({
            "abiVersion": 1,
            "kind": "mapLookup",
            "found": false,
            "value": null
        }))
    }
}

fn record_values_json(
    schema: &crate::ledger_schema::records::CheckedRecordSchema,
    values: &[Value],
) -> Result<Json, i32> {
    if let Some(aggregate) = &schema.aggregate {
        let leaves = values
            .iter()
            .map(|value| match value {
                Value::Native(field) => Ok(Json::String(crate::field_decimal(*field))),
                Value::Bool(value) => Ok(Json::String(u8::from(*value).to_string())),
                Value::UInt { number, .. } => Ok(Json::String(number.to_string())),
                _ => Err(INVALID_ARGUMENT),
            })
            .collect::<Result<Vec<_>, _>>()?;
        let rendered = aggregate
            .from_native_leaves_json(&leaves)
            .map_err(|_| INVALID_ARGUMENT)?;
        return serde_json::from_slice(&rendered).map_err(|_| INVALID_ARGUMENT);
    }

    let fields = schema
        .fields
        .iter()
        .zip(values)
        .map(|(field, value)| {
            Ok((
                field.name.clone().ok_or(INVALID_ARGUMENT)?,
                value.public_json(),
            ))
        })
        .collect::<Result<serde_json::Map<_, _>, i32>>()?;
    Ok(Json::Object(fields))
}

fn key_order(value: &Value) -> Result<Vec<u8>, i32> {
    match value {
        Value::Native(field) => {
            let mut bytes = field.as_le_bytes().to_vec();
            bytes.reverse();
            Ok(bytes)
        }
        Value::Bool(value) => Ok(vec![u8::from(*value)]),
        Value::UInt { number, .. } => {
            let bytes = number.to_bytes_be();
            if bytes.len() > 32 {
                return Err(INVALID_ARGUMENT);
            }
            let mut padded = vec![0; 32 - bytes.len()];
            padded.extend(bytes);
            Ok(padded)
        }
        Value::Bytes(bytes) => Ok(bytes.clone()),
        Value::Foreign(value) => value.to_bytes().map_err(|_| INVALID_ARGUMENT),
        Value::OpaqueBytes(bytes) | Value::BinaryKey(bytes) => Ok(bytes.clone()),
        Value::OpaqueString(text) => Ok(text.as_bytes().to_vec()),
        Value::JubjubScalar(scalar) => Ok(scalar.as_le_bytes().into_iter().rev().collect()),
        Value::JubjubPoint(point) => Ok(crate::jubjub::coordinates(*point)
            .map_err(|_| INVALID_ARGUMENT)?
            .into_iter()
            .flat_map(|field| field.as_le_bytes().into_iter().rev())
            .collect()),
    }
}

struct OrderedEntry {
    order: Vec<u8>,
    key: Json,
    value: Option<Sp<AlignedValue>>,
}

fn collection_page(
    state: &StateValue<Db>,
    schema: &CollectionSchema,
    offset: usize,
    limit: usize,
) -> Result<Json, i32> {
    let StateValue::Map(map) = state else {
        return Err(INVALID_ARGUMENT);
    };
    let map_size = usize::try_from(map.size()).map_err(|_| INVALID_ARGUMENT)?;
    let mut entries = Vec::with_capacity(map_size);
    for entry in map.iter() {
        let (key, value) = &*entry;
        let (order, key) = match schema {
            CollectionSchema::Map {
                key: CollectionValueSchema::Scalar { ty, name },
                ..
            }
            | CollectionSchema::Set {
                key: CollectionValueSchema::Scalar { ty, name },
            } => {
                let key = crate::value::encoding::decode_map_key(
                    key,
                    name,
                    encoding::stored_alignment(ty).as_ref(),
                )
                .map_err(|_| INVALID_ARGUMENT)?;
                let order = key_order(&key)?;
                (order, key.public_json())
            }
            CollectionSchema::Map {
                key: CollectionValueSchema::Record(record_schema),
                ..
            }
            | CollectionSchema::Set {
                key: CollectionValueSchema::Record(record_schema),
            } => {
                let values =
                    crate::ledger_schema::record_values::decode_record_key(record_schema, key)
                        .map_err(|_| INVALID_ARGUMENT)?;
                let mut order = Vec::new();
                for value in &values {
                    let part = key_order(value)?;
                    if matches!(value, Value::BinaryKey(_) | Value::OpaqueString(_)) {
                        order.extend((part.len() as u64).to_be_bytes());
                    }
                    order.extend(part);
                }
                let key = record_values_json(record_schema, &values)?;
                (order, key)
            }
            CollectionSchema::List { .. } => return Err(INVALID_ARGUMENT),
        };
        let value = match schema {
            CollectionSchema::Map { .. } => {
                let StateValue::Cell(value) = &**value else {
                    return Err(INVALID_ARGUMENT);
                };
                Some((*value).clone())
            }
            CollectionSchema::Set { .. } => {
                if !matches!(&**value, StateValue::Null) {
                    return Err(INVALID_ARGUMENT);
                }
                None
            }
            CollectionSchema::List { .. } => return Err(INVALID_ARGUMENT),
        };
        entries.push(OrderedEntry { order, key, value });
    }
    entries.sort_by(|left, right| left.order.cmp(&right.order));

    let end = offset.saturating_add(limit).min(entries.len());
    let mut page = Vec::with_capacity(end.saturating_sub(offset));
    for (index, entry) in entries.into_iter().enumerate() {
        let OrderedEntry { key, value, .. } = entry;
        let rendered = match (value, schema) {
            (
                Some(value),
                CollectionSchema::Map {
                    value: value_schema,
                    ..
                },
            ) => {
                json!({
                    "key": key,
                    "value": collection_value_json(&value, value_schema)?
                })
            }
            (None, CollectionSchema::Set { .. }) => key,
            _ => return Err(INVALID_ARGUMENT),
        };
        if index >= offset && index < end {
            page.push(rendered);
        }
    }
    let kind = match schema {
        CollectionSchema::Map { .. } => "map",
        CollectionSchema::Set { .. } => "set",
        CollectionSchema::List { .. } => return Err(INVALID_ARGUMENT),
    };
    Ok(json!({
        "abiVersion": 1,
        "kind": kind,
        "entries": page,
        "nextOffset": (end < map_size).then_some(end)
    }))
}

fn checked_list_entries(
    state: &StateValue<Db>,
    element_schema: &CollectionValueSchema,
    offset: usize,
    limit: usize,
) -> Result<(Vec<Json>, usize), i32> {
    let mut cursor = state;
    let mut remaining = None;
    let mut length = 0usize;
    let end = offset.saturating_add(limit);
    let mut entries = Vec::with_capacity(limit);

    loop {
        let StateValue::Array(node) = cursor else {
            return Err(INVALID_ARGUMENT);
        };
        if node.len() != 3 {
            return Err(INVALID_ARGUMENT);
        }
        let StateValue::Cell(count) = node.get(2).ok_or(INVALID_ARGUMENT)? else {
            return Err(INVALID_ARGUMENT);
        };
        let Value::UInt { number, .. } =
            encoding::decode_state_cell(count, "UIntRange<18446744073709551616>", "u64")
                .map_err(|_| INVALID_ARGUMENT)?
        else {
            return Err(INVALID_ARGUMENT);
        };
        let count = u64::try_from(number).map_err(|_| INVALID_ARGUMENT)?;
        let count = usize::try_from(count).map_err(|_| INVALID_ARGUMENT)?;
        if count > MAX_BYTES || remaining.is_some_and(|expected| count != expected) {
            return Err(INVALID_ARGUMENT);
        }

        if count == 0 {
            if !matches!(node.get(0), Some(StateValue::Null))
                || !matches!(node.get(1), Some(StateValue::Null))
            {
                return Err(INVALID_ARGUMENT);
            }
            break;
        }

        let StateValue::Cell(head) = node.get(0).ok_or(INVALID_ARGUMENT)? else {
            return Err(INVALID_ARGUMENT);
        };
        if length >= offset && length < end {
            entries.push(collection_value_json(head, element_schema)?);
        } else {
            validate_collection_value(head, element_schema)?;
        }
        length = length.checked_add(1).ok_or(INVALID_ARGUMENT)?;

        let tail = node.get(1).ok_or(INVALID_ARGUMENT)?;
        if !matches!(tail, StateValue::Array(_)) {
            return Err(INVALID_ARGUMENT);
        }
        cursor = tail;
        remaining = Some(count - 1);
    }

    Ok((entries, length))
}

fn list_page(
    state: &StateValue<Db>,
    element_schema: &CollectionValueSchema,
    offset: usize,
    limit: usize,
) -> Result<Json, i32> {
    let end = offset.saturating_add(limit);
    let (entries, length) = checked_list_entries(state, element_schema, offset, limit)?;
    Ok(json!({
        "abiVersion": 1,
        "kind": "list",
        "entries": entries,
        "nextOffset": (end < length).then_some(end)
    }))
}

fn list_head(state: &StateValue<Db>, element_schema: &CollectionValueSchema) -> Result<Json, i32> {
    let (mut entries, _) = checked_list_entries(state, element_schema, 0, 1)?;
    let value = entries.pop();
    Ok(json!({
        "abiVersion": 1,
        "kind": "listHead",
        "found": value.is_some(),
        "value": value.unwrap_or(Json::Null)
    }))
}

enum CollectionSizeSchema {
    Map,
    Set,
    List(CollectionValueSchema),
}

fn collection_size(state: &StateValue<Db>, schema: CollectionSizeSchema) -> Result<Json, i32> {
    let (collection, size) = match (schema, state) {
        (CollectionSizeSchema::Map, StateValue::Map(map)) => ("map", map.size().to_string()),
        (CollectionSizeSchema::Set, StateValue::Map(map)) => ("set", map.size().to_string()),
        (CollectionSizeSchema::List(element), state) => {
            let (_, length) = checked_list_entries(state, &element, 0, 0)?;
            ("list", length.to_string())
        }
        _ => return Err(INVALID_ARGUMENT),
    };
    Ok(json!({
        "abiVersion": 1,
        "kind": "collectionSize",
        "collection": collection,
        "size": size
    }))
}

/// # Safety
/// Each input pointer must reference readable bytes for its declared length.
/// `out_result` must point to writable storage for one `u64`.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_ledger_collection_page(
    request: *const u8,
    request_len: usize,
    plan: *const u8,
    plan_len: usize,
    snapshot: *const u8,
    snapshot_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { native_ffi::output(out_result)? };

        let request: Request = serde_json::from_slice(unsafe {
            native_ffi::input(request, request_len, MAX_REQUEST_BYTES)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if request.abi_version != 1
            || request.name.is_empty()
            || !valid_digest(&request.plan_sha256)
            || !valid_digest(&request.state_sha256)
        {
            return Err(INVALID_ARGUMENT);
        }
        if request.keys.len() > MAX_KEYS {
            return Err(LIMIT);
        }
        match (request.offset, request.limit, &request.merkle_path) {
            (Some(offset), Some(limit), None) => {
                if offset > MAX_OFFSET || limit > MAX_PAGE_SIZE {
                    return Err(LIMIT);
                }
                if limit == 0 {
                    return Err(INVALID_ARGUMENT);
                }
            }
            (None, None, Some(_)) => {}
            _ => return Err(INVALID_ARGUMENT),
        }

        let _work = Work::reserve()?;
        let plan_bytes = unsafe { native_ffi::input(plan, plan_len, MAX_BYTES)? };
        let snapshot_bytes =
            unsafe { native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)? };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::Collection,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let page = if request.merkle_path.is_none() {
            let (final_schema, selected) =
                typed_state_path(&plan.state, &state.data, &request.name, &keys)
                    .map_err(|_| INVALID_ARGUMENT)?;
            match collection_schema(final_schema)? {
                Some(schema) => {
                    let offset = request.offset.ok_or(INVALID_ARGUMENT)?;
                    let limit = request.limit.ok_or(INVALID_ARGUMENT)?;
                    match &schema {
                        CollectionSchema::List { element } => {
                            list_page(&selected, element, offset, limit)?
                        }
                        _ => collection_page(
                            numbered_entries(final_schema, &selected)?,
                            &schema,
                            offset,
                            limit,
                        )?,
                    }
                }
                None => {
                    let tree = merkle_tree_at_node(final_schema, &selected)
                        .map_err(|_| INVALID_ARGUMENT)?;
                    merkle_page(
                        &tree,
                        request.offset.ok_or(INVALID_ARGUMENT)?,
                        request.limit.ok_or(INVALID_ARGUMENT)?,
                    )?
                }
            }
        } else {
            let tree = merkle_tree_at(&plan.state, &state.data, &request.name, &keys)
                .map_err(|_| INVALID_ARGUMENT)?;
            if let Some(query) = &request.merkle_path {
                merkle_path_result(&tree, query)?
            } else {
                merkle_page(
                    &tree,
                    request.offset.ok_or(INVALID_ARGUMENT)?,
                    request.limit.ok_or(INVALID_ARGUMENT)?,
                )?
            }
        };
        let result =
            native_ffi::service_public_bytes(serde_json::to_vec(&page).map_err(|_| INTERNAL)?)?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}

#[cfg(test)]
mod opaque_marker_tests {
    use super::*;
    use crate::Plan;
    use base_crypto::fab::{Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
    use onchain_runtime::state::ChargedState;
    use std::collections::BTreeMap;
    use storage::{arena::Sp, storage::HashMap};
    use transient_crypto::curve::Fr;

    const RAW_VALUE_BYTES: usize = 1_048_576;
    const MAX_COMPRESSED_RAW_CHUNK: usize = 32_700;

    #[test]
    fn numbered_insert_replays_on_live_state_and_pages_by_key() -> anyhow::Result<()> {
        use coin_structure::contract::ContractAddress;
        use ledger::structure::INITIAL_PARAMETERS;
        let mut plan: crate::Plan = serde_json::from_value(json!({
            "schemaVersion":2, "entrypoint":"add", "target":crate::profile::NAME,
            "targetProfile":crate::profile::target_json(),
            "circuit":{"inputs":[{"name":"x","type":"UIntRange<256>","visibility":"public"}],
                "outputs":[],"sharedBindings":[]},
            "state":[{"name":"members","kind":{"tree":{"numberedSet":"UIntRange<256>"}}}],
            "operations":[{"op":"numberedInsert","slot":0,"advance":true,
                "key":{"alignment":"bytes:1","expression":{"tag":"reference","name":"x"}}}],
            "reads":[]
        }))?;
        let blank = crate::constructor::deployment_state(&plan, &Default::default())?;
        let prepare = |p: &crate::Plan, x: &str, state: &_| {
            crate::prepare(
                p,
                &std::collections::BTreeMap::from([("x".into(), json!(x))]),
                state,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
        };
        let delayed = prepare(&plan, "7", &blank)?;
        assert!(delayed.preimage.public_transcript_outputs.is_empty());
        let first = prepare(&plan, "9", &blank)?;
        let replay = first.after.query(
            &delayed.program,
            None,
            &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
        )?;
        let twice = prepare(&plan, "7", &replay.context.state)?;
        assert_eq!(twice.after.state, replay.context.state);
        let crate::Instruction::NumberedInsert { advance, .. } = &mut plan.operations[0] else {
            unreachable!()
        };
        *advance = false;
        let kept = prepare(&plan, "3", &twice.after.state)?;
        let kept = prepare(&plan, "4", &kept.after.state)?;
        let root = crate::root_layout::split_root(kept.after.state.get_ref(), 1)?;
        let schema = &plan.state[0].kind["tree"];
        let entries = numbered_entries(schema, &root[0]).unwrap();
        let schema = collection_schema(schema).unwrap().unwrap();
        let page = collection_page(entries, &schema, 0, 2).unwrap();
        assert_eq!(
            page["entries"],
            json!([{"key":"3","value":"2"},{"key":"4","value":"2"}])
        );
        assert_eq!(page["nextOffset"], 2);
        let page = collection_page(entries, &schema, 2, 2).unwrap();
        assert_eq!(
            page["entries"],
            json!([{"key":"7","value":"1"},{"key":"9","value":"0"}])
        );
        assert!(page["nextOffset"].is_null());
        plan.state[0].kind = json!({"tree":{"counter":true}});
        crate::refusal::refused(prepare(&plan, "7", &blank), "expected NumberedSet state");
        Ok(())
    }

    #[test]
    fn typed_set_pages_preserve_distinct_compact_keys() {
        for (name, entries) in [
            (
                "OpaqueBytes",
                json!([{"kind":"opaqueBytes","values":[]},{"kind":"opaqueBytes","values":[97]},{"kind":"opaqueBytes","values":[97,1]}]),
            ),
            (
                "OpaqueString",
                json!([{"kind":"opaqueString","value":""},{"kind":"opaqueString","value":"é"}]),
            ),
            ("JubjubScalar", json!([{"kind":"jubjubScalar","value":"7"}])),
            (
                "JubjubPoint",
                json!([{"kind":"jubjubPoint","x":"0","y":"1"}]),
            ),
        ] {
            let schema = collection_schema(&json!({"set":name})).unwrap().unwrap();
            let CollectionSchema::Set { key } = &schema else {
                panic!()
            };
            let map = entries
                .as_array()
                .unwrap()
                .iter()
                .rev()
                .map(|value| (collection_map_key(key, value).unwrap(), StateValue::Null))
                .collect();
            let state = StateValue::Map(map);
            let page = collection_page(&state, &schema, 0, 10).unwrap();
            assert_eq!(page["entries"], entries, "{name}");
        }
    }

    fn plan_json() -> Json {
        let plan = json!({
            "schemaVersion":2,
            "target":crate::profile::NAME,
            "targetProfile":crate::profile::target_json(),
            "stateLayout":crate::state_layout::supported_json(),
            "opaqueBytesCodec":"suffix-01-v1",
            "entrypoint":"read",
            "circuit":{"inputs":[],"outputs":[],"sharedBindings":[]},
            "state":[{"name":"bytes","kind":{"cell":"OpaqueBytes"}}],
            "operations":[],"reads":[]
        });
        plan
    }

    fn snapshot(data: ChargedState<Db>) -> Vec<u8> {
        let mut state = ContractState::<Db>::default();
        state.data = data;
        let mut bytes = Vec::new();
        tagged_serialize(&state, &mut bytes).unwrap();
        bytes
    }

    #[test]
    fn collection_snapshot_accepts_one_mib_opaque_bytes_over_generic_limit() {
        let raw: Vec<u8> = (0..RAW_VALUE_BYTES)
            .map(|index| (index % 251) as u8)
            .collect();
        let mut pages = HashMap::new();
        for (index, chunk) in raw.chunks(MAX_COMPRESSED_RAW_CHUNK).enumerate() {
            let mut atom = chunk.to_vec();
            atom.push(1);
            let value = AlignedValue::new(
                FabValue(vec![ValueAtom::from(atom.as_slice())]),
                Alignment::singleton(AlignmentAtom::Compress),
            )
            .expect("chunk fits the pinned FAB Compress atom limit");
            pages = pages.insert(
                AlignedValue::from(index as u64),
                StateValue::Cell(Sp::new(value)),
            );
        }
        let opaque_bytes_sidecar =
            StateValue::Cell(Sp::new(crate::field_value(Fr::from(0x4e4f435449554d01u64))));
        let slots = vec![
            StateValue::Cell(Sp::new(AlignedValue::from(3u64))),
            StateValue::Map(pages),
            StateValue::Cell(Sp::new(AlignedValue::from(1u64))),
            opaque_bytes_sidecar,
        ];

        let state = snapshot(ChargedState::new(StateValue::Array(slots.into())));
        assert!(state.len() > MAX_BYTES);
        assert!(state.len() <= MAX_CONTRACT_STATE_BYTES);
        assert_eq!(
            unsafe { native_ffi::input(state.as_ptr(), state.len(), MAX_BYTES) }.err(),
            Some(LIMIT)
        );
        assert!(
            unsafe { native_ffi::input(state.as_ptr(), state.len(), MAX_CONTRACT_STATE_BYTES) }
                .is_ok()
        );

        let mut plan_json = plan_json();
        plan_json["state"] = json!([
            {"name":"pageCount", "kind":{"cell":"Native"}},
            {"name":"pages", "kind":{"map":["Native", "OpaqueBytes"]}},
            {"name":"activeVersion", "kind":{"cell":"Native"}}
        ]);
        let plan_bytes = serde_json::to_vec(&plan_json).unwrap();
        let admitted = admit_snapshot(
            SnapshotRead::Collection,
            &plan_bytes,
            &state,
            &artifacts::digest(&plan_bytes),
            &artifacts::digest(&state),
            std::iter::empty::<(&str, &Json)>(),
        )
        .expect("large tagged ContractState snapshot is admitted");
        assert_eq!(admitted.plan.state.len(), 3);
    }

    #[test]
    fn snapshot_read_requires_opaque_plan_and_physical_state_marker() {
        let plan_json = plan_json();
        let plan: Plan = serde_json::from_value(plan_json.clone()).unwrap();
        let data = crate::create_state(
            &plan,
            &std::collections::BTreeMap::from([(
                "bytes".into(),
                json!({"kind":"opaqueBytes","values":[0,255,0]}),
            )]),
        )
        .unwrap();
        let state = snapshot(data);
        let plan_bytes = serde_json::to_vec(&plan_json).unwrap();
        let admit = |plan_bytes: &[u8], state: &[u8]| {
            admit_snapshot(
                SnapshotRead::Collection,
                plan_bytes,
                state,
                &artifacts::digest(plan_bytes),
                &artifacts::digest(state),
                std::iter::empty::<(&str, &Json)>(),
            )
        };
        assert!(admit(&plan_bytes, &state).is_ok());

        let mut legacy_plan = plan_json.clone();
        legacy_plan
            .as_object_mut()
            .unwrap()
            .remove("opaqueBytesCodec");
        let legacy_plan = serde_json::to_vec(&legacy_plan).unwrap();
        assert_eq!(admit(&legacy_plan, &state).err(), Some(INVALID_ARGUMENT));

        let old_data = ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(
                crate::value::encoding::aligned_opaque_bytes(&Value::OpaqueBytes(vec![0, 255, 0]))
                    .unwrap(),
            ))]
            .into_iter()
            .collect(),
        ));
        let old_state = snapshot(old_data);
        assert_eq!(admit(&plan_bytes, &old_state).err(), Some(INVALID_ARGUMENT));
    }

    #[test]
    fn shared_bindings_require_schema_two_and_root_cell_read() {
        let mut plan_json = plan_json();
        plan_json
            .as_object_mut()
            .unwrap()
            .remove("opaqueBytesCodec");
        plan_json["schemaVersion"] = json!(2);
        plan_json["circuit"]["sharedBindings"] =
            json!([["amount", {"tag":"constant", "value":"31"}]]);
        plan_json["state"] = json!([{"name":"total", "kind":{"cell":"UIntRange<256>"}}]);
        let plan: Plan = serde_json::from_value(plan_json.clone()).unwrap();
        let state = snapshot(
            crate::create_state(&plan, &BTreeMap::from([("total".into(), json!("31"))])).unwrap(),
        );
        let encode = |plan: &Json| serde_json::to_vec(plan).unwrap();
        let admit = |read, plan: &[u8]| {
            admit_snapshot(
                read,
                plan,
                &state,
                &artifacts::digest(plan),
                &artifacts::digest(&state),
                std::iter::empty(),
            )
        };
        let valid = encode(&plan_json);
        assert!(admit(SnapshotRead::RootCell, &valid).is_ok());
        assert_eq!(
            admit(SnapshotRead::Collection, &valid).err(),
            Some(INVALID_ARGUMENT)
        );

        plan_json["schemaVersion"] = json!(1);
        assert_eq!(
            admit(SnapshotRead::RootCell, &encode(&plan_json)).err(),
            Some(INVALID_ARGUMENT)
        );

        plan_json["schemaVersion"] = json!(2);
        plan_json["circuit"]["inputs"] = json!([{
            "name": "amount", "type": "Native", "visibility": "private"
        }]);
        assert_eq!(
            admit(SnapshotRead::RootCell, &encode(&plan_json)).err(),
            Some(INVALID_ARGUMENT)
        );
    }

    #[test]
    fn a_state_read_needs_a_plan_with_a_layout_that_this_runtime_knows() {
        let supported = plan_json();
        let plan: Plan = serde_json::from_value(supported.clone()).unwrap();
        let state = snapshot(
            crate::create_state(
                &plan,
                &BTreeMap::from([("bytes".into(), json!({"kind":"opaqueBytes","values":[7]}))]),
            )
            .unwrap(),
        );
        let admit = |plan: &Json| {
            let plan = serde_json::to_vec(plan).unwrap();
            admit_snapshot(
                SnapshotRead::RootCell,
                &plan,
                &state,
                &artifacts::digest(&plan),
                &artifacts::digest(&state),
                std::iter::empty(),
            )
            .map(drop)
        };
        assert_eq!(admit(&supported), Ok(()));
        let mut missing = supported.clone();
        missing["circuit"]
            .as_object_mut()
            .unwrap()
            .remove("sharedBindings");
        assert_eq!(admit(&missing), Err(INVALID_ARGUMENT));
        for version in [1, 3] {
            let mut other = supported.clone();
            other["schemaVersion"] = json!(version);
            assert_eq!(admit(&other), Err(INVALID_ARGUMENT));
        }
        let mut unmarked = supported.clone();
        unmarked.as_object_mut().unwrap().remove("stateLayout");
        assert_eq!(admit(&unmarked), Err(INVALID_ARGUMENT));
        let version = crate::state_layout::VERSION;
        for layout in [
            json!({"name":crate::state_layout::NAME,"version":version + 1}),
            json!({"name":crate::state_layout::NAME,"version":version - 1}),
            json!({"name":"other","version":version}),
        ] {
            let mut other = supported.clone();
            other["stateLayout"] = layout;
            assert_eq!(
                admit(&other),
                Err(INVALID_ARGUMENT),
                "{}",
                other["stateLayout"]
            );
        }
    }

    #[test]
    fn input_only_codec_marker_matches_shared_ordinary_state() {
        let mut ordinary_json = plan_json();
        ordinary_json["state"] = json!([{"name":"counter","kind":{"cell":"Native"}}]);
        ordinary_json
            .as_object_mut()
            .unwrap()
            .remove("opaqueBytesCodec");
        let mut typed_json = ordinary_json.clone();
        typed_json["opaqueBytesCodec"] = json!("suffix-01-v1");
        typed_json["circuit"]["inputs"] = json!([{
            "name":"bytes", "type":"OpaqueBytes", "visibility":"private"
        }]);
        let ordinary: Plan = serde_json::from_value(ordinary_json.clone()).unwrap();
        let state = snapshot(
            crate::create_state(
                &ordinary,
                &std::collections::BTreeMap::from([("counter".into(), json!("0"))]),
            )
            .unwrap(),
        );
        let admit = |plan: &Json| {
            let plan_bytes = serde_json::to_vec(plan).unwrap();
            admit_snapshot(
                SnapshotRead::Collection,
                &plan_bytes,
                &state,
                &artifacts::digest(&plan_bytes),
                &artifacts::digest(&state),
                std::iter::empty::<(&str, &Json)>(),
            )
        };
        assert!(admit(&ordinary_json).is_ok());
        assert!(admit(&typed_json).is_ok());
        ordinary_json["opaqueBytesCodec"] = json!("suffix-01-v1");
        assert_eq!(admit(&ordinary_json).err(), Some(INVALID_ARGUMENT));
    }
}

/// Read one UInt64 Counter from an authenticated, canonical state snapshot.
/// The request, plan, and snapshot pointers follow the same safety contract as
/// `noctium_ledger_collection_page`.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_ledger_counter_get(
    request: *const u8,
    request_len: usize,
    plan: *const u8,
    plan_len: usize,
    snapshot: *const u8,
    snapshot_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { native_ffi::output(out_result)? };

        let request: SnapshotReadRequest = serde_json::from_slice(unsafe {
            native_ffi::input(request, request_len, MAX_REQUEST_BYTES)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if request.abi_version != 1
            || request.name.is_empty()
            || !valid_digest(&request.plan_sha256)
            || !valid_digest(&request.state_sha256)
        {
            return Err(INVALID_ARGUMENT);
        }
        if request.keys.len() > MAX_KEYS {
            return Err(LIMIT);
        }

        let _work = Work::reserve()?;
        let plan_bytes = unsafe { native_ffi::input(plan, plan_len, MAX_BYTES)? };
        let snapshot_bytes =
            unsafe { native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)? };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::Collection,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let (schema, selected) = typed_state_path(&plan.state, &state.data, &request.name, &keys)
            .map_err(|_| INVALID_ARGUMENT)?;
        if schema != &json!({"counter": true}) {
            return Err(INVALID_ARGUMENT);
        }
        let value = counter_value(&selected)?;
        let result = native_ffi::service_public_bytes(
            serde_json::to_vec(&json!({
                "abiVersion": 1,
                "kind": "counter",
                "value": value.to_string(),
            }))
            .map_err(|_| INTERNAL)?,
        )?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}

/// Read one root Cell from an authenticated, canonical state snapshot.
/// This getter accepts only an empty key path.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_ledger_cell_get(
    request: *const u8,
    request_len: usize,
    plan: *const u8,
    plan_len: usize,
    snapshot: *const u8,
    snapshot_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { native_ffi::output(out_result)? };

        let request: SnapshotReadRequest = serde_json::from_slice(unsafe {
            native_ffi::input(request, request_len, MAX_REQUEST_BYTES)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if request.abi_version != 1
            || request.name.is_empty()
            || !valid_digest(&request.plan_sha256)
            || !valid_digest(&request.state_sha256)
        {
            return Err(INVALID_ARGUMENT);
        }
        if !request.keys.is_empty() {
            return Err(INVALID_ARGUMENT);
        }

        let _work = Work::reserve()?;
        let plan_bytes = unsafe { native_ffi::input(plan, plan_len, MAX_BYTES)? };
        let snapshot_bytes =
            unsafe { native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)? };
        let AdmittedSnapshot { plan, state, .. } = admit_snapshot(
            SnapshotRead::RootCell,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            std::iter::empty(),
        )?;

        let (_, selected) = typed_state_path(&plan.state, &state.data, &request.name, &[])
            .map_err(|_| INVALID_ARGUMENT)?;
        let declaration = plan
            .state
            .iter()
            .find(|declaration| declaration.name == request.name)
            .ok_or(INVALID_ARGUMENT)?;
        let value = root_cell_value(declaration, &selected)?;
        let response = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "kind": "cell",
            "value": value,
        }))
        .map_err(|_| INTERNAL)?;
        let result = native_ffi::service_public_bytes(response)?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}

/// Read the head of a typed List from an authenticated, canonical state snapshot.
/// The request, plan, and snapshot pointers follow the same safety contract as
/// `noctium_ledger_collection_page`.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_ledger_list_head(
    request: *const u8,
    request_len: usize,
    plan: *const u8,
    plan_len: usize,
    snapshot: *const u8,
    snapshot_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { native_ffi::output(out_result)? };

        let request: SnapshotReadRequest = serde_json::from_slice(unsafe {
            native_ffi::input(request, request_len, MAX_REQUEST_BYTES)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if request.abi_version != 1
            || request.name.is_empty()
            || !valid_digest(&request.plan_sha256)
            || !valid_digest(&request.state_sha256)
        {
            return Err(INVALID_ARGUMENT);
        }
        if request.keys.len() > MAX_KEYS {
            return Err(LIMIT);
        }

        let _work = Work::reserve()?;
        let plan_bytes = unsafe { native_ffi::input(plan, plan_len, MAX_BYTES)? };
        let snapshot_bytes =
            unsafe { native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)? };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::Collection,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let (final_schema, selected) =
            typed_state_path(&plan.state, &state.data, &request.name, &keys)
                .map_err(|_| INVALID_ARGUMENT)?;
        let Some(CollectionSchema::List { element }) = collection_schema(final_schema)? else {
            return Err(INVALID_ARGUMENT);
        };
        let result = list_head(&selected, &element)?;
        let result =
            native_ffi::service_public_bytes(serde_json::to_vec(&result).map_err(|_| INTERNAL)?)?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}

/// Read the size of a typed Map, Set, or List from an authenticated, canonical state snapshot.
/// The request, plan, and snapshot pointers follow the same safety contract as
/// `noctium_ledger_collection_page`.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_ledger_collection_size(
    request: *const u8,
    request_len: usize,
    plan: *const u8,
    plan_len: usize,
    snapshot: *const u8,
    snapshot_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { native_ffi::output(out_result)? };

        let request: SnapshotReadRequest = serde_json::from_slice(unsafe {
            native_ffi::input(request, request_len, MAX_REQUEST_BYTES)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if request.abi_version != 1
            || request.name.is_empty()
            || !valid_digest(&request.plan_sha256)
            || !valid_digest(&request.state_sha256)
        {
            return Err(INVALID_ARGUMENT);
        }
        if request.keys.len() > MAX_KEYS {
            return Err(LIMIT);
        }

        let _work = Work::reserve()?;
        let plan_bytes = unsafe { native_ffi::input(plan, plan_len, MAX_BYTES)? };
        let snapshot_bytes =
            unsafe { native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)? };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::Collection,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let (final_schema, selected) =
            typed_state_path(&plan.state, &state.data, &request.name, &keys)
                .map_err(|_| INVALID_ARGUMENT)?;
        let declaration = plan
            .state
            .iter()
            .find(|declaration| declaration.name == request.name)
            .ok_or(INVALID_ARGUMENT)?;
        let size_schema = if declaration.kind.get("tree").is_some() {
            let bytes32_parents = keys
                .iter()
                .all(|key| key.scalar_type() == ScalarType::Bytes32);
            crate::ledger_schema::trees::validate_tree_schema(
                final_schema,
                keys.len(),
                bytes32_parents,
            )
            .map_err(|_| INVALID_ARGUMENT)?;
            if final_schema.get("map").is_some() || final_schema.get("numberedSet").is_some() {
                CollectionSizeSchema::Map
            } else if final_schema.get("set").is_some() {
                CollectionSizeSchema::Set
            } else if final_schema.get("list").is_some() {
                let Some(CollectionSchema::List { element }) = collection_schema(final_schema)?
                else {
                    return Err(INVALID_ARGUMENT);
                };
                CollectionSizeSchema::List(element)
            } else {
                return Err(INVALID_ARGUMENT);
            }
        } else {
            match collection_schema(final_schema)? {
                Some(CollectionSchema::Map { .. }) => CollectionSizeSchema::Map,
                Some(CollectionSchema::Set { .. }) => CollectionSizeSchema::Set,
                Some(CollectionSchema::List { element }) => CollectionSizeSchema::List(element),
                None => return Err(INVALID_ARGUMENT),
            }
        };
        let result = collection_size(numbered_entries(final_schema, &selected)?, size_schema)?;
        let result =
            native_ffi::service_public_bytes(serde_json::to_vec(&result).map_err(|_| INTERNAL)?)?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}

/// Look up one value in a typed Map from an authenticated, canonical state snapshot.
/// Schema 2 plans support only a root Map from Native to Bool.
/// The request, plan, and snapshot pointers follow the same safety contract as
/// `noctium_ledger_collection_page`.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_ledger_map_lookup(
    request: *const u8,
    request_len: usize,
    plan: *const u8,
    plan_len: usize,
    snapshot: *const u8,
    snapshot_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { native_ffi::output(out_result)? };

        let request: MapLookupRequest = serde_json::from_slice(unsafe {
            native_ffi::input(request, request_len, MAX_REQUEST_BYTES)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if request.abi_version != 1
            || request.name.is_empty()
            || !valid_digest(&request.plan_sha256)
            || !valid_digest(&request.state_sha256)
        {
            return Err(INVALID_ARGUMENT);
        }
        if request.keys.len() > MAX_KEYS {
            return Err(LIMIT);
        }

        let _work = Work::reserve()?;
        let plan_bytes = unsafe { native_ffi::input(plan, plan_len, MAX_BYTES)? };
        let snapshot_bytes =
            unsafe { native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)? };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::MapLookup,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        if !plan.circuit.shared_bindings.is_empty()
            && (!keys.is_empty()
                || !plan.state.iter().any(|decl| {
                    decl.name == request.name && decl.kind == json!({"map":["Native","Bool"]})
                }))
        {
            return Err(INVALID_ARGUMENT);
        }

        let (final_schema, selected) =
            typed_state_path(&plan.state, &state.data, &request.name, &keys)
                .map_err(|_| INVALID_ARGUMENT)?;
        let Some(CollectionSchema::Map {
            key: key_schema,
            value: value_schema,
        }) = collection_schema(final_schema)?
        else {
            return Err(INVALID_ARGUMENT);
        };
        let result = collection_map_lookup(
            numbered_entries(final_schema, &selected)?,
            &key_schema,
            &value_schema,
            &request.key,
        )?;
        let result =
            native_ffi::service_public_bytes(serde_json::to_vec(&result).map_err(|_| INTERNAL)?)?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}

/// Check whether one key is present in a typed Set from an authenticated, canonical state snapshot.
/// The request, plan, and snapshot pointers follow the same safety contract as
/// `noctium_ledger_map_lookup`.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_ledger_set_member(
    request: *const u8,
    request_len: usize,
    plan: *const u8,
    plan_len: usize,
    snapshot: *const u8,
    snapshot_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { native_ffi::output(out_result)? };

        let request: MapLookupRequest = serde_json::from_slice(unsafe {
            native_ffi::input(request, request_len, MAX_REQUEST_BYTES)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if request.abi_version != 1
            || request.name.is_empty()
            || !valid_digest(&request.plan_sha256)
            || !valid_digest(&request.state_sha256)
        {
            return Err(INVALID_ARGUMENT);
        }
        if request.keys.len() > MAX_KEYS {
            return Err(LIMIT);
        }

        let _work = Work::reserve()?;
        let plan_bytes = unsafe { native_ffi::input(plan, plan_len, MAX_BYTES)? };
        let snapshot_bytes =
            unsafe { native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)? };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::Collection,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let (final_schema, selected) =
            typed_state_path(&plan.state, &state.data, &request.name, &keys)
                .map_err(|_| INVALID_ARGUMENT)?;
        let Some(CollectionSchema::Set { key: key_schema }) = collection_schema(final_schema)?
        else {
            return Err(INVALID_ARGUMENT);
        };
        let lookup_key = collection_map_key(&key_schema, &request.key)?;
        let StateValue::Map(set) = &*selected else {
            return Err(INVALID_ARGUMENT);
        };
        let member = match set.get(&lookup_key) {
            Some(value) if matches!(*value, StateValue::Null) => true,
            Some(_) => return Err(INVALID_ARGUMENT),
            None => false,
        };
        let result = json!({
            "abiVersion": 1,
            "kind": "setMember",
            "member": member
        });
        let result =
            native_ffi::service_public_bytes(serde_json::to_vec(&result).map_err(|_| INTERNAL)?)?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}
