//! Bounded native ABI for collection pages and paths in a pinned state snapshot.
use crate::{
    Db, ScalarType, StateDecl, Value,
    aggregates::Schema,
    artifacts,
    merkle::{
        MerkleTreeSnapshot, merkle_curve_leaf_hash, merkle_fab_leaf_hash, merkle_tree_at,
        merkle_tree_at_node, typed_state_path,
    },
    native_ffi::{
        self, INTERNAL, INVALID_ARGUMENT, LIMIT, MAX_BYTES, MAX_CONTRACT_STATE_BYTES, Work,
    },
};
use base_crypto::fab::AlignedValue;
use onchain_runtime::state::{ContractState, StateValue};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use std::collections::BTreeMap;
use storage::arena::Sp;
use transient_crypto::merkle_tree::{MerklePathEntry, leaf_hash};

const MAX_REQUEST_BYTES: usize = 65_536;
const MAX_KEYS: usize = 12;
const MAX_OFFSET: usize = 1_048_576;
const MAX_PAGE_SIZE: usize = 64;
const MAX_ROOT_WIDTH: usize = 16;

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
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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

// A read needs only the state declarations, even if the plan uses newer execution opcodes.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct ReadPlan {
    schema_version: u32,
    target: Option<String>,
    target_profile: Option<Json>,
    #[serde(default)]
    opaque_bytes_codec: Option<String>,
    state: Vec<StateDecl>,
    #[serde(default)]
    circuit: Json,
    #[serde(default)]
    reads: Vec<Json>,
    #[serde(default)]
    returns: Vec<Json>,
    #[serde(default)]
    return_views: Vec<Json>,
    // Preserve metadata outside the lightweight read schema. Target 330 V2
    // snapshots reparse the full Plan and run the shared strict validator.
    #[serde(flatten)]
    extra: BTreeMap<String, Json>,
    #[serde(skip)]
    v2_plan: Option<crate::Plan>,
}

fn read_plan_uses_opaque_bytes(plan: &ReadPlan) -> bool {
    let direct = |item: &Json| item.get("type").and_then(Json::as_str) == Some("OpaqueBytes");
    crate::stored_opaque_bytes(&plan.state)
        || plan.circuit.get("inputs").and_then(Json::as_array)
            .is_some_and(|items| items.iter().any(direct))
        || plan.circuit.get("outputs").and_then(Json::as_array)
            .is_some_and(|items| items.iter().any(direct))
        || plan.reads.iter().any(|item| direct(item)
            || item.get("schema").is_some_and(crate::json_uses_opaque_bytes))
        || plan.returns.iter().any(direct)
        || plan.return_views.iter().any(|item| item.get("schema")
            .is_some_and(crate::json_uses_opaque_bytes))
}

fn valid_digest(value: &str) -> bool {
    value.len() == 64
        && value
            .bytes()
            .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
}

fn decode_state(bytes: &[u8]) -> Result<ContractState<Db>, i32> {
    let state: ContractState<Db> = tagged_deserialize(bytes).map_err(|_| INVALID_ARGUMENT)?;
    let mut canonical = Vec::new();
    tagged_serialize(&state, &mut canonical).map_err(|_| INTERNAL)?;
    if canonical != bytes {
        return Err(INVALID_ARGUMENT);
    }
    Ok(state)
}

struct AdmittedSnapshot {
    plan: ReadPlan,
    state: ContractState<Db>,
    keys: Vec<Value>,
}

enum SnapshotRead {
    SchemaV1,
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

    let mut plan: ReadPlan = serde_json::from_slice(plan_bytes).map_err(|_| INVALID_ARGUMENT)?;
    let paged_opaque_v2 = plan.extra.contains_key("pagedOpaqueV2");
    if paged_opaque_v2 {
        const KNOWN_PLAN_FIELDS: &[&str] = &[
            "nativeCircuitFile",
            "contractName",
            "entrypoint",
            "operations",
            "callInputs",
            "constructor",
            "guards",
            "nativeRelation",
            "pagedOpaqueV2",
        ];
        if plan.extra.keys().any(|field| {
            !KNOWN_PLAN_FIELDS.contains(&field.as_str())
                || field == "pagedOpaque"
                || field == "publishPagedOpaque"
        }) {
            return Err(INVALID_ARGUMENT);
        }
        let parsed: crate::Plan =
            serde_json::from_slice(plan_bytes).map_err(|_| INVALID_ARGUMENT)?;
        if parsed.paged_opaque_v2.len() != 1
            || crate::validate_opaque_bytes_codec(&parsed).is_err()
        {
            return Err(INVALID_ARGUMENT);
        }
        plan.v2_plan = Some(parsed);
    }
    let uses_opaque_bytes = read_plan_uses_opaque_bytes(&plan);
    crate::validate_opaque_bytes_codec_marker(plan.opaque_bytes_codec.as_deref(),
        uses_opaque_bytes).map_err(|_| INVALID_ARGUMENT)?;
    if uses_opaque_bytes != plan.opaque_bytes_codec.is_some() {
        return Err(INVALID_ARGUMENT);
    }
    if !crate::profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()) {
        return Err(INVALID_ARGUMENT);
    }
    match (plan.schema_version, read) {
        (1, SnapshotRead::SchemaV1) => {}
        (1, SnapshotRead::RootCell | SnapshotRead::MapLookup) => {
            if plan.circuit.get("sharedBindings").is_some_and(|bindings| {
                !bindings.as_array().is_some_and(Vec::is_empty)
            }) {
                return Err(INVALID_ARGUMENT);
            }
        }
        // Schema 2 carries circuit bindings the lightweight read schema cannot validate.
        (2, SnapshotRead::RootCell | SnapshotRead::MapLookup) if !paged_opaque_v2 => {
            let parsed: crate::Plan =
                serde_json::from_slice(plan_bytes).map_err(|_| INVALID_ARGUMENT)?;
            crate::validate_environment_schema(&parsed).map_err(|_| INVALID_ARGUMENT)?;
        }
        _ => return Err(INVALID_ARGUMENT),
    }
    if plan.state.len() > MAX_ROOT_WIDTH {
        return Err(LIMIT);
    }

    let keys = keys
        .map(|(ty, value)| crate::input_value(ty, value).map_err(|_| INVALID_ARGUMENT))
        .collect::<Result<Vec<_>, _>>()?;
    let state = decode_state(snapshot_bytes)?;
    let StateValue::Array(root) = state.data.get_ref() else {
        return Err(INVALID_ARGUMENT);
    };
    if root.len() > MAX_ROOT_WIDTH {
        return Err(LIMIT);
    }
    if let Some(v2_plan) = &plan.v2_plan {
        if crate::validate_declared_opaque_bytes_state(v2_plan, &state.data).is_err() {
            return Err(INVALID_ARGUMENT);
        }
    } else if crate::validate_opaque_bytes_state(
        plan.opaque_bytes_codec.as_deref(),
        crate::stored_opaque_bytes(&plan.state),
        plan.state.len(),
        &state.data,
    )
    .is_err()
    {
        return Err(INVALID_ARGUMENT);
    }
    if root.len() != plan.state.len()
        + usize::from(crate::stored_opaque_bytes(&plan.state) && plan.v2_plan.is_none())
    {
        return Err(INVALID_ARGUMENT);
    }

    Ok(AdmittedSnapshot { plan, state, keys })
}

fn counter_value(node: &StateValue<Db>) -> Result<u64, i32> {
    let StateValue::Cell(value) = node else {
        return Err(INVALID_ARGUMENT);
    };
    let Value::UInt { number, .. } =
        crate::decode_state_cell(value, "UIntRange<18446744073709551616>", "u64")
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
    let cell_alignment =
        crate::declared_cell_alignment(declaration).map_err(|_| INVALID_ARGUMENT)?;
    let kind = declaration.kind.as_object().ok_or(INVALID_ARGUMENT)?;
    if kind.len() != 1 {
        return Err(INVALID_ARGUMENT);
    }

    if let Some(ty) = kind.get("cell").and_then(Json::as_str) {
        let parsed = crate::ScalarType::parse(ty).map_err(|_| INVALID_ARGUMENT)?;
        let alignment = match cell_alignment {
            Some(alignment) => alignment.to_owned(),
            None if parsed == ScalarType::OpaqueString => "compress".to_owned(),
            None => crate::scalar_storage_alignment(&parsed),
        };
        return crate::decode_state_cell(value, ty, &alignment)
            .map(|value| value.public_json())
            .map_err(|_| INVALID_ARGUMENT);
    }

    if kind.get("opaqueString") == Some(&Json::Bool(true)) {
        if cell_alignment.is_some() {
            return Err(INVALID_ARGUMENT);
        }
        return crate::decode_state_cell(value, "OpaqueString", "compress")
            .map(|value| value.public_json())
            .map_err(|_| INVALID_ARGUMENT);
    }

    if let Some(tree) = kind.get("tree") {
        if cell_alignment.is_some() {
            return Err(INVALID_ARGUMENT);
        }
        crate::validate_tree_schema(tree, 0, true).map_err(|_| INVALID_ARGUMENT)?;
        let tree = tree
            .as_object()
            .filter(|tree| tree.len() == 1)
            .ok_or(INVALID_ARGUMENT)?;
        if let Some(ty) = tree.get("scalar").and_then(Json::as_str) {
            let parsed = crate::validate_tree_scalar_type(ty).map_err(|_| INVALID_ARGUMENT)?;
            return crate::decode_state_cell(
                value,
                ty,
                &crate::scalar_storage_alignment(&parsed),
            )
            .map(|value| value.public_json())
            .map_err(|_| INVALID_ARGUMENT);
        }
        if let Some(schema) = tree.get("composite") {
            let schema =
                crate::checked_cell_record_schema(schema).map_err(|_| INVALID_ARGUMENT)?;
            let values = crate::decode_record_value(&schema, value).map_err(|_| INVALID_ARGUMENT)?;
            return record_values_json(&schema, &values);
        }
    }

    Err(INVALID_ARGUMENT)
}

fn admitted_state_path<'a>(
    plan: &'a ReadPlan,
    state: &crate::ChargedState<Db>,
    name: &str,
    keys: &[Value],
) -> anyhow::Result<(&'a Json, Sp<StateValue<Db>>)> {
    if let Some(v2_plan) = &plan.v2_plan {
        crate::merkle::typed_state_path_with_v2_plan(v2_plan, state, name, keys)
    } else {
        typed_state_path(&plan.state, state, name, keys)
    }
}

fn admitted_root_cell_value(
    plan: &ReadPlan,
    state: &crate::ChargedState<Db>,
    declaration: &StateDecl,
    node: &StateValue<Db>,
) -> Result<Json, i32> {
    #[cfg(feature = "zkir-330")]
    if let Some(v2_plan) = &plan.v2_plan {
        let binding = v2_plan
            .paged_opaque_v2
            .first()
            .ok_or(INVALID_ARGUMENT)?;
        if declaration.name != binding.root {
            return root_cell_value(declaration, node);
        }
        let slot = v2_plan
            .state
            .iter()
            .position(|item| item.name == binding.root)
            .ok_or(INVALID_ARGUMENT)?;
        return crate::opaque_paged::read_declared(v2_plan, state, slot)
            .map_err(|_| INVALID_ARGUMENT)?
            .map(|value| value.public_json())
            .ok_or(INVALID_ARGUMENT);
    }
    #[cfg(not(feature = "zkir-330"))]
    {
        let _ = state;
        if plan.v2_plan.is_some() {
            return Err(INVALID_ARGUMENT);
        }
    }
    root_cell_value(declaration, node)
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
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
    Record(crate::CheckedRecordSchema),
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

fn collection_record_key_schema(key: &Json) -> Result<crate::CheckedRecordSchema, i32> {
    let record = crate::ordinary_record_key_schema(key).ok_or(INVALID_ARGUMENT)?;
    let schema = crate::checked_typed_record_schema(record).map_err(|_| INVALID_ARGUMENT)?;
    if schema
        .fields
        .iter()
        .any(|field| field.ty == ScalarType::JubjubPoint)
    {
        return Err(INVALID_ARGUMENT);
    }
    Ok(schema)
}

fn collection_schema(schema: &Json) -> Result<Option<CollectionSchema>, i32> {
    if let Some(set) = schema.get("set") {
        let key = if let Some(key_name) = set.as_str() {
            let key_name = key_name.to_owned();
            let ty = crate::ledger_key_type(&Json::String(key_name.clone()))
                .map_err(|_| INVALID_ARGUMENT)?;
            CollectionValueSchema::Scalar { ty, name: key_name }
        } else {
            let record = set
                .as_object()
                .filter(|fields| fields.len() == 1)
                .and_then(|fields| fields.get("composite"))
                .ok_or(INVALID_ARGUMENT)?;
            let schema = if crate::is_shielded_coin_record_schema(record) {
                crate::checked_record_schema(record).map_err(|_| INVALID_ARGUMENT)?
            } else {
                collection_record_key_schema(set)?
            };
            CollectionValueSchema::Record(schema)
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
            let ty = crate::ledger_key_type(&Json::String(key_name.clone()))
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
                    ty: crate::validate_tree_scalar_type(name).map_err(|_| INVALID_ARGUMENT)?,
                    name: name.to_owned(),
                }
            } else {
                let record = descriptor.get("composite").ok_or(INVALID_ARGUMENT)?;
                CollectionValueSchema::Record(
                    crate::checked_typed_record_schema(record).map_err(|_| INVALID_ARGUMENT)?,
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
                ty: crate::validate_tree_scalar_type(name).map_err(|_| INVALID_ARGUMENT)?,
                name: name.to_owned(),
            }
        } else {
            let record = element.get("composite").ok_or(INVALID_ARGUMENT)?;
            CollectionValueSchema::Record(
                crate::checked_list_record_schema(record).map_err(|_| INVALID_ARGUMENT)?,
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
            crate::decode_state_cell(value, name, &crate::scalar_storage_alignment(ty))
                .map(|_| ())
                .map_err(|_| INVALID_ARGUMENT)
        }
        CollectionValueSchema::Record(schema) => {
            let values = crate::decode_record_value(schema, value).map_err(|_| INVALID_ARGUMENT)?;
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
            crate::decode_state_cell(value, name, &crate::scalar_storage_alignment(ty))
                .map(|value| value.public_json())
                .map_err(|_| INVALID_ARGUMENT)
        }
        CollectionValueSchema::Record(record_schema) => {
            let values =
                crate::decode_record_value(record_schema, value).map_err(|_| INVALID_ARGUMENT)?;
            record_values_json(record_schema, &values)
        }
    }
}

fn collection_map_key(key: &CollectionValueSchema, value: &Json) -> Result<AlignedValue, i32> {
    match key {
        CollectionValueSchema::Scalar { ty, name } => {
            let value = crate::input_value(name, value).map_err(|_| INVALID_ARGUMENT)?;
            crate::aligned(&value, crate::key_alignment(ty).as_ref())
                .map_err(|_| INVALID_ARGUMENT)
        }
        CollectionValueSchema::Record(schema) => {
            let values = crate::record_values_from_json(schema, value)
                .map_err(|_| INVALID_ARGUMENT)?;
            crate::aligned_record_value(schema, &values).map_err(|_| INVALID_ARGUMENT)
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

fn record_values_json(schema: &crate::CheckedRecordSchema, values: &[Value]) -> Result<Json, i32> {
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
        #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
        Value::Foreign(value) => value.to_bytes().map_err(|_| INVALID_ARGUMENT),
        Value::OpaqueBytes(_)
        | Value::OpaqueString(_)
        | Value::JubjubScalar(_)
        | Value::JubjubPoint(_) => Err(INVALID_ARGUMENT),
    }
}

fn qualified_coin_key_order(values: &[Value]) -> Result<Vec<u8>, i32> {
    let [
        Value::Bytes(nonce),
        Value::Bytes(color),
        Value::UInt { number, .. },
        Value::UInt {
            number: mt_index, ..
        },
    ] = values
    else {
        return Err(INVALID_ARGUMENT);
    };
    if nonce.len() != 32 || color.len() != 32 {
        return Err(INVALID_ARGUMENT);
    }
    let mut order = Vec::with_capacity(88);
    order.extend_from_slice(nonce);
    order.extend_from_slice(color);
    let number = u128::try_from(number.clone()).map_err(|_| INVALID_ARGUMENT)?;
    let mt_index = u64::try_from(mt_index.clone()).map_err(|_| INVALID_ARGUMENT)?;
    order.extend_from_slice(&number.to_be_bytes());
    order.extend_from_slice(&mt_index.to_be_bytes());
    Ok(order)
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
                let key = crate::decode_state_cell(key, name, crate::key_alignment(ty).as_ref())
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
                    crate::decode_record_value(record_schema, key).map_err(|_| INVALID_ARGUMENT)?;
                let order = if record_schema.shielded_coin {
                    qualified_coin_key_order(&values)?
                } else {
                    let mut order = Vec::new();
                    for value in &values {
                        order.extend(key_order(value)?);
                    }
                    order
                };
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
            crate::decode_state_cell(count, "UIntRange<18446744073709551616>", "u64")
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

fn list_head(
    state: &StateValue<Db>,
    element_schema: &CollectionValueSchema,
) -> Result<Json, i32> {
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
    native_ffi::guard(|| {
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
        let snapshot_bytes = unsafe {
            native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)?
        };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::SchemaV1,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let page = if request.merkle_path.is_none() {
            let (final_schema, selected) =
                admitted_state_path(&plan, &state.data, &request.name, &keys)
                    .map_err(|_| INVALID_ARGUMENT)?;
            match collection_schema(final_schema)? {
                Some(schema) => {
                    let offset = request.offset.ok_or(INVALID_ARGUMENT)?;
                    let limit = request.limit.ok_or(INVALID_ARGUMENT)?;
                    match &schema {
                        CollectionSchema::List { element } => {
                            list_page(&selected, element, offset, limit)?
                        }
                        _ => collection_page(&selected, &schema, offset, limit)?,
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
            let tree = if let Some(v2_plan) = &plan.v2_plan {
                crate::merkle::merkle_tree_at_with_v2_plan(
                    v2_plan, &state.data, &request.name, &keys,
                )
            } else {
                merkle_tree_at(&plan.state, &state.data, &request.name, &keys)
            }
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
    use storage::{arena::Sp, storage::HashMap};
    use transient_crypto::curve::Fr;

    const RAW_VALUE_BYTES: usize = 1_048_576;
    const MAX_COMPRESSED_RAW_CHUNK: usize = 32_700;

    fn plan_json() -> Json {
        let mut plan = json!({
            "schemaVersion":1,
            "target":crate::profile::NAME,
            "targetProfile":crate::profile::target_json(),
            "opaqueBytesCodec":"suffix-01-v1",
            "entrypoint":"read",
            "circuit":{"inputs":[],"outputs":[]},
            "state":[{"name":"bytes","kind":{"cell":"OpaqueBytes"}}],
            "operations":[],"reads":[]
        });
        #[cfg(feature = "zkir-330")]
        {
            plan["nativeRelation"] = json!({
                "version":{"major":3,"minor":3},
                "do_communications_commitment":true,
                "instructions":[],"inputs":[],"outputs":[]
            });
        }
        plan
    }

    #[cfg(feature = "zkir-330")]
    fn paged_v2_plan_json() -> Json {
        json!({
            "schemaVersion":1,
            "target":crate::profile::NAME,
            "targetProfile":crate::profile::target_json(),
            "opaqueBytesCodec":"suffix-01-v1",
            "pagedOpaqueV2":[{
                "root":"root", "pages":"pages", "marker":"published",
                "owner":"owner", "ownerIsContract":"ownerKind", "session":"session",
                "cursor":"cursor", "logicalLength":"logicalLength", "lane0":"lane0",
                "lane1":"lane1", "lane2":"lane2",
                "pendingRatePresent":"pendingRatePresent", "pendingRateField":"pendingRateField",
                "rawCarry":"rawCarry", "carryLength":"carryLength", "expectedRoot":"expectedRoot",
                "layout":"opaque-bytes-full-width-stream-v2"
            }],
            "entrypoint":"stream",
            "circuit":{"inputs":[],"outputs":[]},
            "state":[
                {"name":"root","kind":{"cell":"OpaqueBytes"}},
                {"name":"pages","kind":{"map":["Native","Bytes<1023>"]}},
                {"name":"published","kind":{"cell":"Bool"}},
                {"name":"owner","kind":{"cell":"Bytes<32>"}},
                {"name":"ownerKind","kind":{"cell":"Bool"}},
                {"name":"session","kind":{"cell":"Bytes<32>"}},
                {"name":"cursor","kind":{"cell":"UIntRange<18446744073709551616>"}},
                {"name":"logicalLength","kind":{"cell":"UIntRange<18446744073709551616>"}},
                {"name":"lane0","kind":{"cell":"Native"}},
                {"name":"lane1","kind":{"cell":"Native"}},
                {"name":"lane2","kind":{"cell":"Native"}},
                {"name":"pendingRatePresent","kind":{"cell":"Bool"}},
                {"name":"pendingRateField","kind":{"cell":"Native"}},
                {"name":"rawCarry","kind":{"cell":"Bytes<30>"}},
                {"name":"carryLength","kind":{"cell":"UIntRange<256>"}},
                {"name":"expectedRoot","kind":{"cell":"Native"}}
            ],
            "operations":[],"reads":[],
            "nativeRelation":{
                "version":{"major":3,"minor":3},
                "do_communications_commitment":true,
                "instructions":[],"inputs":[],"outputs":[]
            }
        })
    }

    #[cfg(feature = "zkir-330")]
    fn paged_v2_config() -> std::collections::BTreeMap<String, Json> {
        let bytes = |length| json!({"kind":"bytes","values":vec![0u8; length]});
        std::collections::BTreeMap::from([
            ("root".into(), json!({"kind":"opaqueBytes","values":[]})),
            ("pages".into(), json!([])),
            ("published".into(), json!(false)),
            ("owner".into(), bytes(32)),
            ("ownerKind".into(), json!(false)),
            ("session".into(), bytes(32)),
            ("cursor".into(), json!("0")),
            ("logicalLength".into(), json!("0")),
            ("lane0".into(), json!("0")),
            ("lane1".into(), json!("0")),
            ("lane2".into(), json!("0")),
            ("pendingRatePresent".into(), json!(false)),
            ("pendingRateField".into(), json!("0")),
            ("rawCarry".into(), bytes(30)),
            ("carryLength".into(), json!("0")),
            ("expectedRoot".into(), json!("0")),
        ])
    }

    #[cfg(feature = "zkir-330")]
    fn published_v2_state(plan: &Plan) -> crate::ChargedState<Db> {
        const RAW_LENGTH: usize = 1_048_576;
        const PAGE_WIDTH: usize = 1_023;
        const STAGE_WIDTH: usize = 4 * PAGE_WIDTH;
        // The published value starts with the final 1,024 bytes, followed by
        // stages 255 through 0, preserving chunk order inside each stage.
        let mut raw = vec![0; RAW_LENGTH];
        let stage_zero_start = RAW_LENGTH - STAGE_WIDTH;
        // Distinct bytes in chunks 0 and 3 catch within-stage page reversal.
        raw[stage_zero_start + 30] = 5;
        raw[stage_zero_start + 3 * PAGE_WIDTH + 100] = 7;
        let root_field = crate::opaque_paged::transcript(&raw).unwrap();
        let mut pages = HashMap::new();
        for stage in 0..256 {
            let stage_start = RAW_LENGTH - (stage + 1) * STAGE_WIDTH;
            for offset in 0..4 {
                let start = stage_start + offset * PAGE_WIDTH;
                let page = StateValue::Cell(Sp::new(
                    crate::aligned(
                        &Value::Bytes(raw[start..start + PAGE_WIDTH].to_vec()),
                        "bytes:1023",
                    )
                    .unwrap(),
                ));
                let index = stage * 4 + offset;
                pages = pages.insert(crate::field_value(Fr::from(index as u64)), page);
            }
        }
        for offset in 0..4 {
            let start = offset * 256;
            let mut page = raw[start..start + 256].to_vec();
            page.resize(PAGE_WIDTH, 0);
            pages = pages.insert(
                crate::field_value(Fr::from((1_024 + offset) as u64)),
                StateValue::Cell(Sp::new(
                    crate::aligned(&Value::Bytes(page), "bytes:1023").unwrap(),
                )),
            );
        }
        let cell = |value: &Value, alignment: &str| {
            StateValue::Cell(Sp::new(crate::aligned(value, alignment).unwrap()))
        };
        let cursor = crate::input_value(
            "UIntRange<18446744073709551616>",
            &json!("256"),
        )
        .unwrap();
        let length = crate::input_value(
            "UIntRange<18446744073709551616>",
            &json!(RAW_LENGTH.to_string()),
        )
        .unwrap();
        let carry_length = crate::input_value("UIntRange<256>", &json!("30")).unwrap();
        let initial = crate::create_state(plan, &paged_v2_config()).unwrap();
        let StateValue::Array(root) = initial.get_ref() else {
            panic!("V2 state must be an Array")
        };
        let values = root
            .insert(0, cell(&Value::Native(root_field), "field"))
            .unwrap()
            .insert(1, StateValue::Map(pages))
            .unwrap()
            .insert(2, cell(&Value::Bool(true), "field"))
            .unwrap()
            .insert(3, cell(&Value::Bytes(vec![1; 32]), "bytes32"))
            .unwrap()
            .insert(4, cell(&Value::Bool(false), "field"))
            .unwrap()
            .insert(5, cell(&Value::Bytes(vec![1; 32]), "bytes32"))
            .unwrap()
            .insert(6, cell(&cursor, "field"))
            .unwrap()
            .insert(7, cell(&length, "field"))
            .unwrap()
            .insert(8, cell(&Value::Native(Fr::from(0u64)), "field"))
            .unwrap()
            .insert(9, cell(&Value::Native(Fr::from(0u64)), "field"))
            .unwrap()
            .insert(10, cell(&Value::Native(Fr::from(0u64)), "field"))
            .unwrap()
            .insert(11, cell(&Value::Bool(true), "field"))
            .unwrap()
            .insert(12, cell(&Value::Native(Fr::from(0u64)), "field"))
            .unwrap()
            .insert(13, cell(&Value::Bytes(vec![0; 30]), "bytes:30"))
            .unwrap()
            .insert(14, cell(&carry_length, "field"))
            .unwrap()
            .insert(15, cell(&Value::Native(root_field), "field"))
            .unwrap();
        crate::ChargedState::new(StateValue::Array(values))
    }

    fn snapshot(data: crate::ChargedState<Db>) -> Vec<u8> {
        let mut state = ContractState::<Db>::default();
        state.data = data;
        let mut bytes = Vec::new();
        tagged_serialize(&state, &mut bytes).unwrap();
        bytes
    }

    fn result_json(token: u64) -> Json {
        let mut length = 0;
        assert_eq!(
            unsafe { crate::native_ffi::noctium_native_result_length(token, &mut length) },
            0,
        );
        let mut bytes = vec![0; length];
        let mut written = 0;
        assert_eq!(
            unsafe {
                crate::native_ffi::noctium_native_result_copy(
                    token,
                    bytes.as_mut_ptr(),
                    bytes.len(),
                    &mut written,
                )
            },
            0,
        );
        assert_eq!(written, length);
        assert_eq!(crate::native_ffi::noctium_native_result_free(token), 0);
        serde_json::from_slice(&bytes).unwrap()
    }

    fn call_cell_get(plan: &[u8], state: &[u8], name: &str) -> Json {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(plan),
            "stateSha256": artifacts::digest(state),
            "name": name,
            "keys": []
        }))
        .unwrap();
        let mut token = 0;
        assert_eq!(
            unsafe {
                noctium_ledger_cell_get(
                    request.as_ptr(),
                    request.len(),
                    plan.as_ptr(),
                    plan.len(),
                    state.as_ptr(),
                    state.len(),
                    &mut token,
                )
            },
            0,
        );
        result_json(token)
    }

    fn call_collection_size(plan: &[u8], state: &[u8], name: &str) -> Json {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(plan),
            "stateSha256": artifacts::digest(state),
            "name": name,
            "keys": []
        }))
        .unwrap();
        let mut token = 0;
        assert_eq!(
            unsafe {
                noctium_ledger_collection_size(
                    request.as_ptr(),
                    request.len(),
                    plan.as_ptr(),
                    plan.len(),
                    state.as_ptr(),
                    state.len(),
                    &mut token,
                )
            },
            0,
        );
        result_json(token)
    }

    fn call_map_lookup(plan: &[u8], state: &[u8], name: &str, key: Json) -> Json {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(plan),
            "stateSha256": artifacts::digest(state),
            "name": name,
            "keys": [],
            "key": key
        }))
        .unwrap();
        let mut token = 0;
        assert_eq!(
            unsafe {
                noctium_ledger_map_lookup(
                    request.as_ptr(),
                    request.len(),
                    plan.as_ptr(),
                    plan.len(),
                    state.as_ptr(),
                    state.len(),
                    &mut token,
                )
            },
            0,
        );
        result_json(token)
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
        #[cfg(feature = "zkir-330")]
        let opaque_bytes_sidecar = crate::opaque_paged::initial_sidecar();
        #[cfg(not(feature = "zkir-330"))]
        let opaque_bytes_sidecar = StateValue::Cell(Sp::new(crate::field_value(Fr::from(
            0x4e4f435449554d01u64,
        ))));
        let slots = vec![
            StateValue::Cell(Sp::new(AlignedValue::from(3u64))),
            StateValue::Map(pages),
            StateValue::Cell(Sp::new(AlignedValue::from(1u64))),
            opaque_bytes_sidecar,
        ];

        let state = snapshot(crate::ChargedState::new(StateValue::Array(slots.into())));
        assert!(state.len() > MAX_BYTES);
        assert!(state.len() <= MAX_CONTRACT_STATE_BYTES);
        assert!(unsafe { native_ffi::input(state.as_ptr(), state.len(), MAX_BYTES) }.is_err());
        assert!(unsafe {
            native_ffi::input(state.as_ptr(), state.len(), MAX_CONTRACT_STATE_BYTES)
        }
        .is_ok());

        let mut plan_json = plan_json();
        plan_json["state"] = json!([
            {"name":"pageCount", "kind":{"cell":"Native"}},
            {"name":"pages", "kind":{"map":["Native", "OpaqueBytes"]}},
            {"name":"activeVersion", "kind":{"cell":"Native"}}
        ]);
        let plan_bytes = serde_json::to_vec(&plan_json).unwrap();
        let admitted = admit_snapshot(
            SnapshotRead::SchemaV1,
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
        let data = crate::create_state(&plan, &std::collections::BTreeMap::from([
            ("bytes".into(), json!({"kind":"opaqueBytes","values":[0,255,0]}))
        ])).unwrap();
        let state = snapshot(data);
        let plan_bytes = serde_json::to_vec(&plan_json).unwrap();
        let admit = |plan_bytes: &[u8], state: &[u8]| {
            admit_snapshot(
                SnapshotRead::SchemaV1,
                plan_bytes,
                state,
                &artifacts::digest(plan_bytes),
                &artifacts::digest(state),
                std::iter::empty::<(&str, &Json)>(),
            )
        };
        assert!(admit(&plan_bytes, &state).is_ok());

        let mut legacy_plan = plan_json.clone();
        legacy_plan.as_object_mut().unwrap().remove("opaqueBytesCodec");
        let legacy_plan = serde_json::to_vec(&legacy_plan).unwrap();
        assert!(admit(&legacy_plan, &state).is_err());

        let old_data = crate::ChargedState::new(StateValue::Array(
            vec![StateValue::Cell(Sp::new(crate::aligned_opaque_bytes(
                &Value::OpaqueBytes(vec![0, 255, 0])).unwrap()))].into_iter().collect()));
        let old_state = snapshot(old_data);
        assert!(admit(&plan_bytes, &old_state).is_err());
    }

    #[cfg(feature = "zkir-330")]
    #[test]
    fn collection_snapshot_requires_strict_v2_metadata_and_no_sidecar() {
        let plan_json = paged_v2_plan_json();
        let plan: Plan = serde_json::from_value(plan_json.clone()).unwrap();
        let data = crate::create_state(&plan, &paged_v2_config()).unwrap();
        let state = snapshot(data);
        let plan_bytes = serde_json::to_vec(&plan_json).unwrap();
        let admit = |plan_bytes: &[u8], state: &[u8]| {
            admit_snapshot(
                SnapshotRead::SchemaV1,
                plan_bytes,
                state,
                &artifacts::digest(plan_bytes),
                &artifacts::digest(state),
                std::iter::empty::<(&str, &Json)>(),
            )
        };
        let admitted = admit(&plan_bytes, &state).expect("valid V2 no-sidecar snapshot");

        let (cursor_schema, cursor) =
            admitted_state_path(&admitted.plan, &admitted.state.data, "cursor", &[]).unwrap();
        assert_eq!(cursor_schema, &json!({"cell":"UIntRange<18446744073709551616>"}));
        let cursor_declaration = plan.state.iter().find(|item| item.name == "cursor").unwrap();
        assert_eq!(
            admitted_root_cell_value(
                &admitted.plan,
                &admitted.state.data,
                cursor_declaration,
                &cursor,
            )
            .unwrap(),
            json!("0")
        );
        assert_eq!(call_cell_get(&plan_bytes, &state, "cursor")["value"], json!("0"));
        assert_eq!(
            call_cell_get(&plan_bytes, &state, "root")["value"],
            json!({"kind":"opaqueBytes","values":[]})
        );

        assert_eq!(
            call_collection_size(&plan_bytes, &state, "pages"),
            json!({"abiVersion":1,"kind":"collectionSize","collection":"map","size":"0"})
        );
        assert_eq!(
            call_map_lookup(&plan_bytes, &state, "pages", json!("0")),
            json!({"abiVersion":1,"kind":"mapLookup","found":false,"value":null})
        );

        let mut bad_metadata = plan_json.clone();
        bad_metadata["pagedOpaqueV2"][0]["unexpected"] = json!(true);
        let bad_metadata = serde_json::to_vec(&bad_metadata).unwrap();
        assert!(admit(&bad_metadata, &state).is_err());

        let mut bad_top_level = plan_json.clone();
        bad_top_level["unexpected"] = json!(true);
        let bad_top_level = serde_json::to_vec(&bad_top_level).unwrap();
        assert!(admit(&bad_top_level, &state).is_err());

        let mut mixed_layout = plan_json.clone();
        mixed_layout["pagedOpaque"] = json!([]);
        let mixed_layout = serde_json::to_vec(&mixed_layout).unwrap();
        assert!(admit(&mixed_layout, &state).is_err());

        let sidecar_data = decode_state(&state).unwrap().data;
        let StateValue::Array(root) = sidecar_data.get_ref() else {
            panic!("V2 state must be an Array")
        };
        let wrong_marker_data = crate::ChargedState::new(StateValue::Array(
            root.insert(
                2,
                StateValue::Cell(Sp::new(crate::field_value(Fr::from(1u64)))),
            )
            .unwrap(),
        ));
        let wrong_marker_state = snapshot(wrong_marker_data);
        assert!(admit(&plan_bytes, &wrong_marker_state).is_err());

        let extra_page_map = HashMap::new().insert(
            AlignedValue::from(0u64),
            StateValue::Null,
        );
        let extra_page_data = crate::ChargedState::new(StateValue::Array(
            root.insert(1, StateValue::Map(extra_page_map)).unwrap(),
        ));
        let extra_page_state = snapshot(extra_page_data);
        assert!(admit(&plan_bytes, &extra_page_state).is_err());

        let mut sidecar_slots = (0..root.len())
            .map(|slot| root.get(slot).unwrap().clone())
            .collect::<Vec<_>>();
        sidecar_slots.push(StateValue::Map(HashMap::new()));
        let sidecar_data = crate::ChargedState::new(StateValue::Array(
            sidecar_slots.into_iter().collect(),
        ));
        let sidecar_state = snapshot(sidecar_data);
        assert!(admit(&plan_bytes, &sidecar_state).is_err());
    }

    #[cfg(feature = "zkir-330")]
    #[test]
    fn cell_get_reads_published_v2_root_from_field_storage() {
        let plan_json = paged_v2_plan_json();
        let plan: Plan = serde_json::from_value(plan_json.clone()).unwrap();
        let state = snapshot(published_v2_state(&plan));
        let plan_bytes = serde_json::to_vec(&plan_json).unwrap();

        let response = call_cell_get(&plan_bytes, &state, "root");
        assert_eq!(response["kind"], "cell");
        assert_eq!(response["value"]["kind"], "opaqueBytes");
        let values = response["value"]["values"].as_array().unwrap();
        assert_eq!(values.len(), 1_048_576);
        assert_eq!(values.first(), Some(&json!(0)));
        assert_eq!(values.last(), Some(&json!(0)));
        let stage_zero_start = 1_048_576 - 4 * 1_023;
        assert_eq!(values[stage_zero_start + 30], json!(5));
        assert_eq!(values[stage_zero_start + 3 * 1_023 + 100], json!(7));
    }

    #[test]
    fn shared_bindings_require_schema_two_and_root_cell_read() {
        let mut plan_json = plan_json();
        plan_json.as_object_mut().unwrap().remove("opaqueBytesCodec");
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
            admit(SnapshotRead::SchemaV1, &valid).err(),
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
    fn input_only_codec_marker_matches_shared_ordinary_state() {
        let mut ordinary_json = plan_json();
        ordinary_json["state"] = json!([{"name":"counter","kind":{"cell":"Native"}}]);
        ordinary_json.as_object_mut().unwrap().remove("opaqueBytesCodec");
        let mut typed_json = ordinary_json.clone();
        typed_json["opaqueBytesCodec"] = json!("suffix-01-v1");
        typed_json["circuit"]["inputs"] = json!([{
            "name":"bytes", "type":"OpaqueBytes", "visibility":"private"
        }]);
        let ordinary: Plan = serde_json::from_value(ordinary_json.clone()).unwrap();
        let state = snapshot(crate::create_state(&ordinary,
            &std::collections::BTreeMap::from([("counter".into(), json!("0"))])).unwrap());
        let admit = |plan: &Json| {
            let plan_bytes = serde_json::to_vec(plan).unwrap();
            admit_snapshot(
                SnapshotRead::SchemaV1,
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
        assert!(admit(&ordinary_json).is_err());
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
    native_ffi::guard(|| {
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
        let snapshot_bytes = unsafe {
            native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)?
        };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::SchemaV1,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let (schema, selected) = admitted_state_path(&plan, &state.data, &request.name, &keys)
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
    native_ffi::guard(|| {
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
        let snapshot_bytes = unsafe {
            native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)?
        };
        let AdmittedSnapshot { plan, state, .. } = admit_snapshot(
            SnapshotRead::RootCell,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            std::iter::empty(),
        )?;

        let (_, selected) = admitted_state_path(&plan, &state.data, &request.name, &[])
            .map_err(|_| INVALID_ARGUMENT)?;
        let declaration = plan
            .state
            .iter()
            .find(|declaration| declaration.name == request.name)
            .ok_or(INVALID_ARGUMENT)?;
        let value = admitted_root_cell_value(&plan, &state.data, declaration, &selected)?;
        let response = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "kind": "cell",
            "value": value,
        }))
        .map_err(|_| INTERNAL)?;
        let is_v2_root = plan.v2_plan.as_ref().is_some_and(|v2_plan| {
            v2_plan
                .paged_opaque_v2
                .first()
                .is_some_and(|binding| binding.root == request.name)
        });
        let result = if is_v2_root {
            native_ffi::service_public_opaque_read_bytes(response)?
        } else {
            native_ffi::service_public_bytes(response)?
        };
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
    native_ffi::guard(|| {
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
        let snapshot_bytes = unsafe {
            native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)?
        };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::SchemaV1,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let (final_schema, selected) =
            admitted_state_path(&plan, &state.data, &request.name, &keys)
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
    native_ffi::guard(|| {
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
        let snapshot_bytes = unsafe {
            native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)?
        };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::SchemaV1,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let (final_schema, selected) =
            admitted_state_path(&plan, &state.data, &request.name, &keys)
                .map_err(|_| INVALID_ARGUMENT)?;
        let declaration = plan
            .state
            .iter()
            .find(|declaration| declaration.name == request.name)
            .ok_or(INVALID_ARGUMENT)?;
        let size_schema = if declaration.kind.get("tree").is_some() {
            let bytes32_parents = keys.iter().all(|key| key.scalar_type() == ScalarType::Bytes32);
            crate::validate_tree_schema(final_schema, keys.len(), bytes32_parents)
                .map_err(|_| INVALID_ARGUMENT)?;
            if final_schema.get("map").is_some() {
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
        let result = collection_size(&selected, size_schema)?;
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
    native_ffi::guard(|| {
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
        let snapshot_bytes = unsafe {
            native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)?
        };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::MapLookup,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        if plan.schema_version == 2
            && (!keys.is_empty()
                || !plan.state.iter().any(|decl| {
                    decl.name == request.name
                        && decl.cell_alignment.is_none()
                        && decl.kind == json!({"map":["Native","Bool"]})
                }))
        {
            return Err(INVALID_ARGUMENT);
        }

        let (final_schema, selected) =
            admitted_state_path(&plan, &state.data, &request.name, &keys)
                .map_err(|_| INVALID_ARGUMENT)?;
        let Some(CollectionSchema::Map {
            key: key_schema,
            value: value_schema,
        }) = collection_schema(final_schema)?
        else {
            return Err(INVALID_ARGUMENT);
        };
        let result = collection_map_lookup(
            &*selected,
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
    native_ffi::guard(|| {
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
        let snapshot_bytes = unsafe {
            native_ffi::input(snapshot, snapshot_len, MAX_CONTRACT_STATE_BYTES)?
        };
        let AdmittedSnapshot { plan, state, keys } = admit_snapshot(
            SnapshotRead::SchemaV1,
            plan_bytes,
            snapshot_bytes,
            &request.plan_sha256,
            &request.state_sha256,
            request.keys.iter().map(|key| (key.ty.as_str(), &key.value)),
        )?;

        let (final_schema, selected) =
            admitted_state_path(&plan, &state.data, &request.name, &keys)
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
