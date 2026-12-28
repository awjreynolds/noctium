//! Constructor evaluation and immutable deployment cells.
use crate::{
    Db, Expr, Plan, ScalarType, StateDecl, Value,
    aggregates::Schema,
    create_state, evaluate, input_value,
    root_layout::{MAX_FIELDS, SEGMENT, join_root, split_root},
    scalars,
};
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue};
use onchain_runtime::state::{ChargedState, StateValue};
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet};
use storage::{arena::Sp, storage::HashMap};

#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Constructor {
    pub parameters: Vec<Parameter>,
    pub initializers: Vec<Initializer>,
    #[serde(default, deserialize_with = "deserialize_present")]
    pub witness: Option<ConstructorWitness>,
    #[serde(default)]
    pub actions: Vec<ConstructorAction>,
    #[serde(default, rename = "mapInserts")]
    pub map_inserts: Vec<MapInsert>,
    #[serde(default, rename = "setInserts")]
    pub set_inserts: Vec<SetInsert>,
    #[serde(default, rename = "counterIncrements")]
    pub counter_increments: Vec<CounterIncrement>,
}

/// An explicitly disclosed scalar from the compiler's standalone control plan.
#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConstructorWitness {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
    pub control: Json,
}

/// The caller authenticates the compiler plan and supplies its trusted binding digest.
/// Providers receive request metadata and arguments, never the pending write journal.
pub struct ConstructorHost<'a> {
    pub context: crate::host::Context,
    pub binding_sha256: &'a str,
    pub provide: &'a mut dyn FnMut(&Json, &Json) -> Result<crate::control::TypedResponse>,
}

impl ConstructorWitness {
    fn execute(
        &self,
        scalars: &BTreeMap<String, Value>,
        host: ConstructorHost<'_>,
    ) -> Result<(Value, crate::control::Session)> {
        use crate::control::{InvocationTarget, Session};
        let inputs = self.control["inputs"]
            .as_array()
            .ok_or_else(|| anyhow!("missing constructor witness inputs"))?;
        ensure!(inputs.len() <= 64, "too many constructor witness inputs");
        let mut values = BTreeMap::new();
        for input in inputs {
            let name = input["name"]
                .as_str()
                .ok_or_else(|| anyhow!("invalid constructor witness input"))?;
            let value = scalars
                .get(name)
                .ok_or_else(|| anyhow!("unknown constructor witness input"))?;
            let ty = input["type"]
                .as_str()
                .ok_or_else(|| anyhow!("invalid constructor witness type"))?;
            ensure!(
                input["visibility"] == "public"
                    && ScalarType::parse(ty)? == value.scalar_type()
                    && values
                        .insert(name.to_owned(), value.public_json())
                        .is_none(),
                "constructor witness input mismatch"
            );
        }
        let entrypoint = self.control["name"]
            .as_str()
            .ok_or_else(|| anyhow!("missing constructor witness name"))?;
        // The address depends on the initialized state. Keep the session scoped to
        // its trusted binding until the native deployment fixes the address.
        let mut session = Session::from_json_with_invocation_target(
            self.control.clone(),
            values,
            host.context,
            Some(host.binding_sha256),
            Some(InvocationTarget {
                contract_address: host.binding_sha256.to_owned(),
                entrypoint: entrypoint.to_owned(),
            }),
        )?;
        session.validate_constructor(ScalarType::parse(&self.ty)?)?;
        loop {
            let status = session.advance_accounted()?;
            match status["status"].as_str() {
                Some("need_host") => {
                    let private = session.private_request_accounted()?;
                    let reply = (host.provide)(&status["request"], &private["arguments"])
                        .map_err(|_| anyhow!("constructor witness provider failed"))?;
                    session.resume_typed(reply)?;
                }
                Some("completed") => {
                    let result = input_value(&self.ty, &status["result"])?;
                    result.validate()?;
                    return Ok((result, session));
                }
                _ => bail!("constructor witness execution failed"),
            }
        }
    }
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Parameter {
    pub name: String,
    #[serde(rename = "type")]
    pub ty: String,
    #[serde(default, deserialize_with = "deserialize_present")]
    pub schema: Option<Json>,
    #[serde(default, deserialize_with = "deserialize_present")]
    pub projections: Option<Vec<Projection>>,
}

fn deserialize_present<'de, D, T>(deserializer: D) -> std::result::Result<Option<T>, D::Error>
where
    D: serde::Deserializer<'de>,
    T: Deserialize<'de>,
{
    T::deserialize(deserializer).map(Some)
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Projection {
    pub name: String,
    pub index: usize,
    #[serde(rename = "type")]
    pub ty: String,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Initializer {
    pub state: String,
    #[serde(rename = "type")]
    pub ty: String,
    pub value: InitialValue,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MapInsert {
    pub state: String,
    pub key: Expr,
    pub value: Expr,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum RecordKeyMapValue {
    Scalar {
        #[serde(rename = "valueType")]
        value_type: String,
        expression: Expr,
    },
    Record {
        fields: Vec<Expr>,
    },
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum ConstructorAction {
    Step {
        effect: ConstructorStep,
        #[serde(default)]
        guard: Option<Expr>,
    },
    MerkleInsert {
        state: String,
        hash: Expr,
        #[serde(default, deserialize_with = "deserialize_present")]
        index: Option<Expr>,
    },
    MapInsert {
        state: String,
        key: Expr,
        value: Expr,
        #[serde(default)]
        guard: Option<Expr>,
    },
    InitializeNestedMap {
        state: String,
        owner: Expr,
    },
    InsertNestedScalarMap {
        state: String,
        owner: Expr,
        key: Expr,
        #[serde(rename = "valueType")]
        value_type: String,
        value: Expr,
    },
    CounterIncrement {
        state: String,
        amount: Expr,
        #[serde(default)]
        guard: Option<Expr>,
    },
    InitializeCellFromCounter {
        state: String,
        counter: String,
    },
    InitializeCellFromMapMember {
        state: String,
        map: String,
        key: Expr,
    },
    InitializeRecordCell {
        state: String,
        fields: Vec<Expr>,
    },
    InsertRecordKeyMap {
        state: String,
        fields: Vec<Expr>,
        value: RecordKeyMapValue,
        #[serde(default)]
        guard: Option<Expr>,
    },
    PushRecordList {
        state: String,
        fields: Vec<Expr>,
        #[serde(default)]
        guard: Option<Expr>,
    },
    InsertRecordSet {
        state: String,
        fields: Vec<Expr>,
        #[serde(default)]
        guard: Option<Expr>,
    },
    InsertRecordMap {
        state: String,
        key: Expr,
        fields: Vec<Expr>,
        #[serde(default)]
        guard: Option<Expr>,
    },
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SetInsert {
    pub name: String,
    pub key: Expr,
    #[serde(default)]
    pub guard: Option<Expr>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CounterIncrement {
    pub state: String,
    pub amount: Expr,
    #[serde(default)]
    pub guard: Option<Expr>,
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "kind", rename_all = "camelCase", deny_unknown_fields)]
pub enum InitialValue {
    ScalarExpression { expression: Expr },
    OpaqueStringParameter { name: String },
    OpaqueStringLiteral { value: String },
}

pub(crate) fn opaque_string(value: &Json) -> Result<AlignedValue> {
    let text = value
        .as_str()
        .ok_or_else(|| anyhow!("expected opaque UTF-8 string"))?;
    let atom = scalars::opaque_string_atom(text)?;
    AlignedValue::new(
        FabValue(vec![atom]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .ok_or_else(|| anyhow!("invalid opaque string alignment"))
}

/// Decode a canonical UTF-8 metadata atom.
pub fn decode_opaque_string(value: &AlignedValue) -> Result<String> {
    ensure!(
        value.alignment == Alignment::singleton(AlignmentAtom::Compress)
            && value.value.0.len() == 1,
        "invalid opaque string alignment"
    );
    let atom = &value.value.0[0];
    let bytes = &atom.0;
    scalars::validate_opaque_string_atom(atom)?;
    Ok(String::from_utf8(bytes.clone())?)
}

pub(crate) fn cell_type(decl: &StateDecl) -> Result<&str> {
    if decl.kind.get("opaqueString") == Some(&Json::Bool(true)) {
        Ok("OpaqueString")
    } else {
        decl.kind
            .get("cell")
            .and_then(Json::as_str)
            .ok_or_else(|| anyhow!("constructor initializer must select a cell"))
    }
}

pub(crate) fn scalar_zero(ty: &str) -> Result<Json> {
    let ty = ScalarType::parse(ty)?;
    crate::validate_storage_scalar_type(&ty)?;
    Ok(match ty {
        ScalarType::Native | ScalarType::UInt(_) => json!("0"),
        ScalarType::Bool => json!(false),
        ScalarType::Bytes32 => json!({"kind":"bytes", "values":vec![0u8;32]}),
        ScalarType::Bytes(length) => json!({"kind":"bytes", "values":vec![0u8;length]}),
        ScalarType::OpaqueBytes => json!({"kind":"opaqueBytes", "values":Vec::<u8>::new()}),
        ScalarType::OpaqueString => {
            bail!("OpaqueString requires the dedicated opaque string state kind")
        }
        ScalarType::JubjubScalar => json!({"kind":"jubjubScalar", "value":"0"}),
        ScalarType::JubjubPoint => json!({"kind":"jubjubPoint", "x":"0", "y":"1"}),
        ScalarType::Foreign(ty) => {
            let value = crate::foreign::ForeignValue::zero(ty)?;
            json!({"kind":"foreign", "type":ty.source_name(), "bytes":value.to_bytes()?})
        }
    })
}

fn opaque_string_state_value(decl: &StateDecl, value: &str) -> Json {
    if decl.kind.get("opaqueString") == Some(&Json::Bool(true)) {
        json!(value)
    } else {
        json!({"kind": "opaqueString", "value": value})
    }
}

fn default_value(decl: &StateDecl) -> Result<Json> {
    if matches!(cell_type(decl), Ok("OpaqueString")) {
        return Ok(opaque_string_state_value(decl, ""));
    }
    if let Some(ty) = decl.kind.get("cell").and_then(Json::as_str) {
        return scalar_zero(ty);
    }
    if let Some(schema) = decl.kind.get("tree") {
        if schema.get("counter") == Some(&Json::Bool(true)) {
            return Ok(json!("0"));
        }
        if schema.get("set").is_some() {
            return Ok(json!([]));
        }
        if let Some(ty) = schema.get("scalar").and_then(Json::as_str) {
            return scalar_zero(ty);
        }
        if let Some(record) = schema.get("composite") {
            return crate::default_record_value(record);
        }
    }
    // create_state validates collection schemas and requires these defaults to be empty.
    Ok(json!([]))
}

fn flat_map_types(decl: &StateDecl) -> Result<Option<(ScalarType, ScalarType)>> {
    let Some(types) = decl.kind.get("map").and_then(Json::as_array) else {
        if decl.kind.get("map").is_some() {
            bail!("unsupported constructor Map schema")
        }
        return Ok(None);
    };
    ensure!(types.len() == 2, "unsupported constructor Map schema");
    let key = crate::ledger_key_type(&types[0])?;
    let value = ScalarType::parse(
        types[1]
            .as_str()
            .ok_or_else(|| anyhow!("invalid constructor Map value schema"))?,
    )?;
    ensure!(
        value != ScalarType::OpaqueString,
        "OpaqueString is not supported in constructor Map values"
    );
    Ok(Some((key, value)))
}

fn root_scalar_set_type(decl: &StateDecl) -> Result<Option<ScalarType>> {
    let Some(tree) = decl.kind.get("tree") else {
        return Ok(None);
    };
    let Some(key) = tree.get("set") else {
        return Ok(None);
    };
    ensure!(
        decl.kind.as_object().is_some_and(|kind| kind.len() == 1)
            && tree.as_object().is_some_and(|fields| fields.len() == 1),
        "constructor Set insert requires a root Set"
    );
    Ok(Some(crate::ledger_key_type(key)?))
}

type ConstructorMap = HashMap<AlignedValue, StateValue<Db>, Db>;

fn constructor_counter(decl: &StateDecl) -> bool {
    decl.kind == json!({"tree":{"counter":true}})
}

fn merkle_slot(plan: &Plan, name: &str) -> Result<(usize, u8, bool)> {
    let (slot, decl) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, decl)| decl.name == name)
        .ok_or_else(|| anyhow!("unknown constructor MerkleTree"))?;
    let (depth, historic) = crate::checked_merkle_tree_schema(&decl.kind)?;
    Ok((slot, depth, historic))
}

fn constructor_counter_slot(plan: &Plan, name: &str) -> Result<usize> {
    let (slot, declaration) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, declaration)| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor Counter state"))?;
    ensure!(
        constructor_counter(declaration),
        "constructor Counter operation requires a root Counter"
    );
    Ok(slot)
}

fn constructor_counter_cell_slot(plan: &Plan, name: &str) -> Result<usize> {
    let (slot, declaration) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, declaration)| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor state cell"))?;
    ensure!(
        declaration
            .kind
            .as_object()
            .is_some_and(|kind| { kind.len() == 1 && kind.contains_key("cell") })
            && cell_type(declaration)? == "UIntRange<18446744073709551616>",
        "constructor Counter initializer requires a root UInt64 cell"
    );
    Ok(slot)
}

fn flat_scalar_list_type(decl: &StateDecl) -> Result<Option<ScalarType>> {
    let Some(tree) = decl.kind.get("tree") else {
        return Ok(None);
    };
    let Some(list) = tree.get("list") else {
        return Ok(None);
    };
    ensure!(
        decl.kind.as_object().is_some_and(|kind| kind.len() == 1)
            && tree.as_object().is_some_and(|fields| fields.len() == 1),
        "constructor List requires a root List state"
    );
    let element = list
        .as_object()
        .filter(|element| element.len() == 1)
        .ok_or_else(|| anyhow!("constructor List requires a scalar element"))?;
    let ty = element
        .get("scalar")
        .and_then(Json::as_str)
        .ok_or_else(|| anyhow!("constructor List requires a scalar element"))?;
    let ty = crate::validate_tree_scalar_type(ty)?;
    ensure!(
        ty != ScalarType::OpaqueString,
        "OpaqueString is not supported in constructor Lists"
    );
    Ok(Some(ty))
}

fn counter_totals(
    plan: &Plan,
    increments: &[CounterIncrement],
    environment: &BTreeMap<String, Value>,
) -> Result<BTreeMap<String, u64>> {
    let mut totals = BTreeMap::<String, u64>::new();
    for increment in increments {
        let declaration = plan
            .state
            .iter()
            .find(|declaration| declaration.name == increment.state)
            .ok_or_else(|| anyhow!("unknown constructor Counter state"))?;
        ensure!(
            constructor_counter(declaration),
            "constructor Counter increment requires a root Counter"
        );
        if !constructor_guard_enabled(
            increment.guard.as_ref(),
            environment,
            "constructor Counter increment",
        )? {
            continue;
        }
        let amount = counter_increment_amount(&increment.amount, environment)?;
        let total = totals.entry(increment.state.clone()).or_default();
        *total = total
            .checked_add(amount)
            .ok_or_else(|| anyhow!("constructor Counter sum exceeds UInt64"))?;
    }
    Ok(totals)
}

fn counter_increment_amount(
    expression: &Expr,
    environment: &BTreeMap<String, Value>,
) -> Result<u64> {
    let amount_type = ScalarType::parse("UIntRange<4294967296>")?;
    let amount = evaluate(expression, environment)?;
    ensure!(
        amount.scalar_type() == amount_type,
        "constructor Counter increment amount must use the native UInt32 width"
    );
    amount.validate()?;
    let Value::UInt { number, .. } = amount else {
        bail!("constructor Counter increment amount must use the native UInt32 width")
    };
    u64::try_from(number).map_err(|_| anyhow!("constructor Counter amount exceeds UInt64"))
}

fn apply_map_inserts(
    plan: &Plan,
    inserts: &[MapInsert],
    environment: &BTreeMap<String, Value>,
    state: ChargedState<Db>,
) -> Result<ChargedState<Db>> {
    if inserts.is_empty() {
        return Ok(state);
    }
    let mut maps: BTreeMap<usize, ConstructorMap> = BTreeMap::new();
    for insert in inserts {
        let (slot, key, value) =
            evaluate_map_insert(plan, &insert.state, &insert.key, &insert.value, environment)?;
        let map = maps.entry(slot).or_insert_with(HashMap::new);
        *map = map.insert(key, StateValue::Cell(Sp::new(value)));
    }

    let mut slots = split_root(state.get_ref(), crate::root_entries(plan))?;
    for (slot, map) in maps {
        slots[slot] = StateValue::Map(map);
    }
    Ok(ChargedState::new(join_root(slots)))
}

fn flat_map_slot(plan: &Plan, name: &str) -> Result<(usize, ScalarType, ScalarType)> {
    let (slot, declaration) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, declaration)| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor Map state"))?;
    let (key_type, value_type) = flat_map_types(declaration)?
        .ok_or_else(|| anyhow!("constructor Map insert requires a flat scalar Map"))?;
    Ok((slot, key_type, value_type))
}

fn nested_scalar_map_slot(plan: &Plan, name: &str) -> Result<usize> {
    let (slot, declaration) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, declaration)| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor nested Map state"))?;
    let tree = declaration
        .kind
        .get("tree")
        .and_then(Json::as_object)
        .filter(|tree| tree.len() == 1)
        .ok_or_else(|| anyhow!("constructor nested Map schema mismatch"))?;
    let outer = tree
        .get("map")
        .and_then(Json::as_array)
        .filter(|map| map.len() == 2)
        .ok_or_else(|| anyhow!("constructor nested Map schema mismatch"))?;
    let inner = outer[1]
        .get("map")
        .and_then(Json::as_array)
        .filter(|map| map.len() == 2)
        .ok_or_else(|| anyhow!("constructor nested Map schema mismatch"))?;
    ensure!(
        crate::ledger_key_type(&outer[0])? == ScalarType::Bytes32
            && crate::ledger_key_type(&inner[0])? == ScalarType::Native
            && inner[1].get("scalar").and_then(Json::as_str) == Some("Native"),
        "constructor nested Map schema mismatch"
    );
    Ok(slot)
}

fn constructor_nested_key(
    expression: &Expr,
    environment: &BTreeMap<String, Value>,
    expected: ScalarType,
) -> Result<AlignedValue> {
    let value = evaluate(expression, environment)?;
    ensure!(
        value.scalar_type() == expected,
        "constructor nested Map key type mismatch"
    );
    crate::validate_ledger_key_value(&expected, &value)?;
    crate::aligned(&value, crate::stored_alignment(&expected).as_ref())
}

fn record_cell_slot(plan: &Plan, name: &str) -> Result<(usize, crate::CheckedRecordSchema)> {
    let (slot, declaration) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, declaration)| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor record Cell state"))?;
    ensure!(
        declaration
            .kind
            .as_object()
            .is_some_and(|kind| kind.len() == 1 && kind.contains_key("tree")),
        "constructor record Cell initializer requires a root record Cell"
    );
    let tree = declaration
        .kind
        .get("tree")
        .and_then(Json::as_object)
        .filter(|tree| tree.len() == 1)
        .ok_or_else(|| {
            anyhow!("constructor record Cell initializer requires a root record Cell")
        })?;
    let schema = tree.get("composite").ok_or_else(|| {
        anyhow!("constructor record Cell initializer requires a root record Cell")
    })?;
    Ok((slot, crate::checked_root_cell_record_schema(schema)?))
}

fn record_map_slot(plan: &Plan, name: &str) -> Result<(usize, crate::CheckedRecordSchema)> {
    let (slot, declaration) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, declaration)| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor record Map state"))?;
    ensure!(
        declaration
            .kind
            .as_object()
            .is_some_and(|kind| kind.len() == 1 && kind.contains_key("tree")),
        "constructor record Map insert requires a root Bytes32 Map of records"
    );
    let tree = declaration
        .kind
        .get("tree")
        .and_then(Json::as_object)
        .filter(|tree| tree.len() == 1)
        .ok_or_else(|| {
            anyhow!("constructor record Map insert requires a root Bytes32 Map of records")
        })?;
    let map = tree
        .get("map")
        .and_then(Json::as_array)
        .filter(|map| map.len() == 2)
        .ok_or_else(|| {
            anyhow!("constructor record Map insert requires a root Bytes32 Map of records")
        })?;
    ensure!(
        crate::ledger_key_type(&map[0])? == ScalarType::Bytes32,
        "constructor record Map key must be Bytes32"
    );
    let record = map[1]
        .as_object()
        .filter(|value| value.len() == 1)
        .and_then(|value| value.get("composite"))
        .ok_or_else(|| anyhow!("constructor record Map value must be a record"))?;
    Ok((slot, crate::checked_typed_record_schema(record)?))
}

enum RecordKeyMapValueSchema {
    Scalar(ScalarType),
    Record(crate::CheckedRecordSchema),
}

fn record_key_map_slot(
    plan: &Plan,
    name: &str,
) -> Result<(usize, crate::CheckedRecordSchema, RecordKeyMapValueSchema)> {
    let (slot, declaration) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, declaration)| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor record-key Map state"))?;
    ensure!(
        declaration
            .kind
            .as_object()
            .is_some_and(|kind| kind.len() == 1 && kind.contains_key("tree")),
        "constructor record-key Map insert requires a root record-key Map"
    );
    let tree = declaration
        .kind
        .get("tree")
        .and_then(Json::as_object)
        .filter(|tree| tree.len() == 1)
        .ok_or_else(|| anyhow!("constructor record-key Map insert requires a root Map"))?;
    let map = tree
        .get("map")
        .and_then(Json::as_array)
        .filter(|map| map.len() == 2)
        .ok_or_else(|| anyhow!("constructor record-key Map insert requires a root Map"))?;
    let key_schema = map[0]
        .as_object()
        .filter(|key| key.len() == 1)
        .and_then(|key| key.get("composite"))
        .ok_or_else(|| anyhow!("constructor record-key Map key must be a record"))?;
    let value = map[1]
        .as_object()
        .filter(|value| value.len() == 1)
        .ok_or_else(|| anyhow!("constructor record-key Map value must be scalar or record"))?;
    let value_schema = if let Some(value_type) = value.get("scalar").and_then(Json::as_str) {
        RecordKeyMapValueSchema::Scalar(ScalarType::parse(value_type)?)
    } else if let Some(record) = value.get("composite") {
        RecordKeyMapValueSchema::Record(crate::checked_typed_record_schema(record)?)
    } else {
        bail!("constructor record-key Map value must be scalar or record")
    };
    Ok((
        slot,
        crate::checked_typed_record_schema(key_schema)?,
        value_schema,
    ))
}

fn record_list_slot(plan: &Plan, name: &str) -> Result<(usize, crate::CheckedRecordSchema)> {
    let (slot, declaration) = plan
        .state
        .iter()
        .enumerate()
        .find(|(_, declaration)| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor record List state"))?;
    ensure!(
        declaration
            .kind
            .as_object()
            .is_some_and(|kind| kind.len() == 1 && kind.contains_key("tree")),
        "constructor record List push requires a root List"
    );
    let tree = declaration
        .kind
        .get("tree")
        .and_then(Json::as_object)
        .filter(|tree| tree.len() == 1)
        .ok_or_else(|| anyhow!("constructor record List push requires a root List"))?;
    let list = tree
        .get("list")
        .and_then(Json::as_object)
        .filter(|list| list.len() == 1)
        .ok_or_else(|| anyhow!("constructor record List push requires a root record List"))?;
    let schema = list
        .get("composite")
        .ok_or_else(|| anyhow!("constructor record List push requires a root record List"))?;
    Ok((slot, crate::checked_list_record_schema(schema)?))
}

fn record_set_slot(plan: &Plan, name: &str) -> Result<(usize, crate::CheckedRecordSchema)> {
    let slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor record Set state"))?;
    let schema = crate::ordinary_record_set_schema(plan, u32::try_from(slot)?)
        .ok_or_else(|| anyhow!("constructor record insert requires a root record Set"))?;
    Ok((slot, crate::checked_typed_record_schema(schema)?))
}

fn evaluate_map_insert(
    plan: &Plan,
    state: &str,
    key: &Expr,
    value: &Expr,
    environment: &BTreeMap<String, Value>,
) -> Result<(usize, AlignedValue, AlignedValue)> {
    let (slot, key_type, value_type) = flat_map_slot(plan, state)?;
    let key_value = evaluate(key, environment)?;
    ensure!(
        key_value.scalar_type() == key_type,
        "constructor Map key type mismatch"
    );
    crate::validate_ledger_key_value(&key_type, &key_value)?;
    let value = evaluate(value, environment)?;
    ensure!(
        value.scalar_type() == value_type,
        "constructor Map value type mismatch"
    );
    value.validate()?;
    Ok((
        slot,
        crate::aligned(&key_value, crate::stored_alignment(&key_type).as_ref())?,
        crate::aligned_storage_cell(&value)?,
    ))
}

fn validate_ordered_action_targets(
    plan: &Plan,
    actions: &[ConstructorAction],
    initialized: &mut BTreeSet<String>,
) -> Result<()> {
    for action in actions {
        match action {
            ConstructorAction::Step { effect, .. } => {
                if !matches!(effect, ConstructorStep::Require { .. }) {
                    effect.target(plan)?;
                }
            }
            ConstructorAction::MerkleInsert { state, .. } => {
                merkle_slot(plan, state)?;
            }
            ConstructorAction::MapInsert { state, .. } => {
                flat_map_slot(plan, state)?;
            }
            ConstructorAction::InitializeNestedMap { state, .. }
            | ConstructorAction::InsertNestedScalarMap { state, .. } => {
                nested_scalar_map_slot(plan, state)?;
            }
            ConstructorAction::InsertRecordKeyMap {
                state,
                fields,
                value,
                ..
            } => {
                let (_, key_schema, expected_schema) = record_key_map_slot(plan, state)?;
                ensure!(
                    fields.len() == key_schema.fields.len(),
                    "constructor record-key Map key field count mismatch"
                );
                match (value, expected_schema) {
                    (
                        RecordKeyMapValue::Scalar { value_type, .. },
                        RecordKeyMapValueSchema::Scalar(expected_type),
                    ) => ensure!(
                        ScalarType::parse(value_type)? == expected_type,
                        "constructor record-key Map value type mismatch"
                    ),
                    (
                        RecordKeyMapValue::Record { fields },
                        RecordKeyMapValueSchema::Record(schema),
                    ) => ensure!(
                        fields.len() == schema.fields.len(),
                        "constructor record-key Map value field count mismatch"
                    ),
                    _ => bail!("constructor record-key Map value shape mismatch"),
                }
            }
            ConstructorAction::CounterIncrement { state, .. } => {
                constructor_counter_slot(plan, state)?;
            }
            ConstructorAction::InitializeCellFromCounter { state, counter } => {
                constructor_counter_slot(plan, counter)?;
                constructor_counter_cell_slot(plan, state)?;
                ensure!(
                    initialized.insert(state.clone()),
                    "duplicate constructor initializer"
                );
            }
            ConstructorAction::InitializeRecordCell { state, .. } => {
                record_cell_slot(plan, state)?;
                ensure!(
                    initialized.insert(state.clone()),
                    "duplicate constructor initializer"
                );
            }
            ConstructorAction::PushRecordList { state, fields, .. } => {
                let (_, schema) = record_list_slot(plan, state)?;
                ensure!(
                    fields.len() == schema.fields.len(),
                    "record expression count mismatch"
                );
            }
            ConstructorAction::InsertRecordSet { state, fields, .. } => {
                let (_, schema) = record_set_slot(plan, state)?;
                ensure!(
                    fields.len() == schema.fields.len(),
                    "record expression count mismatch"
                );
            }
            ConstructorAction::InsertRecordMap { state, .. } => {
                record_map_slot(plan, state)?;
            }
            ConstructorAction::InitializeCellFromMapMember { state, map, .. } => {
                flat_map_slot(plan, map)?;
                let declaration = plan
                    .state
                    .iter()
                    .find(|declaration| declaration.name == *state)
                    .ok_or_else(|| anyhow!("unknown constructor state cell"))?;
                ensure!(
                    declaration.sealed
                        && declaration
                            .kind
                            .as_object()
                            .is_some_and(|kind| kind.len() == 1)
                        && declaration.kind.get("cell").and_then(Json::as_str) == Some("Bool"),
                    "constructor Map membership initializer requires a sealed Bool cell"
                );
                ensure!(
                    initialized.insert(state.clone()),
                    "duplicate constructor initializer"
                );
            }
        }
    }
    Ok(())
}

#[derive(Clone, Debug, Deserialize)]
#[serde(tag = "op", rename_all = "camelCase", deny_unknown_fields)]
pub enum ConstructorStep {
    Require {
        condition: Expr,
    },
    Read {
        state: String,
        destination: String,
    },
    Lookup {
        state: String,
        key: Expr,
        destination: String,
    },
    Member {
        state: String,
        key: Expr,
        destination: String,
    },
    Insert {
        state: String,
        key: Expr,
    },
    Remove {
        state: String,
        key: Expr,
    },
    Reset {
        state: String,
    },
    PushFront {
        state: String,
        value: Expr,
    },
    Decrement {
        state: String,
        amount: Expr,
    },
}

impl ConstructorStep {
    fn target(&self, plan: &Plan) -> Result<usize> {
        let name = match self {
            Self::Require { .. } => bail!("assertion has no storage"),
            Self::Read { state, .. }
            | Self::Lookup { state, .. }
            | Self::Member { state, .. }
            | Self::Insert { state, .. }
            | Self::Remove { state, .. }
            | Self::PushFront { state, .. }
            | Self::Reset { state }
            | Self::Decrement { state, .. } => state,
        };
        let slot = plan
            .state
            .iter()
            .position(|decl| &decl.name == name)
            .ok_or_else(|| anyhow!("unknown constructor step target"))?;
        let decl = &plan.state[slot];
        let valid = match self {
            Self::Read { .. } => constructor_counter(decl) || cell_type(decl).is_ok(),
            Self::Lookup { .. } => flat_map_types(decl)?.is_some(),
            Self::Insert { .. } => root_scalar_set_type(decl)?.is_some(),
            Self::Remove { .. } | Self::Member { .. } => {
                root_scalar_set_type(decl)?.is_some() || flat_map_types(decl)?.is_some()
            }
            Self::Reset { .. } => {
                constructor_counter(decl)
                    || root_scalar_set_type(decl)?.is_some()
                    || flat_map_types(decl)?.is_some()
            }
            Self::PushFront { .. } => flat_scalar_list_type(decl)?.is_some(),
            Self::Decrement { .. } => constructor_counter(decl),
            Self::Require { .. } => false,
        };
        ensure!(valid, "constructor step target type mismatch");
        Ok(slot)
    }

    fn apply(
        &self,
        plan: &Plan,
        slots: &mut [StateValue<Db>],
        env: &mut BTreeMap<String, Value>,
        active: bool,
    ) -> Result<()> {
        if let Self::Require { condition } = self {
            if !active {
                return Ok(());
            }
            ensure!(
                matches!(evaluate(condition, env)?, Value::Bool(true)),
                "constructor assertion failed"
            );
            return Ok(());
        }
        let slot = self.target(plan)?;
        let decl = &plan.state[slot];
        let decode = |cell: &StateValue<Db>, ty: &ScalarType| -> Result<Value> {
            let StateValue::Cell(value) = cell else {
                bail!("constructor lookup expected a cell")
            };
            crate::decode_state_cell(
                value,
                &crate::record_type_name(ty)?,
                &crate::stored_alignment(ty),
            )
        };
        let (name, result) = match self {
            Self::Read { destination, .. } => {
                let ty = if constructor_counter(decl) {
                    "UIntRange<18446744073709551616>"
                } else {
                    cell_type(decl)?
                };
                let value = if active {
                    decode(&slots[slot], &ScalarType::parse(ty)?)?
                } else {
                    crate::inactive_read_value(ty)?
                };
                (destination, value)
            }
            Self::Lookup { destination, .. } if !active => {
                let ty = decl.kind["map"][1]
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid constructor Map value schema"))?;
                (destination, crate::inactive_read_value(ty)?)
            }
            Self::Member { destination, .. } if !active => (destination, Value::Bool(false)),
            _ if !active => return Ok(()),
            Self::PushFront { value, .. } => {
                let element_type = flat_scalar_list_type(decl)?
                    .ok_or_else(|| anyhow!("constructor List push requires a flat scalar List"))?;
                let value = evaluate(value, env)?;
                ensure!(
                    value.scalar_type() == element_type,
                    "constructor List value type mismatch"
                );
                value.validate()?;
                return push_list_head(slots, slot, crate::aligned_storage_cell(&value)?);
            }
            Self::Decrement { amount, .. } => {
                let value = constructor_counter_value(&slots[slot])?
                    .checked_sub(counter_increment_amount(amount, env)?)
                    .ok_or_else(|| anyhow!("constructor Counter underflow"))?;
                slots[slot] = StateValue::Cell(Sp::new(AlignedValue::from(value)));
                return Ok(());
            }
            Self::Reset { .. } => {
                slots[slot] = if constructor_counter(decl) {
                    StateValue::Cell(Sp::new(AlignedValue::from(0u64)))
                } else {
                    StateValue::Map(HashMap::new())
                };
                return Ok(());
            }
            Self::Lookup { key, .. }
            | Self::Member { key, .. }
            | Self::Insert { key, .. }
            | Self::Remove { key, .. } => {
                let key_type = match root_scalar_set_type(decl)? {
                    Some(ty) => ty,
                    None => flat_map_slot(plan, &decl.name)?.1,
                };
                let key = constructor_nested_key(key, env, key_type)?;
                let StateValue::Map(map) = &slots[slot] else {
                    bail!("constructor expected a collection")
                };
                match self {
                    Self::Member { destination, .. } => {
                        (destination, Value::Bool(map.get(&key).is_some()))
                    }
                    Self::Lookup { destination, .. } => {
                        let value = map
                            .get(&key)
                            .ok_or_else(|| anyhow!("constructor lookup missing key"))?;
                        (
                            destination,
                            decode(&value, &flat_map_slot(plan, &decl.name)?.2)?,
                        )
                    }
                    Self::Insert { .. } => {
                        slots[slot] = StateValue::Map(map.insert(key, StateValue::Null));
                        return Ok(());
                    }
                    Self::Remove { .. } => {
                        slots[slot] = StateValue::Map(map.remove(&key));
                        return Ok(());
                    }
                    _ => bail!("invalid constructor collection operation"),
                }
            }
            Self::Require { .. } => bail!("invalid constructor action"),
        };
        ensure!(
            !name.is_empty() && !env.contains_key(name),
            "duplicate constructor read binding"
        );
        env.insert(name.clone(), result);
        Ok(())
    }
}

fn apply_ordered_actions(
    plan: &Plan,
    actions: &[ConstructorAction],
    environment: &BTreeMap<String, Value>,
    state: ChargedState<Db>,
) -> Result<ChargedState<Db>> {
    if actions.is_empty() {
        return Ok(state);
    }
    let mut slots = split_root(state.get_ref(), crate::root_entries(plan))?;
    let mut bindings = environment.clone();
    for action in actions {
        let environment = &bindings;
        match action {
            ConstructorAction::Step { effect, guard } => {
                let context = match effect {
                    ConstructorStep::PushFront { .. } => "constructor List push",
                    _ => "constructor step",
                };
                let active = constructor_guard_enabled(guard.as_ref(), environment, context)?;
                effect.apply(plan, &mut slots, &mut bindings, active)?;
            }
            ConstructorAction::MerkleInsert { state, hash, index } => {
                let (slot, depth, historic) = merkle_slot(plan, state)?;
                let (tree, count, history) =
                    crate::merkle_tree_parts(&slots[slot], depth, historic)?;
                let position = match index {
                    None => count,
                    Some(expr) => {
                        let Value::UInt { number, maximum } = evaluate(expr, environment)? else {
                            bail!("MerkleTree insertion index must be UInt64")
                        };
                        ensure!(
                            maximum == u64::MAX.into(),
                            "MerkleTree insertion index must be UInt64"
                        );
                        u64::try_from(number)?
                    }
                };
                ensure!(
                    position < 1u64 << depth,
                    "MerkleTree insertion exceeds capacity"
                );
                let Value::Bytes(bytes) = evaluate(hash, environment)? else {
                    bail!("MerkleTree insertion requires Bytes32")
                };
                let digest = base_crypto::hash::HashOutput(
                    bytes
                        .try_into()
                        .map_err(|_| anyhow!("MerkleTree insertion requires Bytes32"))?,
                );
                let updated = tree
                    .try_update_hash(position, digest, ())
                    .map_err(|_| anyhow!("invalid constructor MerkleTree update"))?
                    .rehash();
                let root = updated
                    .root()
                    .ok_or_else(|| anyhow!("missing MerkleTree root"))?;
                let mut parts = vec![
                    StateValue::BoundedMerkleTree(updated),
                    StateValue::Cell(Sp::new(count.max(position + 1).into())),
                ];
                if let Some(roots) = history {
                    parts.push(StateValue::Map(
                        roots.insert(crate::field_value(root.0), StateValue::Null),
                    ));
                }
                slots[slot] = StateValue::Array(parts.into());
            }
            ConstructorAction::MapInsert {
                state: map_name,
                key,
                value,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor Map insert",
                )? {
                    continue;
                }
                let (slot, key, value) =
                    evaluate_map_insert(plan, map_name, key, value, environment)?;
                let Some(StateValue::Map(map)) = slots.get(slot) else {
                    bail!("constructor Map state requires map storage")
                };
                let map = map.insert(key, StateValue::Cell(Sp::new(value)));
                slots[slot] = StateValue::Map(map);
            }
            ConstructorAction::InitializeNestedMap { state, owner } => {
                let slot = nested_scalar_map_slot(plan, state)?;
                let owner = constructor_nested_key(owner, environment, ScalarType::Bytes32)?;
                let Some(StateValue::Map(owners)) = slots.get(slot) else {
                    bail!("constructor nested Map state requires map storage")
                };
                if let Some(child) = owners.get(&owner) {
                    ensure!(
                        matches!(&*child, StateValue::Map(_)),
                        "constructor nested Map owner must contain a child Map"
                    );
                }
                let owners = owners.insert(owner, StateValue::Map(HashMap::new()));
                slots[slot] = StateValue::Map(owners);
            }
            ConstructorAction::InsertNestedScalarMap {
                state,
                owner,
                key,
                value_type,
                value,
            } => {
                let slot = nested_scalar_map_slot(plan, state)?;
                ensure!(
                    ScalarType::parse(value_type)? == ScalarType::Native,
                    "constructor nested Map value type mismatch"
                );
                let owner = constructor_nested_key(owner, environment, ScalarType::Bytes32)?;
                let key = constructor_nested_key(key, environment, ScalarType::Native)?;
                let value = evaluate(value, environment)?;
                ensure!(
                    value.scalar_type() == ScalarType::Native,
                    "constructor nested Map value type mismatch"
                );
                value.validate()?;
                let value = crate::aligned_storage_cell(&value)?;
                let Some(StateValue::Map(owners)) = slots.get(slot) else {
                    bail!("constructor nested Map state requires map storage")
                };
                let Some(child) = owners.get(&owner) else {
                    bail!("constructor nested Map owner must be initialized before insertion")
                };
                let StateValue::Map(children) = &*child else {
                    bail!("constructor nested Map owner must contain a child Map")
                };
                let children = children.insert(key, StateValue::Cell(Sp::new(value)));
                let owners = owners.insert(owner, StateValue::Map(children));
                slots[slot] = StateValue::Map(owners);
            }
            ConstructorAction::CounterIncrement {
                state: counter_name,
                amount,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor Counter increment",
                )? {
                    continue;
                }
                let amount = counter_increment_amount(amount, environment)?;

                let slot = constructor_counter_slot(plan, counter_name)?;
                let current = slots
                    .get(slot)
                    .ok_or_else(|| anyhow!("constructor Counter slot is outside state"))?;
                let current = constructor_counter_value(current)?;
                let total = current
                    .checked_add(amount)
                    .ok_or_else(|| anyhow!("constructor Counter sum exceeds UInt64"))?;
                slots[slot] = StateValue::Cell(Sp::new(AlignedValue::from(total)));
            }
            ConstructorAction::InitializeCellFromCounter {
                state: cell_name,
                counter: counter_name,
            } => {
                let counter_slot = constructor_counter_slot(plan, counter_name)?;
                let counter = slots
                    .get(counter_slot)
                    .ok_or_else(|| anyhow!("constructor Counter slot is outside state"))?;
                let counter = constructor_counter_value(counter)?;
                let value = input_value(
                    "UIntRange<18446744073709551616>",
                    &json!(counter.to_string()),
                )?;
                let value = crate::aligned_storage_cell(&value)?;
                let cell_slot = constructor_counter_cell_slot(plan, cell_name)?;
                slots[cell_slot] = StateValue::Cell(Sp::new(value));
            }
            ConstructorAction::InitializeRecordCell {
                state: cell_name,
                fields,
            } => {
                let (slot, schema) = record_cell_slot(plan, cell_name)?;
                let values = crate::record_values_from_expressions(&schema, fields, environment)?;
                let value = crate::aligned_record_value(&schema, &values)?;
                slots[slot] = StateValue::Cell(Sp::new(value));
            }
            ConstructorAction::InsertRecordKeyMap {
                state: map_name,
                fields,
                value,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor record-key Map insert",
                )? {
                    continue;
                }
                let (slot, schema, value_schema) = record_key_map_slot(plan, map_name)?;
                let key_values =
                    crate::record_values_from_expressions(&schema, fields, environment)?;
                let key = crate::aligned_record_value(&schema, &key_values)?;
                let value = match (value, value_schema) {
                    (
                        RecordKeyMapValue::Scalar {
                            value_type,
                            expression,
                        },
                        RecordKeyMapValueSchema::Scalar(expected_type),
                    ) => {
                        ensure!(
                            ScalarType::parse(value_type)? == expected_type,
                            "constructor record-key Map value type mismatch"
                        );
                        let value = evaluate(expression, environment)?;
                        ensure!(
                            value.scalar_type() == expected_type,
                            "constructor record-key Map value type mismatch"
                        );
                        value.validate()?;
                        crate::aligned_storage_cell(&value)?
                    }
                    (
                        RecordKeyMapValue::Record { fields },
                        RecordKeyMapValueSchema::Record(value_schema),
                    ) => {
                        let values = crate::record_values_from_expressions(
                            &value_schema,
                            fields,
                            environment,
                        )?;
                        crate::aligned_record_value(&value_schema, &values)?
                    }
                    _ => bail!("constructor record-key Map value shape mismatch"),
                };
                let Some(StateValue::Map(map)) = slots.get(slot) else {
                    bail!("constructor record-key Map requires map storage")
                };
                let map = map.insert(key, StateValue::Cell(Sp::new(value)));
                slots[slot] = StateValue::Map(map);
            }
            ConstructorAction::PushRecordList {
                state: list_name,
                fields,
                guard,
            } => {
                if !constructor_guard_enabled(guard.as_ref(), environment, "constructor List push")?
                {
                    continue;
                }
                let (slot, schema) = record_list_slot(plan, list_name)?;
                let values = crate::record_values_from_expressions(&schema, fields, environment)?;
                let head = crate::aligned_record_value(&schema, &values)?;
                push_list_head(&mut slots, slot, head)?;
            }
            ConstructorAction::InsertRecordSet {
                state: set_name,
                fields,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor record Set insert",
                )? {
                    continue;
                }
                let (slot, schema) = record_set_slot(plan, set_name)?;
                let values = crate::record_values_from_expressions(&schema, fields, environment)?;
                let key = crate::aligned_record_value(&schema, &values)?;
                let Some(StateValue::Map(set)) = slots.get(slot) else {
                    bail!("constructor record Set requires map storage");
                };
                slots[slot] = StateValue::Map(set.insert(key, StateValue::Null));
            }
            ConstructorAction::InsertRecordMap {
                state: map_name,
                key,
                fields,
                guard,
            } => {
                if !constructor_guard_enabled(
                    guard.as_ref(),
                    environment,
                    "constructor record Map insert",
                )? {
                    continue;
                }
                let (slot, schema) = record_map_slot(plan, map_name)?;
                let key_value = evaluate(key, environment)?;
                ensure!(
                    key_value.scalar_type() == ScalarType::Bytes32,
                    "constructor record Map key type mismatch"
                );
                crate::validate_ledger_key_value(&ScalarType::Bytes32, &key_value)?;
                let key = crate::aligned(&key_value, "bytes32")?;
                let values = crate::record_values_from_expressions(&schema, fields, environment)?;
                let value = crate::aligned_record_value(&schema, &values)?;
                let Some(StateValue::Map(map)) = slots.get(slot) else {
                    bail!("constructor record Map state requires map storage")
                };
                let map = map.insert(key, StateValue::Cell(Sp::new(value)));
                slots[slot] = StateValue::Map(map);
            }
            ConstructorAction::InitializeCellFromMapMember {
                state: cell_name,
                map,
                key,
            } => {
                let (map_slot, key_type, _) = flat_map_slot(plan, map)?;
                let key_value = evaluate(key, environment)?;
                ensure!(
                    key_value.scalar_type() == key_type,
                    "constructor Map key type mismatch"
                );
                crate::validate_ledger_key_value(&key_type, &key_value)?;
                let key = crate::aligned(&key_value, crate::stored_alignment(&key_type).as_ref())?;
                let Some(StateValue::Map(entries)) = slots.get(map_slot) else {
                    bail!("constructor Map state requires map storage")
                };
                let member = entries.get(&key).is_some();
                let value = crate::aligned_storage_cell(&Value::Bool(member))?;
                let cell_slot = plan
                    .state
                    .iter()
                    .position(|declaration| declaration.name == *cell_name)
                    .ok_or_else(|| anyhow!("unknown constructor state cell"))?;
                slots[cell_slot] = StateValue::Cell(Sp::new(value));
            }
        }
    }
    Ok(ChargedState::new(join_root(slots)))
}

fn constructor_counter_value(value: &StateValue<Db>) -> Result<u64> {
    let StateValue::Cell(value) = value else {
        bail!("constructor Counter state requires cell storage")
    };
    let value = crate::decode_state_cell(value, "UIntRange<18446744073709551616>", "u64")?;
    let Value::UInt { number, .. } = value else {
        bail!("constructor Counter state requires a UInt64 counter")
    };
    u64::try_from(number).map_err(|_| anyhow!("constructor Counter value exceeds UInt64"))
}

fn constructor_guard_enabled(
    guard: Option<&Expr>,
    environment: &BTreeMap<String, Value>,
    action: &str,
) -> Result<bool> {
    let Some(guard) = guard else {
        return Ok(true);
    };
    let guard = evaluate(guard, environment)?;
    let Value::Bool(enabled) = guard else {
        bail!("{action} guard must be Bool")
    };
    Ok(enabled)
}

fn constructor_list_length(value: &StateValue<Db>) -> Result<u64> {
    let StateValue::Array(node) = value else {
        bail!("constructor List state requires array storage")
    };
    ensure!(node.len() == 3, "invalid constructor List node width");
    let Some(StateValue::Cell(length)) = node.get(2) else {
        bail!("invalid constructor List length cell")
    };
    let Value::UInt { number, .. } =
        crate::decode_state_cell(length, "UIntRange<18446744073709551616>", "u64")?
    else {
        bail!("invalid constructor List length")
    };
    u64::try_from(number).map_err(|_| anyhow!("constructor List length exceeds UInt64"))
}

pub(crate) fn push_list_head(
    slots: &mut [StateValue<Db>],
    slot: usize,
    head: AlignedValue,
) -> Result<()> {
    let previous = slots
        .get(slot)
        .ok_or_else(|| anyhow!("constructor List slot is outside state"))?
        .clone();
    let length = constructor_list_length(&previous)?
        .checked_add(1)
        .ok_or_else(|| anyhow!("constructor List length exceeds UInt64"))?;
    let list = StateValue::Array(
        vec![
            StateValue::Cell(Sp::new(head)),
            previous,
            StateValue::Cell(Sp::new(AlignedValue::from(length))),
        ]
        .into(),
    );
    slots[slot] = list;
    Ok(())
}

fn apply_set_inserts(
    plan: &Plan,
    inserts: &[SetInsert],
    environment: &BTreeMap<String, Value>,
    state: ChargedState<Db>,
) -> Result<ChargedState<Db>> {
    if inserts.is_empty() {
        return Ok(state);
    }
    let mut sets = BTreeMap::<usize, ConstructorMap>::new();
    for insert in inserts {
        let (slot, declaration) = plan
            .state
            .iter()
            .enumerate()
            .find(|(_, declaration)| declaration.name == insert.name)
            .ok_or_else(|| anyhow!("unknown constructor Set state"))?;
        let key_type = root_scalar_set_type(declaration)?
            .ok_or_else(|| anyhow!("constructor Set insert requires a root scalar Set"))?;

        if let Some(guard) = &insert.guard {
            let Value::Bool(guard) = evaluate(guard, environment)? else {
                bail!("constructor Set insert guard must be Bool")
            };
            if !guard {
                continue;
            }
        }

        let key_value = evaluate(&insert.key, environment)?;
        ensure!(
            key_value.scalar_type() == key_type,
            "constructor Set key type mismatch"
        );
        crate::validate_ledger_key_value(&key_type, &key_value)?;
        let key = crate::aligned(&key_value, crate::stored_alignment(&key_type).as_ref())?;
        let set = sets.entry(slot).or_insert_with(HashMap::new);
        *set = set.insert(key, StateValue::Null);
    }

    let mut slots = split_root(state.get_ref(), crate::root_entries(plan))?;
    for (slot, set) in sets {
        slots[slot] = StateValue::Map(set);
    }
    Ok(ChargedState::new(join_root(slots)))
}

/// Build fresh genesis from the artifact's public constructor arguments.
/// This evaluates source initialization off chain; the ledger has no constructor proof.
pub fn construct_state(
    plan: &Plan,
    arguments: &BTreeMap<String, Json>,
) -> Result<ChargedState<Db>> {
    Ok(initialize(plan, arguments, None)?.0)
}

pub(crate) fn initialize(
    plan: &Plan,
    arguments: &BTreeMap<String, Json>,
    host: Option<ConstructorHost<'_>>,
) -> Result<(ChargedState<Db>, Option<crate::control::Session>)> {
    crate::validate_opaque_bytes_codec(plan)?;
    let implicit = Constructor::default();
    let constructor = plan.constructor.as_ref().unwrap_or(&implicit);
    ensure!(
        plan.state.len() <= MAX_FIELDS,
        "contract state has too many fields"
    );
    ensure!(
        !crate::stored_opaque_bytes(&plan.state) || plan.state.len() < SEGMENT,
        "opaque byte state exceeds native root limit"
    );
    ensure!(
        constructor.parameters.len() <= 64,
        "too many constructor parameters"
    );
    ensure!(
        constructor.initializers.len() <= plan.state.len(),
        "too many constructor initializers"
    );
    let action_count = constructor
        .map_inserts
        .len()
        .checked_add(constructor.actions.len())
        .and_then(|count| count.checked_add(constructor.counter_increments.len()))
        .and_then(|count| count.checked_add(constructor.set_inserts.len()))
        .ok_or_else(|| anyhow!("too many constructor collection actions"))?;
    ensure!(
        action_count <= 64,
        "too many constructor collection actions"
    );
    ensure!(
        constructor.actions.is_empty() || constructor.map_inserts.is_empty(),
        "ordered constructor actions cannot be mixed with legacy Map inserts"
    );
    let ordered_counter_actions = constructor.actions.iter().any(|action| {
        matches!(
            action,
            ConstructorAction::Step { .. }
                | ConstructorAction::CounterIncrement { .. }
                | ConstructorAction::InitializeCellFromCounter { .. }
        )
    });
    ensure!(
        constructor.counter_increments.is_empty() || !ordered_counter_actions,
        "ordered constructor Counter actions cannot be mixed with legacy Counter increments"
    );
    for declaration in &plan.state {
        if declaration.kind.get("map").is_some() {
            ensure!(
                flat_map_types(declaration)?.is_some(),
                "unsupported constructor Map schema"
            );
        }
    }
    let mut expected = BTreeSet::new();
    let mut binding_names = BTreeSet::new();
    let mut scalars = BTreeMap::new();
    let mut strings = BTreeMap::new();
    let mut string_bytes = 0usize;
    for parameter in &constructor.parameters {
        ensure!(
            !parameter.name.is_empty()
                && expected.insert(parameter.name.as_str())
                && binding_names.insert(parameter.name.as_str()),
            "invalid or duplicate constructor parameter"
        );
        let value = arguments
            .get(&parameter.name)
            .ok_or_else(|| anyhow!("missing constructor argument"))?;
        if parameter.ty != "Composite" {
            ensure!(
                parameter.schema.is_none() && parameter.projections.is_none(),
                "scalar constructor parameter cannot have Composite metadata"
            );
        }
        match parameter.ty.as_str() {
            "Composite" => {
                let schema_json = parameter
                    .schema
                    .as_ref()
                    .ok_or_else(|| anyhow!("constructor Composite parameter requires a schema"))?;
                let projections = parameter.projections.as_ref().ok_or_else(|| {
                    anyhow!("constructor Composite parameter requires projections")
                })?;
                let schema_bytes = serde_json::to_vec(schema_json)?;
                let schema = Schema::from_json(&schema_bytes)?;
                schema.validate_constructor_schema()?;
                let leaf_types = schema.leaf_types()?;
                ensure!(
                    projections.len() <= leaf_types.len(),
                    "too many constructor Composite projections"
                );
                let mut selected_indices = BTreeSet::new();
                for projection in projections {
                    ensure!(
                        !projection.name.is_empty()
                            && binding_names.insert(projection.name.as_str()),
                        "invalid or duplicate constructor projection name"
                    );
                    let leaf_type = leaf_types
                        .get(projection.index)
                        .ok_or_else(|| anyhow!("constructor projection index out of bounds"))?;
                    ensure!(
                        ScalarType::parse(&projection.ty)? == ScalarType::parse(leaf_type)?,
                        "constructor projection type mismatch"
                    );
                    ensure!(
                        selected_indices.insert(projection.index),
                        "duplicate constructor projection index"
                    );
                }
                let value_bytes = serde_json::to_vec(value)?;
                let leaves = schema.flatten_leaves_json(&value_bytes)?;
                ensure!(
                    leaves.len() == leaf_types.len(),
                    "constructor Composite leaf count mismatch"
                );
                for projection in projections {
                    let leaf_type = &leaf_types[projection.index];
                    let scalar = input_value(leaf_type, &leaves[projection.index])?;
                    scalar.validate()?;
                    scalars.insert(projection.name.clone(), scalar);
                }
            }
            "OpaqueString" => {
                let text = value
                    .as_str()
                    .ok_or_else(|| anyhow!("expected opaque UTF-8 string"))?;
                string_bytes = string_bytes
                    .checked_add(text.len())
                    .ok_or_else(|| anyhow!("constructor byte size overflow"))?;
                ensure!(
                    string_bytes <= scalars::MAX_OPAQUE_STRING_LENGTH,
                    "constructor string byte limit"
                );
                strings.insert(parameter.name.as_str(), text);
            }
            _ => {
                let scalar = input_value(&parameter.ty, value)?;
                let scalar = if plan.opaque_bytes_codec.as_deref() == Some(crate::BINARY_KEY_CODEC)
                {
                    crate::binary_key_value(scalar)?
                } else {
                    scalar
                };
                scalars.insert(parameter.name.clone(), scalar);
            }
        }
    }
    ensure!(
        arguments.len() == expected.len()
            && arguments
                .keys()
                .all(|name| expected.contains(name.as_str())),
        "constructor argument schema mismatch"
    );
    let mut config = BTreeMap::new();
    for declaration in &plan.state {
        ensure!(
            !declaration.name.is_empty() && !config.contains_key(&declaration.name),
            "invalid or duplicate state name"
        );
        config.insert(declaration.name.clone(), default_value(declaration)?);
    }
    let mut initialized = BTreeSet::new();
    let mut cells = Vec::new();
    for initializer in &constructor.initializers {
        ensure!(
            initialized.insert(initializer.state.clone()),
            "duplicate constructor initializer"
        );
        let declaration = plan
            .state
            .iter()
            .find(|decl| decl.name == initializer.state)
            .ok_or_else(|| anyhow!("unknown constructor state cell"))?;
        ensure!(
            cell_type(declaration)? == initializer.ty,
            "constructor initializer type mismatch"
        );
        cells.push((initializer, declaration));
    }
    validate_ordered_action_targets(plan, &constructor.actions, &mut initialized)?;
    let session = match (&constructor.witness, host) {
        (None, None) => None,
        (Some(witness), Some(host)) => {
            ensure!(
                !witness.name.is_empty() && binding_names.insert(&witness.name),
                "invalid or duplicate constructor witness binding"
            );
            let (result, session) = witness.execute(&scalars, host)?;
            scalars.insert(witness.name.clone(), result);
            Some(session)
        }
        (Some(_), None) => bail!("constructor requires a private witness host"),
        (None, Some(_)) => bail!("constructor has no private witness"),
    };
    for (initializer, declaration) in cells {
        let value = match &initializer.value {
            InitialValue::ScalarExpression { expression } => {
                ensure!(
                    initializer.ty != "OpaqueString",
                    "opaque string requires typed initializer"
                );
                let value = evaluate(expression, &scalars)?;
                ensure!(
                    value.scalar_type() == ScalarType::parse(&initializer.ty)?,
                    "constructor scalar expression type mismatch"
                );
                value.validate()?;
                value.public_json()
            }
            InitialValue::OpaqueStringParameter { name } => {
                ensure!(
                    initializer.ty == "OpaqueString",
                    "string initializer type mismatch"
                );
                let text = strings
                    .get(name.as_str())
                    .ok_or_else(|| anyhow!("unknown opaque string parameter"))?;
                opaque_string_state_value(declaration, text)
            }
            InitialValue::OpaqueStringLiteral { value } => {
                ensure!(
                    initializer.ty == "OpaqueString",
                    "string initializer type mismatch"
                );
                opaque_string_state_value(declaration, value)
            }
        };
        config.insert(initializer.state.clone(), value);
    }
    let counter_totals = counter_totals(plan, &constructor.counter_increments, &scalars)?;
    for (state, total) in counter_totals {
        config.insert(state, json!(total.to_string()));
    }
    let state = create_state(plan, &config)?;
    let state = if constructor.actions.is_empty() {
        apply_map_inserts(plan, &constructor.map_inserts, &scalars, state)?
    } else {
        apply_ordered_actions(plan, &constructor.actions, &scalars, state)?
    };
    let state = apply_set_inserts(plan, &constructor.set_inserts, &scalars, state)?;
    Ok((state, session))
}

pub fn deployment_state(plan: &Plan, config: &BTreeMap<String, Json>) -> Result<ChargedState<Db>> {
    ensure!(
        plan.prior_state.is_none(),
        "a migration changes a deployed contract and cannot be deployed"
    );
    construct_state(plan, config)
}

pub(crate) fn check_sealed_state(
    plan: &Plan,
    before: &ChargedState<Db>,
    after: &ChargedState<Db>,
) -> Result<()> {
    if !plan.state.iter().any(|decl| decl.sealed) {
        return Ok(());
    }
    let before = split_root(before.get_ref(), crate::root_entries(plan))?;
    let after = split_root(after.get_ref(), crate::root_entries(plan))?;
    for (slot, declaration) in plan.state.iter().enumerate() {
        if declaration.sealed {
            ensure!(
                before[slot] == after[slot],
                "entrypoint changed sealed state cell"
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod bounded_byte_defaults {
    use super::*;

    #[test]
    fn inactive_reads_bind_typed_defaults_without_reading_storage_or_keys() -> Result<()> {
        let plan: Plan = serde_json::from_value(json!({
            "schemaVersion": 2, "entrypoint": "inspect",
            "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
            "state": [
                {"name":"flag","kind":{"cell":"Bool"}},
                {"name":"count","kind":{"tree":{"counter":true}}},
                {"name":"slots","kind":{"map":["Native","UIntRange<65536>"]}},
                {"name":"members","kind":{"tree":{"set":"Native"}}}
            ],
            "operations": [], "reads": []
        }))?;
        let key = Expr::Reference {
            name: "missing".into(),
        };
        for (step, expected) in [
            (
                ConstructorStep::Read {
                    state: "flag".into(),
                    destination: "v".into(),
                },
                Value::Bool(false),
            ),
            (
                ConstructorStep::Read {
                    state: "count".into(),
                    destination: "v".into(),
                },
                Value::UInt {
                    number: 0u8.into(),
                    maximum: u64::MAX.into(),
                },
            ),
            (
                ConstructorStep::Lookup {
                    state: "slots".into(),
                    destination: "v".into(),
                    key: key.clone(),
                },
                Value::UInt {
                    number: 0u8.into(),
                    maximum: u16::MAX.into(),
                },
            ),
            (
                ConstructorStep::Member {
                    state: "slots".into(),
                    destination: "v".into(),
                    key: key.clone(),
                },
                Value::Bool(false),
            ),
            (
                ConstructorStep::Member {
                    state: "members".into(),
                    destination: "v".into(),
                    key,
                },
                Value::Bool(false),
            ),
        ] {
            let mut bindings = BTreeMap::new();
            step.apply(&plan, &mut [], &mut bindings, false)?;
            assert_eq!(bindings["v"], expected);
            crate::refusal::refused(
                step.apply(&plan, &mut [], &mut bindings, false),
                "duplicate constructor read binding",
            );
        }
        Ok(())
    }

    #[test]
    fn ordered_steps_reject_underflow_missing_keys_and_false_assertions() -> Result<()> {
        let plan: Plan = serde_json::from_value(json!({
            "schemaVersion": 2, "entrypoint": "inspect",
            "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
            "state": [{"name":"count","kind":{"tree":{"counter":true}}},
                {"name":"slots","kind":{"map":["Native","Native"]}}],
            "operations": [], "reads": []
        }))?;
        let state = create_state(
            &plan,
            &BTreeMap::from([("count".into(), json!("0")), ("slots".into(), json!([]))]),
        )?;
        let env = BTreeMap::from([
            (
                "amount".into(),
                Value::UInt {
                    number: 1u32.into(),
                    maximum: u32::MAX.into(),
                },
            ),
            ("key".into(), input_value("Native", &json!("8"))?),
            ("bad".into(), Value::Bool(false)),
        ]);
        let check = |effect, expected| {
            crate::refusal::refused(
                apply_ordered_actions(
                    &plan,
                    &[ConstructorAction::Step {
                        effect,
                        guard: None,
                    }],
                    &env,
                    state.clone(),
                ),
                expected,
            )
        };
        check(
            ConstructorStep::Decrement {
                state: "count".into(),
                amount: Expr::Reference {
                    name: "amount".into(),
                },
            },
            "constructor Counter underflow",
        );
        check(
            ConstructorStep::Lookup {
                state: "slots".into(),
                key: Expr::Reference { name: "key".into() },
                destination: "n".into(),
            },
            "constructor lookup missing key",
        );
        check(
            ConstructorStep::Require {
                condition: Expr::Reference { name: "bad".into() },
            },
            "constructor assertion failed",
        );
        Ok(())
    }

    #[test]
    fn historic_inserts_keep_prior_roots_and_the_highest_cursor() -> Result<()> {
        let plan: Plan = serde_json::from_value(json!({
            "schemaVersion": 2, "entrypoint": "inspect",
            "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
            "state": [{"name":"history","kind":{"merkleTree":3,"historic":true}}],
            "operations": [], "reads": []
        }))?;
        let state = create_state(&plan, &BTreeMap::from([("history".into(), json!([]))]))?;
        let insert = |index: Option<&str>| ConstructorAction::MerkleInsert {
            state: "history".into(),
            hash: Expr::Reference {
                name: "hash".into(),
            },
            index: index.map(|name| Expr::Reference { name: name.into() }),
        };
        let position = |n: u64| Value::UInt {
            number: n.into(),
            maximum: u64::MAX.into(),
        };
        let mut env = BTreeMap::from([
            ("hash".into(), Value::Bytes(vec![7; 32])),
            ("high".into(), position(6)),
            ("low".into(), position(1)),
        ]);
        let actions = [insert(Some("high")), insert(Some("low")), insert(None)];
        let full = apply_ordered_actions(&plan, &actions, &env, state.clone())?;
        let slots = split_root(full.get_ref(), 1)?;
        let (_, count, roots) = crate::merkle_tree_parts(&slots[0], 3, true)?;
        assert_eq!(count, 8);
        assert_eq!(roots.unwrap().iter().count(), 4);
        crate::refusal::refused(
            apply_ordered_actions(&plan, &[insert(None)], &env, full),
            "MerkleTree insertion exceeds capacity",
        );
        env.insert("hash".into(), Value::Bytes(vec![7; 31]));
        crate::refusal::refused(
            apply_ordered_actions(&plan, &actions, &env, state),
            "MerkleTree insertion requires Bytes32",
        );
        Ok(())
    }

    #[test]
    fn implicit_constructor_rejects_even_a_complete_storage_image() -> Result<()> {
        let mut plan: Plan =
            serde_json::from_str(include_str!("../tests/fixtures/unsigned/plan.json"))?;
        let values = BTreeMap::from([("total".into(), json!("0"))]);
        let expected = create_state(&plan, &values)?;
        for constructor in [None, Some(Default::default())] {
            plan.constructor = constructor;
            assert_eq!(deployment_state(&plan, &BTreeMap::new())?, expected);
            crate::refusal::refused(
                deployment_state(&plan, &values),
                "constructor argument schema mismatch",
            );
        }
        Ok(())
    }

    #[test]
    fn changing_an_eight_byte_cell_requires_an_unsealed_slot() {
        let mut plan: Plan = serde_json::from_value(json!({
            "schemaVersion": 2, "entrypoint": "write",
            "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
            "state": [{"name": "count", "kind": {"cell": "UIntRange<18446744073709551616>"}}],
            "operations": [], "reads": []
        }))
        .unwrap();
        let state = |n: u64| {
            ChargedState::new(join_root(vec![StateValue::Cell(Sp::new(
                AlignedValue::from(n),
            ))]))
        };
        let (before, after) = (state(1), state(2));
        check_sealed_state(&plan, &before, &after).unwrap();
        plan.state[0].sealed = true;
        check_sealed_state(&plan, &before, &before).unwrap();
        assert_eq!(
            check_sealed_state(&plan, &before, &after)
                .unwrap_err()
                .to_string(),
            "entrypoint changed sealed state cell"
        );
    }

    #[test]
    fn storage_width_precedes_default_and_inactive_read_materialization() {
        for length in [1024, 1025, 16_777_216] {
            let ty = format!("Bytes<{length}>");
            for kind in [json!({"cell": ty}), json!({"tree": {"scalar": ty}})] {
                let decl = StateDecl {
                    name: "payload".into(),
                    kind,
                    sealed: false,
                };
                let value = default_value(&decl);
                if length == 1024 {
                    assert_eq!(value.unwrap()["values"].as_array().unwrap().len(), length);
                } else {
                    assert_eq!(
                        value.unwrap_err().to_string(),
                        "ledger byte type exceeds the storage limit"
                    );
                }
            }
            let inactive = crate::inactive_read_value(&ty);
            if length == 1024 {
                assert!(matches!(inactive, Ok(Value::Bytes(bytes)) if bytes.len() == length));
            } else {
                assert!(inactive.is_err_and(
                    |error| error.to_string() == "ledger byte type exceeds the storage limit"
                ));
            }
        }
    }
}
