//! Constructor evaluation and immutable deployment cells.
use crate::ledger_cell::in_field;
use crate::{
    Db, Expr, Plan, ScalarType, StateDecl, Value,
    aggregates::Schema,
    create_state, evaluate,
    root_layout::{MAX_FIELDS, SEGMENT, join_root, split_root},
    scalars,
    value::input_value,
};
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::collections::{BTreeMap, BTreeSet};
use storage::{arena::Sp, storage::HashMap};

pub use crate::plan::constructor::{
    Constructor, ConstructorAction, ConstructorStep, ConstructorWitness, CounterIncrement,
    InitialValue, Initializer, MapInsert, Parameter, Projection, RecordKeyMapValue, SetInsert,
};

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

/// Decode a canonical UTF-8 metadata atom.
pub fn decode_opaque_string(value: &AlignedValue) -> Result<String> {
    ensure!(
        value.alignment == Alignment::singleton(AlignmentAtom::Compress)
            && value.value.0.len() == 1,
        "invalid opaque string alignment"
    );
    let text = String::from_utf8(value.value.0[0].0.clone())?;
    scalars::check_opaque_string(&text)?;
    Ok(text)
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
    crate::value::validate_storage_scalar_type(&ty)?;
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
            return crate::ledger_schema::record_values::default_record_value(record);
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
    let key = crate::ledger_schema::paths::ledger_key_type(&types[0])?;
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
    Ok(Some(crate::ledger_schema::paths::ledger_key_type(key)?))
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
    let (depth, historic) = crate::ledger_schema::trees::checked_merkle_tree_schema(&decl.kind)?;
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
    let ty = crate::ledger_schema::trees::validate_tree_scalar_type(ty)?;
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
        let map = maps.entry(slot).or_default();
        *map = map.insert(key, StateValue::Cell(Sp::new(value)));
    }

    let mut slots = split_root(
        state.get_ref(),
        crate::ledger_schema::key_codec::root_entries(plan),
    )?;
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
        crate::ledger_schema::paths::ledger_key_type(&outer[0])? == ScalarType::Bytes32
            && crate::ledger_schema::paths::ledger_key_type(&inner[0])? == ScalarType::Native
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
    crate::ledger_schema::paths::validate_ledger_key_value(&expected, &value)?;
    crate::value::encoding::aligned(
        &value,
        crate::value::encoding::stored_alignment(&expected).as_ref(),
    )
}

fn record_cell_slot(
    plan: &Plan,
    name: &str,
) -> Result<(usize, crate::ledger_schema::records::CheckedRecordSchema)> {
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
    Ok((
        slot,
        crate::ledger_schema::records::checked_root_cell_record_schema(schema)?,
    ))
}

fn record_map_slot(
    plan: &Plan,
    name: &str,
) -> Result<(usize, crate::ledger_schema::records::CheckedRecordSchema)> {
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
        crate::ledger_schema::paths::ledger_key_type(&map[0])? == ScalarType::Bytes32,
        "constructor record Map key must be Bytes32"
    );
    let record = map[1]
        .as_object()
        .filter(|value| value.len() == 1)
        .and_then(|value| value.get("composite"))
        .ok_or_else(|| anyhow!("constructor record Map value must be a record"))?;
    Ok((
        slot,
        crate::ledger_schema::records::checked_typed_record_schema(record)?,
    ))
}

enum RecordKeyMapValueSchema {
    Scalar(ScalarType),
    Record(crate::ledger_schema::records::CheckedRecordSchema),
}

fn record_key_map_slot(
    plan: &Plan,
    name: &str,
) -> Result<(
    usize,
    crate::ledger_schema::records::CheckedRecordSchema,
    RecordKeyMapValueSchema,
)> {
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
        RecordKeyMapValueSchema::Record(crate::ledger_schema::records::checked_typed_record_schema(
            record,
        )?)
    } else {
        bail!("constructor record-key Map value must be scalar or record")
    };
    Ok((
        slot,
        crate::ledger_schema::records::checked_typed_record_schema(key_schema)?,
        value_schema,
    ))
}

fn record_list_slot(
    plan: &Plan,
    name: &str,
) -> Result<(usize, crate::ledger_schema::records::CheckedRecordSchema)> {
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
    Ok((
        slot,
        crate::ledger_schema::records::checked_list_record_schema(schema)?,
    ))
}

fn record_set_slot(
    plan: &Plan,
    name: &str,
) -> Result<(usize, crate::ledger_schema::records::CheckedRecordSchema)> {
    let slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == name)
        .ok_or_else(|| anyhow!("unknown constructor record Set state"))?;
    let schema =
        crate::ledger_schema::collections::ordinary_record_set_schema(plan, u32::try_from(slot)?)
            .ok_or_else(|| anyhow!("constructor record insert requires a root record Set"))?;
    Ok((
        slot,
        crate::ledger_schema::records::checked_typed_record_schema(schema)?,
    ))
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
    crate::ledger_schema::paths::validate_ledger_key_value(&key_type, &key_value)?;
    let value = evaluate(value, environment)?;
    ensure!(
        value.scalar_type() == value_type,
        "constructor Map value type mismatch"
    );
    value.validate()?;
    Ok((
        slot,
        crate::value::encoding::aligned(
            &key_value,
            crate::value::encoding::stored_alignment(&key_type).as_ref(),
        )?,
        crate::value::encoding::aligned_storage_cell(&value)?,
    ))
}

fn constructor_counter_value(value: &StateValue<Db>) -> Result<u64> {
    let StateValue::Cell(value) = value else {
        bail!("constructor Counter state requires cell storage")
    };
    let value =
        crate::value::encoding::decode_state_cell(value, "UIntRange<18446744073709551616>", "u64")?;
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
    let Value::UInt { number, .. } = crate::value::encoding::decode_state_cell(
        length,
        "UIntRange<18446744073709551616>",
        "u64",
    )?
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
        crate::ledger_schema::paths::validate_ledger_key_value(&key_type, &key_value)?;
        let key = crate::value::encoding::aligned(
            &key_value,
            crate::value::encoding::stored_alignment(&key_type).as_ref(),
        )?;
        let set = sets.entry(slot).or_default();
        *set = set.insert(key, StateValue::Null);
    }

    let mut slots = split_root(
        state.get_ref(),
        crate::ledger_schema::key_codec::root_entries(plan),
    )?;
    for (slot, set) in sets {
        slots[slot] = StateValue::Map(set);
    }
    Ok(ChargedState::new(join_root(slots)))
}

pub(crate) fn check_sealed_state(
    plan: &Plan,
    before: &ChargedState<Db>,
    after: &ChargedState<Db>,
) -> Result<()> {
    if !plan.state.iter().any(|decl| decl.sealed) {
        return Ok(());
    }
    let before = split_root(
        before.get_ref(),
        crate::ledger_schema::key_codec::root_entries(plan),
    )?;
    let after = split_root(
        after.get_ref(),
        crate::ledger_schema::key_codec::root_entries(plan),
    )?;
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
mod bounded_byte_defaults;

#[cfg(test)]
use actions::apply_ordered_actions;
mod actions;
pub use actions::ConstructorRefusal;
mod initialization;
#[cfg(feature = "localnet")]
pub(crate) use initialization::check_constructor_argument;
pub(crate) use initialization::initialize;
pub use initialization::{construct_state, deployment_state};
