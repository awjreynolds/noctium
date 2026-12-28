//! Exchanges the states of contracts with 17 and with 226 fields with Compact 0.38.0.
//!
//! `tests/compact/state-layout.mjs` records the states. Compact reads each one from its bytes,
//! so a Noctium state with the same bytes is one that Compact reads.

#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, Value, check,
    constructor::construct_state,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue},
    load_circuit, prepare, prepare_with_context,
};
use num_bigint::BigUint;
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, ContractState, StateValue},
};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use std::collections::BTreeMap;

fn recorded() -> Json {
    serde_json::from_str(include_str!("fixtures/state-layout/compact.json")).unwrap()
}

fn entry(name: &str) -> (Plan, CheckedCircuit) {
    let (plan, circuit): (&[u8], &[u8]) = match name {
        "put" => (
            include_bytes!("fixtures/state-layout/321/StateLayout.put.impact.json"),
            include_bytes!("fixtures/state-layout/321/StateLayout.put.zkir"),
        ),
        "get" => (
            include_bytes!("fixtures/state-layout/321/StateLayout.get.impact.json"),
            include_bytes!("fixtures/state-layout/321/StateLayout.get.zkir"),
        ),
        "clear" => (
            include_bytes!("fixtures/state-layout/321/StateLayout.clear.impact.json"),
            include_bytes!("fixtures/state-layout/321/StateLayout.clear.zkir"),
        ),
        other => panic!("no entrypoint {other}"),
    };
    (
        serde_json::from_slice(plan).unwrap(),
        load_circuit(circuit).unwrap(),
    )
}

fn compact_bytes(recorded: &Json, state: &str) -> Vec<u8> {
    hex::decode(recorded["states"][state].as_str().unwrap()).unwrap()
}

fn compact_state(recorded: &Json, state: &str) -> ChargedState<Db> {
    let bytes = compact_bytes(recorded, state);
    tagged_deserialize::<ContractState<Db>>(&mut bytes.as_slice())
        .unwrap()
        .data
}

fn state_bytes(state: &ChargedState<Db>) -> Vec<u8> {
    let snapshot = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&snapshot, &mut bytes).unwrap();
    bytes
}

fn foreign(family: ForeignFamily, role: ForeignRole, bytes: &[u8]) -> Json {
    Value::Foreign(ForeignValue::from_bytes(ForeignType::new(family, role), bytes).unwrap())
        .public_json()
}

/// The recorded Compact arguments in the form of the Noctium inputs.
fn arguments(recorded: &Json) -> BTreeMap<String, Json> {
    let values = &recorded["values"];
    let number = |name: &str| values[name].as_str().unwrap().parse::<BigUint>().unwrap();
    let scalar = |name: &str, family, role| {
        let mut bytes = number(name).to_bytes_le();
        bytes.resize(32, 0);
        foreign(family, role, &bytes)
    };
    let mut point = vec![2];
    point.extend(
        values["p"]["x"]
            .as_str()
            .unwrap()
            .parse::<BigUint>()
            .unwrap()
            .to_bytes_be(),
    );
    let edwards = values["e"]["y"]
        .as_str()
        .unwrap()
        .parse::<BigUint>()
        .unwrap()
        .to_bytes_le();
    let hash = hex::decode(values["hash"].as_str().unwrap()).unwrap();
    BTreeMap::from([
        ("ready".into(), values["ready"].clone()),
        ("count".into(), values["count"].clone()),
        ("index".into(), values["index"].clone()),
        ("part".into(), values["part"].clone()),
        ("large".into(), values["large"].clone()),
        ("tag".into(), values["tag"].clone()),
        ("hash".into(), json!({"kind": "bytes", "values": hash})),
        (
            "b".into(),
            scalar("b", ForeignFamily::Secp256k1, ForeignRole::Base),
        ),
        (
            "c".into(),
            scalar("c", ForeignFamily::Curve25519, ForeignRole::Scalar),
        ),
        (
            "r".into(),
            scalar("r", ForeignFamily::Secp256r1, ForeignRole::Scalar),
        ),
        (
            "p".into(),
            foreign(ForeignFamily::Secp256k1, ForeignRole::Point, &point),
        ),
        (
            "e".into(),
            foreign(ForeignFamily::Curve25519, ForeignRole::Point, &edwards),
        ),
        (
            "j".into(),
            json!({"kind": "jubjubPoint", "x": values["j"]["x"], "y": values["j"]["y"]}),
        ),
    ])
}

fn compiled(directory: &str, contract: &str, name: &str) -> (Plan, CheckedCircuit) {
    let read = |suffix: &str| {
        let path = format!(
            "{}/tests/fixtures/state-layout/{directory}/{contract}.{name}.{suffix}",
            env!("CARGO_MANIFEST_DIR")
        );
        std::fs::read(path).unwrap()
    };
    let circuit = load_circuit(read("zkir").as_slice()).unwrap();
    (
        serde_json::from_slice(&read("impact.json")).unwrap(),
        circuit,
    )
}

fn run(name: &str, inputs: &BTreeMap<String, Json>, state: &ChargedState<Db>) -> Execution {
    call(&entry(name), inputs, state)
}

fn call(
    (plan, circuit): &(Plan, CheckedCircuit),
    inputs: &BTreeMap<String, Json>,
    state: &ChargedState<Db>,
) -> Execution {
    let execution = prepare(
        plan,
        inputs,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    check(&execution, circuit).unwrap();
    execution
}

fn key(arguments: &BTreeMap<String, Json>) -> BTreeMap<String, Json> {
    ["ready", "count", "index"]
        .map(|name| (name.to_owned(), arguments[name].clone()))
        .into()
}

#[test]
fn noctium_and_compact_write_the_same_states() {
    let recorded = recorded();
    let arguments = arguments(&recorded);
    let initial = construct_state(&entry("put").0, &BTreeMap::new()).unwrap();
    assert_eq!(state_bytes(&initial), compact_bytes(&recorded, "initial"));
    let put = run("put", &arguments, &initial).after.state;
    assert_eq!(state_bytes(&put), compact_bytes(&recorded, "put"));
    let clear = run("clear", &key(&arguments), &put).after.state;
    assert_eq!(state_bytes(&clear), compact_bytes(&recorded, "clear"));
}

#[test]
fn noctium_reads_the_state_that_compact_wrote() {
    let recorded = recorded();
    let arguments = arguments(&recorded);
    let state = compact_state(&recorded, "put");
    let results = run("get", &key(&arguments), &state).returns_json();
    for (result, argument) in [
        ("flagOut", "ready"),
        ("smallOut", "count"),
        ("shareOut", "part"),
        ("amountOut", "large"),
        ("plainOut", "tag"),
        ("digestOut", "hash"),
        ("baseOut", "b"),
        ("scalarOut", "c"),
        ("pointOut", "p"),
        ("edwardsOut", "e"),
        ("embeddedOut", "j"),
        ("openedOut", "ready"),
        ("partOut", "part"),
        ("linkOut", "j"),
        ("keyOut", "tag"),
        ("nestedOut", "r"),
        ("totalOut", "count"),
    ] {
        assert_eq!(results[result], arguments[argument], "{result}");
    }
    assert_eq!(results["memberOut"], json!(true));
}

#[test]
fn a_root_of_three_levels_is_exchanged_with_compact() {
    let recorded = &recorded()["wide"];
    let entries = ["put", "get"].map(|name| compiled("wide", "StateLayoutWide", name));
    let [put, get] = &entries;
    assert_eq!(recorded["cells"], json!(put.0.state.len()));
    let values = recorded["values"].as_object().unwrap();
    let inputs = values.iter().map(|(name, value)| {
        let value = match value.as_str().and_then(|text| hex::decode(text).ok()) {
            Some(bytes) if bytes.len() == 32 => json!({"kind": "bytes", "values": bytes}),
            _ => value.clone(),
        };
        (name.clone(), value)
    });
    let inputs: BTreeMap<_, _> = inputs.collect();

    let initial = construct_state(&put.0, &BTreeMap::new()).unwrap();
    assert_eq!(state_bytes(&initial), compact_bytes(recorded, "initial"));
    let top = fields(initial.get_ref());
    let segments = top.iter().map(|part| fields(part).len());
    assert_eq!(segments.collect::<Vec<_>>(), [1, 15]);
    let written = call(put, &inputs, &initial).after.state;
    assert_eq!(state_bytes(&written), compact_bytes(recorded, "put"));

    let results = call(get, &BTreeMap::new(), &compact_state(recorded, "put")).returns_json();
    assert_eq!(results.len(), 9);
    for (name, value) in inputs {
        assert_eq!(results[&name.replace('v', "out")], value, "{name}");
    }
}

#[test]
fn a_root_write_in_another_form_is_refused() {
    let recorded = recorded();
    let arguments = arguments(&recorded);
    let state = compact_state(&recorded, "initial");
    let plan: Json = serde_json::from_slice(include_bytes!(
        "fixtures/state-layout/321/StateLayout.put.impact.json"
    ))
    .unwrap();
    let refusal = |change: &dyn Fn(&mut Vec<Json>)| {
        let mut plan = plan.clone();
        change(plan["operations"].as_array_mut().unwrap());
        let plan = serde_json::from_value(plan).unwrap();
        let result = prepare(
            &plan,
            &arguments,
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        );
        result.err().map(|error| format!("{error:#}"))
    };
    assert_eq!(refusal(&|_| ()), None);

    let stored = |operations: &[Json], key: &str, form: &str| {
        operations
            .iter()
            .position(|op| op["storage"] == true && op[key] == form)
            .unwrap()
    };
    let width = refusal(&|operations| {
        let write = stored(operations, "alignment", "bytes:16");
        operations[write]["alignment"] = json!("field");
    });
    let width = width.unwrap();
    assert!(width.contains("Cell write alignment differs"), "{width}");
    let schema = refusal(&|operations| {
        let write = stored(operations, "schema", "Secp256k1Base");
        operations[write]["schema"] = json!("Secp256r1Scalar");
    });
    let schema = schema.unwrap();
    assert!(schema.contains("Cell write type differs"), "{schema}");
    let slot = refusal(&|operations| {
        let write = stored(operations, "alignment", "bytes:16");
        operations[write - 1]["alignment"] = json!("field");
    });
    let slot = slot.unwrap();
    assert!(
        slot.contains("a root write does not start with its slot"),
        "{slot}"
    );
}

#[test]
fn a_plan_with_another_target_or_a_key_that_is_no_boolean_is_refused() {
    let recorded = recorded();
    let arguments = arguments(&recorded);
    let state = compact_state(&recorded, "initial");
    let plan: Json = serde_json::from_slice(include_bytes!(
        "fixtures/state-layout/321/StateLayout.put.impact.json"
    ))
    .unwrap();
    let call = |plan: Json| {
        prepare(
            &serde_json::from_value(plan).unwrap(),
            &arguments,
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    call(plan.clone()).unwrap();

    let boolean = plan["operations"]
        .as_array()
        .unwrap()
        .iter()
        .position(|op| op["op"] == "indexPath" && op["keys"][0]["alignment"] == "bytes:1")
        .unwrap();
    for (key, reason) in [
        (
            json!({"tag": "constant", "value": "3"}),
            "noncanonical Bool map key",
        ),
        (
            json!({"tag": "reference", "name": "hash"}),
            "bytes have no numeric scalar encoding",
        ),
    ] {
        let mut changed = plan.clone();
        changed["operations"][boolean]["keys"][0]["expression"] = key;
        refused(call(changed), reason);
    }

    let mut target = plan.clone();
    target["target"] = json!("other");
    let mut profile = plan;
    profile["targetProfile"]["zkir"] = json!("other");
    for (case, changed) in [("target", target), ("target profile", profile)] {
        refused_in(
            case,
            call(changed),
            "plan target differs from linked native profile",
        );
    }
}

#[test]
fn a_flat_root_with_seventeen_fields_is_refused() {
    let recorded = recorded();
    let nested = compact_state(&recorded, "put");
    let StateValue::Array(segments) = nested.get_ref() else {
        panic!("root array")
    };
    assert_eq!(segments.len(), 2);
    let StateValue::Array(first) = segments.get(0).unwrap() else {
        panic!("first segment")
    };
    assert_eq!(first.len(), 2);
    let short = ChargedState::new(StateValue::Array(first.clone()));
    let (plan, _) = entry("get");
    let inputs = key(&arguments(&recorded));
    refused(
        prepare(
            &plan,
            &inputs,
            &short,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "contract state root is not an Array",
    );
}

fn fields(root: &StateValue<Db>) -> Vec<StateValue<Db>> {
    let StateValue::Array(entries) = root else {
        panic!("root array")
    };
    entries.iter_deref().cloned().collect()
}

#[test]
fn collections_behave_alike_in_a_flat_and_a_nested_root() {
    const PADS: usize = 12;
    let own = ContractAddress(HashOutput([9; 32]));
    let bytes = |byte: u8| json!({"kind": "bytes", "values": vec![byte; 32]});
    let owner = ("owner".to_owned(), bytes(7));
    let update = |enabled: bool| {
        BTreeMap::from([
            owner.clone(),
            ("enabled".into(), json!(enabled)),
            ("amount".into(), json!("41")),
            ("count".into(), json!("3")),
        ])
    };
    let clear = |enabled: bool| BTreeMap::from([owner.clone(), ("enabled".into(), json!(enabled))]);
    let steps = [
        ("setup", BTreeMap::from([owner.clone()])),
        (
            "book",
            BTreeMap::from([
                owner.clone(),
                ("key".into(), bytes(6)),
                ("offered_nonce".into(), bytes(2)),
                ("offered_color".into(), bytes(1)),
                ("offered_value".into(), json!("5")),
            ]),
        ),
        ("update", update(false)),
        ("update", update(true)),
        ("clear", clear(false)),
        ("clear", clear(true)),
    ];
    let [flat_steps, nested_steps] = ["FlatCollections", "NestedCollections"].map(|contract| {
        let mut state =
            construct_state(&compiled("321", contract, "setup").0, &BTreeMap::new()).unwrap();
        let mut results = Vec::new();
        for (name, inputs) in &steps {
            let (plan, circuit) = compiled("321", contract, name);
            let context = QueryContext::new(state.clone(), own);
            let execution = prepare_with_context(&plan, inputs, context, &INITIAL_PARAMETERS)
                .unwrap_or_else(|error| panic!("{contract} {name}: {error:?}"));
            let activity = check(&execution, &circuit)
                .unwrap_or_else(|error| panic!("{contract} {name}: {error:?}"));
            assert_eq!(activity, execution.activity_schedule, "{contract} {name}");
            state = execution.after.state.clone();
            results.push((name, execution.returns_json(), state.clone()));
        }
        results
    });
    for (index, ((name, flat, flat_state), (_, nested, nested_state))) in
        flat_steps.iter().zip(&nested_steps).enumerate()
    {
        assert_eq!(flat, nested, "{name}");
        // Twenty-six fields are a segment of eleven and a segment of fifteen.
        let segments = fields(nested_state.get_ref());
        assert_eq!(
            segments
                .iter()
                .map(|part| fields(part).len())
                .collect::<Vec<_>>(),
            [11, 15]
        );
        let all = segments.iter().flat_map(fields).collect::<Vec<_>>();
        assert_eq!(all[PADS..], fields(flat_state.get_ref()), "{name}");
        if let Some((_, _, previous)) = index.checked_sub(1).map(|index| &nested_steps[index]) {
            // A false guard leaves the state as it was; every other step changes it.
            assert_eq!(nested_state == previous, matches!(index, 2 | 4), "{name}");
        }
    }
}
