#[path = "common/input.rs"]
mod input;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use input::input_path;
use noctium_runtime::{CheckedCircuit, Db, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, path::Path};

fn fresh(directory: &Path, entry: &str) -> (Plan, CheckedCircuit) {
    let artifact = |extension: &str| {
        std::fs::File::open(directory.join(format!("NativeCounter.{entry}.{extension}"))).unwrap()
    };
    (
        serde_json::from_reader(artifact("impact.json")).unwrap(),
        load_circuit(artifact("zkir")).unwrap(),
    )
}

fn fixture(operation: &str) -> (Plan, CheckedCircuit) {
    if let Some(directory) = std::env::var_os("NOCTIUM_COUNTER_SNAPSHOT_SOURCE_DIR") {
        let entry = match operation {
            "decrement" => "reduce",
            "reset" => "resetCounters",
            "read" => "readCounters",
            name => name,
        };
        return fresh(Path::new(&directory), entry);
    }
    let (plan, circuit): (&str, &[u8]) = match operation {
        "bump" => (
            include_str!("fixtures/native-counter/321/NativeCounter.bump.impact.json"),
            include_bytes!("fixtures/native-counter/321/NativeCounter.bump.zkir"),
        ),
        "decrement" => (
            include_str!("fixtures/native-counter/321/NativeCounter.reduce.impact.json"),
            include_bytes!("fixtures/native-counter/321/NativeCounter.reduce.zkir"),
        ),
        "reset" => (
            include_str!("fixtures/native-counter/321/NativeCounter.resetCounters.impact.json"),
            include_bytes!("fixtures/native-counter/321/NativeCounter.resetCounters.zkir"),
        ),
        "read" => (
            include_str!("fixtures/native-counter/321/NativeCounter.readCounters.impact.json"),
            include_bytes!("fixtures/native-counter/321/NativeCounter.readCounters.zkir"),
        ),
        "guarded" => (
            include_str!("fixtures/native-counter/321/NativeCounter.guarded.impact.json"),
            include_bytes!("fixtures/native-counter/321/NativeCounter.guarded.zkir"),
        ),
        _ => unreachable!(),
    };
    (
        serde_json::from_str(plan).unwrap(),
        load_circuit(circuit).unwrap(),
    )
}

fn inputs(plan: &Plan, enabled: bool) -> BTreeMap<String, Json> {
    plan.circuit
        .inputs
        .iter()
        .map(|input| {
            let value = match input.name.as_str() {
                "owner" => json!({"kind":"bytes", "values":vec![0u8; 32]}),
                "spender" => json!({"kind":"bytes", "values":vec![1u8; 32]}),
                "enabled" => json!(enabled),
                other => panic!("unexpected input {other}"),
            };
            (input.name.clone(), value)
        })
        .collect()
}

fn total(state: &ChargedState<Db>, expected: u64) {
    let StateValue::Array(state) = state.get_ref() else {
        panic!("expected state array")
    };
    let StateValue::Cell(value) = state.get(0).unwrap() else {
        panic!("expected counter Cell")
    };
    assert_eq!(**value, AlignedValue::from(expected));
}

fn epoch(state: &ChargedState<Db>, spender: u8, expected: u64) {
    let StateValue::Array(state) = state.get_ref() else {
        panic!("expected state array")
    };
    let StateValue::Map(owners) = state.get(1).unwrap() else {
        panic!("expected owners map")
    };
    let owner: AlignedValue = [0u8; 32].into();
    let spender: AlignedValue = [spender; 32].into();
    let StateValue::Map(spenders) = &*owners.get(&owner).unwrap() else {
        panic!("expected spender map")
    };
    let StateValue::Cell(value) = &*spenders.get(&spender).unwrap() else {
        panic!("expected nested counter Cell")
    };
    assert_eq!(**value, AlignedValue::from(expected));
}

#[test]
#[ignore = "needs fresh NativeCounter ledger output"]
fn a_new_counter_reads_as_zero() {
    let directory = input_path(
        "NOCTIUM_COUNTER_SNAPSHOT_SOURCE_DIR",
        "the ledger output of tests/NativeCounter.lean",
    );
    let (plan, relation) = fresh(&directory, "readTotal");
    let initial = create_state(
        &plan,
        &BTreeMap::from([("total".into(), json!("0")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    let read = prepare(
        &plan,
        &BTreeMap::new(),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    check(&read, &relation).unwrap();
    assert_eq!(read.after.state, initial);
    assert_eq!(
        read.returns_json(),
        BTreeMap::from([("totalValue".into(), json!("0"))])
    );
}

#[test]
fn native_counter_codec_updates_reads_guards_and_checked_arithmetic() {
    let (bump, _) = fixture("bump");
    let initial = create_state(
        &bump,
        &BTreeMap::from([("total".into(), json!("0")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    total(&initial, 0);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let (guarded, circuit) = fixture("guarded");
    let inactive = prepare(
        &guarded,
        &inputs(&guarded, false),
        &initial,
        params,
        address,
    )
    .unwrap();
    check(&inactive, &circuit).unwrap();
    assert_eq!(inactive.after.state, initial);
    let mut state = initial.clone();
    for (operation, expected_total, expected_epoch) in [
        ("bump", 3, 1),
        ("bump", 6, 2),
        ("decrement", 4, 1),
        ("reset", 0, 0),
    ] {
        let (plan, circuit) = fixture(operation);
        let execution = prepare(&plan, &inputs(&plan, true), &state, params, address).unwrap();
        check(&execution, &circuit).unwrap();
        state = execution.after.state;
        total(&state, expected_total);
        epoch(&state, 1, expected_epoch);
    }
    let (reset, reset_circuit) = fixture("reset");
    let mut missing_leaf = inputs(&reset, true);
    missing_leaf.insert(
        "spender".into(),
        json!({"kind":"bytes", "values":vec![2u8; 32]}),
    );
    refusal::refused(
        prepare(&reset, &missing_leaf, &initial, params, address),
        "native state prefix rejected",
    );

    let (seed, seed_circuit) = fixture("bump");
    let seeded = prepare(&seed, &inputs(&seed, true), &initial, params, address).unwrap();
    check(&seeded, &seed_circuit).unwrap();
    let (read, read_circuit) = fixture("read");
    let observed = prepare(
        &read,
        &inputs(&read, true),
        &seeded.after.state,
        params,
        address,
    )
    .unwrap();
    check(&observed, &read_circuit).unwrap();
    assert_eq!(
        observed.returns_json(),
        BTreeMap::from([
            ("totalValue".into(), json!("3")),
            ("epochValue".into(), json!("1")),
        ])
    );
    assert_eq!(observed.after.state, seeded.after.state);
    refusal::refused(
        prepare(&read, &inputs(&read, true), &initial, params, address),
        "missing map path key",
    );
    let mut absent = inputs(&read, true);
    absent.insert(
        "spender".into(),
        json!({"kind":"bytes", "values":vec![2u8; 32]}),
    );
    refusal::refused(
        prepare(&read, &absent, &seeded.after.state, params, address),
        "missing map path key",
    );
    let reset_absent =
        prepare(&reset, &missing_leaf, &seeded.after.state, params, address).unwrap();
    check(&reset_absent, &reset_circuit).unwrap();
    total(&reset_absent.after.state, 0);
    epoch(&reset_absent.after.state, 1, 1);
    epoch(&reset_absent.after.state, 2, 0);
    let read_zero = prepare(&read, &absent, &reset_absent.after.state, params, address).unwrap();
    check(&read_zero, &read_circuit).unwrap();
    assert_eq!(read_zero.after.state, reset_absent.after.state);
    assert_eq!(
        read_zero.returns_json(),
        BTreeMap::from([
            ("totalValue".into(), json!("0")),
            ("epochValue".into(), json!("0")),
        ])
    );
    let (decrement, _) = fixture("decrement");
    refusal::refused(
        prepare(
            &decrement,
            &inputs(&decrement, true),
            &state,
            params,
            address,
        ),
        "native state prefix rejected",
    );
    let overflow = create_state(
        &bump,
        &BTreeMap::from([
            ("total".into(), json!(u64::MAX.to_string())),
            ("epochs".into(), json!([])),
        ]),
    )
    .unwrap();
    refusal::refused(
        prepare(&bump, &inputs(&bump, true), &overflow, params, address),
        "native state prefix rejected",
    );
    let mut field_plan = bump.clone();
    field_plan.state[0].kind = json!({"tree":{"scalar":"Native"}});
    let wrong_codec = create_state(
        &field_plan,
        &BTreeMap::from([("total".into(), json!("0")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    refusal::refused(
        prepare(&bump, &inputs(&bump, true), &wrong_codec, params, address),
        "state cell alignment or encoding mismatch",
    );
}
