#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, check, create_state, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, ContractState};
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

type Fixture = (Plan, CheckedCircuit);

fn fixture(name: &str) -> Fixture {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_TWO_PARENT_RECORD_MAP_DIR")
            .expect("set NOCTIUM_TWO_PARENT_RECORD_MAP_DIR to fresh Lean emission"),
    );
    let stem = format!("TwoParentRecordMap.{name}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit =
        load_circuit(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, circuit)
}

fn path(owner: u8, group: u8) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "owner".into(),
            json!({"kind":"bytes", "values":vec![owner; 32]}),
        ),
        (
            "group".into(),
            json!({"kind":"bytes", "values":vec![group; 32]}),
        ),
    ])
}

fn key(owner: u8, group: u8, amount: u16) -> BTreeMap<String, Json> {
    let mut inputs = path(owner, group);
    inputs.insert("active".into(), json!(true));
    inputs.insert("amount".into(), json!(amount.to_string()));
    inputs
}

fn default_inputs(owner: u8, group: u8, enabled: bool) -> BTreeMap<String, Json> {
    let mut inputs = key(owner, group, 513);
    inputs.insert("enabled".into(), json!(enabled));
    inputs
}

fn write_inputs(owner: u8, group: u8, code: u16, enabled: bool) -> BTreeMap<String, Json> {
    let mut inputs = default_inputs(owner, group, enabled);
    inputs.insert("accepted".into(), json!(true));
    inputs.insert("code".into(), json!(code.to_string()));
    inputs
}

fn run(fixture: &Fixture, inputs: BTreeMap<String, Json>, state: &ChargedState<Db>) -> Execution {
    let execution = prepare(
        &fixture.0,
        &inputs,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap_or_else(|error| panic!("{}: {error}", fixture.0.entrypoint));
    assert_eq!(
        check(&execution, &fixture.1).unwrap(),
        execution.activity_schedule
    );
    execution
}

fn state_bytes(state: &ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

#[test]
#[ignore = "requires fresh TwoParentRecordMap artifacts"]
fn two_parent_record_default_overwrite_and_read_match_compact() {
    let setup = fixture("setup");
    let default = fixture("defaultMemo");
    let upsert = fixture("upsert");
    let inspect = fixture("inspect");
    let mut state = create_state(&setup.0, &BTreeMap::from([("memos".into(), json!([]))])).unwrap();
    for (owner, group) in [(1, 10), (1, 11), (2, 10)] {
        state = run(&setup, path(owner, group), &state).after.state;
    }
    state = run(&upsert, write_inputs(1, 11, 22, true), &state)
        .after
        .state;
    state = run(&upsert, write_inputs(2, 10, 99, true), &state)
        .after
        .state;

    let inspect_value =
        |state: &ChargedState<Db>, owner: u8, group: u8, amount: u16, accepted: bool, code: u16| {
            let execution = run(&inspect, key(owner, group, amount), state);
            let returns = execution.returns_json();
            assert_eq!(returns["present"], json!(true));
            assert_eq!(returns["storedAccepted"], json!(accepted));
            assert_eq!(returns["storedCode"], json!(code.to_string()));
            assert_eq!(state_bytes(&execution.after.state), state_bytes(state));
            execution
        };
    inspect_value(&state, 1, 11, 513, true, 22);
    inspect_value(&state, 2, 10, 513, true, 99);

    let before_inactive = state_bytes(&state);
    let inactive_default = run(&default, default_inputs(1, 10, false), &state);
    assert_eq!(
        inactive_default.returns_json()["presentBefore"],
        json!(false)
    );
    assert_eq!(
        inactive_default.returns_json()["presentAfter"],
        json!(false)
    );
    state = inactive_default.after.state;
    let inactive_write = run(&upsert, write_inputs(1, 10, 41, false), &state);
    assert_eq!(inactive_write.returns_json()["presentBefore"], json!(false));
    assert_eq!(inactive_write.returns_json()["presentAfter"], json!(false));
    state = inactive_write.after.state;
    assert_eq!(state_bytes(&state), before_inactive);

    let inserted = run(&default, default_inputs(1, 10, true), &state);
    assert_eq!(inserted.returns_json()["presentBefore"], json!(false));
    assert_eq!(inserted.returns_json()["presentAfter"], json!(true));
    state = inserted.after.state;
    inspect_value(&state, 1, 10, 513, false, 0);
    let overwritten = run(&upsert, write_inputs(1, 10, 41, true), &state);
    assert_eq!(overwritten.returns_json()["presentBefore"], json!(true));
    assert_eq!(overwritten.returns_json()["presentAfter"], json!(true));
    state = overwritten.after.state;
    let mut selected = inspect_value(&state, 1, 10, 513, true, 41);
    selected.preimage.public_transcript_outputs[1] = Fr::from(0u64);
    refused(
        selected.preimage.check(inspect.1.as_ir()),
        "Public transcript input mismatch",
    );
    inspect_value(&state, 1, 11, 513, true, 22);
    inspect_value(&state, 2, 10, 513, true, 99);

    let before_invalid = state_bytes(&state);
    exact::refused(
        prepare(
            &inspect.0,
            &key(1, 10, 514),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "missing map path key",
    );
    for (owner, group) in [(3, 10), (1, 12)] {
        for (fixture, inputs) in [
            (&default, default_inputs(owner, group, true)),
            (&upsert, write_inputs(owner, group, 41, true)),
        ] {
            exact::refused(
                prepare(
                    &fixture.0,
                    &inputs,
                    &state,
                    &INITIAL_PARAMETERS,
                    ContractAddress::default(),
                ),
                "native map membership query rejected",
            );
        }
    }
    assert_eq!(state_bytes(&state), before_invalid);
}
