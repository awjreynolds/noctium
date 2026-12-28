#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, check, create_state, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn artifacts() -> PathBuf {
    PathBuf::from(
        std::env::var_os("NOCTIUM_SELECTED_LIST_RECOVERY_DIR")
            .expect("set fresh SelectedListRecovery artifacts"),
    )
}

fn fixture(directory: &std::path::Path, entry: &str) -> (Plan, CheckedCircuit) {
    let stem = format!("SelectedListRecovery.{entry}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit = load_circuit(
        fs::read(directory.join(format!("{stem}.zkir")))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    (plan, circuit)
}

fn inputs(plan: &Plan, owner: u8, sibling: u8, value: &[u8]) -> BTreeMap<String, Json> {
    plan.circuit
        .inputs
        .iter()
        .map(|input| {
            let bytes = match input.name.as_str() {
                "owner" => vec![owner; 32],
                "sibling" => vec![sibling; 32],
                "value" => value.to_vec(),
                other => panic!("unexpected input {other}"),
            };
            (input.name.clone(), json!({"kind":"bytes", "values":bytes}))
        })
        .collect()
}

fn run(
    plan: &Plan,
    circuit: &CheckedCircuit,
    owner: u8,
    sibling: u8,
    value: &[u8],
    state: &ChargedState<Db>,
) -> Execution {
    let execution = prepare(
        plan,
        &inputs(plan, owner, sibling, value),
        state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    check(&execution, circuit).expect("native relation checks");
    execution
}

fn bytes128(value: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(value)]),
        Alignment::singleton(AlignmentAtom::Bytes { length: 128 }),
    )
    .unwrap()
}

fn tagged(state: &ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn assert_list(state: &ChargedState<Db>, plan: &Plan, owner: u8, expected: &[Vec<u8>]) {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected root array")
    };
    let slot = plan
        .state
        .iter()
        .position(|decl| decl.name == "lists")
        .unwrap();
    let StateValue::Map(lists) = root.get(slot).unwrap() else {
        panic!("expected List map")
    };
    let key: AlignedValue = [owner; 32].into();
    let value = lists.get(&key).expect("selected List exists");
    let mut node = &*value;
    for (index, item) in expected.iter().enumerate() {
        let StateValue::Array(parts) = node else {
            panic!("expected List array")
        };
        let StateValue::Cell(length) = parts.get(2).unwrap() else {
            panic!("expected List count Cell")
        };
        assert_eq!(
            **length,
            AlignedValue::from((expected.len() - index) as u64)
        );
        let StateValue::Cell(head) = parts.get(0).unwrap() else {
            panic!("expected head Cell")
        };
        assert_eq!(**head, bytes128(item));
        node = parts.get(1).unwrap();
    }
    let StateValue::Array(parts) = node else {
        panic!("expected empty List array")
    };
    assert_eq!(parts.len(), 3, "empty List has the native three-slot shape");
    assert!(matches!(parts.get(0), Some(StateValue::Null)));
    assert!(matches!(parts.get(1), Some(StateValue::Null)));
    assert_eq!(
        parts.get(2).unwrap(),
        &StateValue::Cell(storage::arena::Sp::new(AlignedValue::from(0u64)))
    );
}

#[test]
#[ignore = "requires fresh selected-profile artifacts"]
fn selected_empty_list_recovers_in_one_call_and_rejects_changed_bound_reads() {
    let directory = artifacts();
    let oracle_path = std::env::var_os("NOCTIUM_SELECTED_LIST_RECOVERY_COMPACT")
        .expect("set pinned Compact oracle output");
    let oracle: Json = serde_json::from_slice(&fs::read(oracle_path).unwrap()).unwrap();
    assert_eq!(oracle["fixture"], "SelectedListRecovery");
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["owner"], hex::encode([1u8; 32]));
    assert_eq!(oracle["sibling"], hex::encode([2u8; 32]));
    assert_eq!(oracle["value"], hex::encode([37u8; 128]));
    assert_eq!(
        oracle["recovered"],
        json!({"selectedLength":0, "selectedHasHead":false,
        "siblingLength":1, "siblingHasHead":true})
    );
    assert_eq!(
        oracle["afterPush"],
        json!({"selectedLength":1, "selectedHasHead":true,
        "siblingLength":1, "siblingHasHead":true})
    );
    assert_eq!(oracle["emptyPopRead"], json!({"length":0, "hasHead":false}));
    assert_eq!(oracle["missingOwnerRejected"], true);
    let (seed, seed_circuit) = fixture(&directory, "seed");
    let (recover, recover_circuit) = fixture(&directory, "recover");
    let (pop, pop_circuit) = fixture(&directory, "popOnly");
    let (inspect, inspect_circuit) = fixture(&directory, "inspect");
    let (push, push_circuit) = fixture(&directory, "push");
    let value = vec![37u8; 128];
    let zero = vec![0u8; 128];
    let initial = create_state(&seed, &BTreeMap::from([("lists".into(), json!([]))])).unwrap();
    let seeded = run(&seed, &seed_circuit, 1, 2, &value, &initial)
        .after
        .state;
    assert_list(&seeded, &seed, 1, &[]);
    assert_list(&seeded, &seed, 2, std::slice::from_ref(&value));

    let recovered = run(&recover, &recover_circuit, 1, 2, &value, &seeded);
    assert_eq!(
        recovered.returns_json(),
        BTreeMap::from([
            ("selectedLength".into(), json!("0")),
            ("selectedHasHead".into(), json!(false)),
            (
                "selectedHead".into(),
                json!({"kind":"bytes", "values":zero})
            ),
            ("siblingLength".into(), json!("1")),
            ("siblingHasHead".into(), json!(true)),
            (
                "siblingHead".into(),
                json!({"kind":"bytes", "values":value})
            ),
        ])
    );
    assert_list(&recovered.after.state, &recover, 1, &[]);
    assert_list(
        &recovered.after.state,
        &recover,
        2,
        std::slice::from_ref(&value),
    );
    assert_eq!(
        recovered.preimage.public_transcript_outputs[0],
        Fr::from(0u64)
    );
    assert_eq!(
        recovered.preimage.public_transcript_outputs[1],
        Fr::from(0u64)
    );
    for output_index in [0, 1] {
        let mut changed = run(&recover, &recover_circuit, 1, 2, &value, &seeded);
        let read = &mut changed.preimage.public_transcript_outputs;
        read[output_index] = Fr::from(1u64);
        if output_index == 1 {
            // A present head also has a value. The value of the sibling is a valid one.
            let head = read[4..].to_vec();
            read.splice(2..2, head);
        }
        refused(
            changed.preimage.check(recover_circuit.as_ir()),
            "Public transcript input mismatch",
        );
    }

    let pushed = run(&push, &push_circuit, 1, 2, &value, &recovered.after.state)
        .after
        .state;
    let selected = run(&inspect, &inspect_circuit, 1, 2, &value, &pushed);
    assert_eq!(selected.returns_json()["listLength"], json!("1"));
    assert_eq!(selected.returns_json()["hasHead"], json!(true));
    assert_eq!(
        selected.returns_json()["listHead"],
        json!({"kind":"bytes", "values":value})
    );
    assert_list(&pushed, &push, 2, std::slice::from_ref(&value));

    let popped = run(&pop, &pop_circuit, 1, 2, &value, &recovered.after.state);
    assert_eq!(popped.after.state, recovered.after.state);
    let emptied = run(
        &inspect,
        &inspect_circuit,
        1,
        2,
        &value,
        &popped.after.state,
    );
    assert_eq!(emptied.returns_json()["listLength"], json!("0"));
    assert_eq!(emptied.returns_json()["hasHead"], json!(false));
    refused(
        prepare(
            &recover,
            &inputs(&recover, 3, 2, &value),
            &seeded,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "missing map path key",
    );
}

#[test]
#[ignore = "requires fresh selected-profile artifacts and pinned Compact oracle"]
fn list_push_works_after_a_pop_of_an_empty_list() {
    let directory = artifacts();
    let oracle_path = std::env::var_os("NOCTIUM_SELECTED_LIST_RECOVERY_COMPACT")
        .expect("set pinned Compact oracle output");
    let oracle: Json = serde_json::from_slice(&fs::read(oracle_path).unwrap()).unwrap();
    assert_eq!(oracle["fixture"], "SelectedListRecovery");
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(
        oracle["separatePop"],
        json!({
            "emptyPopKeepsState":true,
            "selectedLength":1,
            "selectedHead":hex::encode([53u8;128]),
            "siblingLength":1,
            "siblingHead":hex::encode([25u8;128]),
        })
    );

    let (seed, seed_circuit) = fixture(&directory, "seed");
    let (pop, pop_circuit) = fixture(&directory, "popOnly");
    let (push, push_circuit) = fixture(&directory, "push");
    let (reset_and_push, reset_and_push_circuit) = fixture(&directory, "resetAndPush");
    let (inspect, inspect_circuit) = fixture(&directory, "inspect");
    let old_value = vec![25u8; 128];
    let new_value = vec![53u8; 128];
    let initial = create_state(&seed, &BTreeMap::from([("lists".into(), json!([]))])).unwrap();
    let seeded = run(&seed, &seed_circuit, 1, 2, &old_value, &initial)
        .after
        .state;
    assert_list(&seeded, &seed, 1, &[]);
    assert_list(&seeded, &seed, 2, std::slice::from_ref(&old_value));

    let predecessor = run(&pop, &pop_circuit, 1, 2, &old_value, &seeded)
        .after
        .state;
    assert_eq!(predecessor, seeded);
    let predecessor_bytes = tagged(&predecessor);
    let pushed = run(&push, &push_circuit, 1, 2, &new_value, &predecessor)
        .after
        .state;
    assert_list(&pushed, &push, 1, std::slice::from_ref(&new_value));
    assert_list(&pushed, &push, 2, std::slice::from_ref(&old_value));

    let restored = run(
        &reset_and_push,
        &reset_and_push_circuit,
        1,
        2,
        &new_value,
        &predecessor,
    );
    assert_eq!(
        restored.returns_json(),
        BTreeMap::from([
            ("selectedLength".into(), json!("1")),
            ("selectedHasHead".into(), json!(true)),
            (
                "selectedHead".into(),
                json!({"kind":"bytes","values":new_value})
            ),
            ("siblingLength".into(), json!("1")),
            ("siblingHasHead".into(), json!(true)),
            (
                "siblingHead".into(),
                json!({"kind":"bytes","values":old_value})
            ),
        ])
    );
    assert_list(
        &restored.after.state,
        &reset_and_push,
        1,
        std::slice::from_ref(&new_value),
    );
    assert_list(
        &restored.after.state,
        &reset_and_push,
        2,
        std::slice::from_ref(&old_value),
    );
    assert_eq!(tagged(&predecessor), predecessor_bytes);
    assert_eq!(
        run(
            &inspect,
            &inspect_circuit,
            1,
            2,
            &new_value,
            &restored.after.state
        )
        .returns_json()["listLength"],
        json!("1")
    );
    assert_eq!(
        run(
            &inspect,
            &inspect_circuit,
            2,
            1,
            &old_value,
            &restored.after.state
        )
        .returns_json()["listHead"],
        json!({"kind":"bytes","values":old_value})
    );
}
