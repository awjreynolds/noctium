use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{CheckedCircuit, Db, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::Path};

fn fixture(directory: &Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("DeepOpaqueBytesList.{entry}");
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    assert_eq!(plan.opaque_bytes_codec.as_deref(), Some("suffix-01-v1"));
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, circuit))
}

fn inputs(group: u8, bytes: Option<&[u8]>) -> BTreeMap<String, Json> {
    let owner_key = [0x61; 32];
    let group_key = [group; 32];
    let mut inputs = BTreeMap::from([
        ("owner".into(), json!({"kind":"bytes", "values":owner_key})),
        ("group".into(), json!({"kind":"bytes", "values":group_key})),
    ]);
    if let Some(bytes) = bytes {
        inputs.insert(
            "bytes".into(),
            json!({"kind":"opaqueBytes", "values":bytes}),
        );
    }
    inputs
}

fn list_at(state: &ChargedState<Db>, group: u8) -> StateValue<Db> {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected root Array")
    };
    let StateValue::Map(owners) = root.get(0).expect("payloads slot") else {
        panic!("expected owner Map")
    };
    let owner = owners
        .get(&AlignedValue::from([0x61; 32]))
        .expect("owner exists");
    let StateValue::Map(groups) = &*owner else {
        panic!("expected group Map")
    };
    (*groups
        .get(&AlignedValue::from([group; 32]))
        .expect("group exists"))
    .clone()
}

fn assert_list(mut list: &StateValue<Db>, items: &[Vec<u8>]) {
    for bytes in items {
        let StateValue::Array(node) = list else {
            panic!("expected List node")
        };
        let StateValue::Cell(head) = node.get(0).expect("head") else {
            panic!("expected FAB head")
        };
        let mut encoded = bytes.clone();
        if !encoded.is_empty() {
            encoded.push(1);
        }
        let expected = AlignedValue::new(
            FabValue(vec![ValueAtom::from(encoded.as_slice())]),
            Alignment::singleton(AlignmentAtom::Compress),
        )
        .expect("canonical opaque value");
        assert_eq!(**head, expected);
        list = node.get(1).expect("tail");
    }
    let StateValue::Array(empty) = list else {
        panic!("expected empty List sentinel")
    };
    assert!(matches!(empty.get(0), Some(StateValue::Null)));
    assert!(matches!(empty.get(1), Some(StateValue::Null)));
}

fn assert_compact_list(state: &ChargedState<Db>, head: &Json, group: u8, compact: &Json) {
    let items: Vec<Vec<u8>> = serde_json::from_value(compact["items"].clone()).unwrap();
    assert_list(&list_at(state, group), &items);
    let fields = &head["bytesHead"]["fields"];
    assert_eq!(fields[0]["value"]["value"], compact["is_some"]);
    assert_eq!(fields[1]["value"]["values"], compact["value"]);
}

fn tagged_state(state: &ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).expect("tagged native state");
    bytes
}

#[test]
#[ignore = "requires fresh suffix-01-v1 DeepOpaqueBytesList artifacts"]
fn deep_opaque_bytes_trailing_zero_round_trips_and_preserves_sibling() -> Result<()> {
    let directory = env::var("NOCTIUM_DEEP_OPAQUE_BYTES_TRAILING_ZERO_DIR")?;
    let oracle_bytes = fs::read(env::var("NOCTIUM_DEEP_OPAQUE_BYTES_TRAILING_ZERO_COMPACT")?)?;
    let oracle: Json = serde_json::from_slice(&oracle_bytes)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(
        oracle["rejected"],
        "aligned value is not in normal form (has trailing zero bytes)"
    );
    assert_eq!(oracle["rejectedStateUnchanged"], true);
    let directory = Path::new(&directory);
    let (clear, clear_circuit) = fixture(directory, "clear")?;
    let (push, push_circuit) = fixture(directory, "push")?;
    let (inspect, inspect_circuit) = fixture(directory, "inspect")?;
    let (pop, pop_circuit) = fixture(directory, "pop")?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let initial = create_state(&clear, &BTreeMap::from([("payloads".into(), json!([]))]))?;
    let run = |plan: &Plan,
               circuit: &CheckedCircuit,
               values: &BTreeMap<String, Json>,
               state: &ChargedState<Db>| {
        let execution =
            prepare(plan, values, state, parameters, address).expect("native operation prepares");
        check(&execution, circuit).expect("native relation checks");
        execution
    };
    let selected_path = inputs(0x62, None);
    let sibling_path = inputs(0x63, None);
    let selected_clear = run(&clear, &clear_circuit, &selected_path, &initial);
    let sibling_clear = run(
        &clear,
        &clear_circuit,
        &sibling_path,
        &selected_clear.after.state,
    );
    let sibling_seed = run(
        &push,
        &push_circuit,
        &inputs(0x63, Some(&[128, 0, 254])),
        &sibling_clear.after.state,
    );
    let seeded = run(
        &push,
        &push_circuit,
        &inputs(0x62, Some(&[65, 0, 66])),
        &sibling_seed.after.state,
    );
    let before = tagged_state(&seeded.after.state);
    let observe = |state: &ChargedState<Db>, compact: &Json| {
        for (group, path, name) in [
            (0x62, &selected_path, "selected"),
            (0x63, &sibling_path, "sibling"),
        ] {
            let head =
                serde_json::to_value(run(&inspect, &inspect_circuit, path, state).returns_json())
                    .unwrap();
            assert_compact_list(state, &head, group, &compact[name]);
        }
    };
    observe(&seeded.after.state, &oracle["seeded"]);
    // The pinned Compact run rejected [65, 0]; the current native codec preserves it.
    let trailing = run(
        &push,
        &push_circuit,
        &inputs(0x62, Some(&[65, 0])),
        &seeded.after.state,
    );
    assert_list(
        &list_at(&trailing.after.state, 0x62),
        &[vec![65, 0], vec![65, 0, 66]],
    );
    assert_list(&list_at(&trailing.after.state, 0x63), &[vec![128, 0, 254]]);
    let read = run(
        &inspect,
        &inspect_circuit,
        &selected_path,
        &trailing.after.state,
    );
    assert_eq!(
        tagged_state(&read.after.state),
        tagged_state(&trailing.after.state)
    );
    assert_eq!(
        read.returns_json()["bytesHead"],
        json!({
            "kind":"struct",
            "id":"DeepOpaqueBytesList.MaybeOpaqueBytes",
            "fields":[
                {"name":"is_some", "value":{"kind":"bool", "value":true}},
                {"name":"value", "value":{"kind":"opaqueBytes", "values":[65,0]}},
            ],
        }),
    );

    let popped = run(&pop, &pop_circuit, &selected_path, &trailing.after.state);
    assert_eq!(tagged_state(&popped.after.state), before);
    assert_list(&list_at(&popped.after.state, 0x62), &[vec![65, 0, 66]]);
    assert_eq!(
        list_at(&seeded.after.state, 0x63),
        list_at(&trailing.after.state, 0x63)
    );
    let restored = run(
        &inspect,
        &inspect_circuit,
        &selected_path,
        &popped.after.state,
    );
    assert_eq!(
        restored.returns_json()["bytesHead"]["fields"][1]["value"]["values"],
        json!([65, 0, 66])
    );
    assert_eq!(tagged_state(&restored.after.state), before);

    let retried = run(
        &push,
        &push_circuit,
        &inputs(0x62, Some(&[65, 0, 67])),
        &restored.after.state,
    );
    observe(&retried.after.state, &oracle["afterRetry"]);
    let retry_popped = run(&pop, &pop_circuit, &selected_path, &retried.after.state);
    observe(&retry_popped.after.state, &oracle["afterPop"]);
    assert_eq!(tagged_state(&retry_popped.after.state), before);
    Ok(())
}
