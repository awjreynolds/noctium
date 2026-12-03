#![cfg(feature = "zkir-321")]

use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{check, create_state, prepare, zkir::IrSource, Db, Plan};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{json, Value as Json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::Path};

fn fixture(directory: &Path, entry: &str) -> Result<(Plan, IrSource)> {
    let stem = format!("DeepOpaqueBytesList.{entry}");
    let plan = serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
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
        let expected = AlignedValue::new(
            FabValue(vec![ValueAtom::from(bytes.as_slice())]),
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

fn tagged_state(state: &ChargedState<Db>) -> Vec<u8> {
    let mut contract = ContractState::<Db>::default();
    contract.data = state.clone();
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).expect("tagged native state");
    bytes
}

#[test]
#[ignore = "requires fresh DeepOpaqueBytesList artifacts and pinned Compact oracle"]
fn deep_opaque_bytes_trailing_zero_rejects_without_mutation_then_retries() -> Result<()> {
    let directory = env::var("NOCTIUM_DEEP_OPAQUE_BYTES_TRAILING_ZERO_DIR")?;
    let oracle: Json = serde_json::from_slice(&fs::read(env::var(
        "NOCTIUM_DEEP_OPAQUE_BYTES_TRAILING_ZERO_COMPACT",
    )?)?)?;
    assert!(oracle["compact"]
        .as_str()
        .unwrap()
        .starts_with("0.36.1 (7fa3a117c"));
    assert_eq!(oracle["runtime"], "0.21.0");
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
               circuit: &IrSource,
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
    let before_rejection = tagged_state(&seeded.after.state);

    let invalid = inputs(0x62, Some(&[65, 0]));
    let error = match prepare(&push, &invalid, &seeded.after.state, parameters, address) {
        Ok(_) => panic!("trailing zero push prepared"),
        Err(error) => error,
    };
    assert!(
        format!("{error:#}")
            .contains("invalid input 'bytes': opaque byte value has trailing zero bytes"),
        "{error:#}"
    );
    assert_eq!(tagged_state(&seeded.after.state), before_rejection);

    let retry = run(
        &push,
        &push_circuit,
        &inputs(0x62, Some(&[65, 0, 67])),
        &seeded.after.state,
    );
    let popped = run(&pop, &pop_circuit, &selected_path, &retry.after.state);
    assert_eq!(tagged_state(&popped.after.state), before_rejection);
    for (stage, state) in [
        ("seeded", &seeded.after.state),
        ("afterRetry", &retry.after.state),
        ("afterPop", &popped.after.state),
    ] {
        for (name, group, path) in [
            ("selected", 0x62, &selected_path),
            ("sibling", 0x63, &sibling_path),
        ] {
            let expected = &oracle[stage][name];
            let items: Vec<Vec<u8>> = serde_json::from_value(expected["items"].clone())?;
            assert_list(&list_at(state, group), &items);
            let head = run(&inspect, &inspect_circuit, path, state);
            assert_eq!(tagged_state(&head.after.state), tagged_state(state));
            assert_eq!(
                head.returns_json()["bytesHead"],
                json!({
                    "kind":"struct",
                    "id":"DeepOpaqueBytesList.MaybeOpaqueBytes",
                    "fields":[
                        {"name":"is_some", "value":{"kind":"bool", "value":expected["is_some"]}},
                        {"name":"value", "value":{"kind":"opaqueBytes", "values":expected["value"]}},
                    ],
                }),
                "{stage}.{name}"
            );
        }
    }
    assert_eq!(
        list_at(&seeded.after.state, 0x62),
        list_at(&popped.after.state, 0x62)
    );
    assert_eq!(
        list_at(&seeded.after.state, 0x63),
        list_at(&retry.after.state, 0x63)
    );
    Ok(())
}
