#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context, Result};
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Expr, Instruction, Plan, check, construct_state, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};

fn bytes32(byte: u8) -> Json {
    json!({"kind":"bytes", "values":vec![byte; 32]})
}

fn load(directory: &std::path::Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("NestedMapConstructor.{entry}");
    Ok((
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
        load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?,
    ))
}

fn owner_and_child_sizes(state: &ChargedState<Db>, owner: u8) -> (usize, usize) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected constructor state array")
    };
    let StateValue::Map(owners) = slots.get(0).unwrap() else {
        panic!("expected owner Map")
    };
    let child = owners.get(&AlignedValue::from([owner; 32])).unwrap();
    let StateValue::Map(children) = &*child else {
        panic!("expected child Map")
    };
    (owners.size(), children.size())
}

#[test]
#[ignore = "requires fresh selected-profile artifacts in NOCTIUM_NESTED_MAP_CONSTRUCTOR_DIR"]
fn nested_map_constructor_initializes_selected_owner_and_rejects_bad_evidence() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NESTED_MAP_CONSTRUCTOR_DIR")
            .context("NOCTIUM_NESTED_MAP_CONSTRUCTOR_DIR")?,
    );
    let (inspect, inspect_relation) = load(&directory, "inspect")?;
    let (contains, contains_relation) = load(&directory, "contains")?;
    let args = BTreeMap::from([
        ("owner".into(), bytes32(1)),
        ("sibling".into(), bytes32(2)),
        ("key".into(), json!("513")),
        ("value".into(), json!("77")),
    ]);
    let encoded: Json = serde_json::from_reader(File::open(
        directory.join("NestedMapConstructor.inspect.impact.json"),
    )?)?;
    let actions = encoded["constructor"]["actions"]
        .as_array()
        .context("ordered actions")?;
    assert_eq!(actions.len(), 3);
    assert_eq!(
        actions[0]["owner"],
        json!({"tag":"reference", "name":"owner"})
    );
    assert_eq!(
        actions[1]["owner"],
        json!({"tag":"reference", "name":"owner"})
    );
    assert_eq!(
        actions[2]["owner"],
        json!({"tag":"reference", "name":"sibling"})
    );
    assert_eq!(actions[1]["key"], json!({"tag":"reference", "name":"key"}));
    assert_eq!(
        actions[1]["value"],
        json!({"tag":"reference", "name":"value"})
    );
    let initial = construct_state(&inspect, &args)?;
    assert_eq!(owner_and_child_sizes(&initial, 1), (2, 1));
    assert_eq!(owner_and_child_sizes(&initial, 2), (2, 0));
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let selected_inputs =
        BTreeMap::from([("owner".into(), bytes32(1)), ("key".into(), json!("513"))]);
    let selected = prepare(&inspect, &selected_inputs, &initial, parameters, address)?;
    assert_eq!(
        check(&selected, &inspect_relation)?,
        selected.activity_schedule
    );
    assert_eq!(
        selected.returns_json(),
        BTreeMap::from([
            ("found".into(), json!(true)),
            ("result".into(), json!("77")),
        ])
    );
    assert_eq!(selected.after.state, initial);

    let sibling_inputs =
        BTreeMap::from([("owner".into(), bytes32(2)), ("key".into(), json!("513"))]);
    let sibling = prepare(&contains, &sibling_inputs, &initial, parameters, address)?;
    assert_eq!(
        check(&sibling, &contains_relation)?,
        sibling.activity_schedule
    );
    assert_eq!(
        sibling.returns_json(),
        BTreeMap::from([("found".into(), json!(false))])
    );
    assert_eq!(sibling.after.state, initial);

    let mut aliased_args = args.clone();
    aliased_args.insert("sibling".into(), bytes32(1));
    let aliased = construct_state(&inspect, &aliased_args)?;
    assert_eq!(owner_and_child_sizes(&aliased, 1), (1, 0));
    let absent = prepare(&contains, &selected_inputs, &aliased, parameters, address)?;
    assert_eq!(
        check(&absent, &contains_relation)?,
        absent.activity_schedule
    );
    assert_eq!(
        absent.returns_json(),
        BTreeMap::from([("found".into(), json!(false))])
    );
    refused(
        prepare(&inspect, &selected_inputs, &aliased, parameters, address),
        "missing map path key",
    );

    let mut wrong_owner = args.clone();
    wrong_owner.insert(
        "owner".into(),
        json!({"kind":"bytes", "values":vec![1; 31]}),
    );
    refused(
        construct_state(&inspect, &wrong_owner),
        "byte input length mismatch",
    );
    let mut malformed_value = args.clone();
    malformed_value.insert("value".into(), json!({"bad":"value"}));
    refused(
        construct_state(&inspect, &malformed_value),
        "Native input requires decimal string",
    );

    let mut premature: Json = serde_json::from_reader(File::open(
        directory.join("NestedMapConstructor.inspect.impact.json"),
    )?)?;
    premature["constructor"]["actions"]
        .as_array_mut()
        .unwrap()
        .remove(0);
    let premature: Plan = serde_json::from_value(premature)?;
    refused(
        construct_state(&premature, &args),
        "constructor nested Map owner must be initialized before insertion",
    );

    let mut altered = contains.clone();
    let indexed = altered
        .operations
        .iter_mut()
        .find_map(|operation| match operation {
            Instruction::IndexPath { keys, .. } => keys.first_mut(),
            _ => None,
        })
        .context("selected-owner path")?;
    indexed.expression = Expr::BytesLiteral {
        length: 32,
        values: vec![2; 32],
    };
    let altered = prepare(&altered, &selected_inputs, &initial, parameters, address)?;
    assert_eq!(
        altered.returns_json(),
        BTreeMap::from([("found".into(), json!(false))])
    );
    refused(
        altered.preimage.check(contains_relation.as_ir()),
        "Public transcript input mismatch",
    );
    Ok(())
}
