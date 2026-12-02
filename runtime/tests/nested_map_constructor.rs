#![cfg(feature = "zkir-321")]

use anyhow::{Context, Result};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Instruction, Plan, check, construct_state, prepare, zkir::IrSource};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};

fn bytes32(byte: u8) -> Json {
    json!({"kind":"bytes", "values":vec![byte; 32]})
}

fn load(directory: &PathBuf, entry: &str) -> Result<(Plan, IrSource)> {
    let stem = format!("NestedMapConstructor.{entry}");
    Ok((
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
        IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?,
    ))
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
        json!({"tag":"reference", "name":"sibling"})
    );
    assert_eq!(
        actions[2]["owner"],
        json!({"tag":"reference", "name":"owner"})
    );
    assert_eq!(actions[2]["key"], json!({"tag":"reference", "name":"key"}));
    assert_eq!(
        actions[2]["value"],
        json!({"tag":"reference", "name":"value"})
    );
    let initial = construct_state(&inspect, &args)?;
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

    let mut wrong_owner = args.clone();
    wrong_owner.insert(
        "owner".into(),
        json!({"kind":"bytes", "values":vec![1; 31]}),
    );
    assert!(construct_state(&inspect, &wrong_owner).is_err());
    let mut malformed_value = args.clone();
    malformed_value.insert("value".into(), json!({"bad":"value"}));
    assert!(construct_state(&inspect, &malformed_value).is_err());

    let mut premature: Json = serde_json::from_reader(File::open(
        directory.join("NestedMapConstructor.inspect.impact.json"),
    )?)?;
    premature["constructor"]["actions"]
        .as_array_mut()
        .unwrap()
        .remove(0);
    let premature: Plan = serde_json::from_value(premature)?;
    assert!(construct_state(&premature, &args).is_err());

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
    assert!(check(&altered, &contains_relation).is_err());
    Ok(())
}
