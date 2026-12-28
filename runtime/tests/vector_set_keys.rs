#[path = "common/input.rs"]
mod input;
use base_crypto::fab::AlignedValue;
use input::input_path;
use noctium_runtime::{
    CheckedCircuit, Db, MODULUS, Plan, canonical_field, check, create_state, field_value, prepare,
};
use num_bigint::BigUint;
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, path::Path};

fn vector_set_artifacts() -> std::path::PathBuf {
    input_path(
        "NOCTIUM_VECTOR_SET_KEYS_DIR",
        "the ledger output of tests/VectorSetKeys.lean",
    )
}

fn load_plan(directory: &Path, name: &str) -> Plan {
    serde_json::from_slice(&std::fs::read(directory.join(name)).unwrap()).unwrap()
}

fn load_circuit(directory: &Path, name: &str) -> CheckedCircuit {
    noctium_runtime::load_circuit(std::fs::read(directory.join(name)).unwrap().as_slice()).unwrap()
}

fn update_inputs() -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("first".into(), json!("11")),
        ("second".into(), json!("22")),
        ("third".into(), json!("23")),
    ])
}

fn palindrome_inputs() -> BTreeMap<String, Json> {
    let mut inputs = update_inputs();
    inputs.insert("second".into(), json!("11"));
    inputs
}

fn vector_key(first: &str, second: &str) -> AlignedValue {
    let leaves = [
        field_value(canonical_field(first).unwrap()),
        field_value(canonical_field(second).unwrap()),
    ];
    AlignedValue::concat(leaves.iter())
}

fn assert_vector_set(state: &ChargedState<Db>, expected: &[(&str, &str)]) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected contract state array");
    };
    let StateValue::Map(set) = slots.get(0).expect("root Set slot exists") else {
        panic!("expected root Set-backed map");
    };
    assert_eq!(set.size(), expected.len());
    for (first, second) in expected {
        assert!(set.get(&vector_key(first, second)).is_some());
    }
}

fn largest_field() -> anyhow::Result<String> {
    Ok((MODULUS.parse::<BigUint>()? - BigUint::from(1u8)).to_string())
}

#[test]
#[ignore = "needs the output of tests/compact/vector-set-keys.mjs"]
fn compact_keeps_the_same_vector_keys_at_the_field_bounds() -> anyhow::Result<()> {
    let path = input_path(
        "NOCTIUM_VECTOR_SET_KEYS_COMPACT",
        "the output of tests/compact/vector-set-keys.mjs",
    );
    let oracle: Json = serde_json::from_slice(&std::fs::read(path)?)?;
    let maximum = largest_field()?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["boundary"]["modulus"], MODULUS);
    assert_eq!(oracle["boundary"]["maximum"], maximum);
    assert_eq!(
        oracle["boundary"]["keys"],
        json!([["0", maximum], [maximum, "0"], ["0", "0"]])
    );
    assert_eq!(
        oracle["boundary"]["retainedAfterRemove"],
        json!([[maximum, "0"], ["0", "0"]])
    );
    assert_eq!(
        oracle["outputs"]["boundaryUpdate"],
        json!([true, true, true, "3"])
    );
    assert_eq!(
        oracle["outputs"]["boundaryRemove"],
        json!([false, true, true, "2"])
    );
    assert!(
        oracle["boundary"]["noncanonicalDiagnostic"]
            .as_str()
            .unwrap()
            .contains("remove argument 2")
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh VectorSetKeys artifacts in NOCTIUM_VECTOR_SET_KEYS_DIR"]
fn root_vector_set_preserves_order_duplicates_removal_and_reset() -> anyhow::Result<()> {
    let directory = vector_set_artifacts();
    let update = load_plan(&directory, "VectorSetKeys.update.impact.json");
    let update_circuit = load_circuit(&directory, "VectorSetKeys.update.zkir");
    let remove = load_plan(&directory, "VectorSetKeys.remove.impact.json");
    let remove_circuit = load_circuit(&directory, "VectorSetKeys.remove.zkir");
    let reset = load_plan(&directory, "VectorSetKeys.reset.impact.json");
    let reset_circuit = load_circuit(&directory, "VectorSetKeys.reset.zkir");

    let mut state = create_state(&update, &BTreeMap::from([("vectorKeys".into(), json!([]))]))?;
    assert_vector_set(&state, &[]);

    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    let inserted = prepare(&update, &update_inputs(), &state, parameters, address)?;
    assert_eq!(
        check(&inserted, &update_circuit)?,
        inserted.activity_schedule
    );
    let inserted_returns = inserted.returns_json();
    assert_eq!(inserted_returns["containsA"], json!(true));
    assert_eq!(inserted_returns["containsB"], json!(true));
    assert_eq!(inserted_returns["containsC"], json!(true));
    assert_eq!(inserted_returns["keyCount"], json!("3"));
    state = inserted.after.state;
    assert_vector_set(&state, &[("11", "22"), ("11", "23"), ("22", "11")]);

    let removed = prepare(&remove, &update_inputs(), &state, parameters, address)?;
    assert_eq!(check(&removed, &remove_circuit)?, removed.activity_schedule);
    let removed_returns = removed.returns_json();
    assert_eq!(removed_returns["containsA"], json!(false));
    assert_eq!(removed_returns["containsB"], json!(true));
    assert_eq!(removed_returns["containsC"], json!(true));
    assert_eq!(removed_returns["keyCount"], json!("2"));
    state = removed.after.state;
    assert_vector_set(&state, &[("11", "23"), ("22", "11")]);

    let reset_result = prepare(&reset, &BTreeMap::new(), &state, parameters, address)?;
    assert_eq!(
        check(&reset_result, &reset_circuit)?,
        reset_result.activity_schedule
    );
    let reset_returns = reset_result.returns_json();
    assert_eq!(reset_returns["keyCount"], json!("0"));
    assert_eq!(reset_returns["isEmpty"], json!(true));
    state = reset_result.after.state;
    assert_vector_set(&state, &[]);

    let palindrome = palindrome_inputs();
    let palindrome_inserted = prepare(&update, &palindrome, &state, parameters, address)?;
    assert_eq!(
        check(&palindrome_inserted, &update_circuit)?,
        palindrome_inserted.activity_schedule
    );
    assert_eq!(
        palindrome_inserted.returns_json(),
        BTreeMap::from([
            ("containsA".into(), json!(true)),
            ("containsB".into(), json!(true)),
            ("containsC".into(), json!(true)),
            ("keyCount".into(), json!("2")),
        ])
    );
    let populated = palindrome_inserted.after.state;
    assert_vector_set(&populated, &[("11", "11"), ("11", "23")]);

    let palindrome_removed = prepare(&remove, &palindrome, &populated, parameters, address)?;
    assert_eq!(
        check(&palindrome_removed, &remove_circuit)?,
        palindrome_removed.activity_schedule
    );
    let palindrome_removed_returns = palindrome_removed.returns_json();
    let after_remove = palindrome_removed.after.state;
    assert_eq!(
        palindrome_removed_returns,
        BTreeMap::from([
            ("containsA".into(), json!(false)),
            ("containsB".into(), json!(true)),
            ("containsC".into(), json!(false)),
            ("keyCount".into(), json!("1")),
        ])
    );
    assert_vector_set(&after_remove, &[("11", "23")]);
    assert_vector_set(&populated, &[("11", "11"), ("11", "23")]);

    let repeated = prepare(&remove, &palindrome, &after_remove, parameters, address)?;
    assert_eq!(
        check(&repeated, &remove_circuit)?,
        repeated.activity_schedule
    );
    assert_eq!(repeated.returns_json(), palindrome_removed_returns);
    assert_eq!(repeated.after.state, after_remove);

    let mut negative = palindrome;
    negative.insert("second".into(), json!("-1"));
    let rejected = prepare(&update, &negative, &after_remove, parameters, address)
        .err()
        .expect("negative Field argument rejected before effects");
    assert!(
        format!("{rejected:#}").contains("Native input must be a canonical decimal string"),
        "{rejected:#}"
    );
    assert_vector_set(&after_remove, &[("11", "23")]);

    let maximum = largest_field()?;
    let boundary_inputs = BTreeMap::from([
        ("first".into(), json!("0")),
        ("second".into(), json!(maximum)),
        ("third".into(), json!("0")),
    ]);
    let boundary_inserted = prepare(&update, &boundary_inputs, &state, parameters, address)?;
    assert_eq!(
        check(&boundary_inserted, &update_circuit)?,
        boundary_inserted.activity_schedule
    );
    assert_eq!(
        boundary_inserted.returns_json(),
        BTreeMap::from([
            ("containsA".into(), json!(true)),
            ("containsB".into(), json!(true)),
            ("containsC".into(), json!(true)),
            ("keyCount".into(), json!("3")),
        ])
    );
    let populated_boundary = boundary_inserted.after.state;
    assert_vector_set(
        &populated_boundary,
        &[("0", &maximum), (&maximum, "0"), ("0", "0")],
    );

    let mut noncanonical_inputs = boundary_inputs.clone();
    noncanonical_inputs.insert("second".into(), json!(MODULUS));
    let error = prepare(
        &remove,
        &noncanonical_inputs,
        &populated_boundary,
        parameters,
        address,
    )
    .err()
    .expect("noncanonical second Field rejected before removal");
    assert_eq!(
        format!("{error:#}"),
        "invalid input 'second': Native input out of range"
    );
    assert_vector_set(
        &populated_boundary,
        &[("0", &maximum), (&maximum, "0"), ("0", "0")],
    );

    let boundary_removed = prepare(
        &remove,
        &boundary_inputs,
        &populated_boundary,
        parameters,
        address,
    )?;
    assert_eq!(
        check(&boundary_removed, &remove_circuit)?,
        boundary_removed.activity_schedule
    );
    assert_eq!(
        boundary_removed.returns_json(),
        BTreeMap::from([
            ("containsA".into(), json!(false)),
            ("containsB".into(), json!(true)),
            ("containsC".into(), json!(true)),
            ("keyCount".into(), json!("2")),
        ])
    );
    assert_vector_set(
        &boundary_removed.after.state,
        &[(&maximum, "0"), ("0", "0")],
    );

    Ok(())
}
