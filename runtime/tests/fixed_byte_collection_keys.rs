#[path = "common/exact.rs"]
mod exact;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, check, create_state, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::Path};

fn artifacts(dir: &Path, contract: &str, entry: &str) -> anyhow::Result<(Plan, CheckedCircuit)> {
    let stem = format!("{contract}.{entry}");
    Ok((
        serde_json::from_reader(File::open(dir.join(format!("{stem}.impact.json")))?)?,
        load_circuit(File::open(dir.join(format!("{stem}.zkir")))?)?,
    ))
}

fn empty_state(plan: &Plan) -> anyhow::Result<ChargedState<Db>> {
    let config = plan
        .state
        .iter()
        .map(|state| (state.name.clone(), json!([])))
        .collect();
    create_state(plan, &config)
}

fn run(
    operation: &(Plan, CheckedCircuit),
    state: &ChargedState<Db>,
    inputs: &BTreeMap<String, Json>,
) -> anyhow::Result<Execution> {
    let execution = prepare(
        &operation.0,
        inputs,
        state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(
        check(&execution, &operation.1)?,
        execution.activity_schedule
    );
    Ok(execution)
}

fn nested_inputs(parent: &[u8], member: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("emptyKey".into(), json!({"kind":"bytes","values":parent})),
        ("shortKey".into(), json!({"kind":"bytes","values":member})),
    ])
}

fn nested_snapshot(state: &ChargedState<Db>, plan: &Plan) -> Json {
    let slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == "nestedGroups")
        .expect("nestedGroups declaration");
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected root state array");
    };
    let StateValue::Map(groups) = slots.get(slot).expect("nestedGroups slot") else {
        panic!("expected owner Map");
    };
    let parent_count = groups.size();
    if parent_count == 0 {
        return json!({"parentCount":0,"keys":[],"member167":false,"member168":false});
    }
    assert_eq!(
        parent_count, 1,
        "the Bytes0 Map has one possible parent key"
    );
    let parent: AlignedValue = [0u8; 0].into();
    let selected = groups.get(&parent).expect("Bytes0 parent exists");
    let StateValue::Map(members) = &*selected else {
        panic!("expected nested Set-backed Map");
    };
    let keys: Vec<Vec<u8>> = (u8::MIN..=u8::MAX)
        .filter_map(|byte| {
            let key: AlignedValue = [byte].into();
            members.get(&key).map(|value| {
                assert!(matches!(&*value, StateValue::Null));
                vec![byte]
            })
        })
        .collect();
    assert_eq!(
        members.size(),
        keys.len(),
        "normalized scan must cover every Bytes1 key"
    );
    json!({
        "parentCount":parent_count,
        "member167":keys.contains(&vec![167]),
        "member168":keys.contains(&vec![168]),
        "keys":keys,
    })
}

#[test]
#[ignore = "requires Noctium artifacts generated from tests/FixedByteCollectionKeys.lean"]
fn fixed_byte_collection_keys_roundtrip() -> anyhow::Result<()> {
    let directory = env::var("NOCTIUM_FIXED_BYTE_KEYS_DIR")?;
    let directory = Path::new(&directory);
    let direct = artifacts(directory, "FixedByteCollectionKeys", "exerciseDirect")?;
    let direct_state = empty_state(&direct.0)?;
    let short = [167u8];
    let wide: Vec<u8> = (1..=33).collect();
    let direct_inputs = BTreeMap::from([
        ("emptyKey".into(), json!({"kind":"bytes","values":[]})),
        ("shortKey".into(), json!({"kind":"bytes","values":short})),
        ("longKey".into(), json!({"kind":"bytes","values":wide})),
        ("value".into(), json!("71")),
    ]);
    let direct_output = run(&direct, &direct_state, &direct_inputs)?.returns_json();
    for name in ["zeroResult", "oneResult", "wideResult"] {
        assert_eq!(direct_output[name], json!("71"));
    }
    assert_eq!(direct_output["nestedResult"], json!(true));

    let mut invalid = direct_inputs;
    invalid.insert("longKey".into(), json!({"kind":"bytes","values":[1]}));
    exact::refused(
        run(&direct, &direct_state, &invalid),
        "invalid input 'longKey': byte input length mismatch",
    );

    let compact: Json =
        serde_json::from_reader(File::open(env::var("NOCTIUM_FIXED_BYTE_KEYS_COMPACT")?)?)?;
    assert_eq!(compact["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");
    let steps = compact["nestedSet"]["steps"]
        .as_array()
        .expect("pinned Compact lifecycle steps");
    assert_eq!(steps.len(), 6);
    let insert_nested = artifacts(directory, "FixedByteCollectionKeys", "insertNested")?;
    let remove_nested = artifacts(directory, "FixedByteCollectionKeys", "removeNested")?;
    let mut state = empty_state(&insert_nested.0)?;
    assert_eq!(
        nested_snapshot(&state, &insert_nested.0),
        steps[0]["snapshot"]
    );
    assert_eq!(steps[0]["name"], "initial");
    for (index, name, byte, operation) in [
        (1, "firstInsert", 167, &insert_nested),
        (2, "duplicateInsert", 167, &insert_nested),
        (3, "siblingInsert", 168, &insert_nested),
        (4, "selectedRemoval", 167, &remove_nested),
        (5, "absentRemoval", 167, &remove_nested),
    ] {
        assert_eq!(steps[index]["name"], name);
        let before = state.clone();
        let execution = run(operation, &state, &nested_inputs(&[], &[byte]))?;
        let returns = execution.returns_json();
        let result = if index <= 3 {
            json!([
                returns["wasInitialized"],
                returns["wasPresent"],
                returns["isPresent"]
            ])
        } else {
            json!([returns["wasPresent"], returns["isPresent"]])
        };
        assert_eq!(result, steps[index]["result"], "{name} result");
        state = execution.after.state;
        assert_eq!(
            nested_snapshot(&state, &insert_nested.0),
            steps[index]["snapshot"],
            "{name} exact keys"
        );
        if name == "duplicateInsert" || name == "absentRemoval" {
            assert_eq!(state, before, "{name} must preserve state");
        }
    }
    assert_eq!(
        compact["nestedSet"]["rejectedLengths"],
        json!({"parent":1,"member":2})
    );
    for operation in [&insert_nested, &remove_nested] {
        let before = state.clone();
        for (name, invalid) in [
            ("emptyKey", nested_inputs(&[0], &[167])),
            ("shortKey", nested_inputs(&[], &[167, 168])),
        ] {
            exact::refused(
                prepare(
                    &operation.0,
                    &invalid,
                    &state,
                    &ledger::structure::INITIAL_PARAMETERS,
                    ContractAddress::default(),
                ),
                &format!("invalid input '{name}': byte input length mismatch"),
            );
        }
        assert_eq!(
            state, before,
            "wrong-width inputs must reject before effects"
        );
        assert_eq!(
            nested_snapshot(&state, &insert_nested.0),
            steps[5]["snapshot"]
        );
    }

    for (suffix, key, value) in [
        ("Zero", &[][..], "9"),
        ("One", short.as_slice(), "17"),
        ("Wide", wide.as_slice(), "42"),
    ] {
        let contract = "FixedByteGenericCollectionKeys";
        let put = artifacts(directory, contract, &format!("put{suffix}"))?;
        let lookup = artifacts(directory, contract, &format!("lookup{suffix}"))?;
        let state = empty_state(&put.0)?;
        let flattened_key: BTreeMap<_, _> = key
            .iter()
            .enumerate()
            .map(|(index, byte)| (format!("key.{index}"), json!(byte.to_string())))
            .collect();
        let mut insert = flattened_key.clone();
        insert.insert("enabled".into(), json!(true));
        insert.insert("next".into(), json!(value));
        let after = run(&put, &state, &insert)?.after.state;
        let read = run(&lookup, &after, &flattened_key)?;
        assert_eq!(read.returns_json()["result"], json!(value));
        assert_eq!(read.after.state, after);
    }
    Ok(())
}
