use anyhow::Result;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Plan, artifacts, check,
    collection_ffi::noctium_ledger_collection_size,
    create_state, field_decimal, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::Path};
use transient_crypto::fab::AlignedValueExt;

fn owner(value: u8) -> Value {
    json!({"kind":"bytes","values":vec![value;32]})
}

fn path(value: u8) -> Value {
    json!({"type":"Bytes<32>","value":owner(value)})
}

fn operation(directory: &Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("NestedMapSize.{entry}");
    let plan = serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, relation))
}

fn step(
    operation: &(Plan, CheckedCircuit),
    inputs: BTreeMap<String, Value>,
    state: &ChargedState<Db>,
) -> Result<ChargedState<Db>> {
    let execution = prepare(
        &operation.0,
        &inputs,
        state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(
        check(&execution, &operation.1)?,
        execution.activity_schedule
    );
    Ok(execution.after.state)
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

fn size(
    plan: &[u8],
    state: &[u8],
    keys: Vec<Value>,
    digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": digest,
        "name": "flags",
        "keys": keys,
    }))
    .unwrap();
    let mut token = 0;
    let status = unsafe {
        noctium_ledger_collection_size(
            request.as_ptr(),
            request.len(),
            plan.as_ptr(),
            plan.len(),
            state.as_ptr(),
            state.len(),
            &mut token,
        )
    };
    if status != OK {
        assert_eq!(token, 0, "rejected size read returned a result token");
        return Err(status);
    }
    let mut length = 0;
    assert_eq!(
        unsafe { noctium_native_result_length(token, &mut length) },
        OK
    );
    let mut output = vec![0; length];
    let mut written = 0;
    assert_eq!(
        unsafe { noctium_native_result_copy(token, output.as_mut_ptr(), length, &mut written) },
        OK
    );
    assert_eq!(written, length);
    assert_eq!(noctium_native_result_free(token), OK);
    Ok(serde_json::from_slice(&output).unwrap())
}

fn sibling_false(state: &ChargedState<Db>) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected state array");
    };
    let StateValue::Map(owners) = slots.get(0).unwrap() else {
        panic!("expected outer Map");
    };
    let owner_key: AlignedValue = [2; 32].into();
    let StateValue::Map(bucket) = &*owners.get(&owner_key).expect("sibling owner") else {
        panic!("expected sibling Map");
    };
    assert_eq!(bucket.size(), 1);
    let entry = bucket.iter().next().expect("sibling entry");
    let (key, value) = &*entry;
    let mut key_fields = Vec::new();
    key.value_only_field_repr(&mut key_fields);
    assert_eq!(key_fields.len(), 1);
    assert_eq!(field_decimal(key_fields[0]), "2");
    let StateValue::Cell(value) = &**value else {
        panic!("expected Bool cell");
    };
    let mut fields = Vec::new();
    value.value_only_field_repr(&mut fields);
    assert_eq!(fields.len(), 1);
    assert_eq!(field_decimal(fields[0]), "0");
}

fn put_value(
    operation: &(Plan, CheckedCircuit),
    state: &ChargedState<Db>,
    byte: u8,
    key: u64,
    value: bool,
) -> Result<ChargedState<Db>> {
    step(
        operation,
        BTreeMap::from([
            ("owner".into(), owner(byte)),
            ("key".into(), json!(key.to_string())),
            ("value".into(), json!(value)),
        ]),
        state,
    )
}

#[test]
#[ignore = "requires fresh selected-profile NestedMapSize artifacts and pinned Compact output"]
fn nested_scalar_map_size_and_emptiness_match_compact_snapshot() -> Result<()> {
    let directory = env::var("NOCTIUM_NESTED_MAP_SIZE_DIR")?;
    let oracle: Value =
        serde_json::from_slice(&fs::read(env::var("NOCTIUM_NESTED_MAP_SIZE_COMPACT")?)?)?;
    assert_eq!(oracle["compactVersion"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    let observations = oracle["observations"]
        .as_array()
        .expect("Compact observations");
    assert_eq!(observations.len(), 5);
    let directory = Path::new(&directory);
    let initialize = operation(directory, "initializeOwner")?;
    let put = operation(directory, "put")?;
    let drop_key = operation(directory, "dropKey")?;
    let plan = fs::read(directory.join("NestedMapSize.count.impact.json"))?;
    let mut state = create_state(
        &initialize.0,
        &BTreeMap::from([("flags".into(), json!([]))]),
    )?;
    for byte in [1, 2] {
        state = step(
            &initialize,
            BTreeMap::from([("owner".into(), owner(byte))]),
            &state,
        )?;
    }
    state = put_value(&put, &state, 2, 2, false)?;
    let initialized_empty = state.clone();
    state = put_value(&put, &state, 1, 2, true)?;
    state = put_value(&put, &state, 1, 3, false)?;
    let inserted = state.clone();
    state = put_value(&put, &state, 1, 2, false)?;
    let overwritten = state.clone();
    state = step(
        &drop_key,
        BTreeMap::from([("owner".into(), owner(1)), ("key".into(), json!("3"))]),
        &state,
    )?;
    let removed = state.clone();
    state = step(
        &drop_key,
        BTreeMap::from([("owner".into(), owner(1)), ("key".into(), json!("2"))]),
        &state,
    )?;

    for ((stage, snapshot, expected_size), observation) in [
        ("initializedEmpty", &initialized_empty, 0),
        ("insert", &inserted, 2),
        ("overwrite", &overwritten, 2),
        ("remove", &removed, 1),
        ("emptyAfterRemove", &state, 0),
    ]
    .into_iter()
    .zip(observations)
    {
        assert_eq!(observation["stage"], stage);
        assert_eq!(observation["size"], expected_size.to_string());
        assert_eq!(observation["isEmpty"], expected_size == 0);
        assert_eq!(observation["siblingSize"], "1");
        assert_eq!(observation["siblingEmpty"], false);
        assert_eq!(observation["siblingEntries"], json!([["2", false]]));
        sibling_false(snapshot);
        let bytes = tagged(snapshot);
        let digest = artifacts::digest(&bytes);
        for (keys, count) in [
            (vec![], 2),
            (vec![path(1)], expected_size),
            (vec![path(2)], 1),
        ] {
            let result = size(&plan, &bytes, keys, &digest).expect("valid C size read");
            assert_eq!(
                result,
                json!({
                    "abiVersion":1,"kind":"collectionSize","collection":"map",
                    "size":count.to_string(),
                })
            );
            assert_eq!(
                tagged(snapshot),
                bytes,
                "C size read changed snapshot bytes"
            );
        }
        assert_eq!(expected_size == 0, observation["isEmpty"]);
    }

    let bytes = tagged(&state);
    let digest = artifacts::digest(&bytes);
    assert_eq!(
        size(&plan, &bytes, vec![path(3)], &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        size(
            &plan,
            &bytes,
            vec![json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![1;31]}})],
            &digest
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        size(
            &plan,
            &bytes,
            vec![json!({"type":"Native","value":"1"})],
            &digest
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        size(&plan, &bytes, vec![path(1)], &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    Ok(())
}
