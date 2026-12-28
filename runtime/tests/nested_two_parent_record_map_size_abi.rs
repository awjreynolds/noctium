use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Plan, artifacts, check,
    collection_ffi::{noctium_ledger_collection_size, noctium_ledger_map_lookup},
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::Path};

fn bytes(value: &[u8]) -> Value {
    json!({"kind":"bytes","values":value})
}

fn id(last: u8) -> [u8; 33] {
    let mut value = [3; 33];
    value[32] = last;
    value
}

fn digest(last: u8) -> [u8; 33] {
    let mut value = [6; 33];
    value[32] = last;
    value
}

fn operation(directory: &Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("NestedTwoParentRecordKeyValues.{entry}");
    let plan = serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, relation))
}

fn store_inputs(group: u8, id_tail: u8, label: u8, digest_tail: u8) -> BTreeMap<String, Value> {
    BTreeMap::from([
        ("owner".into(), bytes(&[1; 32])),
        ("group".into(), bytes(&[group; 32])),
        ("tag".into(), bytes(&[7])),
        ("id".into(), bytes(&id(id_tail))),
        ("label".into(), bytes(&[label])),
        ("digest".into(), bytes(&digest(digest_tail))),
    ])
}

fn remove_inputs() -> BTreeMap<String, Value> {
    let mut inputs = store_inputs(1, 4, 11, 4);
    inputs.remove("label");
    inputs.remove("digest");
    inputs
}

fn step(
    operation: &(Plan, CheckedCircuit),
    inputs: &BTreeMap<String, Value>,
    state: &ChargedState<Db>,
) -> Result<ChargedState<Db>> {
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
    Ok(execution.after.state)
}

fn tagged(state: ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state,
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
        "name": "profiles",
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

fn lookup(
    plan: &[u8],
    state: &[u8],
    keys: Vec<Value>,
    final_id: &[u8],
    digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": digest,
        "name": "profiles",
        "keys": keys,
        "key": {"tag": bytes(&[7]), "id": bytes(final_id)},
    }))
    .unwrap();
    let mut token = u64::MAX;
    let status = unsafe {
        noctium_ledger_map_lookup(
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
        assert_eq!(token, 0, "rejected lookup did not clear the result token");
        return Err(status);
    }
    assert_ne!(token, 0);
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

fn path(bytes_value: u8) -> Value {
    json!({"type":"Bytes<32>","value":bytes(&[bytes_value; 32])})
}

fn check_counts(plan: &[u8], state: &ChargedState<Db>, expected: &Value) {
    let snapshot = tagged(state.clone());
    let digest = artifacts::digest(&snapshot);
    for (keys, name) in [
        (vec![], "root"),
        (vec![path(1)], "owner"),
        (vec![path(1), path(1)], "groupA"),
        (vec![path(1), path(2)], "groupB"),
    ] {
        assert_eq!(
            size(plan, &snapshot, keys, &digest),
            Ok(json!({
                "abiVersion":1,"kind":"collectionSize","collection":"map",
                "size":expected[name].as_u64().unwrap().to_string(),
            }))
        );
        assert_eq!(
            tagged(state.clone()),
            snapshot,
            "size read changed selected or sibling bytes"
        );
    }
}

fn profile(label: u8, digest_tail: u8) -> Value {
    json!({"label": bytes(&[label]), "digest": bytes(&digest(digest_tail))})
}

fn check_lookup(plan: &[u8], state: &ChargedState<Db>, group: u8, id_tail: u8, expected: &Value) {
    let snapshot = tagged(state.clone());
    let state_digest = artifacts::digest(&snapshot);
    assert_eq!(
        lookup(
            plan,
            &snapshot,
            vec![path(1), path(group)],
            &id(id_tail),
            &state_digest,
        ),
        Ok(json!({
            "abiVersion": 1, "kind": "mapLookup", "found": true, "value": expected,
        }))
    );
    assert_eq!(
        tagged(state.clone()),
        snapshot,
        "lookup changed selected or sibling bytes"
    );
}

#[test]
#[ignore = "requires fresh selected-profile NestedTwoParentRecordKeyValues artifacts and pinned Compact output"]
fn two_parent_record_map_size_matches_compact_and_rejects_missing_paths() -> Result<()> {
    let directory = env::var("NOCTIUM_TWO_PARENT_RECORD_KEY_VALUES_DIR")?;
    let oracle: Value = serde_json::from_slice(&fs::read(env::var(
        "NOCTIUM_TWO_PARENT_RECORD_KEY_VALUES_COMPACT",
    )?)?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(
        oracle["counts"]["initial"],
        json!({"root":1,"owner":2,"groupA":2,"groupB":1})
    );
    assert_eq!(oracle["counts"]["overwritten"], oracle["counts"]["initial"]);
    assert_eq!(
        oracle["counts"]["removed"],
        json!({"root":1,"owner":2,"groupA":1,"groupB":1})
    );
    assert_eq!(oracle["outputs"]["initialFirst"], profile(11, 4));
    assert_eq!(oracle["outputs"]["initialSibling"], profile(12, 5));
    assert_eq!(oracle["outputs"]["initialOtherOwner"], profile(21, 6));
    assert_eq!(oracle["outputs"]["overwritten"], profile(13, 7));
    assert_eq!(oracle["outputs"]["survivingSibling"], profile(12, 5));
    assert_eq!(oracle["outputs"]["survivingOtherOwner"], profile(21, 6));
    let directory = Path::new(&directory);
    let store = operation(directory, "store")?;
    let remove = operation(directory, "remove")?;
    let plan = fs::read(directory.join("NestedTwoParentRecordKeyValues.store.impact.json"))?;
    let mut state = create_state(&store.0, &BTreeMap::from([("profiles".into(), json!([]))]))?;
    for inputs in [
        store_inputs(1, 4, 11, 4),
        store_inputs(1, 5, 12, 5),
        store_inputs(2, 4, 21, 6),
    ] {
        state = step(&store, &inputs, &state)?;
    }
    check_counts(&plan, &state, &oracle["counts"]["initial"]);
    check_lookup(&plan, &state, 1, 4, &oracle["outputs"]["initialFirst"]);
    check_lookup(&plan, &state, 1, 5, &oracle["outputs"]["initialSibling"]);
    check_lookup(&plan, &state, 2, 4, &oracle["outputs"]["initialOtherOwner"]);
    state = step(&store, &store_inputs(1, 4, 13, 7), &state)?;
    check_counts(&plan, &state, &oracle["counts"]["overwritten"]);
    check_lookup(&plan, &state, 1, 4, &oracle["outputs"]["overwritten"]);
    check_lookup(&plan, &state, 1, 5, &oracle["outputs"]["initialSibling"]);
    check_lookup(&plan, &state, 2, 4, &oracle["outputs"]["initialOtherOwner"]);
    state = step(&remove, &remove_inputs(), &state)?;
    check_counts(&plan, &state, &oracle["counts"]["removed"]);

    check_lookup(&plan, &state, 1, 5, &oracle["outputs"]["survivingSibling"]);
    check_lookup(
        &plan,
        &state,
        2,
        4,
        &oracle["outputs"]["survivingOtherOwner"],
    );

    let snapshot = tagged(state.clone());
    let digest = artifacts::digest(&snapshot);
    assert_eq!(
        lookup(&plan, &snapshot, vec![path(1), path(1)], &id(4), &digest),
        Ok(json!({"abiVersion":1,"kind":"mapLookup","found":false,"value":null}))
    );
    assert_eq!(
        lookup(
            &plan,
            &snapshot,
            vec![path(1), path(1)],
            &id(4)[..32],
            &digest
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(&plan, &snapshot, vec![path(1), path(3)], &id(4), &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(
            &plan,
            &snapshot,
            vec![path(1), path(1)],
            &id(5),
            &"0".repeat(64)
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(&plan, &snapshot, vec![path(1), path(1)], &id(5), &digest),
        Ok(json!({
            "abiVersion":1,"kind":"mapLookup","found":true,
            "value":oracle["outputs"]["survivingSibling"],
        }))
    );
    assert_eq!(
        tagged(state),
        snapshot,
        "lookup changed selected or sibling bytes"
    );
    assert_eq!(
        size(&plan, &snapshot, vec![path(1), path(3)], &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        size(&plan, &snapshot, vec![path(3)], &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        size(&plan, &snapshot, vec![path(1), path(1)], &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    Ok(())
}
