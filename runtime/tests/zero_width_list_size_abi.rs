#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    artifacts, check,
    collection_ffi::{noctium_ledger_collection_size, noctium_ledger_list_head},
    create_state,
    native_ffi::{
        noctium_native_result_copy, noctium_native_result_free, noctium_native_result_length,
        INVALID_ARGUMENT, OK,
    },
    prepare,
    zkir::IrSource,
    Db, Execution, Plan,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, ContractState, StateValue},
};
use serde_json::{json, Value};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::Path};

fn operation(directory: &Path, entry: &str) -> Result<(Plan, IrSource)> {
    let stem = format!("NativeZeroWidthListMaybe.{entry}");
    let plan = serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, relation))
}

fn run(operation: &(Plan, IrSource), state: &ChargedState<Db>) -> Result<Execution> {
    let execution = prepare(
        &operation.0,
        &BTreeMap::new(),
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

fn tagged(state: &ChargedState<Db>) -> Vec<u8> {
    let mut contract = ContractState::<Db>::default();
    contract.data = state.clone();
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn size(plan: &[u8], state: &[u8], digest: &str) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": digest,
        "name": "inbox",
        "keys": [],
    }))
    .unwrap();
    let mut token = u64::MAX;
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

fn head(plan: &[u8], state: &[u8], digest: &str) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": digest,
        "name": "inbox",
        "keys": [],
    }))
    .unwrap();
    let mut token = u64::MAX;
    let status = unsafe {
        noctium_ledger_list_head(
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
        assert_eq!(token, 0, "rejected head read returned a result token");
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

#[test]
#[ignore = "requires fresh NativeZeroWidthListMaybe artifacts and separate Compact head oracle"]
fn root_bytes0_list_head_matches_compact_and_rejects_bad_snapshot() -> Result<()> {
    let directory = env::var("NOCTIUM_ZERO_WIDTH_LIST_HEAD_DIR")?;
    let directory = Path::new(&directory);
    let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact-head.json"))?)?;
    assert!(oracle["compact"]
        .as_str()
        .unwrap()
        .starts_with("0.36.1 (7fa3a117c"));
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["emptyPopRead"], "rejected");

    let push = operation(directory, "push")?;
    let pop = operation(directory, "pop")?;
    let peek = operation(directory, "peek")?;
    let plan = fs::read(directory.join("NativeZeroWidthListMaybe.peek.impact.json"))?;
    let initial = create_state(&push.0, &BTreeMap::from([("inbox".into(), json!([]))]))?;
    let pushed = run(&push, &initial)?.after.state;
    let popped = run(&pop, &pushed)?.after.state;

    for (stage, state) in [
        ("empty", &initial),
        ("populated", &pushed),
        ("afterPop", &popped),
    ] {
        let expected = &oracle[stage];
        assert_eq!(expected["value"], json!([]), "{stage}");
        let present = expected["is_some"].as_bool().unwrap();
        let checked = run(&peek, state)?;
        assert_eq!(
            checked.returns_json()["item"]["fields"][0]["value"]["value"],
            json!(present),
            "{stage} native Maybe tag"
        );
        let snapshot = tagged(state);
        let digest = artifacts::digest(&snapshot);
        assert_eq!(
            head(&plan, &snapshot, &digest),
            Ok(json!({
                "abiVersion": 1,
                "kind": "listHead",
                "found": present,
                "value": if present { json!({"kind": "bytes", "values": []}) } else { Value::Null },
            })),
            "{stage} C head"
        );
        assert_eq!(tagged(state), snapshot, "C head changed {stage} snapshot");
        println!("stage={stage}, state_sha256={digest}, found={present}");
    }

    let empty_pop = run(&pop, &popped)?;
    let malformed = QueryContext::new(popped.clone(), ContractAddress::default())
        .query(
            &empty_pop.program,
            None,
            &ledger::structure::INITIAL_PARAMETERS
                .cost_model
                .runtime_cost_model,
        )?
        .context
        .state;
    let StateValue::Array(root) = malformed.get_ref() else {
        panic!("expected root state array after empty pop");
    };
    assert!(matches!(root.get(0), Some(StateValue::Null)));
    let malformed_snapshot = tagged(&malformed);
    let malformed_digest = artifacts::digest(&malformed_snapshot);
    assert_eq!(
        head(&plan, &malformed_snapshot, &malformed_digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(tagged(&malformed), malformed_snapshot);
    println!("stage=malformed, state_sha256={malformed_digest}, head=rejected");
    let valid_snapshot = tagged(&popped);
    assert_eq!(
        head(&plan, &valid_snapshot, &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(tagged(&popped), valid_snapshot);
    Ok(())
}

#[test]
#[ignore = "requires fresh NativeZeroWidthListMaybe artifacts and Compact oracle"]
fn root_bytes0_list_size_matches_compact_emptiness_and_rejects_bad_snapshot() -> Result<()> {
    let directory = env::var("NOCTIUM_ZERO_WIDTH_LIST_SIZE_DIR")?;
    let directory = Path::new(&directory);
    let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
    assert_eq!(oracle["compiler"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["emptyPopRead"], "rejected");
    let observations = oracle["observations"].as_array().unwrap();
    assert_eq!(observations.len(), 3);

    let push = operation(directory, "push")?;
    let pop = operation(directory, "pop")?;
    let plan = fs::read(directory.join("NativeZeroWidthListMaybe.push.impact.json"))?;
    let initial = create_state(&push.0, &BTreeMap::from([("inbox".into(), json!([]))]))?;
    let pushed = run(&push, &initial)?.after.state;
    let popped = run(&pop, &pushed)?.after.state;

    for ((stage, state, count), observation) in [
        ("initial", &initial, 0u8),
        ("pushed", &pushed, 1u8),
        ("popped", &popped, 0u8),
    ]
    .into_iter()
    .zip(observations)
    {
        assert_eq!(observation["stage"], stage);
        assert_eq!(observation["isEmpty"], count == 0);
        let snapshot = tagged(state);
        let digest = artifacts::digest(&snapshot);
        assert_eq!(
            size(&plan, &snapshot, &digest),
            Ok(json!({
                "abiVersion": 1,
                "kind": "collectionSize",
                "collection": "list",
                "size": count.to_string(),
            }))
        );
        assert_eq!(tagged(state), snapshot, "C read changed snapshot bytes");
        println!("stage={stage}, state_sha256={digest}, size={count}");
    }

    let empty_pop = run(&pop, &popped)?;
    let malformed = QueryContext::new(popped.clone(), ContractAddress::default())
        .query(
            &empty_pop.program,
            None,
            &ledger::structure::INITIAL_PARAMETERS
                .cost_model
                .runtime_cost_model,
        )?
        .context
        .state;
    let StateValue::Array(root) = malformed.get_ref() else {
        panic!("expected root state array after empty pop");
    };
    assert!(matches!(root.get(0), Some(StateValue::Null)));
    let malformed_snapshot = tagged(&malformed);
    let malformed_digest = artifacts::digest(&malformed_snapshot);
    assert_eq!(
        size(&plan, &malformed_snapshot, &malformed_digest),
        Err(INVALID_ARGUMENT)
    );
    println!("stage=malformed, state_sha256={malformed_digest}, size=rejected");
    let valid_snapshot = tagged(&popped);
    assert_eq!(
        size(&plan, &valid_snapshot, &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    Ok(())
}
