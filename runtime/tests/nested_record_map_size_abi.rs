#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    artifacts, check,
    collection_ffi::{noctium_ledger_collection_size, noctium_ledger_map_lookup},
    create_state,
    native_ffi::{
        noctium_native_result_copy, noctium_native_result_free, noctium_native_result_length,
        INVALID_ARGUMENT, OK,
    },
    prepare,
    zkir::IrSource,
    Plan,
};
use onchain_runtime::state::ContractState;
use serde_json::{json, Value};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::Path};

fn owner(byte: u8) -> Value {
    json!({"kind":"bytes","values":vec![byte; 32]})
}

fn path(byte: u8) -> Value {
    json!({"type":"Bytes<32>","value":owner(byte)})
}

fn result(token: u64) -> Value {
    let mut length = 0;
    assert_eq!(
        unsafe { noctium_native_result_length(token, &mut length) },
        OK
    );
    let mut bytes = vec![0; length];
    let mut written = 0;
    assert_eq!(
        unsafe { noctium_native_result_copy(token, bytes.as_mut_ptr(), length, &mut written) },
        OK
    );
    assert_eq!(written, length);
    assert_eq!(noctium_native_result_free(token), OK);
    serde_json::from_slice(&bytes).unwrap()
}

fn size(
    plan: &[u8],
    state: &[u8],
    owner_byte: u8,
    digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion":1,
        "planSha256":artifacts::digest(plan),
        "stateSha256":digest,
        "name":"memos",
        "keys":[path(owner_byte)],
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
        assert_eq!(
            token, 0,
            "rejected size read did not clear its result token"
        );
        return Err(status);
    }
    assert_ne!(token, 0);
    Ok(result(token))
}

fn lookup(
    plan: &[u8],
    state: &[u8],
    active: bool,
    digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion":1,
        "planSha256":artifacts::digest(plan),
        "stateSha256":digest,
        "name":"memos",
        "keys":[path(0x22)],
        "key":{"active":active,"amount":"513"},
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
        assert_eq!(token, 0, "rejected lookup did not clear its result token");
        return Err(status);
    }
    assert_ne!(token, 0);
    Ok(result(token))
}

#[test]
#[ignore = "requires fresh selected-profile NestedRecordMapReadGuards artifacts and pinned Compact replay"]
fn nested_record_key_map_size_and_emptiness_match_compact_snapshot() -> Result<()> {
    let directory = env::var("NOCTIUM_NESTED_RECORD_MAP_SIZE_DIR")?;
    let oracle: Value = serde_json::from_slice(&fs::read(env::var(
        "NOCTIUM_NESTED_RECORD_MAP_SIZE_COMPACT",
    )?)?)?;
    assert!(oracle["compactVersion"]
        .as_str()
        .is_some_and(|version| version.starts_with("0.36.1 (7fa3a117c")));
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(
        oracle["observations"]["emptyEnabled"],
        json!({"empty":true,"count":"0"})
    );
    assert_eq!(
        oracle["observations"]["populatedEnabled"],
        json!({"empty":false,"count":"2"})
    );
    assert_eq!(oracle["stateUnchanged"], true);
    assert_eq!(oracle["missingRejected"], true);

    let directory = Path::new(&directory);
    let plan_bytes = fs::read(directory.join("NestedRecordMapReadGuards.seed.impact.json"))?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let relation = IrSource::load(fs::File::open(
        directory.join("NestedRecordMapReadGuards.seed.zkir"),
    )?)?;
    let initial = create_state(&plan, &BTreeMap::from([("memos".into(), json!([]))]))?;
    let seeded = prepare(
        &plan,
        &BTreeMap::from([
            ("emptyOwner".into(), owner(0x11)),
            ("populatedOwner".into(), owner(0x22)),
        ]),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&seeded, &relation)?, seeded.activity_schedule);

    let mut contract = ContractState::default();
    contract.data = seeded.after.state;
    let mut snapshot = Vec::new();
    tagged_serialize(&contract, &mut snapshot)?;
    let digest = artifacts::digest(&snapshot);
    for (name, owner_byte, expected_size, expected_empty) in [
        ("emptyEnabled", 0x11, "0", true),
        ("populatedEnabled", 0x22, "2", false),
    ] {
        let observed = size(&plan_bytes, &snapshot, owner_byte, &digest).unwrap();
        assert_eq!(
            observed,
            json!({
                "abiVersion":1,"kind":"collectionSize","collection":"map","size":expected_size,
            })
        );
        assert_eq!(observed["size"] == "0", expected_empty, "{name}");
        assert_eq!(oracle["observations"][name]["empty"], expected_empty);
        assert_eq!(oracle["observations"][name]["count"], expected_size);
    }
    for (active, value) in [(true, "17"), (false, "23")] {
        assert_eq!(
            lookup(&plan_bytes, &snapshot, active, &digest),
            Ok(json!({"abiVersion":1,"kind":"mapLookup","found":true,"value":value}))
        );
    }
    assert_eq!(
        size(&plan_bytes, &snapshot, 0x33, &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        size(&plan_bytes, &snapshot, 0x11, &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    let mut afterward = Vec::new();
    tagged_serialize(&contract, &mut afterward)?;
    assert_eq!(afterward, snapshot, "snapshot reads changed tagged state");
    Ok(())
}
