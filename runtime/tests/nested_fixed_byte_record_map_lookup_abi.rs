#![cfg(feature = "zkir-321")]

use anyhow::Result;
use noctium_runtime::{
    artifacts,
    collection_ffi::noctium_ledger_map_lookup,
    native_ffi::{
        noctium_native_result_copy, noctium_native_result_free, noctium_native_result_length,
        INVALID_ARGUMENT, OK,
    },
};
use serde_json::{json, Value};
use std::{fs, path::Path};

fn bytes(value: &[u8]) -> Value {
    json!({"kind":"bytes","values":value})
}

fn id(last: u8) -> Vec<u8> {
    let mut value = vec![3; 33];
    value[32] = last;
    value
}

fn lookup(
    plan: &[u8],
    state: &[u8],
    owner: u8,
    final_id: &[u8],
    state_digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": state_digest,
        "name": "records",
        "keys": [{"type":"Bytes<32>","value":bytes(&[owner; 32])}],
        "key": {"tag":bytes(&[7]),"id":bytes(final_id)},
    }))
    .unwrap();
    let mut token = 0;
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
        assert_eq!(token, 0, "rejected lookup returned a result token");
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

#[test]
fn selected_fixed_byte_record_map_lookup_matches_compact() -> Result<()> {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/swift/Tests/NoctiumTests/Fixtures/NestedFixedByteRecordMap");
    let plan = fs::read(fixture.join("plan.impact.json"))?;
    let populated = fs::read(fixture.join("populated.state"))?;
    let empty = fs::read(fixture.join("empty.state"))?;
    let oracle: Value = serde_json::from_slice(&fs::read(fixture.join("compact.json"))?)?;
    assert_eq!(oracle["compact"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    let selected = oracle["selected"]
        .as_array()
        .expect("selected Compact entries");
    let sibling = oracle["sibling"].as_array().expect("sibling Compact entry");
    assert_eq!(selected.len(), 2);
    assert_eq!(sibling.len(), 1);
    let populated_digest = artifacts::digest(&populated);
    let empty_digest = artifacts::digest(&empty);

    for (owner, last, entry) in [
        (1, 4, &selected[0]),
        (1, 6, &selected[1]),
        (2, 4, &sibling[0]),
    ] {
        assert_eq!(entry["key"]["tag"], bytes(&[7]));
        assert_eq!(entry["key"]["id"], bytes(&id(last)));
        assert_eq!(
            lookup(&plan, &populated, owner, &id(last), &populated_digest),
            Ok(json!({
                "abiVersion": 1, "kind": "mapLookup", "found": true, "value": entry["value"],
            }))
        );
    }
    assert_eq!(selected[0]["value"], json!({"accepted":false,"code":"303"}));
    assert_eq!(selected[1]["value"], json!({"accepted":false,"code":"606"}));
    assert_eq!(sibling[0]["value"], json!({"accepted":true,"code":"909"}));

    let absent = json!({"abiVersion":1,"kind":"mapLookup","found":false,"value":null});
    assert_eq!(
        lookup(&plan, &populated, 1, &id(3), &populated_digest),
        Ok(absent.clone())
    );
    assert_eq!(lookup(&plan, &empty, 1, &id(4), &empty_digest), Ok(absent));

    let earlier_compact: Value = serde_json::from_str(include_str!(
        "fixtures/nested-fixed-byte-record-map/compact-0.36.1.json"
    ))?;
    assert_eq!(
        earlier_compact["owners"]["first"]["inspect"]["recordFirstPresent"],
        false
    );
    assert_eq!(
        earlier_compact["owners"]["first"]["inspect"]["recordLatePresent"],
        true
    );
    assert_eq!(
        earlier_compact["owners"]["first"]["inspect"]["recordLateCode"],
        "303"
    );

    assert_eq!(
        lookup(&plan, &populated, 3, &id(4), &populated_digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(&plan, &populated, 1, &id(4)[..32], &populated_digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(&plan, &populated, 1, &id(4), &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    Ok(())
}
