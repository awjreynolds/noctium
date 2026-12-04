#![cfg(feature = "zkir-321")]

use anyhow::Result;
use noctium_runtime::{
    artifacts,
    collection_ffi::noctium_ledger_map_lookup,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
};
use serde_json::{Value, json};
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
    key_id: &[u8],
    state_digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": state_digest,
        "name": "memos",
        "keys": [],
        "key": {"tag": bytes(&[7]), "id": bytes(key_id)},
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
        assert_eq!(
            token, 0,
            "rejected lookup must clear the seeded result token"
        );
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
fn root_fixed_byte_record_keys_match_compact_point_lookups() -> Result<()> {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/swift/Tests/NoctiumTests/Fixtures/FixedRecordMap");
    let plan = fs::read(fixture.join("plan.impact.json"))?;
    let state = fs::read(fixture.join("populated.state"))?;
    let original_state = state.clone();
    let oracle: Value = serde_json::from_slice(&fs::read(fixture.join("compact.json"))?)?;
    assert_eq!(oracle["compact"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    let entries = oracle["recordMapPageEntries"]
        .as_array()
        .expect("Compact entries");
    assert_eq!(entries.len(), 2);
    for (entry, last, value) in [(&entries[0], 3, "101"), (&entries[1], 4, "303")] {
        assert_eq!(
            entry["key"],
            json!({"tag":bytes(&[7]),"id":bytes(&id(last))})
        );
        assert_eq!(entry["value"], value);
    }
    let digest = artifacts::digest(&state);
    let result = |found: bool, value: Value| json!({"abiVersion":1,"kind":"mapLookup","found":found,"value":value});
    assert_eq!(
        lookup(&plan, &state, &id(3), &digest),
        Ok(result(true, json!("101")))
    );
    assert_eq!(
        lookup(&plan, &state, &id(4), &digest),
        Ok(result(true, json!("303")))
    );
    assert_eq!(
        lookup(&plan, &state, &id(5), &digest),
        Ok(result(false, Value::Null))
    );
    assert_eq!(
        lookup(&plan, &state, &id(3)[..32], &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(&plan, &state, &id(3), &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(state, original_state, "C lookup changed tagged state bytes");
    Ok(())
}
