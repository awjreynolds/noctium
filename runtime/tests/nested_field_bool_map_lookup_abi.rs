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

fn owner(byte: u8) -> Value {
    json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![byte;32]}})
}

fn lookup(
    plan: &[u8],
    state: &[u8],
    parent: u8,
    key: Value,
    state_digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": state_digest,
        "name": "nestedFlags",
        "keys": [owner(parent)],
        "key": key,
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
        assert_eq!(token, 0, "failed lookup must clear the seeded result token");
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
fn adjacent_field_keys_preserve_false_and_absence_in_c_lookup() -> Result<()> {
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/swift/Tests/NoctiumTests/Fixtures/NestedFieldBoolMap");
    let plan = fs::read(fixture.join("plan.impact.json"))?;
    let state = fs::read(fixture.join("populated.state"))?;
    let original_state = state.clone();
    let oracle: Value = serde_json::from_slice(&fs::read(fixture.join("compact.json"))?)?;
    assert_eq!(oracle["compact"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(
        oracle["selected"],
        json!([
            {"key":"10","value":true},
            {"key":"18446744073709551617","value":true},
            {"key":"18446744073709551618","value":false},
        ])
    );
    assert_eq!(
        oracle["sibling"],
        json!([
            {"key":"4","value":true}, {"key":"8","value":false},
        ])
    );
    let digest = artifacts::digest(&state);
    let response = |found: bool, value: Value| json!({"abiVersion":1,"kind":"mapLookup","found":found,"value":value});
    for (parent, key, expected) in [
        (7, "18446744073709551617", response(true, json!(true))),
        (7, "18446744073709551618", response(true, json!(false))),
        (7, "18446744073709551619", response(false, Value::Null)),
        (9, "8", response(true, json!(false))),
    ] {
        assert_eq!(
            lookup(&plan, &state, parent, json!(key), &digest),
            Ok(expected)
        );
    }
    assert_eq!(
        lookup(&plan, &state, 8, json!("8"), &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(&plan, &state, 7, json!(8), &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(
            &plan,
            &state,
            7,
            json!("18446744073709551617"),
            &"0".repeat(64)
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(state, original_state, "C lookup changed tagged state bytes");
    Ok(())
}
