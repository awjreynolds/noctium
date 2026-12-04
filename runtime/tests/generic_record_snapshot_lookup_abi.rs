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

fn lookup(plan: &[u8], state: &[u8], key: &str, digest: &str) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion":1,
        "planSha256":artifacts::digest(plan),
        "stateSha256":digest,
        "name":"nlm_512935148750951597_state_0",
        "keys":[],
        "key":key,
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
        assert_eq!(token, 0, "rejected lookup did not clear its seeded token");
        return Err(status);
    }
    assert_ne!(token, 0, "successful lookup returned no result token");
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
fn generic_receipt_point_lookup_validates_selected_record() -> Result<()> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/swift/Tests/NoctiumTests/Fixtures/GenericRecordMap");
    let plan = fs::read(directory.join("plan.impact.json"))?;
    let populated = fs::read(directory.join("populated.state"))?;
    let malformed = fs::read(directory.join("malformed.state"))?;
    let original_populated = populated.clone();
    let original_malformed = malformed.clone();
    let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
    assert_eq!(oracle["compact"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(
        oracle["entries"],
        json!([
            {"key":"11","value":{"amount":"101","active":true}},
            {"key":"12","value":{"amount":"303","active":true}},
        ])
    );

    let digest = artifacts::digest(&populated);
    let response = |found: bool, value: Value| json!({"abiVersion":1,"kind":"mapLookup","found":found,"value":value});
    for (key, expected) in [
        ("11", response(true, json!({"amount":"101","active":true}))),
        ("12", response(true, json!({"amount":"303","active":true}))),
        ("13", response(false, Value::Null)),
    ] {
        assert_eq!(lookup(&plan, &populated, key, &digest), Ok(expected));
        assert_eq!(
            populated, original_populated,
            "C lookup changed tagged state"
        );
    }

    let malformed_digest = artifacts::digest(&malformed);
    assert_eq!(
        lookup(&plan, &malformed, "11", &malformed_digest),
        Err(INVALID_ARGUMENT),
        "Receipt without active must reject with its authentic digest"
    );
    assert_eq!(
        malformed, original_malformed,
        "invalid lookup changed malformed state"
    );
    assert_eq!(
        lookup(&plan, &populated, "11", &"0".repeat(64)),
        Err(INVALID_ARGUMENT),
        "stale trusted digest must reject"
    );
    assert_eq!(
        populated, original_populated,
        "invalid lookup changed populated state"
    );
    Ok(())
}
