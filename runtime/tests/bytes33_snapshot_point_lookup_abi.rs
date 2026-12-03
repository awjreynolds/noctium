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

const FIXTURES: &str = "../sdk/swift/Tests/NoctiumTests/Fixtures/Bytes33Map";
const ROOT_NAME: &str = "nlm_16288565938969572259_state_0";

fn key(suffix: u8) -> Vec<u8> {
    let mut value: Vec<u8> = (1..=32).collect();
    value.push(suffix);
    value
}

fn lookup(
    plan: &[u8],
    state: &[u8],
    key_bytes: &[u8],
    state_digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": state_digest,
        "name": ROOT_NAME,
        "keys": [],
        "key": {"kind": "bytes", "values": key_bytes},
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
fn bytes33_point_lookup_preserves_overwrite_and_final_octet() -> Result<()> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
    let plan = fs::read(directory.join("plan.impact.json"))?;
    let state = fs::read(directory.join("populated.state"))?;
    let before = state.clone();
    let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
    assert_eq!(oracle["compact"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    let entries = oracle["bytes33PageEntries"].as_array().unwrap();
    assert_eq!(entries.len(), 3);
    let digest = artifacts::digest(&state);

    for (index, suffix, value) in [(0, 1, "11"), (1, 128, "80"), (2, 255, "255")] {
        assert_eq!(entries[index]["key"], json!(key(suffix)));
        assert_eq!(entries[index]["value"], value);
        assert_eq!(
            lookup(&plan, &state, &key(suffix), &digest),
            Ok(json!({
                "abiVersion": 1,
                "kind": "mapLookup",
                "found": true,
                "value": value,
            })),
            "suffix {suffix:#x}"
        );
        assert_eq!(state, before, "lookup changed tagged state bytes");
    }

    assert_eq!(
        lookup(&plan, &state, &key(254), &digest),
        Ok(json!({"abiVersion":1,"kind":"mapLookup","found":false,"value":null}))
    );
    assert_eq!(state, before, "absent lookup changed tagged state bytes");
    assert_eq!(
        lookup(&plan, &state, &key(1)[..32], &digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        lookup(&plan, &state, &key(1), &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(state, before, "invalid lookup changed tagged state bytes");
    Ok(())
}
