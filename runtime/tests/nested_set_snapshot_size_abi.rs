#![cfg(feature = "zkir-321")]

use anyhow::Result;
use noctium_runtime::{
    artifacts,
    collection_ffi::noctium_ledger_collection_size,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
};
use serde_json::{Value, json};
use std::{fs, path::Path};

const FIXTURES: &str = "../sdk/swift/Tests/NoctiumTests/Fixtures/NestedSet";

fn owner(suffix: u8) -> Value {
    let mut bytes = vec![7u8; 32];
    bytes[31] = suffix;
    json!({"type":"Bytes<32>","value":{"kind":"bytes","values":bytes}})
}

fn size(plan: &[u8], state: &[u8], key: Value, digest: &str) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion":1,
        "planSha256":artifacts::digest(plan),
        "stateSha256":digest,
        "name":"nestedMembers",
        "keys":[key],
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
            "rejected size read did not clear its seeded token"
        );
        return Err(status);
    }
    assert_ne!(token, 0, "successful size read returned no result token");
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
fn selected_nested_set_sizes_match_compact_across_removal() -> Result<()> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
    let plan = fs::read(directory.join("plan.impact.json"))?;
    for (stage, file, counts) in [
        ("empty", "empty.state", ["0", "0"]),
        ("inserted", "inserted.state", ["3", "2"]),
        ("removed", "removed.state", ["2", "2"]),
    ] {
        let state = fs::read(directory.join(file))?;
        let before = state.clone();
        let digest = artifacts::digest(&state);
        for (suffix, count) in [(1, counts[0]), (2, counts[1])] {
            assert_eq!(
                size(&plan, &state, owner(suffix), &digest),
                Ok(json!({
                    "abiVersion":1,
                    "kind":"collectionSize",
                    "collection":"set",
                    "size":count,
                })),
                "{stage}: owner {suffix}"
            );
            assert_eq!(state, before, "{stage}: size read changed tagged state");
        }
        if stage == "removed" {
            let stale_digest = "0".repeat(64);
            for (key, supplied_digest) in [
                (owner(3), digest.as_str()),
                (json!({"type":"Native","value":"1"}), digest.as_str()),
                (owner(1), stale_digest.as_str()),
            ] {
                assert_eq!(
                    size(&plan, &state, key, supplied_digest),
                    Err(INVALID_ARGUMENT)
                );
                assert_eq!(state, before, "invalid probe changed tagged state");
            }
        }
    }
    Ok(())
}
