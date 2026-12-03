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

const FIXTURES: &str = "../sdk/swift/Tests/NoctiumTests/Fixtures/DeepOpaqueBytesList";

fn key(byte: u8, width: usize) -> Value {
    json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![byte; width]}})
}

fn size(
    plan: &[u8],
    state: &[u8],
    keys: Vec<Value>,
    state_digest: &str,
) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": state_digest,
        "name": "payloads",
        "keys": keys,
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
        assert_eq!(token, 0, "rejected size read did not clear its token");
        return Err(status);
    }
    assert_ne!(token, 0, "successful size read returned no handle");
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
fn selected_opaque_bytes_list_size_counts_present_empty_item() -> Result<()> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
    let plan = fs::read(directory.join("plan.impact.json"))?;
    let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
    assert_eq!(oracle["compact"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");

    for (stage, file, selected_count) in [
        ("afterBinaryPush", "afterBinaryPush.state", "2"),
        ("afterFinalPop", "afterFinalPop.state", "0"),
    ] {
        let state = fs::read(directory.join(file))?;
        let before = state.clone();
        let digest = artifacts::digest(&state);
        assert_eq!(
            oracle[stage]["selected"]["items"]
                .as_array()
                .unwrap()
                .len()
                .to_string(),
            selected_count
        );
        if stage == "afterBinaryPush" {
            assert_eq!(oracle[stage]["selected"]["items"], json!([[0, 255], []]));
        }
        assert_eq!(oracle[stage]["sibling"]["items"], json!([[128, 0, 254]]));
        let mut selected_is_empty = None;
        for (group, count) in [(0x62, selected_count), (0x63, "1")] {
            let observed = size(&plan, &state, vec![key(0x61, 32), key(group, 32)], &digest);
            assert_eq!(
                observed,
                Ok(json!({
                    "abiVersion": 1,
                    "kind": "collectionSize",
                    "collection": "list",
                    "size": count,
                })),
                "{stage}: group {group:#x}"
            );
            if group == 0x62 {
                selected_is_empty = Some(observed.unwrap()["size"] == "0");
            }
            assert_eq!(state, before, "{stage}: read changed tagged state bytes");
        }
        assert_eq!(selected_is_empty, Some(stage == "afterFinalPop"));

        let stale_digest = "0".repeat(64);
        for (keys, supplied_digest) in [
            (vec![key(0x64, 32), key(0x62, 32)], digest.as_str()),
            (vec![key(0x61, 32), key(0x65, 32)], digest.as_str()),
            (vec![key(0x61, 32), key(0x62, 31)], digest.as_str()),
            (vec![key(0x61, 32), key(0x62, 32)], stale_digest.as_str()),
        ] {
            assert_eq!(
                size(&plan, &state, keys, supplied_digest),
                Err(INVALID_ARGUMENT)
            );
            assert_eq!(
                state, before,
                "{stage}: invalid read changed tagged state bytes"
            );
        }
    }
    Ok(())
}
