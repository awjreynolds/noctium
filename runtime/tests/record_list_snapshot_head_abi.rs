#![cfg(feature = "zkir-321")]

use anyhow::Result;
use noctium_runtime::{
    artifacts,
    collection_ffi::noctium_ledger_list_head,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
};
use serde_json::{Value, json};
use std::{fs, path::Path};

const FIXTURES: &str = "../sdk/swift/Tests/NoctiumTests/Fixtures/RecordList";

fn head(plan: &[u8], state: &[u8], state_digest: &str) -> std::result::Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": state_digest,
        "name": "recordList",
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
        assert_eq!(
            token, 0,
            "rejected head read did not clear its seeded token"
        );
        return Err(status);
    }
    assert_ne!(token, 0, "successful head read returned no result token");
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
fn checked_record_list_head_rejects_malformed_tail() -> Result<()> {
    let directory = Path::new(env!("CARGO_MANIFEST_DIR")).join(FIXTURES);
    let plan = fs::read(directory.join("plan.impact.json"))?;
    let empty = fs::read(directory.join("empty.state"))?;
    let populated = fs::read(directory.join("populated.state"))?;
    let malformed = fs::read(directory.join("malformed.state"))?;
    let original = [empty.clone(), populated.clone(), malformed.clone()];

    assert_eq!(
        head(&plan, &empty, &artifacts::digest(&empty)),
        Ok(json!({"abiVersion":1,"kind":"listHead","found":false,"value":null}))
    );
    assert_eq!(
        head(&plan, &populated, &artifacts::digest(&populated)),
        Ok(json!({
            "abiVersion": 1,
            "kind": "listHead",
            "found": true,
            "value": {
                "kind": "struct",
                "id": "Issue69CompositeMap.Ciphertext4",
                "fields": [
                    {"name":"c1x","value":{"kind":"native","value":"5"}},
                    {"name":"c1y","value":{"kind":"native","value":"6"}},
                    {"name":"c2x","value":{"kind":"native","value":"7"}},
                    {"name":"c2y","value":{"kind":"native","value":"8"}},
                ],
            },
        }))
    );
    assert_eq!(
        head(&plan, &malformed, &artifacts::digest(&malformed)),
        Err(INVALID_ARGUMENT),
        "a valid first record must not hide a malformed List tail"
    );
    assert_eq!(
        head(&plan, &populated, &"0".repeat(64)),
        Err(INVALID_ARGUMENT),
        "a stale trusted digest must reject"
    );
    assert_eq!(
        [empty, populated, malformed],
        original,
        "head reads changed tagged state bytes"
    );
    Ok(())
}
