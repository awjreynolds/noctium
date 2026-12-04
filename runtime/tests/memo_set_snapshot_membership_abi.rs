#![cfg(feature = "zkir-321")]

use anyhow::Result;
use noctium_runtime::{
    artifacts,
    collection_ffi::noctium_ledger_set_member,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
};
use serde_json::{Value, json};
use std::{fs, path::Path};

const FIXTURES: &str = "../sdk/swift/Tests/NoctiumTests/Fixtures/RecordSet";

fn member(plan: &[u8], state: &[u8], key: Value, state_digest: &str) -> Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": state_digest,
        "name": "memoSet",
        "keys": [],
        "key": key,
    }))
    .unwrap();
    let mut token = u64::MAX;
    let status = unsafe {
        noctium_ledger_set_member(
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
        assert_eq!(token, 0, "failed query must clear the seeded result token");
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
fn memo_membership_distinguishes_removed_record_and_retained_fields() -> Result<()> {
    assert_eq!(INVALID_ARGUMENT, 1);
    let fixtures = Path::new(FIXTURES);
    let plan = fs::read(fixtures.join("plan.impact.json"))?;
    let empty = fs::read(fixtures.join("empty.state"))?;
    let populated = fs::read(fixtures.join("populated.state"))?;
    let removed = fs::read(fixtures.join("removed.state"))?;
    let original = [&plan, &empty, &populated, &removed].map(|bytes| bytes.clone());
    let keys = [
        json!({"active": false, "amount": "513"}),
        json!({"active": true, "amount": "513"}),
        json!({"active": true, "amount": "514"}),
        json!({"active": false, "amount": "514"}),
    ];
    for (state, expected) in [
        (&empty, [false, false, false, false]),
        (&populated, [true, true, true, false]),
        (&removed, [false, true, true, false]),
    ] {
        let digest = artifacts::digest(state);
        for (key, present) in keys.iter().zip(expected) {
            assert_eq!(
                member(&plan, state, key.clone(), &digest),
                Ok(json!({"abiVersion": 1, "kind": "setMember", "member": present}))
            );
        }
    }

    let populated_digest = artifacts::digest(&populated);
    assert_eq!(
        member(
            &plan,
            &populated,
            json!({"active": true, "amount": "65536"}),
            &populated_digest,
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        member(&plan, &populated, keys[0].clone(), &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    for (actual, before) in [&plan, &empty, &populated, &removed]
        .into_iter()
        .zip(original)
    {
        assert_eq!(
            *actual, before,
            "fixture bytes changed during membership query"
        );
    }
    Ok(())
}
