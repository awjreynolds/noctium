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

const FIXTURES: &str = "../sdk/swift/Tests/NoctiumTests/Fixtures/QualifiedCoinSet";

fn coin(nonce: u8, color: u8, value: &str, index: &str) -> Value {
    json!({
        "nonce": {"kind": "bytes", "values": vec![nonce; 32]},
        "color": {"kind": "bytes", "values": vec![color; 32]},
        "value": value,
        "mtIndex": index,
    })
}

fn member(plan: &[u8], state: &[u8], key: Value, state_digest: &str) -> Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": state_digest,
        "name": "coinSet",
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
fn qualified_coin_snapshot_membership_compares_all_key_fields() -> Result<()> {
    let directory = Path::new(FIXTURES);
    let plan = fs::read(directory.join("plan.impact.json"))?;
    let empty = fs::read(directory.join("empty.state"))?;
    let populated = fs::read(directory.join("populated.state"))?;
    let malformed_marker = fs::read(directory.join("malformed-marker.state"))?;
    let original_empty = empty.clone();
    let original_populated = populated.clone();
    let original_malformed_marker = malformed_marker.clone();
    let oracle: Value = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
    assert_eq!(oracle["compiler"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    let first = coin(2, 1, "5", "0");
    let second = coin(3, 1, "7", "0");
    assert_eq!(oracle["set"], json!([first, second]));
    let membership = |present| json!({"abiVersion": 1, "kind": "setMember", "member": present});
    let empty_digest = artifacts::digest(&empty);
    let populated_digest = artifacts::digest(&populated);
    assert_eq!(
        member(&plan, &empty, first.clone(), &empty_digest),
        Ok(membership(false))
    );
    for present in [first.clone(), second] {
        assert_eq!(
            member(&plan, &populated, present, &populated_digest),
            Ok(membership(true))
        );
    }
    for absent in [
        coin(4, 1, "5", "0"),
        coin(2, 2, "5", "0"),
        coin(2, 1, "6", "0"),
        coin(2, 1, "5", "1"),
    ] {
        assert_eq!(
            member(&plan, &populated, absent, &populated_digest),
            Ok(membership(false))
        );
    }

    let mut short_nonce = first.clone();
    short_nonce["nonce"]["values"] = json!(vec![2u8; 31]);
    assert_eq!(
        member(&plan, &populated, short_nonce, &populated_digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        member(&plan, &populated, first, &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    let malformed_digest = artifacts::digest(&malformed_marker);
    assert_eq!(
        member(
            &plan,
            &malformed_marker,
            coin(4, 1, "11", "0"),
            &malformed_digest
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(empty, original_empty, "empty tagged bytes changed");
    assert_eq!(
        populated, original_populated,
        "populated tagged bytes changed"
    );
    assert_eq!(
        malformed_marker, original_malformed_marker,
        "malformed tagged bytes changed"
    );
    Ok(())
}
