#![cfg(feature = "zkir-321")]

use noctium_runtime::{
    artifacts,
    collection_ffi::noctium_ledger_collection_page,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
};
use serde_json::{Value, json};

const PLAN: &[u8] = include_bytes!(
    "../../sdk/swift/Tests/NoctiumTests/Fixtures/ForeignPointMerklePath/plan.impact.json"
);
const SNAPSHOT: &[u8] = include_bytes!(
    "../../sdk/swift/Tests/NoctiumTests/Fixtures/ForeignPointMerklePath/append.state"
);
const COMPACT: &str =
    include_str!("../../sdk/swift/Tests/NoctiumTests/Fixtures/ForeignPointMerklePath/compact.json");
const ROOT: &str = "29308643502898248841175151593143966204430426991185167457955902416380898286303";
const IDENTITY_CANDIDATE_ROOT: &str =
    "6744025770099033628302380870222314143643882897783317663550380388976751944983";

fn request(snapshot: &[u8], leaf: Value, index: Option<&str>) -> Vec<u8> {
    let mut path = json!({"leaf": leaf});
    if let Some(index) = index {
        path["index"] = json!(index);
    }
    serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(PLAN),
        "stateSha256": artifacts::digest(snapshot),
        "name": "c255PointTree",
        "keys": [],
        "merklePath": path,
    }))
    .unwrap()
}

fn query(snapshot: &[u8], leaf: Value, index: Option<&str>, expected_status: i32) -> Value {
    let request = request(snapshot, leaf, index);
    let mut token = 99;
    let status = unsafe {
        noctium_ledger_collection_page(
            request.as_ptr(),
            request.len(),
            PLAN.as_ptr(),
            PLAN.len(),
            snapshot.as_ptr(),
            snapshot.len(),
            &mut token,
        )
    };
    assert_eq!(
        status,
        expected_status,
        "{}",
        String::from_utf8_lossy(&request)
    );
    if status != OK {
        assert_eq!(token, 0, "rejected read retained a seeded result token");
        return Value::Null;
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
    serde_json::from_slice(&output).unwrap()
}

#[test]
fn historic_curve25519_point_paths_match_compact() {
    let snapshot = SNAPSHOT.to_vec();
    let before = snapshot.clone();
    let vectors: Vec<Value> = serde_json::from_str(COMPACT).unwrap();
    assert_eq!(vectors.len(), 21, "retained Compact oracle count");
    let point_vectors: Vec<&Value> = vectors
        .iter()
        .filter(|vector| vector["leaf"]["type"] == "Curve25519Point")
        .collect();
    assert_eq!(point_vectors.len(), 2);
    let generator = &point_vectors[0]["leaf"];
    let identity = &point_vectors[1]["leaf"];
    assert_eq!(
        generator["bytes"],
        json!([&[88u8][..], &[102; 31][..]].concat())
    );
    assert_eq!(
        identity["bytes"],
        json!([&[1u8][..], &[0; 31][..]].concat())
    );
    assert_eq!(point_vectors[0]["root"], ROOT);
    assert_eq!(point_vectors[1]["root"], IDENTITY_CANDIDATE_ROOT);

    let steps = json!([
        {"sibling": "0", "goesLeft": true},
        {"sibling": "0", "goesLeft": true},
    ]);
    let expected = json!({
        "abiVersion": 1,
        "kind": "merklePath",
        "snapshotRoot": ROOT,
        "candidateRoot": ROOT,
        "steps": steps,
    });
    assert_eq!(query(&snapshot, generator.clone(), Some("0"), OK), expected);
    assert_eq!(query(&snapshot, generator.clone(), None, OK), expected);

    assert_eq!(
        query(&snapshot, identity.clone(), None, OK),
        json!({
            "abiVersion": 1,
            "kind": "merklePath",
            "snapshotRoot": ROOT,
            "candidateRoot": null,
            "steps": null,
        })
    );
    assert_eq!(
        query(&snapshot, identity.clone(), Some("0"), OK),
        json!({
            "abiVersion": 1,
            "kind": "merklePath",
            "snapshotRoot": ROOT,
            "candidateRoot": IDENTITY_CANDIDATE_ROOT,
            "steps": steps,
        })
    );

    let mut short = generator.clone();
    short["bytes"].as_array_mut().unwrap().pop();
    query(&snapshot, short, Some("0"), INVALID_ARGUMENT);
    query(&snapshot, generator.clone(), Some("4"), INVALID_ARGUMENT);
    assert_eq!(query(&snapshot, generator.clone(), None, OK), expected);
    assert_eq!(snapshot, before, "tagged snapshot bytes changed");
}
