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
const ROOT: &str = "16513985350471895405034118975452176211571932232101708916376751074754561958312";
const ZERO_CANDIDATE: &str =
    "35734388770706037965419088983234587329655180963606935885597261560364317588468";

fn scalar(bytes: Vec<u8>) -> Value {
    json!({"kind": "foreign", "type": "Secp256r1Scalar", "bytes": bytes})
}

fn query(plan: &[u8], snapshot: &[u8], leaf: Value, index: Option<&str>, expected: i32) -> Value {
    let mut path = json!({"leaf": leaf});
    if let Some(index) = index {
        path["index"] = json!(index);
    }
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": artifacts::digest(snapshot),
        "name": "r1ScalarTree",
        "keys": [],
        "merklePath": path,
    }))
    .unwrap();
    let mut token = u64::MAX;
    let status = unsafe {
        noctium_ledger_collection_page(
            request.as_ptr(),
            request.len(),
            plan.as_ptr(),
            plan.len(),
            snapshot.as_ptr(),
            snapshot.len(),
            &mut token,
        )
    };
    assert_eq!(status, expected, "{}", String::from_utf8_lossy(&request));
    if status != OK {
        assert_eq!(token, 0, "rejected read retained a seeded result token");
        return Value::Null;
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
    serde_json::from_slice(&output).unwrap()
}

#[test]
fn p256_scalar_paths_reject_the_modulus() {
    assert_eq!(INVALID_ARGUMENT, 1);
    let plan = PLAN.to_vec();
    let snapshot = SNAPSHOT.to_vec();
    let before_plan = plan.clone();
    let before_snapshot = snapshot.clone();
    let vectors: Vec<Value> = serde_json::from_str(COMPACT).unwrap();
    assert_eq!(vectors.len(), 21, "retained Compact oracle count");
    let scalar_vectors: Vec<&Value> = vectors
        .iter()
        .filter(|vector| vector["leaf"]["type"] == "Secp256r1Scalar")
        .collect();
    assert_eq!(scalar_vectors.len(), 2);
    let zero = scalar(vec![0; 32]);
    let one = scalar([&[1u8][..], &[0; 31][..]].concat());
    assert_eq!(scalar_vectors[0]["leaf"], zero);
    assert_eq!(scalar_vectors[1]["leaf"], one);
    assert_eq!(scalar_vectors[0]["root"], ZERO_CANDIDATE);
    assert_eq!(scalar_vectors[1]["root"], ROOT);

    let steps = json!([
        {"sibling": "0", "goesLeft": true},
        {"sibling": "0", "goesLeft": true},
    ]);
    let accepted = json!({
        "abiVersion": 1,
        "kind": "merklePath",
        "snapshotRoot": ROOT,
        "candidateRoot": ROOT,
        "steps": steps,
    });
    assert_eq!(
        query(&plan, &snapshot, one.clone(), Some("0"), OK),
        accepted
    );
    assert_eq!(query(&plan, &snapshot, one.clone(), None, OK), accepted);
    assert_eq!(
        query(&plan, &snapshot, zero.clone(), None, OK),
        json!({
            "abiVersion": 1,
            "kind": "merklePath",
            "snapshotRoot": ROOT,
            "candidateRoot": null,
            "steps": null,
        })
    );
    assert_eq!(
        query(&plan, &snapshot, zero, Some("0"), OK),
        json!({
            "abiVersion": 1,
            "kind": "merklePath",
            "snapshotRoot": ROOT,
            "candidateRoot": ZERO_CANDIDATE,
            "steps": steps,
        })
    );

    let mut order =
        hex::decode("ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551").unwrap();
    order.reverse();
    assert_eq!(
        hex::encode(&order),
        "512563fcc2cab9f3849e17a7adfae6bcffffffffffffffff00000000ffffffff"
    );
    query(
        &plan,
        &snapshot,
        scalar(order.clone()),
        Some("0"),
        INVALID_ARGUMENT,
    );
    query(&plan, &snapshot, scalar(order), None, INVALID_ARGUMENT);
    query(
        &plan,
        &snapshot,
        scalar(vec![1; 31]),
        Some("0"),
        INVALID_ARGUMENT,
    );
    assert_eq!(query(&plan, &snapshot, one, None, OK), accepted);
    assert_eq!(plan, before_plan, "plan bytes changed");
    assert_eq!(snapshot, before_snapshot, "tagged snapshot bytes changed");
}
