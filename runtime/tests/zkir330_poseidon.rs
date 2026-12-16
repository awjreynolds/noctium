#![cfg(feature = "zkir-330")]

use noctium_runtime::{Environment, Expr, Value, evaluate};
use serde_json::json;
use transient_crypto::curve::Fr;

fn field_from_be_hex(value: &str) -> Fr {
    let mut bytes = hex::decode(value).unwrap();
    bytes.reverse();
    Fr::from_le_bytes(&bytes).unwrap()
}

fn expression(lane: usize) -> Expr {
    serde_json::from_value(json!({
        "tag": "poseidonPermutationV1Lane",
        "lane": lane,
        "inputs": [
            {"tag":"constant","value":"0"},
            {"tag":"constant","value":"1"},
            {"tag":"constant","value":"2"}
        ]
    }))
    .unwrap()
}

#[test]
fn host_lane_projection_matches_the_native_zkir_permutation() {
    let expected = [
        "0adce03a461e0b599b8fcb8e6b304f984a344dc79e9c625de7f57bd5b3e49ed6",
        "630e9f46c1f70f1091e45f0318856e13f60f70adbf5ffa489f547f1f47a748e5",
        "523b675602a83a5172c413259e4f2d6efd5d5f6b519baa7eac71340c47029939",
    ];
    for (lane, value) in expected.into_iter().enumerate() {
        assert_eq!(
            evaluate(&expression(lane), &Environment::new()).unwrap(),
            Value::Native(field_from_be_hex(value))
        );
    }
    assert!(evaluate(&expression(3), &Environment::new()).is_err());
    let mut wrong_arity = expression(0);
    if let Expr::PoseidonPermutationV1Lane { inputs, .. } = &mut wrong_arity {
        inputs.pop();
    }
    assert!(evaluate(&wrong_arity, &Environment::new()).is_err());
    let non_native: Expr = serde_json::from_value(json!({
        "tag":"poseidonPermutationV1Lane", "lane":0,
        "inputs":[{"tag":"bool","value":true},{"tag":"constant","value":"1"},{"tag":"constant","value":"2"}]
    }))
    .unwrap();
    assert!(evaluate(&non_native, &Environment::new()).is_err());
}
