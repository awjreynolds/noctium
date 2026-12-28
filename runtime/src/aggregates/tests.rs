use super::Schema;
use serde_json::{Value as Json, json};

#[test]
fn native_returns_reconstruct_typed_aggregate_and_reject_invalid_leaves() {
    let schema = Schema::from_json(
        br#"{"schemaVersion":1,"typeFingerprint":"NoctiumCompositeTypeV1;t2;[sBsU10;]NoctiumCompositeLayoutV1;0;0;","layout":{"kind":"tuple","items":[{"kind":"scalar","leaf":{"kind":"bool"}},{"kind":"scalar","leaf":{"kind":"uint","maximum":"10"}}]},"counts":{"leaves":2,"expandedNodes":3,"layoutNodes":3}}"#,
    )
    .unwrap();
    let rendered = schema
        .from_native_leaves_json(&[json!("1"), json!("8")])
        .unwrap();
    let value: Json = serde_json::from_slice(&rendered).unwrap();
    assert_eq!(
        value,
        json!({"kind":"tuple","items":[
            {"kind":"bool","value":true},
            {"kind":"uint","maximum":"10","value":"8"}
        ]})
    );
    crate::refusal::refused(
        schema.from_native_leaves_json(&[json!("2"), json!("8")]),
        "noncanonical aggregate Boolean return",
    );
    crate::refusal::refused(
        schema.from_native_leaves_json(&[json!("1"), json!("11")]),
        "aggregate scalar outside declared range",
    );

    for (schema_json, expected) in [
        (
            br#"{"schemaVersion":1,"typeFingerprint":"NoctiumCompositeTypeV1;uNoctiumCompositeLayoutV1;0;0;","layout":{"kind":"unit"},"counts":{"leaves":0,"expandedNodes":1,"layoutNodes":1}}"#.as_slice(),
            json!({"kind":"unit"}),
        ),
        (
            br#"{"schemaVersion":1,"typeFingerprint":"NoctiumCompositeTypeV1;t0;[]NoctiumCompositeLayoutV1;0;0;","layout":{"kind":"tuple","items":[]},"counts":{"leaves":0,"expandedNodes":1,"layoutNodes":1}}"#.as_slice(),
            json!({"kind":"tuple","items":[]}),
        ),
    ] {
        let schema = Schema::from_json(schema_json).unwrap();
        let rendered = schema.from_native_leaves_json(&[]).unwrap();
        let value: Json = serde_json::from_slice(&rendered).unwrap();
        assert_eq!(value, expected);
    }
}

#[test]
fn typed_curves_flatten_reconstruct_and_reject_invalid_encodings() {
    let schema = Schema::from_json(
        br#"{"schemaVersion":1,"typeFingerprint":"NoctiumCompositeTypeV1;t2;[sJSsJP]NoctiumCompositeLayoutV1;0;0;","layout":{"kind":"tuple","items":[{"kind":"curve","type":"JubjubScalar"},{"kind":"curve","type":"JubjubPoint"}]},"counts":{"leaves":3,"expandedNodes":6,"layoutNodes":3}}"#,
    )
    .unwrap();
    assert_eq!(
        schema.leaf_types().unwrap(),
        vec![
            "Native".to_owned(),
            "Native".to_owned(),
            "Native".to_owned()
        ]
    );
    let value = json!({
        "kind":"tuple",
        "items":[
            {"kind":"jubjubScalar","value":"7"},
            {"kind":"jubjubPoint","x":"0","y":"1"}
        ]
    });
    let json = serde_json::to_vec(&value).unwrap();
    assert_eq!(
        schema.flatten_leaves_json(&json).unwrap(),
        vec![json!("7"), json!("0"), json!("1")]
    );
    let wire = schema.encode_json_value(&json).unwrap();
    let decoded: Json = serde_json::from_slice(&schema.decode_wire(&wire).unwrap()).unwrap();
    assert_eq!(decoded, value);
    let from_native: Json = serde_json::from_slice(
        &schema
            .from_native_leaves_json(&[json!("7"), json!("0"), json!("1")])
            .unwrap(),
    )
    .unwrap();
    assert_eq!(from_native, value);

    let invalid_point = json!({
        "kind":"tuple",
        "items":[
            {"kind":"jubjubScalar","value":"7"},
            {"kind":"jubjubPoint","x":"0","y":"0"}
        ]
    });
    crate::refusal::refused(
        schema.validate_value_json(&serde_json::to_vec(&invalid_point).unwrap()),
        "invalid Jubjub point",
    );
    let mut invalid_wire = wire;
    let last_field = invalid_wire.len() - 32;
    invalid_wire[last_field..].fill(0);
    crate::refusal::refused(schema.decode_wire(&invalid_wire), "invalid Jubjub point");

    let wrong_curve_type = br#"{"schemaVersion":1,"typeFingerprint":"NoctiumCompositeTypeV1;sNNoctiumCompositeLayoutV1;0;0;","layout":{"kind":"curve","type":"Native"},"counts":{"leaves":1,"expandedNodes":2,"layoutNodes":1}}"#;
    crate::refusal::refused(
        Schema::from_json(wrong_curve_type),
        "unsupported aggregate curve type",
    );
}
