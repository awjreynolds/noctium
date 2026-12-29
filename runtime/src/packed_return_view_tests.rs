use crate::aggregates::Schema;
use crate::refusal::refused;
use crate::return_views::{reconstruct_return_views, validate_return_views_specs};
use crate::value::encoding::{aligned_call_returns, aligned_opaque_bytes, aligned_opaque_string};
use crate::{ReturnView, Value, canonical_field};
use num_bigint::BigUint;
use serde_json::Value as Json;
use serde_json::json;
use transient_crypto::fab::AlignedValueExt;

fn schema() -> Json {
    json!({
        "typeFingerprint": "NoctiumCompositeTypeV1;r42:Noctium.Midnight.ShieldedBurnAddressResultNoctiumCompositeLayoutV1;3;R32:Noctium.Midnight.ContractAddress1;f5:bytesb32;R42:Noctium.Midnight.ShieldedBurnAddressResult3;f7:is_leftsBf4:leftr35:Noctium.Midnight.ZswapCoinPublicKeyf5:rightr32:Noctium.Midnight.ContractAddressR35:Noctium.Midnight.ZswapCoinPublicKey1;f5:bytesb32;0;",
        "schemaVersion": 1,
        "layout": {"kind":"struct", "id":"Noctium.Midnight.ShieldedBurnAddressResult", "fields":[
            {"name":"is_left", "layout":{"kind":"scalar", "leaf":{"kind":"bool"}}},
            {"name":"left", "layout":{"kind":"struct", "id":"Noctium.Midnight.ZswapCoinPublicKey", "fields":[
                {"name":"bytes", "layout":{"kind":"bytes", "length":32}}]}},
            {"name":"right", "layout":{"kind":"struct", "id":"Noctium.Midnight.ContractAddress", "fields":[
                {"name":"bytes", "layout":{"kind":"bytes", "length":32}}]}}
        ]},
        "counts":{"leaves":65, "expandedNodes":70, "layoutNodes":6}
    })
}

fn return_view() -> ReturnView {
    serde_json::from_value(json!({
        "name":"result", "schema":schema(),
        "fields":["result_0", "result_1", "result_2", "result_3", "result_4"],
        "packedBytesFields":[
            {"leafOffset":1, "byteLength":32, "fields":["result_1", "result_2"], "chunkWidths":[1,31]},
            {"leafOffset":33, "byteLength":32, "fields":["result_3", "result_4"], "chunkWidths":[1,31]}
        ]
    }))
    .unwrap()
}

fn optional_opaque_schema(ty: &str, encoding: &str) -> Json {
    json!({
        "typeFingerprint": format!(
            "NoctiumCompositeTypeV1;t2;[sBs{encoding}]NoctiumCompositeLayoutV1;0;0;"
        ),
        "schemaVersion": 1,
        "layout": {
            "kind":"tuple",
            "items":[
                {"kind":"scalar", "leaf":{"kind":"bool"}},
                {"kind":"opaque", "type":ty}
            ]
        },
        "counts":{"leaves":2,"expandedNodes":3,"layoutNodes":3}
    })
}

fn optional_opaque_view(ty: &str, encoding: &str) -> ReturnView {
    serde_json::from_value(json!({
        "name":"result",
        "schema":optional_opaque_schema(ty, encoding),
        "fields":["result_is_some", "result_value"]
    }))
    .unwrap()
}

fn pack(bytes: &[u8]) -> BigUint {
    bytes
        .iter()
        .enumerate()
        .fold(BigUint::from(0u8), |value, (index, byte)| {
            value + (BigUint::from(*byte) << (index * 8))
        })
}

fn native(value: BigUint) -> Value {
    Value::Native(canonical_field(&value.to_str_radix(10)).unwrap())
}

#[test]
fn packed_returns_expand_across_the_31_32_byte_boundary() {
    let view = return_view();
    let names = (0..5)
        .map(|index| format!("result_{index}"))
        .collect::<Vec<_>>();
    let returns = names
        .iter()
        .map(|name| (name.as_str(), "Native", "public"))
        .collect::<Vec<_>>();
    validate_return_views_specs(std::slice::from_ref(&view), returns).unwrap();

    let left = (0..32)
        .map(|index| (index as u8).wrapping_mul(7))
        .collect::<Vec<_>>();
    let right = (0..32)
        .map(|index| (index as u8).wrapping_mul(11))
        .collect::<Vec<_>>();
    let values = vec![
        (
            "result_0".into(),
            Value::Native(canonical_field("1").unwrap()),
        ),
        ("result_1".into(), native(BigUint::from(left[31]))),
        ("result_2".into(), native(pack(&left[..31]))),
        ("result_3".into(), native(BigUint::from(right[31]))),
        ("result_4".into(), native(pack(&right[..31]))),
    ];
    let reconstructed = reconstruct_return_views(&[view], &values).unwrap();
    let expected_bytes = |bytes: &[u8]| json!({"kind":"bytes", "values":bytes.iter().copied().map(u64::from).collect::<Vec<_>>()});
    assert_eq!(
        reconstructed[0].1["fields"][0]["value"],
        json!({"kind":"bool", "value":true})
    );
    assert_eq!(
        reconstructed[0].1["fields"][1]["value"]["fields"][0]["value"],
        expected_bytes(&left)
    );
    assert_eq!(
        reconstructed[0].1["fields"][2]["value"]["fields"][0]["value"],
        expected_bytes(&right)
    );

    let mut too_wide = values;
    too_wide[1].1 = native(BigUint::from(256u16));
    assert!(
        reconstruct_return_views(&[return_view()], &too_wide)
            .unwrap_err()
            .to_string()
            .contains("declared width")
    );
}

#[test]
fn packed_return_validation_rejects_non_byte_schema_ranges() {
    let mut view = return_view();
    view.packed_bytes_fields[0].leaf_offset = 0;
    let names = (0..5)
        .map(|index| format!("result_{index}"))
        .collect::<Vec<_>>();
    let returns = names
        .iter()
        .map(|name| (name.as_str(), "Native", "public"))
        .collect::<Vec<_>>();
    refused(
        validate_return_views_specs(&[view], returns),
        "packed byte return range does not select byte leaves",
    );
}

#[test]
fn packed_return_validation_rejects_zero_length_ranges() {
    let mut view = return_view();
    view.packed_bytes_fields[0].byte_length = 0;
    let names = (0..5)
        .map(|index| format!("result_{index}"))
        .collect::<Vec<_>>();
    let returns = names
        .iter()
        .map(|name| (name.as_str(), "Native", "public"))
        .collect::<Vec<_>>();
    refused(
        validate_return_views_specs(&[view], returns),
        "packed byte return range is outside its schema",
    );
}

#[test]
fn packed_return_validation_rejects_out_of_schema_ranges_before_width_allocation() {
    let mut view = return_view();
    view.packed_bytes_fields[0].leaf_offset = usize::MAX;
    let names = (0..5)
        .map(|index| format!("result_{index}"))
        .collect::<Vec<_>>();
    let returns = names
        .iter()
        .map(|name| (name.as_str(), "Native", "public"))
        .collect::<Vec<_>>();
    refused(
        validate_return_views_specs(&[view], returns),
        "packed byte return range is outside its schema",
    );

    let mut view = return_view();
    view.packed_bytes_fields[0].byte_length = usize::MAX;
    let names = (0..5)
        .map(|index| format!("result_{index}"))
        .collect::<Vec<_>>();
    let returns = names
        .iter()
        .map(|name| (name.as_str(), "Native", "public"))
        .collect::<Vec<_>>();
    refused(
        validate_return_views_specs(&[view], returns),
        "packed byte return range is outside its schema",
    );
}

#[test]
fn packed_return_validation_rejects_adjacent_native_vector_leaves() {
    let mut view = return_view();
    view.schema["layout"]["fields"][1]["layout"]["fields"][0]["layout"] = json!({
        "kind":"vector",
        "length":32,
        "element":{"kind":"scalar", "leaf":{"kind":"native"}}
    });
    view.schema["counts"]["layoutNodes"] = json!(7);
    // The fingerprint describes the new layout. Only the declaration of the first field differs.
    let key = "R35:Noctium.Midnight.ZswapCoinPublicKey1;f5:bytes";
    let fingerprint = view.schema["typeFingerprint"].as_str().unwrap();
    let fingerprint = fingerprint.replace(&format!("{key}b32;"), &format!("{key}v32;sN"));
    view.schema["typeFingerprint"] = json!(fingerprint);
    let names = (0..5)
        .map(|index| format!("result_{index}"))
        .collect::<Vec<_>>();
    let returns = names
        .iter()
        .map(|name| (name.as_str(), "Native", "public"))
        .collect::<Vec<_>>();
    refused(
        validate_return_views_specs(&[view], returns),
        "packed byte return range does not select byte leaves",
    );
}

#[test]
fn optional_opaque_return_views_preserve_raw_typed_payloads_and_compress_binding() {
    for (ty, encoding, payload, expected_json, value) in [
        (
            "OpaqueBytes",
            "O",
            json!({"kind":"opaqueBytes", "values":[0, 255, 1]}),
            json!({"kind":"opaqueBytes", "values":[0, 255, 1]}),
            Value::OpaqueBytes(vec![0, 255, 1]),
        ),
        (
            "OpaqueString",
            "S",
            json!({"kind":"opaqueString", "value":"A\0B"}),
            json!({"kind":"opaqueString", "value":"A\0B"}),
            Value::OpaqueString("A\0B".into()),
        ),
    ] {
        let view = optional_opaque_view(ty, encoding);
        let schema = Schema::from_json(&serde_json::to_vec(&view.schema).unwrap()).unwrap();
        assert_eq!(schema.leaf_types().unwrap(), ["Bool", ty]);
        let source_value = schema
            .from_leaf_json(&[json!(false), payload.clone()])
            .unwrap();
        assert_eq!(
            schema.flatten_leaves_json(&source_value).unwrap(),
            [json!(false), payload.clone()]
        );
        schema.validate_value_json(&source_value).unwrap();
        let logical_value: Json = serde_json::from_slice(&source_value).unwrap();
        let mut registry = crate::witness::Registry::default();
        registry
            .register_json("Aggregate:t0", &serde_json::to_vec(&view.schema).unwrap())
            .unwrap();
        registry.validate("Aggregate:t0", &logical_value).unwrap();
        assert_eq!(
            registry
                .flatten_leaves("Aggregate:t0", &logical_value)
                .unwrap(),
            [json!(false), payload.clone()]
        );
        assert_eq!(
            registry
                .from_source_leaves("Aggregate:t0", &[json!(false), payload.clone()])
                .unwrap(),
            logical_value
        );
        validate_return_views_specs(
            std::slice::from_ref(&view),
            [
                ("result_is_some", "Native", "public"),
                ("result_value", ty, "public"),
            ],
        )
        .unwrap();

        for tag in ["0", "1"] {
            let values = vec![
                (
                    "result_is_some".into(),
                    Value::Native(canonical_field(tag).unwrap()),
                ),
                ("result_value".into(), value.clone()),
            ];
            let reconstructed =
                reconstruct_return_views(std::slice::from_ref(&view), &values).unwrap();
            assert_eq!(
                reconstructed[0].1,
                json!({"kind":"tuple", "items":[
                    {"kind":"bool", "value":tag == "1"}, expected_json.clone()
                ]})
            );

            let call_output = aligned_call_returns(&values).unwrap();
            let compressed = match &value {
                Value::OpaqueBytes(_) | Value::BinaryKey(_) => {
                    aligned_opaque_bytes(&value).unwrap()
                }
                Value::OpaqueString(_) => aligned_opaque_string(&value).unwrap(),
                _ => unreachable!(),
            };
            let mut actual_fields = Vec::new();
            call_output.value_only_field_repr(&mut actual_fields);
            let mut expected_fields = Vec::new();
            compressed.value_only_field_repr(&mut expected_fields);
            assert_eq!(&actual_fields[1..], expected_fields);
            assert_eq!(actual_fields.len(), 2);
        }

        refused(
            schema.from_native_leaves_json(&[json!("0"), json!("0")]),
            "opaque aggregate values require typed leaf transport",
        );
        refused(
            schema.encode_json_value(
                br#"{"kind":"tuple","items":[
                        {"kind":"bool","value":false},{"kind":"opaqueBytes","values":[1]}
                    ]}"#,
            ),
            "opaque aggregate values require typed leaf transport",
        );
        refused(
            schema.decode_wire(&[]),
            "opaque aggregate values require typed leaf transport",
        );
    }
}

#[test]
fn optional_opaque_return_views_reject_wrong_schema_carriers_and_payloads() {
    let view = optional_opaque_view("OpaqueBytes", "O");
    let mut invalid_schema = optional_opaque_schema("OpaqueBytes", "O");
    invalid_schema["layout"]["items"][1]["type"] = json!("OpaqueSecret");
    refused(
        Schema::from_json(&serde_json::to_vec(&invalid_schema).unwrap()),
        "unsupported scalar type",
    );

    refused(
        validate_return_views_specs(
            std::slice::from_ref(&view),
            [
                ("result_is_some", "Native", "public"),
                ("result_value", "OpaqueString", "public"),
            ],
        ),
        "composite return field type differs from its qualified schema",
    );

    let values = vec![
        (
            "result_is_some".into(),
            Value::Native(canonical_field("0").unwrap()),
        ),
        ("result_value".into(), Value::OpaqueString("wrong".into())),
    ];
    refused(
        reconstruct_return_views(&[view], &values),
        "opaque return type differs from its qualified schema",
    );

    let schema = Schema::from_json(
        &serde_json::to_vec(&optional_opaque_schema("OpaqueBytes", "O")).unwrap(),
    )
    .unwrap();
    let trailing_zero = json!({"kind":"tuple", "items":[
        {"kind":"bool", "value":false},
        {"kind":"opaqueBytes", "values":[7, 0]}
    ]});
    let trailing_zero = serde_json::to_vec(&trailing_zero).unwrap();
    schema.validate_value_json(&trailing_zero).unwrap();
    assert_eq!(
        schema.flatten_leaves_json(&trailing_zero).unwrap(),
        [json!(false), json!({"kind":"opaqueBytes", "values":[7, 0]})]
    );
    let malformed = json!({"kind":"tuple", "items":[
        {"kind":"bool", "value":false},
        {"kind":"opaqueBytes", "values":[7, 256]}
    ]});
    refused(
        schema.validate_value_json(&serde_json::to_vec(&malformed).unwrap()),
        "expected canonical opaque byte integer",
    );
}
