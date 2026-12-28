use super::super::plan::Plan;
use super::super::session::Session;
use super::super::test_support::{host_plan, run_host_plan, source_context};
use crate::refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;

#[test]
fn hash_to_curve_control_session_preserves_order_and_checks_arity() {
    use transient_crypto::curve::{EmbeddedFr, EmbeddedGroupAffine, Fr};
    use transient_crypto::hash::hash_to_curve;

    fn native(value: u64) -> Json {
        json!({"tag":"constant","value":value.to_string()})
    }

    fn hash(operation: &str, arguments: Vec<Json>) -> Json {
        run_host_plan(host_plan(
            "JubjubPoint",
            json!({"tag":"curve","operation":operation,"arguments":arguments}),
        ))
    }

    let empty = hash("hashToCurve:0", vec![]);
    assert_eq!(empty["status"], "completed");
    assert_eq!(
        empty["result"],
        crate::Value::JubjubPoint(hash_to_curve(&[] as &[Fr])).public_json()
    );

    let one = hash("hashToCurve:1", vec![native(3)]);
    assert_eq!(one["status"], "completed");
    assert_eq!(
        one["result"],
        crate::Value::JubjubPoint(hash_to_curve(&[Fr::from(3u64)][..])).public_json()
    );

    let left = 3u64;
    let right = 5u64;
    let fields = vec![native(left), native(right)];
    let multiple = hash("hashToCurve:2", fields.clone());
    assert_eq!(multiple["status"], "completed");
    let point = hash_to_curve(&[Fr::from(left), Fr::from(right)][..]);
    assert_eq!(
        multiple["result"],
        crate::Value::JubjubPoint(point).public_json()
    );

    let composed = run_host_plan(host_plan(
        "JubjubPoint",
        json!({
            "tag":"curve",
            "operation":"jubjubAdd",
            "arguments":[
                {"tag":"curve","operation":"hashToCurve:2","arguments":fields},
                {"tag":"curve","operation":"jubjubMulGenerator","arguments":[
                    {"tag":"curve","operation":"jubjubScalarFromNative","arguments":[native(right)]}
                ]}
            ]
        }),
    ));
    let expected = point + EmbeddedGroupAffine::generator() * EmbeddedFr::from(right);
    assert_eq!(composed["status"], "completed");
    assert_eq!(
        composed["result"],
        crate::Value::JubjubPoint(expected).public_json()
    );

    for (operation, arguments, reason) in [
        (
            "hashToCurve:01",
            vec![native(3)],
            "noncanonical control hashToCurve arity",
        ),
        (
            "hashToCurve:1025",
            vec![],
            "control hashToCurve field limit",
        ),
        (
            "hashToCurve:2",
            vec![native(3)],
            "control curve argument count",
        ),
        (
            "hashToCurve:1",
            vec![json!({"tag":"bool","value":true})],
            "control curve argument type",
        ),
    ] {
        let plan = host_plan(
            "JubjubPoint",
            json!({"tag":"curve","operation":operation,"arguments":arguments}),
        );
        crate::refusal::refused_in(operation, Plan::parse(&plan, None), reason);
    }
}

#[test]
fn schnorr_challenge_reserves_exactly_two_affine_points() {
    let challenge = |count| super::bytes_operation("jubjubSchnorrChallenge", count);
    crate::refusal::refused(challenge(1), "invalid Jubjub Schnorr challenge arity");
    assert!(challenge(2).is_ok());
    let bound = crate::expression::evaluate::MAX_SCHNORR_MESSAGE_FIELDS;
    refused(
        challenge(bound + 3),
        "invalid Jubjub Schnorr challenge arity",
    );
    let (_, _, crate::Expr::TransientHash { mut values }) = challenge(bound + 2).unwrap() else {
        panic!("expected a single transient hash");
    };
    assert_eq!(values.len(), bound + 4);
    assert!(crate::expression::evaluate::valid_transient_hash_size(
        &values
    ));
    values.swap(1, 3);
    assert!(!crate::expression::evaluate::valid_transient_hash_size(
        &values
    ));
    values.swap(1, 3);
    values.push(values[4].clone());
    assert!(!crate::expression::evaluate::valid_transient_hash_size(
        &values
    ));
}

#[test]
fn transient_hash_native_vectors_preserve_native_order_and_bounds() {
    use transient_crypto::curve::Fr;
    use transient_crypto::hash::transient_hash;

    fn native(value: usize) -> Json {
        json!({"tag":"constant","value":value.to_string()})
    }
    fn run(value: Json, max_steps: usize) -> Json {
        let mut plan = host_plan("Native", value);
        plan["limits"]["maxSteps"] = json!(max_steps);
        run_host_plan(plan)
    }

    for count in [0usize, 1, 3, 1024] {
        let fields = (0..count)
            .map(|value| Fr::from(value as u64))
            .collect::<Vec<_>>();
        let expected = json!(crate::field_decimal(transient_hash(&fields)));
        let values = (0..count).map(native).collect::<Vec<_>>();
        let direct = run(json!({"tag":"transientHash","values":values}), 4096);
        let typed = run(
            json!({
                "tag":"curve",
                "operation":format!("transientHashNativeVector:{count}"),
                "arguments":(0..count).map(native).collect::<Vec<_>>()
            }),
            4096,
        );
        assert_eq!(direct["status"], "completed");
        assert_eq!(direct["result"], expected);
        assert_eq!(typed["status"], "completed");
        assert_eq!(typed["result"], expected);
        let bytes_operation = run(
            json!({
                "tag":"bytes",
                "operation":"transientHashNativeVector",
                "arguments":(0..count).map(native).collect::<Vec<_>>()
            }),
            4096,
        );
        assert_eq!(bytes_operation["status"], "completed");
        assert_eq!(bytes_operation["result"], expected);
        if count == 0 {
            assert_eq!(direct["result"], "0");
        }
    }

    let direct = run(
        json!({
            "tag":"transientHash",
            "values":[native(3),native(5),native(8)]
        }),
        256,
    );
    let typed = run(
        json!({
            "tag":"curve",
            "operation":"transientHashNativeVector:3",
            "arguments":[native(3),native(5),native(8)]
        }),
        256,
    );
    let legacy = run(
        json!({
            "tag":"poseidon2",
            "domain":"3",
            "left":native(5),
            "right":native(8)
        }),
        256,
    );
    assert_eq!(direct["result"], legacy["result"]);
    assert_eq!(typed["result"], legacy["result"]);

    for value in [
        json!({"tag":"bool","value":true}),
        json!({"tag":"uint","maximum":"1","value":"1"}),
        json!({
            "tag":"curve",
            "operation":"jubjubScalarFromNative",
            "arguments":[native(1)]
        }),
    ] {
        refused(
            Plan::parse(
                &host_plan(
                    "Native",
                    json!({"tag":"transientHash","values":[value.clone()]}),
                ),
                None,
            ),
            "control transientHashNativeVector argument type",
        );
        refused(
            Plan::parse(
                &host_plan(
                    "Native",
                    json!({
                        "tag":"curve",
                        "operation":"transientHashNativeVector:1",
                        "arguments":[value]
                    }),
                ),
                None,
            ),
            "control curve argument type",
        );
    }

    let oversized_values = (0..=crate::MAX_TRANSIENT_HASH_FIELDS)
        .map(native)
        .collect::<Vec<_>>();
    refused(
        Plan::parse(
            &host_plan(
                "Native",
                json!({"tag":"transientHash","values":oversized_values}),
            ),
            None,
        ),
        "control transientHashNativeVector field limit",
    );
    refused(
        super::curve_operation(&format!(
            "transientHashNativeVector:{}",
            crate::MAX_TRANSIENT_HASH_FIELDS + 1
        )),
        "control transientHashNativeVector field limit",
    );
    refused(
        super::curve_operation("transientHashNativeVector:01"),
        "noncanonical control transientHashNativeVector arity",
    );
}

#[test]
fn typed_foreign_values_preserve_type_through_inputs_equality_and_select() {
    use crate::foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue};

    let foreign_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Base);
    let zero = ForeignValue::from_bytes(foreign_type, &[0; 32]).unwrap();
    let one = ForeignValue::from_bytes(
        foreign_type,
        &[
            1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
            0, 0, 0,
        ],
    )
    .unwrap();
    let encoded = |value: &ForeignValue| {
        value
            .encode()
            .unwrap()
            .iter()
            .map(|field| crate::field_decimal(*field))
            .collect::<Vec<_>>()
    };
    let literal = |value: &ForeignValue| {
        json!({
            "tag":"foreignConstant",
            "type":foreign_type.source_name(),
            "encoding":encoded(value)
        })
    };
    let zero_literal = literal(&zero);
    let one_literal = literal(&one);
    let expression = json!({
        "tag":"select",
        "condition":{
            "tag":"eq",
            "left":{"tag":"reference","name":"candidate"},
            "right":zero_literal
        },
        "yes":one_literal,
        "no":literal(&zero)
    });
    let mut plan = host_plan(foreign_type.source_name(), expression);
    plan["inputs"] = json!([{
        "name":"candidate",
        "type":foreign_type.source_name(),
        "visibility":"public"
    }]);
    plan["functions"][0]["parameters"] = json!([{
        "name":"candidate",
        "type":foreign_type.source_name()
    }]);

    let parsed = Plan::parse(&plan, None).unwrap();
    let context = source_context(&parsed, &"d".repeat(64));
    let inputs = BTreeMap::from([(
        "candidate".to_owned(),
        crate::Value::Foreign(zero).public_json(),
    )]);
    let mut session = Session::from_json(plan, inputs, context).unwrap();
    let completed = session.advance().unwrap();
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        crate::Value::Foreign(one.clone()).public_json()
    );

    let projected = run_host_plan(host_plan(
        "Native",
        json!({"tag":"foreignEncodedField","value":literal(&one),"index":0}),
    ));
    let expected_native = crate::Value::Native(one.encode().unwrap()[0]).public_json();
    assert_eq!(projected["status"], "completed");
    assert_eq!(projected["result"], expected_native);

    for (malformed, reason) in [
        (
            json!({"tag":"foreignConstant","type":"Native","encoding":["0"]}),
            "foreign constant requires a foreign source type",
        ),
        (
            json!({"tag":"foreignConstant","type":foreign_type.source_name(),"encoding":["0"]}),
            "wrong native field count for foreign constant",
        ),
        (
            json!({"tag":"foreignConstant","type":foreign_type.source_name(),"encoding":["00","0"]}),
            "Native input must be a canonical decimal string",
        ),
    ] {
        crate::refusal::refused(
            Plan::parse(&host_plan(foreign_type.source_name(), malformed), None),
            reason,
        );
    }
}

#[test]
fn foreign_curve_and_byte_operations_execute_through_control_session() {
    use crate::foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue};

    let base_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Base);
    let point_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point);
    let other_family = ForeignType::new(ForeignFamily::Secp256r1, ForeignRole::Base);
    let base = |value: u8| ForeignValue::from_bytes_reducing(base_type, &[value]).unwrap();
    let literal = |value: &ForeignValue| {
        json!({
            "tag":"foreignConstant",
            "type":value.foreign_type().source_name(),
            "encoding":value.encode().unwrap().iter().map(|field| crate::field_decimal(*field)).collect::<Vec<_>>()
        })
    };
    let three = base(3);
    let five = base(5);
    let eight = base(8);

    // The direct expression tags carry their own types. The nested byte
    // decoder accepts a short little-endian input and the outer encoder
    // returns the typed canonical result.
    let direct = json!({
        "tag":"foreignToBytes",
        "value":{
            "tag":"foreignBinary",
            "operation":"add",
            "left":literal(&three),
            "right":{
                "tag":"foreignFromBytes",
                "type":base_type.source_name(),
                "length":1,
                "value":{"tag":"bytesLiteral","length":1,"values":[5]}
            }
        }
    });
    let completed = run_host_plan(host_plan("Bytes<32>", direct));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        json!({"kind":"bytes","values":eight.to_bytes().unwrap()})
    );

    // The helper operation-name route must share the same checked SDK
    // evaluator as the direct source expression tags.
    let helper_route = json!({
        "tag":"bytes",
        "operation":format!("foreignToBytes:{}", base_type.source_name()),
        "arguments":[{
            "tag":"curve",
            "operation":format!(
                "foreignBinary:add:{}:{}",
                base_type.source_name(),
                base_type.source_name()
            ),
            "arguments":[literal(&three), literal(&five)]
        }]
    });
    let completed = run_host_plan(host_plan("Bytes<32>", helper_route));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        json!({"kind":"bytes","values":eight.to_bytes().unwrap()})
    );

    let identity = ForeignValue::from_bytes_reducing(point_type, &[0; 33]).unwrap();
    let identity_bytes = json!({
        "tag":"bytes",
        "operation":format!("foreignToBytes:{}", point_type.source_name()),
        "arguments":[literal(&identity)]
    });
    let point_roundtrip = json!({
        "tag":"foreignFromBytes",
        "type":point_type.source_name(),
        "length":33,
        "value":identity_bytes
    });
    let completed = run_host_plan(host_plan(point_type.source_name(), point_roundtrip));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        crate::Value::Foreign(identity).public_json()
    );

    let scalar_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Scalar);
    let one_scalar = ForeignValue::from_bytes_reducing(scalar_type, &[1]).unwrap();
    let generator = ForeignValue::from_bytes(
        point_type,
        &hex::decode("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798").unwrap(),
    )
    .unwrap();
    let generated_point = json!({
        "tag":"curve",
        "operation":format!("foreignUnary:mulGenerator:{}", scalar_type.source_name()),
        "arguments":[literal(&one_scalar)]
    });
    let completed = run_host_plan(host_plan(point_type.source_name(), generated_point));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        crate::Value::Foreign(generator.clone()).public_json()
    );
    let extracted_x = json!({
        "tag":"foreignUnary",
        "operation":"x",
        "value":literal(&generator)
    });
    let completed = run_host_plan(host_plan(base_type.source_name(), extracted_x));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        crate::Value::Foreign(generator.unary(crate::foreign::ForeignUnaryOp::X).unwrap())
            .public_json()
    );

    let empty_decode = json!({
        "tag":"foreignFromBytes",
        "type":base_type.source_name(),
        "length":0,
        "value":{"tag":"bytesLiteral","length":0,"values":[]}
    });
    let completed = run_host_plan(host_plan(base_type.source_name(), empty_decode));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        crate::Value::Foreign(base(0)).public_json()
    );

    let zero_inverse = json!({
        "tag":"foreignUnary",
        "operation":"inv",
        "value":literal(&base(0))
    });
    assert_eq!(
        run_host_plan(host_plan(base_type.source_name(), zero_inverse))["status"],
        "failed"
    );

    let mismatched_curve = json!({
        "tag":"foreignBinary",
        "operation":"add",
        "left":literal(&three),
        "right":literal(&ForeignValue::from_bytes_reducing(other_family, &[5]).unwrap())
    });
    crate::refusal::refused(
        Plan::parse(&host_plan(base_type.source_name(), mismatched_curve), None),
        "foreign curve family mismatch",
    );
    let wrong_point_length = json!({
        "tag":"foreignFromBytes",
        "type":point_type.source_name(),
        "length":32,
        "value":{"tag":"bytesLiteral","length":32,"values":vec![0;32]}
    });
    crate::refusal::refused(
        Plan::parse(
            &host_plan(point_type.source_name(), wrong_point_length),
            None,
        ),
        "foreign point decoding requires exactly 33 bytes",
    );
    crate::refusal::refused(
        super::curve_operation(&format!("foreignUnary:inv:{}", point_type.source_name())),
        "cannot invert a foreign point",
    );
}

#[test]
fn curve25519_field_point_and_byte_operations_execute_through_control_session() {
    use crate::foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue};

    let base_type = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Base);
    let scalar_type = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Scalar);
    let point_type = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Point);
    let base = |value: u8| ForeignValue::from_bytes_reducing(base_type, &[value]).unwrap();
    let scalar = |value: u8| ForeignValue::from_bytes_reducing(scalar_type, &[value]).unwrap();
    let literal = |value: &ForeignValue| {
        json!({
            "tag":"foreignConstant",
            "type":value.foreign_type().source_name(),
            "encoding":value.encode().unwrap().iter().map(|field| crate::field_decimal(*field)).collect::<Vec<_>>()
        })
    };

    let base_sum = json!({
        "tag":"bytes",
        "operation":format!("foreignToBytes:{}", base_type.source_name()),
        "arguments":[{
            "tag":"curve",
            "operation":format!("foreignBinary:add:{}:{}", base_type.source_name(), base_type.source_name()),
            "arguments":[literal(&base(3)), literal(&base(5))]
        }]
    });
    let completed = run_host_plan(host_plan("Bytes<32>", base_sum));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        json!({"kind":"bytes","values":base(8).to_bytes().unwrap()})
    );

    let scalar_product = json!({
        "tag":"bytes",
        "operation":format!("foreignToBytes:{}", scalar_type.source_name()),
        "arguments":[{
            "tag":"curve",
            "operation":format!("foreignBinary:mul:{}:{}", scalar_type.source_name(), scalar_type.source_name()),
            "arguments":[literal(&scalar(2)), literal(&scalar(3))]
        }]
    });
    let completed = run_host_plan(host_plan("Bytes<32>", scalar_product));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        json!({"kind":"bytes","values":scalar(6).to_bytes().unwrap()})
    );

    let identity_coordinates = json!({
        "tag":"curve",
        "operation":format!("foreignBinary:fromCoordinates:{}:{}", base_type.source_name(), base_type.source_name()),
        "arguments":[literal(&base(0)), literal(&base(1))]
    });
    let coordinates = ["x", "y"].map(|coordinate| {
        json!({
            "tag":"bytes",
            "operation":format!("foreignToBytes:{}", base_type.source_name()),
            "arguments":[{
                "tag":"curve",
                "operation":format!("foreignUnary:{}:{}", coordinate, point_type.source_name()),
                "arguments":[identity_coordinates.clone()]
            }]
        })
    });
    let identity_coordinate_bytes = json!({
        "tag":"bytes",
        "operation":"concatBytes:32:32",
        "arguments":coordinates
    });
    let mut identity_coordinates_bytes = base(0).to_bytes().unwrap();
    identity_coordinates_bytes.extend(base(1).to_bytes().unwrap());
    let completed = run_host_plan(host_plan("Bytes<64>", identity_coordinate_bytes));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        json!({"kind":"bytes","values":identity_coordinates_bytes})
    );

    let identity_roundtrip = json!({
        "tag":"bytes",
        "operation":format!("fromBytes:{}:32", point_type.source_name()),
        "arguments":[{
            "tag":"bytes",
            "operation":format!("foreignToBytes:{}", point_type.source_name()),
            "arguments":[identity_coordinates]
        }]
    });
    let completed = run_host_plan(host_plan(point_type.source_name(), identity_roundtrip));
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        crate::Value::Foreign(ForeignValue::zero(point_type).unwrap()).public_json()
    );

    let generator_mul = json!({
        "tag":"bytes",
        "operation":format!("foreignToBytes:{}", point_type.source_name()),
        "arguments":[{
            "tag":"curve",
            "operation":format!("foreignUnary:mulGenerator:{}", scalar_type.source_name()),
            "arguments":[literal(&scalar(1))]
        }]
    });
    let completed = run_host_plan(host_plan("Bytes<32>", generator_mul));
    let mut generator_bytes = [0x66; 32];
    generator_bytes[0] = 0x58;
    assert_eq!(completed["status"], "completed");
    assert_eq!(
        completed["result"],
        json!({"kind":"bytes","values":generator_bytes})
    );

    let invalid_subgroup_bytes = {
        let mut bytes = vec![0xff; 32];
        bytes[0] = 0xec;
        bytes[31] = 0x7f;
        bytes
    };
    let invalid_subgroup = json!({
        "tag":"bytes",
        "operation":format!("fromBytes:{}:32", point_type.source_name()),
        "arguments":[{"tag":"bytesLiteral","length":32,"values":invalid_subgroup_bytes}]
    });
    assert_eq!(
        run_host_plan(host_plan(point_type.source_name(), invalid_subgroup))["status"],
        "failed"
    );

    let wrong_point_length = host_plan(
        point_type.source_name(),
        json!({
            "tag":"foreignFromBytes",
            "type":point_type.source_name(),
            "length":31,
            "value":{"tag":"bytesLiteral","length":31,"values":vec![0;31]}
        }),
    );
    crate::refusal::refused(
        Plan::parse(&wrong_point_length, None),
        "foreign point decoding requires exactly 32 bytes",
    );

    let wrong_helper_point_length = host_plan(
        point_type.source_name(),
        json!({
            "tag":"bytes",
            "operation":format!("fromBytes:{}:31", point_type.source_name()),
            "arguments":[{"tag":"bytesLiteral","length":31,"values":vec![0;31]}]
        }),
    );
    crate::refusal::refused(
        Plan::parse(&wrong_helper_point_length, None),
        "fromBytes requires 32 bytes for Curve25519Point",
    );
}
