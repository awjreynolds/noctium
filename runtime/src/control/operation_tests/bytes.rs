use super::super::plan::Plan;
use super::super::test_support::{host_plan, run_host_plan};
use crate::ScalarType;
use crate::refusal::refused;
use serde_json::{Value as Json, json};

#[test]
fn generic_fixed_bytes_execute_operations_and_reject_bad_bounds() {
    let source = json!({"tag":"bytesLiteral","length":4,"values":[1,2,3,4]});
    let reverse = json!({
        "tag":"bytes",
        "operation":"reverseBytes:4",
        "arguments":[source]
    });
    let slice = json!({
        "tag":"bytes",
        "operation":"sliceBytes:4:1:3",
        "arguments":[reverse]
    });
    let joined = json!({
        "tag":"bytes",
        "operation":"concatBytes:2:0",
        "arguments":[slice,{"tag":"bytesLiteral","length":0,"values":[]}]
    });
    let nonempty_plan = host_plan("Bytes<2>", joined);
    let completed = run_host_plan(nonempty_plan.clone());
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], json!({"kind":"bytes","values":[3,2]}));

    let mut out_of_bounds = nonempty_plan;
    out_of_bounds["functions"][0]["body"][0]["value"]["arguments"][0]["operation"] =
        json!("sliceBytes:4:1:5");
    refused(Plan::parse(&out_of_bounds, None), "sliceBytes bounds");

    let empty = json!({
        "tag":"bytes",
        "operation":"sliceBytes:4:2:2",
        "arguments":[{"tag":"bytesLiteral","length":4,"values":[9,8,7,6]}]
    });
    let completed = run_host_plan(host_plan("Bytes<0>", empty));
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], json!({"kind":"bytes","values":[]}));

    let (parameters, _, projection) = super::bytes_operation("__byteAt:1025:1024", 1).unwrap();
    assert_eq!(parameters, vec![ScalarType::Bytes(1025)]);
    assert!(matches!(
        projection,
        crate::Expr::ByteAt { index: 1024, .. }
    ));
    assert!(super::bytes_operation("__byteAt:1055:1024", 1).is_ok());
    refused(
        super::bytes_operation("__byteAt:4097:4097", 1),
        "control byte index",
    );
    assert!(super::bytes_operation("__byteAt:16777216:16777215", 1).is_ok());
    refused(
        super::bytes_operation("__byteAt:16777217:0", 1),
        "control byte index",
    );
    assert!(super::bytes_operation("sliceBytes:4097:4097:4097", 1).is_ok());
    assert!(super::bytes_operation("reverseBytes:4097", 1).is_ok());
    assert!(super::bytes_operation("concatBytes:1055:3042", 2).is_ok());
    refused(
        super::bytes_operation("sha256:1025", 1),
        "control byte length exceeds the source limit",
    );
}

#[test]
fn generic_scalar_from_bytes_reduces_directly_and_checks_control_routes() {
    const JUBJUB_ORDER: &str =
        "6554484396890773809930967563523245729705921265872317281365359162392183254199";
    let native_modulus = num_bigint::BigUint::parse_bytes(crate::MODULUS.as_bytes(), 10).unwrap();
    let jubjub_order = num_bigint::BigUint::parse_bytes(JUBJUB_ORDER.as_bytes(), 10).unwrap();
    let raw_value = &native_modulus + &jubjub_order;
    let mut raw_bytes = raw_value.to_bytes_le();
    raw_bytes.resize(64, 0);
    let literal =
        |values: Vec<u8>| json!({"tag":"bytesLiteral","length":values.len(),"values":values});
    let direct = |ty: &str, length: usize, value: Json| json!({"tag":"fromBytes","type":ty,"length":length,"value":value});

    let native = run_host_plan(host_plan(
        "Native",
        direct("Native", raw_bytes.len(), literal(raw_bytes.clone())),
    ));
    assert_eq!(native["status"], "completed");
    assert_eq!(native["result"], json!(jubjub_order.to_str_radix(10)));

    let jubjub = run_host_plan(host_plan(
        "JubjubScalar",
        direct("JubjubScalar", raw_bytes.len(), literal(raw_bytes.clone())),
    ));
    assert_eq!(jubjub["status"], "completed");
    assert_eq!(
        jubjub["result"],
        json!({"kind":"jubjubScalar","value":(&native_modulus % &jubjub_order).to_str_radix(10)})
    );

    let helper_route = json!({
        "tag":"bytes",
        "operation":"reduceBytes:JubjubScalar:64",
        "arguments":[literal(raw_bytes)]
    });
    let helper = run_host_plan(host_plan("JubjubScalar", helper_route));
    assert_eq!(helper["status"], "completed");
    assert_eq!(helper["result"], jubjub["result"]);

    for enabled in [true, false] {
        let mut plan = host_plan("Native", direct("Native", 0, literal(Vec::new())));
        plan["functions"][0]["body"] = json!([
            {"tag":"assert","condition":{"tag":"bool","value":enabled}},
            {"tag":"return","value":direct("Native", 0, literal(Vec::new()))}
        ]);
        let result = run_host_plan(plan);
        assert_eq!(
            result["status"],
            if enabled { "completed" } else { "failed" }
        );
        if enabled {
            assert_eq!(result["result"], json!("0"));
        }
    }
    let empty_scalar = run_host_plan(host_plan(
        "JubjubScalar",
        direct("JubjubScalar", 0, literal(Vec::new())),
    ));
    assert_eq!(empty_scalar["status"], "completed");
    assert_eq!(
        empty_scalar["result"],
        json!({"kind":"jubjubScalar","value":"0"})
    );

    for (malformed, reason) in [
        (
            direct("JubjubPoint", 0, literal(Vec::new())),
            "reduceBytes requires a prime field type",
        ),
        (
            direct("Native", 1, literal(Vec::new())),
            "fromBytes operand length mismatch",
        ),
    ] {
        crate::refusal::refused(Plan::parse(&host_plan("Native", malformed), None), reason);
    }
    crate::refusal::refused(
        super::bytes_operation("reduceBytes:Native:1025", 1),
        "control byte length exceeds the source limit",
    );
}

#[test]
fn from_bytes_refuses_every_encoding_but_the_canonical_one() {
    use num_bigint::BigUint;
    let decimal = |value: &str| value.parse::<BigUint>().unwrap();
    let hexadecimal = |value: &str| BigUint::parse_bytes(value.as_bytes(), 16).unwrap();
    let two = BigUint::from(2u8);
    let mut orders = vec![
        ("Native", decimal(crate::MODULUS)),
        (
            "JubjubScalar",
            decimal("6554484396890773809930967563523245729705921265872317281365359162392183254199"),
        ),
    ];
    orders.extend([
        ("Curve25519Base", two.pow(255) - 19u8),
        (
            "Curve25519Scalar",
            two.pow(252) + decimal("27742317777372353535851937790883648493"),
        ),
        (
            "Secp256k1Scalar",
            hexadecimal("fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141"),
        ),
        (
            "Secp256r1Base",
            hexadecimal("ffffffff00000001000000000000000000000000ffffffffffffffffffffffff"),
        ),
    ]);
    let run = |ty: &str, operation: String, length: usize, value: &BigUint| {
        let mut bytes = value.to_bytes_le();
        bytes.resize(length, 0);
        run_host_plan(host_plan(
            ty,
            json!({"tag":"bytes", "operation":operation, "arguments":[
                {"tag":"bytesLiteral", "length":length, "values":bytes}]}),
        ))
    };
    for (ty, order) in orders {
        for operation in [format!("fromBytes:{ty}:32"), format!("fromBytes:{ty}:33")] {
            let length = if operation.ends_with("33") { 33 } else { 32 };
            let accepted = run(ty, operation.clone(), length, &(&order - 1u8));
            assert_eq!(accepted["status"], "completed", "{operation}");
            for refused in [order.clone(), &order + 7u8, two.pow(256) - 1u8] {
                let result = run(ty, operation.clone(), length, &refused);
                assert_eq!(result["status"], "failed", "{operation} {refused}");
            }
        }
        let tail = run(ty, format!("fromBytes:{ty}:33"), 33, &two.pow(256));
        assert_eq!(tail["status"], "failed", "{ty}");
        let reduced = run(ty, format!("reduceBytes:{ty}:32"), 32, &(&order + 7u8));
        let seven = run(ty, format!("fromBytes:{ty}:1"), 1, &BigUint::from(7u8));
        assert_eq!(reduced["status"], "completed", "{ty}");
        assert_eq!(reduced["result"], seven["result"], "{ty}");
    }
    let limit = |value: u32| {
        let ty = "UIntRange<1000>";
        run(ty, format!("fromBytes:{ty}:2"), 2, &value.into())["status"].clone()
    };
    assert_eq!(limit(999), "completed");
    assert_eq!(limit(1000), "failed");
    for (refused, reason) in [
        ("fromBytes:Native:0", "fromBytes requires at least one byte"),
        (
            "fromBytes:Bool:1",
            "reduceBytes requires a prime field type",
        ),
        (
            "fromBytes:JubjubPoint:31",
            "fromBytes requires 32 bytes for JubjubPoint",
        ),
        (
            "reduceBytes:JubjubPoint:32",
            "reduceBytes requires a prime field type",
        ),
        (
            "reduceBytes:UIntRange<1000>:2",
            "reduceBytes requires a prime field type",
        ),
    ] {
        crate::refusal::refused_in(refused, super::bytes_operation(refused, 1), reason);
    }
}

#[test]
fn generic_bytes_hashes_match_sha256_sha512_and_keccak256_vectors() {
    fn run_hash(operation: &str, input_length: usize, values: Vec<u8>, result_type: &str) -> Json {
        let plan = host_plan(
            result_type,
            json!({
                    "tag":"bytes",
                    "operation":operation,
                    "arguments":[{"tag":"bytesLiteral","length":input_length,"values":values}]
            }),
        );
        run_host_plan(plan)
    }

    let abc = b"abc".to_vec();
    let sha256_abc = run_hash("sha256:3", 3, abc.clone(), "Bytes<32>");
    assert_eq!(sha256_abc["status"], "completed");
    assert_eq!(
        sha256_abc["result"]["values"],
        json!(
            hex::decode("ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad")
                .unwrap()
        )
    );

    let sha512_abc = run_hash("sha512:3", 3, abc.clone(), "Bytes<64>");
    assert_eq!(sha512_abc["status"], "completed");
    assert_eq!(
        sha512_abc["result"]["values"],
        json!(hex::decode(
            "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"
        ).unwrap())
    );

    let keccak_abc = run_hash("keccak256:3", 3, abc, "Bytes<32>");
    assert_eq!(keccak_abc["status"], "completed");
    assert_eq!(
        keccak_abc["result"]["values"],
        json!(
            hex::decode("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
                .unwrap()
        )
    );

    let sha512_empty = run_hash("sha512:0", 0, Vec::new(), "Bytes<64>");
    assert_eq!(sha512_empty["status"], "completed");
    assert_eq!(
        sha512_empty["result"]["values"],
        json!(hex::decode(
            "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"
        ).unwrap())
    );

    let keccak_empty = run_hash("keccak256:0", 0, Vec::new(), "Bytes<32>");
    assert_eq!(keccak_empty["status"], "completed");
    assert_eq!(
        keccak_empty["result"]["values"],
        json!(
            hex::decode("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
                .unwrap()
        )
    );

    crate::refusal::refused(
        super::bytes_operation("sha256:03", 1),
        "noncanonical control index",
    );
    crate::refusal::refused(
        super::bytes_operation("sha512:3", 0),
        "sha512 argument count",
    );
    crate::refusal::refused(
        super::bytes_operation("sha512:1025", 1),
        "control byte length exceeds the source limit",
    );
    crate::refusal::refused(
        super::bytes_operation("keccak256:03", 1),
        "noncanonical control index",
    );
    crate::refusal::refused(
        super::bytes_operation("keccak256:0", 2),
        "keccak256 argument count",
    );
}
