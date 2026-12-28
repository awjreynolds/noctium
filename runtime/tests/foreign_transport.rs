#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use num_bigint::BigUint;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

fn value(ty: &str, bytes: Vec<u8>) -> Json {
    json!({"kind":"foreign","type":ty,"bytes":bytes})
}

fn field_boundary(ty: &str, property: &str) -> Vec<u8> {
    let fixture: Json =
        serde_json::from_str(include_str!("fixtures/foreign-codec/321/encoding.json")).unwrap();
    let row = fixture["fields"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["type"] == ty && row["value"] != "0" && row["value"] != "1")
        .unwrap();
    let mut bytes = BigUint::parse_bytes(row[property].as_str().unwrap().as_bytes(), 10)
        .unwrap()
        .to_bytes_le();
    bytes.resize(32, 0);
    bytes
}

fn inputs_and_results(choose: bool) -> (BTreeMap<String, Json>, BTreeMap<String, Json>) {
    let mut inputs = BTreeMap::from([("choose".into(), json!(choose))]);
    let mut returns = BTreeMap::new();
    for (suffix, source_type, native_type, generator) in [
        (
            "K",
            "Secp256k1",
            "Secp256k1",
            "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
        ),
        (
            "R",
            "Secp256r1",
            "Secp256r1",
            "036b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296",
        ),
    ] {
        for role in ["Base", "Scalar", "Point"] {
            let source_type = format!("{source_type}{role}");
            let actual = if role == "Point" {
                hex::decode(generator).unwrap()
            } else {
                field_boundary(&format!("{role}<{native_type}>"), "value")
            };
            let mut fallback = vec![0; if role == "Point" { 33 } else { 32 }];
            if role == "Base" {
                fallback[0] = 1;
            }
            let expected = value(&source_type, if choose { actual.clone() } else { fallback });
            inputs.insert(format!("actual{suffix}{role}"), value(&source_type, actual));
            inputs.insert(format!("expected{suffix}{role}"), expected.clone());
            returns.insert(format!("{}{role}", suffix.to_lowercase()), expected);
        }
    }
    (inputs, returns)
}

#[test]
fn typed_foreign_inputs_constants_selection_and_results_match_native() {
    let plan: Plan = serde_json::from_str(include_str!(
        "fixtures/foreign-transport/321/ForeignTransport.inspect.impact.json"
    ))
    .unwrap();
    let circuit = load_circuit(
        include_bytes!("fixtures/foreign-transport/321/ForeignTransport.inspect.zkir").as_slice(),
    )
    .unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    for choose in [true, false] {
        let (inputs, expected) = inputs_and_results(choose);
        let mut execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        check(&execution, &circuit).unwrap();
        assert_eq!(execution.returns_json(), expected);
        assert_eq!(execution.preimage.private_transcript.len(), 19);
        let original = execution.preimage.public_transcript_outputs[0];
        execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
        refused(
            execution.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
        execution.preimage.public_transcript_outputs[0] = original;
        execution.preimage.private_transcript[8] = Fr::from(2u64);
        refused(
            execution.preimage.check(circuit.as_ir()),
            "The encoded value of type Secp256k1Point is not in canonical form",
        );
    }

    // Use direct zero-valued private inputs, including both SEC1 identities.
    // The unselected fallback uses one for Base, so it cannot cover Base zero.
    let (mut inputs, mut expected) = inputs_and_results(true);
    for (suffix, family) in [("K", "Secp256k1"), ("R", "Secp256r1")] {
        for role in ["Base", "Scalar", "Point"] {
            let zero = value(
                &format!("{family}{role}"),
                vec![0; if role == "Point" { 33 } else { 32 }],
            );
            inputs.insert(format!("actual{suffix}{role}"), zero.clone());
            inputs.insert(format!("expected{suffix}{role}"), zero.clone());
            expected.insert(format!("{}{role}", suffix.to_lowercase()), zero);
        }
    }
    let run = |values: &BTreeMap<String, Json>| {
        prepare(
            &plan,
            values,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    let execution = run(&inputs).unwrap();
    check(&execution, &circuit).unwrap();
    assert_eq!(execution.returns_json(), expected);

    for (suffix, family, other, off_curve_x) in [
        ("K", "Secp256k1", "Secp256r1", 0u8),
        ("R", "Secp256r1", "Secp256k1", 1u8),
    ] {
        // Disable the private arm so the equality assertion cannot mask an
        // admission failure for invalid, nonzero inputs.
        let reject = |role: &str, invalid: Json, reason: &str| {
            let (mut changed, _) = inputs_and_results(false);
            changed.insert(format!("actual{suffix}{role}"), invalid.clone());
            refusal::refused_in(
                format_args!("{family}{role} {invalid}"),
                run(&changed),
                &format!("invalid input 'actual{suffix}{role}': {reason}"),
            );
        };
        for (role, wrong) in [("Base", "Scalar"), ("Scalar", "Base")] {
            let ty = format!("{family}{role}");
            reject(
                role,
                value(&ty, field_boundary(&format!("{role}<{family}>"), "modulus")),
                "foreign bytes are not canonical",
            );
            reject(
                role,
                value(&ty, vec![0; 31]),
                "foreign byte length mismatch",
            );
            reject(
                role,
                value(&format!("{family}{wrong}"), vec![0; 32]),
                "invalid foreign value object",
            );
            reject(
                role,
                value(&format!("{other}{role}"), vec![0; 32]),
                "invalid foreign value object",
            );
        }
        let ty = format!("{family}Point");
        reject(
            "Point",
            value(&format!("{other}Point"), vec![0; 33]),
            "invalid foreign value object",
        );
        let mut invalid = vec![0; 33];
        invalid[0] = 4;
        reject(
            "Point",
            value(&ty, invalid),
            &format!("Invalid {ty} encoding"),
        );
        // Both x values are canonical, but x^3 + ax + b is a nonsquare.
        let mut off_curve = vec![0; 33];
        off_curve[0] = 2;
        off_curve[32] = off_curve_x;
        reject(
            "Point",
            value(&ty, off_curve),
            &format!("Invalid {ty} encoding"),
        );
    }
}
