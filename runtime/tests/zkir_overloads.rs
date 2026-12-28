//! Compiled relations for typed ZKIR overloads that no other retained relation contains.

#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan, Value, check, create_state,
    foreign::{ForeignType, ForeignUnaryOp, ForeignValue},
    load_circuit, prepare,
};
use num_bigint::BigUint;
use onchain_runtime::state::ChargedState;
use refusal::refused_in;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha512};
use std::collections::BTreeMap;
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    hash::transient_commit,
    proofs::Zkir,
};

type Inputs = BTreeMap<String, Json>;

fn field(ty: &str, number: &BigUint) -> ForeignValue {
    let mut bytes = number.to_bytes_le();
    bytes.resize(32, 0);
    ForeignValue::from_bytes(ForeignType::parse_source_name(ty).unwrap(), &bytes).unwrap()
}

fn public(value: ForeignValue) -> Json {
    Value::Foreign(value).public_json()
}

fn number(ty: &str, value: u64) -> Json {
    public(field(ty, &value.into()))
}

fn point(family: &str, scalar: u64) -> Json {
    let scalar = field(&format!("{family}Scalar"), &scalar.into());
    public(scalar.unary(ForeignUnaryOp::MulGenerator).unwrap())
}

fn curve25519_moduli() -> (BigUint, BigUint) {
    let base = (BigUint::from(1u8) << 255usize) - BigUint::from(19u8);
    let scalar = (BigUint::from(1u8) << 252usize)
        + BigUint::parse_bytes(b"27742317777372353535851937790883648493", 10).unwrap();
    (base, scalar)
}

fn little_endian(value: u8, length: usize) -> Vec<u8> {
    let mut bytes = vec![value];
    bytes.resize(length, 0);
    bytes
}

fn changed(inputs: &Inputs, name: &str, value: Json) -> Inputs {
    let mut inputs = inputs.clone();
    assert!(inputs.insert(name.into(), value).is_some());
    inputs
}

fn empty_state(plan: &Plan) -> ChargedState<Db> {
    let cells = BTreeMap::from([("marker".into(), json!("0")), ("bases".into(), json!([]))]);
    create_state(plan, &cells).unwrap()
}

fn execute(plan: &Plan, inputs: &Inputs, state: &ChargedState<Db>) -> anyhow::Result<Execution> {
    prepare(
        plan,
        inputs,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

#[test]
fn compiled_conversions_match_known_values_and_reject_changed_witnesses() {
    let plan: Plan = serde_json::from_str(include_str!(
        "fixtures/zkir-overloads/321/ZkirOverloads.convert.impact.json"
    ))
    .unwrap();
    let circuit = load_circuit(
        include_bytes!("fixtures/zkir-overloads/321/ZkirOverloads.convert.zkir").as_slice(),
    )
    .unwrap();
    assert_eq!(circuit.k(), 14);
    let (base_modulus, scalar_modulus) = curve25519_moduli();
    let inverse = BigUint::from(3u8).modpow(&(&scalar_modulus - 2u8), &scalar_modulus);
    let negative = public(field("Curve25519Base", &(&base_modulus - 5u8)));
    let inputs = Inputs::from([
        ("kScalar".into(), number("Secp256k1Scalar", 3)),
        ("rScalar".into(), number("Secp256r1Scalar", 4)),
        ("cBase".into(), number("Curve25519Base", 5)),
        ("cScalar".into(), number("Curve25519Scalar", 3)),
        ("choose".into(), json!(true)),
        ("anchor".into(), json!("7")),
    ]);
    let mut expected = BTreeMap::from([
        (
            "kScalarBytes".into(),
            json!({"kind":"bytes","values":little_endian(3, 32)}),
        ),
        (
            "rScalarBytes".into(),
            json!({"kind":"bytes","values":little_endian(4, 32)}),
        ),
        ("cBaseNegative".into(), negative.clone()),
        (
            "cScalarInverse".into(),
            public(field("Curve25519Scalar", &inverse)),
        ),
        ("cBaseChoice".into(), number("Curve25519Base", 9)),
        (
            "anchorDigest".into(),
            json!({"kind":"bytes","values":Sha512::digest(little_endian(7, 32)).to_vec()}),
        ),
        ("previousBase".into(), number("Curve25519Base", 0)),
    ]);
    let other = changed(&inputs, "choose", json!(false));
    let absent = execute(&plan, &other, &empty_state(&plan)).unwrap();
    check(&absent, &circuit).unwrap();
    assert_eq!(absent.returns_json(), expected);
    assert_eq!(absent.preimage.public_transcript_outputs, [Fr::from(0u64)]);

    let stored = absent.after.state;
    let mut execution = execute(&plan, &inputs, &stored).unwrap();
    expected.insert("cBaseChoice".into(), number("Curve25519Base", 5));
    expected.insert("previousBase".into(), negative);
    check(&execution, &circuit).unwrap();
    assert_eq!(execution.returns_json(), expected);

    let honest = execution.preimage.private_transcript.clone();
    // Two limbs for each foreign field, then the selector and the hashed field.
    assert_eq!(honest.len(), 10);
    for index in [0, 2, 4, 6, 8, 9] {
        execution.preimage.private_transcript[index] = honest[index] - Fr::from(1u64);
        refused_in(
            format_args!("changed witness limb {index}"),
            execution.preimage.check(circuit.as_ir()),
            if index == 4 {
                "Public transcript input mismatch for input 43"
            } else {
                "Communications commitment mismatch"
            },
        );
        execution.preimage.private_transcript.clone_from(&honest);
    }
    let read = execution.preimage.public_transcript_outputs.clone();
    assert_eq!(read.len(), 3);
    execution.preimage.public_transcript_outputs[1] = read[1] - Fr::from(1u64);
    refused_in(
        "changed ledger read",
        execution.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );

    let zero = changed(&inputs, "cScalar", number("Curve25519Scalar", 0));
    refused_in(
        "inverted zero",
        execute(&plan, &zero, &stored),
        "cannot invert zero of type Curve25519Scalar",
    );
}

fn accept_inputs() -> Inputs {
    Inputs::from([
        ("kScalar".into(), number("Secp256k1Scalar", 3)),
        ("kPoint".into(), point("Secp256k1", 3)),
        ("rBase".into(), number("Secp256r1Base", 5)),
        ("rScalar".into(), number("Secp256r1Scalar", 3)),
        ("rPoint".into(), point("Secp256r1", 3)),
        ("cBase".into(), number("Curve25519Base", 5)),
        ("cScalar".into(), number("Curve25519Scalar", 3)),
        ("cPoint".into(), point("Curve25519", 3)),
        ("jScalar".into(), json!({"kind":"jubjubScalar","value":"3"})),
        ("jPoint".into(), jubjub(3)),
    ])
}

fn jubjub(scalar: u64) -> Json {
    let point = EmbeddedGroupAffine::generator() * EmbeddedFr::from(scalar);
    json!({
        "kind":"jubjubPoint",
        "x":noctium_runtime::field_decimal(point.x().unwrap()),
        "y":noctium_runtime::field_decimal(point.y().unwrap()),
    })
}

#[test]
fn compiled_typed_arguments_copy_exact_values_and_reject_other_encodings() {
    let plan: Plan = serde_json::from_str(include_str!(
        "fixtures/zkir-overloads/321/ZkirOverloads.accept.impact.json"
    ))
    .unwrap();
    let circuit = load_circuit(
        include_bytes!("fixtures/zkir-overloads/321/ZkirOverloads.accept.zkir").as_slice(),
    )
    .unwrap();
    assert_eq!(circuit.k(), 17);
    let inputs = accept_inputs();
    let state = empty_state(&plan);
    let mut execution = execute(&plan, &inputs, &state).unwrap();
    check(&execution, &circuit).unwrap();
    for (name, value) in [
        ("kScalar", number("Secp256k1Scalar", 4)),
        ("kPoint", point("Secp256k1", 4)),
        ("rBase", number("Secp256r1Base", 6)),
        ("rScalar", number("Secp256r1Scalar", 4)),
        ("rPoint", point("Secp256r1", 4)),
        ("cBase", number("Curve25519Base", 6)),
        ("cScalar", number("Curve25519Scalar", 4)),
        ("cPoint", point("Curve25519", 4)),
        ("jScalar", json!({"kind":"jubjubScalar","value":"4"})),
        ("jPoint", jubjub(4)),
    ] {
        let wrong = execute(&plan, &changed(&inputs, name, value), &state).unwrap();
        refused_in(
            format_args!("changed {name}"),
            wrong.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
    }
    for (prefix, family) in [("k", "Secp256k1"), ("r", "Secp256r1"), ("c", "Curve25519")] {
        let scalar = number(&format!("{family}Scalar"), 4);
        let wrong = changed(&inputs, &format!("{prefix}Scalar"), scalar);
        let wrong = changed(&wrong, &format!("{prefix}Point"), point(family, 4));
        let wrong = execute(&plan, &wrong, &state).unwrap();
        refused_in(
            format_args!("changed {family} pair"),
            wrong.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
    }

    let honest = execution.preimage.inputs.clone();
    let opening = execution.preimage.communications_commitment.unwrap().1;
    // First limb of each argument: scalars and bases take two, points five or four.
    for index in [0, 2, 7, 9, 11, 16, 18, 20] {
        let mut encoded = honest.clone();
        encoded[index] = Fr::from(0u64) - Fr::from(1u64);
        execution.preimage.communications_commitment =
            Some((transient_commit(&encoded[..], opening), opening));
        execution.preimage.inputs = encoded;
        let refusal = execution
            .preimage
            .check(circuit.as_ir())
            .unwrap_err()
            .to_string();
        assert!(
            refusal.contains("decode"),
            "argument limb {index}: {refusal}"
        );
    }
    execution.preimage.communications_commitment =
        Some((transient_commit(&honest[..], opening), opening));
    execution.preimage.inputs = honest;
    check(&execution, &circuit).unwrap();
}
