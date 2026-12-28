#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use refusal::refused;
#[path = "common/constraints.rs"]
mod constraints;

use constraints::{Classes, GUARD, INVERSE, Relation, SELECTION, accepts, alias_byte};
use noctium_runtime::{
    CheckedCircuit, Execution, Expr, Plan, Value, check,
    constructor::construct_state,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignUnaryOp, ForeignValue},
    load_circuit, prepare,
};
use num_bigint::BigUint;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

fn scalar_bytes(number: &BigUint) -> Vec<u8> {
    let mut bytes = number.to_bytes_le();
    assert!(bytes.len() <= 32);
    bytes.resize(32, 0);
    bytes
}

fn foreign(role: ForeignRole, bytes: &[u8]) -> ForeignValue {
    ForeignValue::from_bytes(ForeignType::new(ForeignFamily::Curve25519, role), bytes).unwrap()
}

fn field(role: ForeignRole, number: &BigUint) -> Json {
    Value::Foreign(foreign(role, &scalar_bytes(number))).public_json()
}

const PLAN: &str = include_str!("fixtures/curve25519/321/Curve25519.inspect.impact.json");
const SCALAR_ORDER: &str =
    "7237005577332262213973186563042994240857116359379907606001950938285454250989";
const CIRCUIT: &[u8] = include_bytes!("fixtures/curve25519/321/Curve25519.inspect.zkir");

#[test]
fn curve25519_source_operations_storage_and_guard_match_native() {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    check_operations(plan, load_circuit(CIRCUIT).unwrap());
}

#[test]
#[ignore = "requires fresh Curve25519 artifacts in NOCTIUM_CURVE25519_DIR"]
fn fresh_curve25519_operations_storage_and_guard_match_native() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_CURVE25519_DIR")?);
    let plan = serde_json::from_reader(std::fs::File::open(
        dir.join("Curve25519.inspect.impact.json"),
    )?)?;
    let circuit = load_circuit(std::fs::File::open(dir.join("Curve25519.inspect.zkir"))?)?;
    check_operations(plan, circuit);
    Ok(())
}

fn check_operations(plan: Plan, circuit: CheckedCircuit) {
    let initial = construct_state(&plan, &BTreeMap::new()).unwrap();
    let mut generator_bytes = [0x66; 32];
    generator_bytes[0] = 0x58;
    let generator = foreign(ForeignRole::Point, &generator_bytes);
    let raw: Vec<u8> = (0..64).collect();
    let mut supplied = BTreeMap::from([
        ("base".into(), field(ForeignRole::Base, &5u8.into())),
        ("scalar".into(), field(ForeignRole::Scalar, &3u8.into())),
        (
            "point".into(),
            Value::Foreign(generator.clone()).public_json(),
        ),
        ("rawBytes".into(), json!({"kind":"bytes","values":raw})),
        ("decodeGuard".into(), json!(false)),
    ]);
    let p = (BigUint::from(1u8) << 255usize) - BigUint::from(19u8);
    let q = (BigUint::from(1u8) << 252usize)
        + BigUint::parse_bytes(b"27742317777372353535851937790883648493", 10).unwrap();
    let inverse = BigUint::from(5u8).modpow(&(&p - BigUint::from(2u8)), &p);
    let point_result = foreign(ForeignRole::Scalar, &scalar_bytes(&6u8.into()))
        .unary(ForeignUnaryOp::MulGenerator)
        .unwrap();
    let identity = Value::Foreign(
        ForeignValue::zero(ForeignType::new(
            ForeignFamily::Curve25519,
            ForeignRole::Point,
        ))
        .unwrap(),
    )
    .public_json();
    let identity_bytes = identity["bytes"].clone();
    let expected = BTreeMap::from([
        (
            "baseResult".into(),
            field(ForeignRole::Base, &((inverse * 7u8) % &p)),
        ),
        (
            "scalarResult".into(),
            field(ForeignRole::Scalar, &7u8.into()),
        ),
        (
            "pointResult".into(),
            Value::Foreign(point_result.clone()).public_json(),
        ),
        (
            "pointBytes".into(),
            json!({"kind":"bytes","values":point_result.to_bytes().unwrap()}),
        ),
        (
            "baseBytes".into(),
            json!({"kind":"bytes","values":scalar_bytes(&5u8.into())}),
        ),
        (
            "roundtripPoint".into(),
            Value::Foreign(generator).public_json(),
        ),
        ("identityX".into(), field(ForeignRole::Base, &0u8.into())),
        ("identityY".into(), field(ForeignRole::Base, &1u8.into())),
        (
            "rawBase".into(),
            field(ForeignRole::Base, &(BigUint::from_bytes_le(&raw) % &p)),
        ),
        (
            "rawScalar".into(),
            field(ForeignRole::Scalar, &(BigUint::from_bytes_le(&raw) % &q)),
        ),
        ("initialPoint".into(), identity.clone()),
        (
            "storedPointResult".into(),
            Value::Foreign(point_result.clone()).public_json(),
        ),
        (
            "mapPointResult".into(),
            Value::Foreign(point_result).public_json(),
        ),
        ("missingPointResult".into(), identity),
        (
            "guardedPointBytes".into(),
            json!({"kind":"bytes","values":identity_bytes}),
        ),
    ]);
    for (input, output) in [
        ("expectedBase", "baseResult"),
        ("expectedRawScalar", "rawScalar"),
        ("expectedPoint", "pointResult"),
    ] {
        supplied.insert(input.into(), expected[output].clone());
    }
    let execute = |inputs| {
        prepare(
            &plan,
            inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    let mut execution = execute(&supplied).unwrap();
    check(&execution, &circuit).unwrap();
    assert_eq!(execution.returns_json(), expected);
    assert_eq!(execution.preimage.private_transcript.len(), 73);
    let original = execution.preimage.public_transcript_outputs[0];
    execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    execution.preimage.public_transcript_outputs[0] = original;
    execution.preimage.private_transcript[72] = Fr::from(1u64);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    execution.preimage.private_transcript[72] = Fr::from(0u64);
    let zero = ForeignValue::zero(ForeignType::new(
        ForeignFamily::Curve25519,
        ForeignRole::Base,
    ))
    .unwrap();
    execution.preimage.private_transcript[..2].copy_from_slice(&zero.encode().unwrap());
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    let mut active = supplied.clone();
    active.insert("decodeGuard".into(), json!(true));
    exact::refused(execute(&active), "Invalid Curve25519Point encoding");
    let mut zero_inverse = supplied.clone();
    zero_inverse.insert("base".into(), Value::Foreign(zero).public_json());
    exact::refused(
        execute(&zero_inverse),
        "cannot invert zero of type Curve25519Base",
    );
}

/// Valid inputs with a payload of 64 nonzero bytes.
fn valid_inputs() -> BTreeMap<String, Json> {
    let p = (BigUint::from(1u8) << 255usize) - 19u8;
    let q = BigUint::parse_bytes(SCALAR_ORDER.as_bytes(), 10).unwrap();
    let generator = |scalar: u8| {
        let scalar = foreign(ForeignRole::Scalar, &scalar_bytes(&scalar.into()));
        let point = scalar.unary(ForeignUnaryOp::MulGenerator).unwrap();
        Value::Foreign(point).public_json()
    };
    let raw: Vec<u8> = (1..=64).collect();
    let quotient = BigUint::from(5u8).modpow(&(&p - 2u8), &p) * 7u8 % &p;
    let raw_scalar = BigUint::from_bytes_le(&raw) % q;
    BTreeMap::from([
        ("base".into(), field(ForeignRole::Base, &5u8.into())),
        ("scalar".into(), field(ForeignRole::Scalar, &3u8.into())),
        ("point".into(), generator(1)),
        ("rawBytes".into(), json!({"kind":"bytes","values":raw})),
        ("decodeGuard".into(), json!(false)),
        ("expectedBase".into(), field(ForeignRole::Base, &quotient)),
        (
            "expectedRawScalar".into(),
            field(ForeignRole::Scalar, &raw_scalar),
        ),
        ("expectedPoint".into(), generator(6)),
    ])
}

fn execution(plan: &Plan, supplied: &BTreeMap<String, Json>) -> Execution {
    let initial = construct_state(plan, &BTreeMap::new()).unwrap();
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    prepare(plan, supplied, &initial, params, address).unwrap()
}

fn encoded(role: ForeignRole, number: &BigUint) -> Vec<Fr> {
    foreign(role, &scalar_bytes(number)).encode().unwrap()
}

#[test]
fn curve25519_witnesses_refuse_invalid_points_and_scalars() {
    let circuit = load_circuit(CIRCUIT).unwrap();
    let relation = Relation::new(CIRCUIT);
    let mut claim = execution(&serde_json::from_str(PLAN).unwrap(), &valid_inputs());
    check(&claim, &circuit).unwrap();
    let p = (BigUint::from(1u8) << 255usize) - 19u8;
    let q = BigUint::parse_bytes(SCALAR_ORDER.as_bytes(), 10).unwrap();
    let limb = BigUint::from(1u8) << 192usize;
    for (name, order) in [("%input_base", &p), ("%input_scalar", &q)] {
        let start = relation.offset("private_input", name);
        let limbs = &claim.preimage.private_transcript[start..start + 2];
        let [low, high] = [0, 1].map(|index| BigUint::from_bytes_le(&limbs[index].as_le_bytes()));
        let same = low + high * &limb + order;
        let same = [&same % &limb, same / &limb]
            .map(|part| Fr::from_le_bytes(&part.to_bytes_le()).unwrap());
        let altered = relation.with_input(&claim.preimage, "private_input", name, &same);
        assert!(
            !accepts(&circuit, &mut claim, &altered),
            "{name} plus its order"
        );
    }
    let coordinates = |x: u8, y: &BigUint| {
        [
            encoded(ForeignRole::Base, &x.into()),
            encoded(ForeignRole::Base, y),
        ]
        .concat()
    };
    for (name, point) in [
        ("off the curve", coordinates(1, &1u8.into())),
        ("of order two", coordinates(0, &(&p - 1u8))),
    ] {
        let altered = relation.with_input(&claim.preimage, "private_input", "%input_point", &point);
        assert!(!accepts(&circuit, &mut claim, &altered), "point {name}");
    }
    let identity = coordinates(0, &1u8.into());
    let one = encoded(ForeignRole::Scalar, &1u8.into());
    for (name, value) in [("%input_point", identity), ("%input_scalar", one)] {
        let altered = relation.with_input(&claim.preimage, "private_input", name, &value);
        assert!(!accepts(&circuit, &mut claim, &altered), "another {name}");
    }
}

/// Comparisons of a value with itself or of constants.
const CONSTANT: [&str; 13] = [
    "assert 0x01",
    "assert 0x01",
    "assert %v6 == %v6",
    "assert %v10 == %v10",
    "assert %v14 == %v14",
    "assert %v26 == %v26",
    "assert %v34 == %v34",
    "assert %v35 == %v35",
    "assert %v2 == %v181",
    "assert %v179 == %v182",
    "assert %v180 == %v33",
    "assert %v34 == %v2",
    "assert %v35 == %v179",
];

/// No execution breaks these comparisons, because both sides come from the same input. A witness
/// can only choose that input.
const BY_READING: [&str; 15] = [
    // Two limbs of an encoded point, before and after a round trip through its bytes.
    "assert %v23 == %v28",
    "assert %v24 == %v29",
    // P - P and the identity, and (A + B) - B and A.
    "assert %v166 == %v33",
    "assert %v169 == %v12",
    // The coordinates of a point, and the point, after a round trip through its coordinates.
    "assert %v171 == %v174",
    "assert %v172 == %v175",
    "assert %v173 == %input_point",
    // Two limbs of the encoded result, and the decoded result.
    "assert %v17 == %v191",
    "assert %v18 == %v192",
    "assert %v189 == %v14",
    // Two limbs of the encoded base, and the decoded base.
    "assert %v200 == %v21",
    "assert %v199 == %v20",
    "assert %v197 == %input_base",
    // The two limbs of the guarded decoder. It reads the identity when the guard is false. When
    // the guard is true it reads zeros, which encode no valid point, so the decoder refuses them.
    "assert %v237 == %v241",
    "assert 0x00 == %v242",
];

#[test]
fn each_curve25519_input_constraint_is_noticed_or_repeated_by_another_instruction() {
    let relation = Relation::new(CIRCUIT);
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let mut claim = execution(&plan, &valid_inputs());
    relation.classify_constants(&claim);
    let start = relation.offset("private_input", "%input_rawBytes_byte_0");
    for byte in 0..64 {
        let limb = byte / 31 * 31;
        let mut altered = claim.preimage.clone();
        let packed = start + limb..start + (limb + 31).min(64);
        alias_byte(&mut altered.private_transcript[packed], byte - limb);
        let name = format!("%input_rawBytes_byte_{byte}");
        relation.refused_only_by(
            relation.find(&format!("constrain_bits {name} 8")),
            &mut claim,
            &altered,
            &name,
        );
    }
    for (name, result, other) in [
        ("expectedBase", "%v6", field(ForeignRole::Base, &1u8.into())),
        (
            "expectedRawScalar",
            "%v162",
            field(ForeignRole::Scalar, &1u8.into()),
        ),
        ("expectedPoint", "%v14", valid_inputs()["point"].clone()),
    ] {
        let mut supplied = valid_inputs();
        supplied.insert(name.into(), other);
        let compared = relation.find(&format!("assert {result} == %input_{name}"));
        let mut claim = execution(&plan, &supplied);
        let altered = claim.preimage.clone();
        relation.refused_only_by(compared, &mut claim, &altered, name);
    }
    // The inverse of zero does not exist. Impact and cond_select need a boolean.
    let zero = encoded(ForeignRole::Base, &0u8.into());
    let altered = relation.with_input(&claim.preimage, "private_input", "%input_base", &zero);
    let nonzero = relation.find("assert not(%input_base == %v2)");
    relation.refused_again(&[nonzero], INVERSE, &altered, "zero base");
    let two = Fr::from(2u64);
    let altered = relation.with_input(
        &claim.preimage,
        "private_input",
        "%input_decodeGuard",
        &[two],
    );
    let boolean = relation.find("constrain_to_boolean %input_decodeGuard");
    relation.refused_again(&[boolean], GUARD, &altered, "decodeGuard");
    let exists = "%input_missingPointExists";
    let altered = relation.with_input(&claim.preimage, "public_input", exists, &[two]);
    let boolean = relation.find(&format!("constrain_to_boolean {exists}"));
    relation.refused_again(&[boolean], SELECTION, &altered, exists);
    check_skipped_map_read(&relation, &plan);
    relation.assert_classes(&Classes {
        noticed: 64 + 3,
        system_only: 1,
        repeated: 1 + 2,
        constant: &CONSTANT,
        by_reading: &BY_READING,
    });
}

/// The executor always gives a skipped read its default value, so `check` cannot see whether the
/// assertion on it is missing. Only the constraint system shows that the assertion binds it.
fn check_skipped_map_read(relation: &Relation, plan: &Plan) {
    let mut plan = plan.clone();
    let skipped = "%input_missingPointValue";
    let identity = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Point);
    let identity = ForeignValue::zero(identity).unwrap().encode().unwrap();
    let honest = execution(&plan, &valid_inputs());
    assert!(relation.satisfied(&[], &honest, &honest.preimage, &[(skipped, identity)]));

    let returned = |plan: &Plan, name: &str| {
        plan.returns
            .iter()
            .position(|output| output.name == name)
            .unwrap()
    };
    let point = Expr::Reference {
        name: "point".into(),
    };
    let result = returned(&plan, "missingPointResult");
    plan.returns[result].expression = point;
    let forged = execution(&plan, &valid_inputs());
    let start = relation.offset("private_input", "%input_point");
    let value = forged.preimage.private_transcript[start..start + 4].to_vec();
    let forged_read = [(skipped, value)];
    let bound = relation.find(&format!("assert {skipped} == %v206"));
    relation.bound_in_the_system(bound, &forged, &forged.preimage, &forged_read);
}
