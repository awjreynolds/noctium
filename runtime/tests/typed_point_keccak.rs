#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::{
    Plan, Value, check, create_state,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue},
    load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha3::{Digest, Keccak256};
use std::collections::BTreeMap;
use std::path::PathBuf;

const GENERATOR: &str = "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798";
const EXPECTED: &str = "571cf838e63c171196cd7a301bb8fab87d13d946769a41e1004d9da49f6bfca8";
const IDENTITY_DIGEST: &str = "d29a02360aac3906a2d41ceb2c10a343ff71392aff6ac384073d3f42ec276d72";

#[test]
fn typed_secp256k1_keccak_matches_compact_fab_encoding_and_binds_output() {
    let plan: Plan = serde_json::from_str(include_str!(
        "fixtures/typed-point-keccak/321/TypedPointKeccak.hash.impact.json"
    ))
    .unwrap();
    let circuit = load_circuit(
        include_bytes!("fixtures/typed-point-keccak/321/TypedPointKeccak.hash.zkir").as_slice(),
    )
    .unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    let point_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point);
    let point = ForeignValue::from_bytes(point_type, &hex::decode(GENERATOR).unwrap()).unwrap();
    let inputs = BTreeMap::from([("point".into(), Value::Foreign(point).public_json())]);
    let mut execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    check(&execution, &circuit).unwrap();

    let compact_encoding = format!(
        "{}{}{}",
        "9717f8165b81f259d928ce2ddbfc9b02070b87ce9562a055acbbdcf97e66be79",
        "b7d410fb8fd0479c195485a648b417fda808110efcfba45d65c4a32677da3a48",
        "00".repeat(32),
    );
    let expected = hex::decode(EXPECTED).unwrap();
    assert_eq!(compact_encoding.len(), 192);
    assert_eq!(
        hex::encode(Keccak256::digest(hex::decode(compact_encoding).unwrap())),
        EXPECTED
    );
    assert_eq!(
        execution.returns(),
        [("pointHashResult".to_owned(), Value::Bytes(expected.clone()))]
    );

    let mut changed_digest = expected.clone();
    changed_digest[0] ^= 1;
    let output = AlignedValue {
        value: FabValue(vec![ValueAtom::from(changed_digest.as_slice())]),
        alignment: Alignment::singleton(AlignmentAtom::Bytes { length: 32 }),
    };
    let (commitment, randomness) = execution.preimage.communications_commitment.unwrap();
    execution.preimage.communications_commitment = Some((
        onchain_runtime::communication_commitment(
            AlignedValue::concat(std::iter::empty::<&AlignedValue>()),
            output,
            randomness,
        ),
        randomness,
    ));
    assert!(execution.preimage.communications_commitment.unwrap().0 != commitment);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    refused(
        check(&execution, &circuit),
        "call arguments or returns differ from the committed communication",
    );

    let mut invalid = inputs;
    let Json::Object(point) = invalid.get_mut("point").unwrap() else {
        panic!("expected typed point object");
    };
    let mut invalid_encoding = vec![2u8];
    invalid_encoding.extend([u8::MAX; 32]);
    point.insert("bytes".into(), json!(invalid_encoding));
    refused(
        prepare(
            &plan,
            &invalid,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        ),
        "invalid input 'point': Invalid Secp256k1Point encoding",
    );
}

#[test]
#[ignore = "requires fresh TypedPointKeccak Lean artifacts"]
fn typed_secp256k1_identity_and_generator_match_fresh_relation() {
    let dir = PathBuf::from(
        std::env::var("NOCTIUM_TYPED_POINT_KECCAK_DIR")
            .expect("set NOCTIUM_TYPED_POINT_KECCAK_DIR to fresh selected artifacts"),
    );
    let plan: Plan = serde_json::from_str(
        &std::fs::read_to_string(dir.join("TypedPointKeccak.hash.impact.json")).unwrap(),
    )
    .unwrap();
    let bytes = std::fs::read(dir.join("TypedPointKeccak.hash.zkir")).unwrap();
    let circuit = load_circuit(bytes.as_slice()).unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    let point_type = ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point);
    let generator_preimage = format!(
        "{}{}{}",
        "9717f8165b81f259d928ce2ddbfc9b02070b87ce9562a055acbbdcf97e66be79",
        "b7d410fb8fd0479c195485a648b417fda808110efcfba45d65c4a32677da3a48",
        "00".repeat(32),
    );
    let identity_preimage = format!(
        "{}{}",
        "2efcfffffeffffffffffffffffffffffffffffffffffffffffffffffffffffff".repeat(2),
        format_args!("01{}", "00".repeat(31)),
    );
    for (point_bytes, expected_preimage, expected_digest) in [
        (
            hex::decode(GENERATOR).unwrap(),
            generator_preimage,
            EXPECTED,
        ),
        (vec![0; 33], identity_preimage, IDENTITY_DIGEST),
    ] {
        let point = ForeignValue::from_bytes(point_type, &point_bytes).unwrap();
        assert_eq!(point.to_bytes().unwrap(), point_bytes);
        let encoded = point.encode().unwrap();
        assert_eq!(encoded.len(), 5);
        let preimage: Vec<u8> = encoded
            .iter()
            .zip([24usize, 8, 24, 8, 32])
            .flat_map(|(field, width)| {
                let bytes = field.as_le_bytes();
                assert!(bytes[width..].iter().all(|byte| *byte == 0));
                bytes[..width].to_vec()
            })
            .collect();
        assert_eq!(preimage.len(), 96);
        assert_eq!(hex::encode(&preimage), expected_preimage);
        assert_eq!(hex::encode(Keccak256::digest(&preimage)), expected_digest);

        let inputs = BTreeMap::from([("point".into(), Value::Foreign(point).public_json())]);
        let mut execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        check(&execution, &circuit).unwrap();
        assert_eq!(
            execution.returns(),
            [(
                "pointHashResult".to_owned(),
                Value::Bytes(hex::decode(expected_digest).unwrap())
            )]
        );

        let other_digest = if expected_digest == EXPECTED {
            IDENTITY_DIGEST
        } else {
            EXPECTED
        };
        let output = AlignedValue {
            value: FabValue(vec![ValueAtom::from(
                hex::decode(other_digest).unwrap().as_slice(),
            )]),
            alignment: Alignment::singleton(AlignmentAtom::Bytes { length: 32 }),
        };
        let (_, randomness) = execution.preimage.communications_commitment.unwrap();
        execution.preimage.communications_commitment = Some((
            onchain_runtime::communication_commitment(
                AlignedValue::concat(std::iter::empty::<&AlignedValue>()),
                output,
                randomness,
            ),
            randomness,
        ));
        refused(
            execution.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
        refused(
            check(&execution, &circuit),
            "call arguments or returns differ from the committed communication",
        );
    }

    let mut malformed = vec![0; 33];
    malformed[32] = 1;
    let invalid = BTreeMap::from([(
        "point".into(),
        json!({"kind":"foreign", "type":"Secp256k1Point", "bytes":malformed}),
    )]);
    refused(
        prepare(
            &plan,
            &invalid,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        ),
        "invalid input 'point': Invalid Secp256k1Point encoding",
    );
}
