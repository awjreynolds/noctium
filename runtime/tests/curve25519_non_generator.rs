#![cfg(feature = "zkir-321")]

use anyhow::Result;
use noctium_runtime::{
    check, create_state, field_decimal,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue},
    prepare,
    zkir::IrSource,
    Plan, Value,
};
use num_bigint::BigUint;
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn decimal(value: &Json) -> BigUint {
    BigUint::parse_bytes(value.as_str().unwrap().as_bytes(), 10).unwrap()
}

fn le32(number: &BigUint) -> Vec<u8> {
    let mut bytes = number.to_bytes_le();
    assert!(bytes.len() <= 32);
    bytes.resize(32, 0);
    bytes
}

fn foreign(role: ForeignRole, bytes: &[u8]) -> ForeignValue {
    ForeignValue::from_bytes(ForeignType::new(ForeignFamily::Curve25519, role), bytes).unwrap()
}

fn atoms(value: &ForeignValue) -> Json {
    json!(value
        .encode()
        .unwrap()
        .into_iter()
        .map(field_decimal)
        .collect::<Vec<_>>())
}

#[test]
#[ignore = "requires fresh Curve25519NonGenerator artifacts in NOCTIUM_CURVE25519_NON_GENERATOR_DIR"]
fn non_generator_projection_and_scalar_transport_match_compact() -> Result<()> {
    let directory =
        PathBuf::from(std::env::var_os("NOCTIUM_CURVE25519_NON_GENERATOR_DIR").unwrap());
    let oracle: Json = serde_json::from_reader(fs::File::open(directory.join("../compact.json"))?)?;
    assert_eq!(oracle["multiple"], "2");
    assert_eq!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.36.1 (7fa3a117c"),
        true
    );
    assert_eq!(oracle["runtime"], "0.21.0");
    let stem = "Curve25519NonGenerator.project";
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let relation = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert_eq!(plan.target.as_deref(), Some("midnight-ledger-9-zkir-3.2.1"));
    assert_eq!(
        plan.returns
            .iter()
            .map(|item| (item.name.as_str(), item.ty.as_str()))
            .collect::<Vec<_>>(),
        [
            ("x", "Curve25519Base"),
            ("y", "Curve25519Base"),
            ("compressed", "Bytes<32>"),
            ("transportedScalar", "Curve25519Scalar"),
        ]
    );

    let point_bytes = hex::decode(oracle["point"]["compressed"].as_str().unwrap())?;
    let point = foreign(ForeignRole::Point, &point_bytes);
    let x = foreign(ForeignRole::Base, &le32(&decimal(&oracle["point"]["x"])));
    let y = foreign(ForeignRole::Base, &le32(&decimal(&oracle["point"]["y"])));
    let scalar = foreign(
        ForeignRole::Scalar,
        &le32(&decimal(&oracle["scalar"]["value"])),
    );
    assert_eq!(point.to_bytes()?, point_bytes);
    assert_eq!(atoms(&point), oracle["point"]["atoms"]);
    assert_eq!(atoms(&x), oracle["base"]["x"]);
    assert_eq!(atoms(&y), oracle["base"]["y"]);
    assert_eq!(atoms(&scalar), oracle["scalar"]["atoms"]);

    let inputs = BTreeMap::from([
        ("point".into(), Value::Foreign(point).public_json()),
        (
            "scalar".into(),
            Value::Foreign(scalar.clone()).public_json(),
        ),
    ]);
    let initial = create_state(&plan, &BTreeMap::new())?;
    let run = |inputs: &BTreeMap<String, Json>| {
        prepare(
            &plan,
            inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    let mut execution = run(&inputs)?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(execution.after.state.get_ref(), initial.get_ref());
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("x".into(), Value::Foreign(x).public_json()),
            ("y".into(), Value::Foreign(y).public_json()),
            (
                "compressed".into(),
                json!({"kind":"bytes","values":point_bytes})
            ),
            (
                "transportedScalar".into(),
                Value::Foreign(scalar).public_json()
            ),
        ])
    );
    let original = execution.preimage.public_transcript_outputs[0];
    execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
    assert!(check(&execution, &relation).is_err());

    let mut wrong_width = inputs.clone();
    wrong_width.insert(
        "scalar".into(),
        json!({
            "kind":"foreign", "type":"Curve25519Scalar", "bytes":vec![0; 31]
        }),
    );
    assert!(run(&wrong_width).is_err(), "31-byte scalar entered the ABI");
    let mut noncanonical = inputs;
    let mut noncanonical_point = vec![0xff; 32];
    noncanonical_point[0] = 0xed;
    noncanonical_point[31] = 0x7f;
    noncanonical.insert(
        "point".into(),
        json!({
            "kind":"foreign", "type":"Curve25519Point", "bytes":noncanonical_point
        }),
    );
    assert!(
        run(&noncanonical).is_err(),
        "noncanonical compressed point entered the ABI"
    );
    Ok(())
}
