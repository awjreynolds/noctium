#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, Value, artifacts, check, create_state, field_decimal,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue},
    prepare,
    zkir::IrSource,
};
use num_bigint::BigUint;
use refusal::refused_in;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;

const PLAN: &[u8] = include_bytes!(
    "fixtures/curve25519-scalar-arithmetic/321/Curve25519ScalarArithmetic.arithmetic.impact.json"
);
const RELATION: &[u8] = include_bytes!(
    "fixtures/curve25519-scalar-arithmetic/321/Curve25519ScalarArithmetic.arithmetic.zkir"
);
const ORACLE: &str = include_str!("fixtures/curve25519-scalar-arithmetic/compact.json");
const LEAN_SOURCE: &[u8] = include_bytes!("../../tests/Curve25519ScalarArithmetic.lean");
const COMPACT_SOURCE: &[u8] =
    include_bytes!("../../tests/compact/Curve25519ScalarArithmetic.compact");

fn scalar(number: &BigUint) -> ForeignValue {
    let mut bytes = number.to_bytes_le();
    assert!(bytes.len() <= 32);
    bytes.resize(32, 0);
    ForeignValue::from_bytes(
        ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Scalar),
        &bytes,
    )
    .unwrap()
}

#[test]
fn curve25519_scalar_modulus_arithmetic_matches_compact_and_binds_output() -> Result<()> {
    let oracle: Json = serde_json::from_str(ORACLE)?;
    assert_eq!(oracle["compiler"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["sourceSha256"], artifacts::digest(COMPACT_SOURCE));
    assert_eq!(
        artifacts::digest(LEAN_SOURCE),
        "8ef61fdbfc25e17269f9bdaeec672364ae530843264add4e6a8f1795fb3f996e"
    );
    assert_eq!(
        artifacts::digest(PLAN),
        "197afd1369f84535a8b90879b8ece46228d8e6e7c704cd96e36d2e92b3f0bab3"
    );
    assert_eq!(
        artifacts::digest(RELATION),
        "06465133bec8543f31120e86416aa71015d81afa0fa2b6e8313b4fd665b37200"
    );

    let plan_json: Json = serde_json::from_slice(PLAN)?;
    assert_eq!(plan_json["target"], "midnight-ledger-10-zkir-4.0.0-rc.2");
    assert_eq!(plan_json["targetProfile"]["ledger"], "10.1.0.0-rc.2");
    assert_eq!(plan_json["targetProfile"]["zkir"], "4.0.0-rc.2");
    let plan: Plan = serde_json::from_slice(PLAN)?;
    let relation = IrSource::load(RELATION)?;
    let type_names: Vec<_> = plan
        .circuit
        .inputs
        .iter()
        .map(|input| input.ty.as_str())
        .collect();
    assert_eq!(type_names, ["Curve25519Scalar"; 3]);
    let return_types: Vec<_> = plan.returns.iter().map(|value| value.ty.as_str()).collect();
    assert_eq!(return_types, ["Curve25519Scalar"; 3]);
    assert_eq!(oracle["signature"]["inputs"], json!(type_names));
    assert_eq!(oracle["signature"]["outputs"], json!(return_types));

    let modulus = (BigUint::from(1u8) << 252usize)
        + BigUint::parse_bytes(b"27742317777372353535851937790883648493", 10).unwrap();
    assert_eq!(oracle["modulus"], modulus.to_str_radix(10));
    let boundary = &modulus - BigUint::from(1u8);
    let input_values = [boundary.clone(), 1u8.into(), 0u8.into()];
    let input_names = ["boundary", "one", "zero"];
    let mut inputs = BTreeMap::new();
    for (index, (name, value)) in input_names.iter().zip(input_values.iter()).enumerate() {
        let foreign = scalar(value);
        assert_eq!(oracle["inputHex"][index], hex::encode(foreign.to_bytes()?));
        inputs.insert((*name).into(), Value::Foreign(foreign).public_json());
    }
    let state = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    let expected_values = [0u8.into(), boundary, 1u8.into()];
    let expected_names = ["wrappedSum", "wrappedDifference", "square"];
    let expected = BTreeMap::from_iter(
        expected_names
            .iter()
            .zip(expected_values.iter())
            .map(|(name, value)| ((*name).into(), Value::Foreign(scalar(value)).public_json())),
    );
    assert_eq!(execution.returns_json(), expected);
    for (index, value) in expected_values.iter().enumerate() {
        assert_eq!(
            oracle["outputHex"][index],
            hex::encode(scalar(value).to_bytes()?)
        );
        assert_eq!(oracle["outputDecimal"][index], value.to_str_radix(10));
    }

    let mut changed_plan = plan.clone();
    changed_plan.returns[0].expression = Expr::ForeignConstant {
        ty: "Curve25519Scalar".into(),
        encoding: scalar(&BigUint::from(1u8))
            .encode()?
            .into_iter()
            .map(field_decimal)
            .collect(),
    };
    let altered = prepare(
        &changed_plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_ne!(altered.returns_json(), execution.returns_json());
    assert_ne!(
        altered.preimage.communications_commitment,
        execution.preimage.communications_commitment
    );
    refused_in(
        "changed bound scalar output accepted",
        altered.preimage.check(&relation),
        "Communications commitment mismatch",
    );
    Ok(())
}
