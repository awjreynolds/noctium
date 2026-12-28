#[path = "common/refusal.rs"]
mod refusal;
use refusal::refused;
#[path = "common/constraints.rs"]
mod constraints;

use constraints::{BYTES, Classes, Relation, alias_byte};
use noctium_runtime::{
    Expr, MODULUS, Plan, ScalarType, check, create_state, load_circuit, prepare,
};
use num_bigint::BigUint;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

const PLAN: &str =
    include_str!("fixtures/scalar-from-bytes/321/ScalarFromBytes.decode.impact.json");
const CIRCUIT: &[u8] = include_bytes!("fixtures/scalar-from-bytes/321/ScalarFromBytes.decode.zkir");
const JUBJUB_ORDER: &str =
    "6554484396890773809930967563523245729705921265872317281365359162392183254199";

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes", "values":value})
}

fn private_index(plan: &Plan, name: &str) -> usize {
    plan.circuit
        .inputs
        .iter()
        .filter(|input| input.visibility == "private")
        .take_while(|input| input.name != name)
        .map(|input| {
            ScalarType::parse(&input.ty)
                .unwrap()
                .bytes_length()
                .unwrap_or(1)
        })
        .sum()
}

#[test]
fn scalar_decoders_reduce_full_byte_values_and_keep_empty_operand_assertions() {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let circuit = load_circuit(CIRCUIT).unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    let wide = vec![255u8; 64];
    let maximum: Vec<_> = (0..1024).map(|index| (index % 256) as u8).collect();
    let modulus = BigUint::parse_bytes(MODULUS.as_bytes(), 10).unwrap();
    let scalar_order = BigUint::parse_bytes(JUBJUB_ORDER.as_bytes(), 10).unwrap();
    let wide_integer = BigUint::from_bytes_le(&wide);
    assert_ne!(
        &wide_integer % &scalar_order,
        (&wide_integer % &modulus) % &scalar_order
    );
    let supplied = BTreeMap::from([
        ("wide64".into(), bytes(&wide)),
        ("maximum1024".into(), bytes(&maximum)),
        ("empty0".into(), bytes(&[])),
        ("nativeEnabled".into(), json!(true)),
        ("scalarEnabled".into(), json!(true)),
    ]);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let execution = prepare(&plan, &supplied, &initial, params, address).unwrap();
    assert_eq!(
        check(&execution, &circuit).unwrap(),
        execution.activity_schedule
    );
    assert_eq!(execution.preimage.private_transcript.len(), 1090);
    let expected = BTreeMap::from([
        (
            "native64".into(),
            json!((&wide_integer % &modulus).to_str_radix(10)),
        ),
        (
            "scalar64".into(),
            json!((&wide_integer % &scalar_order).to_str_radix(10)),
        ),
        (
            "native1024".into(),
            json!((BigUint::from_bytes_le(&maximum) % &modulus).to_str_radix(10)),
        ),
        (
            "scalar1024".into(),
            json!((BigUint::from_bytes_le(&maximum) % &scalar_order).to_str_radix(10)),
        ),
        ("emptyNative".into(), json!("0")),
        ("emptyScalar".into(), json!("0")),
    ]);
    assert_eq!(execution.returns_json(), expected);
    assert_eq!(execution.after.state, initial);

    for guard in ["nativeEnabled", "scalarEnabled"] {
        let mut disabled = supplied.clone();
        disabled.insert(guard.into(), json!(false));
        refused(
            prepare(&plan, &disabled, &initial, params, address),
            "helper assertion failed",
        );
        let mut altered = prepare(&plan, &supplied, &initial, params, address).unwrap();
        altered.preimage.private_transcript[private_index(&plan, guard)] = Fr::from(0u64);
        refused(
            altered.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
    }
    let mut changed = prepare(&plan, &supplied, &initial, params, address).unwrap();
    changed.preimage.private_transcript[0] = Fr::from(256u64);
    refused(changed.preimage.check(circuit.as_ir()), "Bit bound failed");
    let mut forged = plan.clone();
    forged.returns[0].expression = Expr::Constant { value: "0".into() };
    let forged = prepare(&forged, &supplied, &initial, params, address).unwrap();
    refused(
        forged.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    for (name, length) in [("wide64", 63), ("maximum1024", 1025), ("empty0", 1)] {
        let mut invalid = supplied.clone();
        invalid.insert(name.into(), bytes(&vec![0; length]));
        refusal::refused_in(
            name,
            prepare(&plan, &invalid, &initial, params, address),
            &format!("invalid input '{name}': byte input length mismatch"),
        );
    }
}

#[test]
fn each_scalar_input_constraint_is_noticed_or_repeated_by_another_instruction() {
    let relation = Relation::new(CIRCUIT);
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    let raw = |length: usize| {
        (0..length)
            .map(|index| (index % 255) as u8 + 1)
            .collect::<Vec<_>>()
    };
    let supplied = BTreeMap::from([
        ("wide64".into(), bytes(&raw(64))),
        ("maximum1024".into(), bytes(&raw(1024))),
        ("empty0".into(), bytes(&[])),
        ("nativeEnabled".into(), json!(true)),
        ("scalarEnabled".into(), json!(true)),
    ]);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let mut claim = prepare(&plan, &supplied, &initial, params, address).unwrap();
    relation.classify_constants(&claim);
    let width = |name: &str| relation.find(&format!("constrain_bits {name} 8"));

    let alone = [("maximum1024", 1023)];
    for (input, length) in [("wide64", 64), ("maximum1024", 1024)] {
        let start = relation.offset("private_input", &format!("%input_{input}_byte_0"));
        for byte in (0..length).filter(|byte| !alone.contains(&(input, *byte))) {
            let limb = byte / 31 * 31;
            let mut altered = claim.preimage.clone();
            let packed = start + limb..start + (limb + 31).min(length);
            alias_byte(&mut altered.private_transcript[packed], byte - limb);
            let name = format!("%input_{input}_byte_{byte}");
            relation.refused_only_by(width(&name), &mut claim, &altered, &name);
        }
    }
    for (input, byte) in alone {
        let name = format!("%input_{input}_byte_{byte}");
        let altered =
            relation.with_input(&claim.preimage, "private_input", &name, &[Fr::from(256u64)]);
        relation.refused_again(&[width(&name)], BYTES, &altered, &name);
    }
    for name in ["%input_nativeEnabled", "%input_scalarEnabled"] {
        let disabled =
            relation.with_input(&claim.preimage, "private_input", name, &[Fr::from(0u64)]);
        let enabled = relation.find(&format!("assert {name}"));
        relation.refused_only_by(enabled, &mut claim, &disabled, name);
        // The executor reads an asserted value as a boolean. The circuit only checks for zero.
        let two = relation.with_input(&claim.preimage, "private_input", name, &[Fr::from(2u64)]);
        let boolean = relation.find(&format!("constrain_to_boolean {name}"));
        relation.bound_in_the_system(boolean, &claim, &two, &[]);
    }
    relation.assert_classes(&Classes {
        noticed: 64 + 1023 + 2,
        system_only: 2,
        repeated: 1,
        ..Classes::default()
    });
}
