use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, Value, artifacts, check, create_state, load_circuit, prepare};
use num_bigint::BigUint;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

const PLAN: &[u8] =
    include_bytes!("fixtures/field-zero-range-cast/321/FieldZeroRangeCast.narrow.impact.json");
const RELATION: &[u8] =
    include_bytes!("fixtures/field-zero-range-cast/321/FieldZeroRangeCast.narrow.zkir");
const ORACLE: &str = include_str!("fixtures/field-zero-range-cast/compact.json");
const LEAN_SOURCE: &[u8] = include_bytes!("../../tests/FieldZeroRangeCast.lean");
const COMPACT_SOURCE: &[u8] = include_bytes!("../../tests/compact/FieldZeroRangeCast.compact");

#[test]
fn field_zero_range_cast_binds_exclusive_bound_one() -> Result<()> {
    let oracle: Json = serde_json::from_str(ORACLE)?;
    assert_eq!(oracle["compiler"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["sourceSha256"], artifacts::digest(COMPACT_SOURCE));
    assert_eq!(oracle["inputType"], "Field");
    assert_eq!(oracle["outputType"], "Uint<0..1>");
    assert_eq!(oracle["exclusiveBound"], "1");
    assert_eq!(oracle["acceptedInput"], "0");
    assert_eq!(oracle["acceptedOutput"], "0");
    assert_eq!(oracle["rejectedInput"], "1");
    assert_eq!(oracle["rejectionCategory"], "CompactError");
    assert!(
        oracle["rejectionMessage"]
            .as_str()
            .unwrap()
            .contains("1 is greater than 0")
    );
    assert_eq!(
        artifacts::digest(LEAN_SOURCE),
        "f886848fca5e52c5327abba56b278cf4c80183aa01b57cbab62f3c87f50b482f"
    );
    assert_eq!(
        artifacts::digest(PLAN),
        "5a81db7ec298d26bf7fec125c4789c380a8764068849ca8bf1101c9bfca8954c"
    );
    assert_eq!(
        artifacts::digest(RELATION),
        "8418e8a7d362d03a1b0ed85bcdf7e7443acad0123ac699be4b5af00da5fa1e37"
    );

    let plan_json: Json = serde_json::from_slice(PLAN)?;
    assert_eq!(plan_json["target"], "midnight-ledger-10-zkir-4.0.0-rc.2");
    assert_eq!(plan_json["targetProfile"]["ledger"], "10.1.0.0-rc.2");
    assert_eq!(plan_json["targetProfile"]["zkir"], "4.0.0-rc.2");
    let plan: Plan = serde_json::from_slice(PLAN)?;
    assert_eq!(plan.circuit.inputs.len(), 1);
    assert_eq!(plan.circuit.inputs[0].name, "value");
    assert_eq!(plan.circuit.inputs[0].ty, "Native");
    assert_eq!(plan.circuit.inputs[0].visibility, "public");
    assert_eq!(plan.returns.len(), 1);
    assert_eq!(plan.returns[0].name, "result");
    assert_eq!(plan.returns[0].ty, "UIntRange<1>");
    let relation_json: Json = serde_json::from_slice(RELATION)?;
    assert_eq!(relation_json["instructions"][0]["op"], "public_input");
    assert_eq!(relation_json["instructions"][1]["op"], "constrain_eq");
    assert_eq!(relation_json["instructions"][1]["b"], "0x00");
    let relation = load_circuit(RELATION)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let inputs = |value: u8| BTreeMap::from([("value".into(), json!(value.to_string()))]);
    let accepted = prepare(
        &plan,
        &inputs(0),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&accepted, &relation)?, accepted.activity_schedule);
    assert_eq!(
        accepted.returns(),
        &[(
            "result".into(),
            Value::UInt {
                number: BigUint::from(0u8),
                maximum: BigUint::from(0u8)
            }
        )]
    );
    assert_eq!(
        accepted.returns_json(),
        BTreeMap::from([("result".into(), json!("0"))])
    );

    let host_rejection = prepare(
        &plan,
        &inputs(1),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .err()
    .expect("Field 1 passed zero-only narrowing");
    assert!(format!("{host_rejection:#}").contains("unsigned value outside declared type"));

    assert!(accepted.preimage.inputs.is_empty());
    // The selected plan pushes the public value and checks its typed return.
    // Both operation encodings carry the same bound public input.
    assert_eq!(accepted.preimage.public_transcript_inputs.len(), 9);
    assert_eq!(
        accepted.preimage.public_transcript_inputs[4],
        Fr::from(0u64)
    );
    assert_eq!(
        accepted.preimage.public_transcript_inputs[8],
        Fr::from(0u64)
    );
    let mut changed = accepted.preimage.clone();
    changed.public_transcript_inputs[4] = Fr::from(1u64);
    changed.public_transcript_inputs[8] = Fr::from(1u64);
    let rejection = changed
        .check(relation.as_ir())
        .expect_err("changed bound public input accepted");
    assert!(format!("{rejection:#}").contains("Public transcript input mismatch"));
    Ok(())
}
