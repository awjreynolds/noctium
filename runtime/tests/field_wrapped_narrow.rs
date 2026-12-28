#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, Value, artifacts, check, create_state, load_circuit, prepare};
use num_bigint::BigUint;
use refusal::refused_in;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use std::str::FromStr;

const PLAN: &[u8] =
    include_bytes!("fixtures/field-wrapped-narrow/321/FieldWrappedNarrow.narrow.impact.json");
const RELATION: &[u8] =
    include_bytes!("fixtures/field-wrapped-narrow/321/FieldWrappedNarrow.narrow.zkir");
const ORACLE: &str = include_str!("fixtures/field-wrapped-narrow/compact.json");
const LEAN_SOURCE: &[u8] = include_bytes!("../../tests/FieldWrappedNarrow.lean");
const COMPACT_SOURCE: &[u8] = include_bytes!("../../tests/compact/FieldWrappedNarrow.compact");

#[test]
fn wrapped_field_sum_narrows_to_exclusive_eleven() -> Result<()> {
    let oracle: Json = serde_json::from_str(ORACLE)?;
    assert_eq!(oracle["compiler"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["sourceSha256"], artifacts::digest(COMPACT_SOURCE));
    assert_eq!(
        artifacts::digest(LEAN_SOURCE),
        "d24d6505886475b1f1523a0fe393eb49449ce3c8077668cc2bc98aebac78b688"
    );
    assert_eq!(
        artifacts::digest(ORACLE.as_bytes()),
        "0332adb2777c48176fdf52872a46cbe59e8e7cfb1b77b99001966d10b1425778"
    );
    assert_eq!(
        artifacts::digest(PLAN),
        "87d93106a1f294cf65ebc6007b14899047aedb21913beb03e6d2e38f1c86c533"
    );
    assert_eq!(
        artifacts::digest(RELATION),
        "f9f084a706f7df8cda5872d1f9cde90e90240fad4fc878d55e6d9bb92bfaeb8c"
    );
    assert_eq!(oracle["outputType"], "Uint<0..11>");
    assert_eq!(oracle["accepted"].as_array().unwrap().len(), 2);
    assert_eq!(oracle["rejected"].as_array().unwrap().len(), 2);
    for rejected in oracle["rejected"].as_array().unwrap() {
        assert_eq!(rejected["category"], "CompactError");
        assert!(
            rejected["message"]
                .as_str()
                .unwrap()
                .contains("11 is greater than 10")
        );
    }

    let modulus = BigUint::from_str(oracle["modulus"].as_str().unwrap())?;
    assert_eq!(
        modulus.to_string(),
        "52435875175126190479447740508185965837690552500527637822603658699938581184513"
    );
    let plan_json: Json = serde_json::from_slice(PLAN)?;
    assert_eq!(plan_json["target"], "midnight-ledger-10-zkir-4.0.0-rc.2");
    assert_eq!(plan_json["targetProfile"]["ledger"], "10.1.0.0-rc.2");
    assert_eq!(plan_json["targetProfile"]["zkir"], "4.0.0-rc.2");
    let plan: Plan = serde_json::from_slice(PLAN)?;
    assert_eq!(plan.circuit.inputs.len(), 2);
    assert_eq!(plan.circuit.inputs[0].ty, "Native");
    assert_eq!(plan.circuit.inputs[1].ty, "Native");
    assert_eq!(plan.returns.len(), 1);
    assert_eq!(plan.returns[0].ty, "UIntRange<11>");
    let relation_json: Json = serde_json::from_slice(RELATION)?;
    assert_eq!(relation_json["instructions"][2]["op"], "add");
    assert_eq!(relation_json["instructions"][3]["op"], "constrain_bits");
    assert_eq!(relation_json["instructions"][4]["op"], "less_than");
    assert_eq!(relation_json["instructions"][4]["b"], "0x0b");
    assert_eq!(relation_json["instructions"][5]["op"], "assert");
    let relation = load_circuit(RELATION)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let inputs = |left: &str, right: &str| {
        BTreeMap::from([("left".into(), json!(left)), ("right".into(), json!(right))])
    };

    for accepted in oracle["accepted"].as_array().unwrap() {
        let left = accepted["left"].as_str().unwrap();
        let right = accepted["right"].as_str().unwrap();
        let result = accepted["result"].as_str().unwrap();
        let prepared = prepare(
            &plan,
            &inputs(left, right),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&prepared, &relation)?, prepared.activity_schedule);
        assert_eq!(
            prepared.returns(),
            &[(
                "result".into(),
                Value::UInt {
                    number: BigUint::from_str(result)?,
                    maximum: BigUint::from(10u8),
                }
            )]
        );
        assert_eq!(
            prepared.returns_json(),
            BTreeMap::from([("result".into(), json!(result))])
        );
    }

    for rejected in oracle["rejected"].as_array().unwrap() {
        let left = rejected["left"].as_str().unwrap();
        let right = rejected["right"].as_str().unwrap();
        let error = prepare(
            &plan,
            &inputs(left, right),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .err()
        .expect("out-of-range Field sum accepted");
        assert!(format!("{error:#}").contains("unsigned value outside declared type"));
    }

    let bound_inputs = inputs(&(modulus - BigUint::from(1u8)).to_string(), "11");
    let original = prepare(
        &plan,
        &bound_inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    // Replace the accepted return with a different value that still fits UIntRange<11>.
    let mut changed_plan = plan.clone();
    changed_plan.returns[0].expression = Expr::Uint {
        maximum: "10".into(),
        value: "9".into(),
    };
    let changed = prepare(
        &changed_plan,
        &bound_inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_ne!(changed.returns_json(), original.returns_json());
    assert_ne!(
        changed.preimage.communications_commitment,
        original.preimage.communications_commitment
    );
    refused_in(
        "changed in-range result accepted",
        changed.preimage.check(relation.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
