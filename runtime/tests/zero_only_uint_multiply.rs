#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, Value, check, create_state, load_circuit, max_uint, prepare};
use refusal::refused;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CompactOracle {
    compiler: String,
    runtime: String,
    zero_only_result_maximum: u8,
    cases: [CompactCase; 2],
    widened: String,
    widened_zero: String,
    admission: CompactAdmission,
}

#[derive(Deserialize)]
struct CompactCase {
    value: String,
    result: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CompactAdmission {
    compare_value: String,
    compare_diagnostic: String,
    widen_factor: String,
    widen_diagnostic: String,
}

#[test]
#[ignore = "requires fresh ZeroOnlyUintMultiply artifacts and compact.json in NOCTIUM_ZERO_ONLY_UINT_MULTIPLY_DIR"]
fn zero_only_product_retains_exact_bound_in_native_relation() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_ZERO_ONLY_UINT_MULTIPLY_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    assert_eq!(oracle.zero_only_result_maximum, 0);
    let maximum = max_uint();
    let maximum_text = maximum.to_str_radix(10);
    assert_eq!(oracle.cases[0].value, "0");
    assert_eq!(oracle.cases[1].value, maximum_text);
    assert_eq!(oracle.cases[0].result, "0");
    assert_eq!(oracle.cases[1].result, "0");
    assert_eq!(oracle.widened_zero, "0");
    let invalid_compare = (&maximum + 1u8).to_str_radix(10);
    assert_eq!(oracle.admission.compare_value, invalid_compare);
    assert_eq!(
        oracle.admission.compare_diagnostic,
        format!(
            "CompactError: type error: compare argument 1 at ZeroOnlyUintMultiply.compact line 4 char 1; expected value of type Uint<0..{invalid_compare}> but received {invalid_compare}n"
        )
    );
    assert_eq!(oracle.admission.widen_factor, "4");
    assert_eq!(
        oracle.admission.widen_diagnostic,
        "CompactError: type error: widen argument 2 at ZeroOnlyUintMultiply.compact line 8 char 1; expected value of type Uint<0..4> but received 4n"
    );

    let stem = "ZeroOnlyUintMultiply.compare";
    let plan_json: Json =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let plan: Plan = serde_json::from_value(plan_json.clone())?;
    let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert_eq!(
        plan.circuit.inputs[0].ty,
        format!("UIntRange<{}>", &maximum + 1u8)
    );
    assert_eq!(plan.circuit.inputs[1].ty, "UIntRange<1>");
    assert_eq!(plan.circuit.outputs[0].ty, "UIntRange<1>");
    assert_eq!(plan.returns[0].ty, "UIntRange<1>");
    assert_eq!(
        plan_json["circuit"]["outputs"][0]["expression"]["maximum"],
        "0"
    );
    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |value: &str, zero: &str| {
        prepare(
            &plan,
            &BTreeMap::from([("value".into(), json!(value)), ("zero".into(), json!(zero))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    refused(
        execute(&maximum_text, "1"),
        "invalid input 'zero': unsigned value outside declared type",
    );
    assert_eq!(
        execute(&invalid_compare, "0")
            .err()
            .expect("invalid compare operand")
            .to_string(),
        "invalid input 'value'"
    );
    for case in &oracle.cases {
        let execution = execute(&case.value, "0")?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), json!("0"))])
        );
        assert_eq!(
            execution.returns(),
            &[(
                "result".into(),
                Value::UInt {
                    number: 0u8.into(),
                    maximum: 0u8.into(),
                }
            )]
        );
        let mut changed = execution.preimage.clone();
        assert_eq!(changed.private_transcript.len(), 2);
        changed.private_transcript[1] = Fr::from(1u64);
        refused(
            changed.check(relation.as_ir()),
            "Equality constraint failed",
        );
    }

    let widened_stem = "ZeroOnlyUintMultiply.widen";
    let widened_plan: Plan = serde_json::from_reader(File::open(
        directory.join(format!("{widened_stem}.impact.json")),
    )?)?;
    let widened_relation =
        load_circuit(File::open(directory.join(format!("{widened_stem}.zkir")))?)?;
    assert_eq!(widened_plan.returns[0].ty, "Native");
    let widened_state = create_state(&widened_plan, &BTreeMap::new())?;
    let widen = |value: &str, factor: &str| {
        prepare(
            &widened_plan,
            &BTreeMap::from([
                ("value".into(), json!(value)),
                ("factor".into(), json!(factor)),
            ]),
            &widened_state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    assert_eq!(
        widen("0", &oracle.admission.widen_factor)
            .err()
            .expect("invalid widen operand")
            .to_string(),
        "invalid input 'factor'"
    );
    let widened_zero = widen(&maximum_text, "0")?;
    assert_eq!(
        check(&widened_zero, &widened_relation)?,
        widened_zero.activity_schedule
    );
    assert_eq!(
        widened_zero.returns_json(),
        BTreeMap::from([("result".into(), json!(oracle.widened_zero))])
    );
    assert_eq!(
        widened_zero.returns(),
        &[("result".into(), Value::Native(Fr::from(0u8)))]
    );
    let widened_execution = widen(&maximum_text, "3")?;
    assert_eq!(
        check(&widened_execution, &widened_relation)?,
        widened_execution.activity_schedule
    );
    assert_eq!(
        widened_execution.returns_json(),
        BTreeMap::from([("result".into(), json!(oracle.widened))])
    );
    Ok(())
}
