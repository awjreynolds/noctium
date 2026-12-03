#![cfg(feature = "zkir-321")]

use anyhow::{Context, Result};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{artifacts, check, create_state, prepare, zkir::IrSource, Plan, Value};
use num_bigint::BigUint;
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, fs, path::PathBuf, str::FromStr};

#[test]
#[ignore = "requires fresh FieldUInt128Narrow artifacts in NOCTIUM_FIELD_UINT128_NARROW_DIR"]
fn field_narrows_to_exact_uint128_boundary() -> Result<()> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let directory = PathBuf::from(std::env::var("NOCTIUM_FIELD_UINT128_NARROW_DIR")?);
    let receipt: Json = serde_json::from_slice(&fs::read(
        root.join("tests/field-uint128-narrow-evidence.json"),
    )?)?;
    let oracle: Json = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
    assert_eq!(oracle["compiler"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["outputType"], "Uint<128>");
    assert_eq!(oracle["rejected"]["category"], "CompactError");
    assert_eq!(oracle["rejected"]["message"],
        "FieldUInt128Narrow.compact line 5 char 10: cast from Field or Uint value to smaller Uint value failed: 340282366920938463463374607431768211456 is greater than 340282366920938463463374607431768211455");

    let source_hashes = &receipt["sourceSha256"];
    for (name, relative) in [
        ("FieldUInt128Narrow.lean", "tests/FieldUInt128Narrow.lean"),
        (
            "FieldUInt128Narrow.compact",
            "tests/compact/FieldUInt128Narrow.compact",
        ),
        (
            "field-uint128-narrow.mjs",
            "tests/compact/field-uint128-narrow.mjs",
        ),
        (
            "field_uint128_narrow.rs",
            "runtime/tests/field_uint128_narrow.rs",
        ),
    ] {
        let bytes = fs::read(root.join(relative))?;
        assert_eq!(artifacts::digest(&bytes), source_hashes[name]);
    }
    assert_eq!(
        oracle["sourceSha256"],
        source_hashes["FieldUInt128Narrow.compact"]
    );
    let plan_bytes = fs::read(directory.join("FieldUInt128Narrow.narrow.impact.json"))?;
    let relation_bytes = fs::read(directory.join("FieldUInt128Narrow.narrow.zkir"))?;
    assert_eq!(
        artifacts::digest(&plan_bytes),
        receipt["artifactSha256"]["FieldUInt128Narrow.narrow.impact.json"]
    );
    assert_eq!(
        artifacts::digest(&relation_bytes),
        receipt["artifactSha256"]["FieldUInt128Narrow.narrow.zkir"]
    );
    for name in ["noctium.json", "compact.json"] {
        assert_eq!(
            artifacts::digest(&fs::read(directory.join(name))?),
            receipt["artifactSha256"][name]
        );
    }
    let plan_json: Json = serde_json::from_slice(&plan_bytes)?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let relation_json: Json = serde_json::from_slice(&relation_bytes)?;
    let relation = IrSource::load(relation_bytes.as_slice())?;
    assert_eq!(plan_json["target"], "midnight-ledger-9-zkir-3.2.1");
    assert_eq!(plan_json["targetProfile"]["ledger"], "9.1.0.1");
    assert_eq!(plan_json["targetProfile"]["zkir"], "3.2.1");
    assert_eq!(plan.circuit.inputs.len(), 1);
    assert_eq!(plan.circuit.inputs[0].ty, "Native");
    assert_eq!(
        plan.circuit.outputs[0].ty,
        "UIntRange<340282366920938463463374607431768211456>"
    );
    assert_eq!(plan.returns.len(), 1);
    assert_eq!(
        plan.returns[0].ty,
        "UIntRange<340282366920938463463374607431768211456>"
    );
    assert_eq!(relation_json["instructions"][1]["op"], "constrain_bits");
    assert_eq!(relation_json["instructions"][1]["bits"], 128);

    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |value: &str| {
        prepare(
            &plan,
            &BTreeMap::from([("value".into(), json!(value))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let maximum = BigUint::from_str("340282366920938463463374607431768211455")?;
    assert_eq!(
        oracle["accepted"]
            .as_array()
            .context("accepted array")?
            .len(),
        3
    );
    for (accepted, expected) in oracle["accepted"].as_array().unwrap().iter().zip([
        "0",
        "170141183460469231731687303715884105728",
        "340282366920938463463374607431768211455",
    ]) {
        let value = accepted["value"].as_str().context("value string")?;
        assert_eq!(value, expected);
        assert_eq!(accepted["result"], value);
        let execution = execute(value)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), json!(value))])
        );
        assert_eq!(
            execution.returns(),
            &[(
                "result".into(),
                Value::UInt {
                    number: BigUint::from_str(value)?,
                    maximum: maximum.clone(),
                }
            )]
        );
    }
    let rejected = oracle["rejected"]["value"]
        .as_str()
        .context("rejected value")?;
    assert_eq!(rejected, "340282366920938463463374607431768211456");
    let error = execute(rejected)
        .err()
        .context("2^128 unexpectedly prepared")?;
    assert!(format!("{error:#}").contains("unsigned value outside declared type"));
    Ok(())
}
