#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, check, create_state, prepare, zkir::IrSource};
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh ZeroOnlyUintCodec artifacts in NOCTIUM_ZERO_ONLY_UINT_CODEC_DIR"]
fn zero_only_uint_exact_and_padded_wire_match_compact() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ZERO_ONLY_UINT_CODEC_DIR")
            .expect("NOCTIUM_ZERO_ONLY_UINT_CODEC_DIR"),
    );
    let oracle: Value = serde_json::from_str(include_str!(
        "../../tests/zero-only-uint-codec-evidence.json"
    ))?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.36.1 (7fa3a117c")
    );
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["inputType"], "Uint<0..1>");
    assert_eq!(oracle["exclusiveBound"], "1");
    assert_eq!(
        oracle["outputTypes"],
        json!(["Bytes<0>", "Uint<0..1>", "Bytes<2>", "Uint<0..1>"])
    );
    assert_eq!(oracle["exact"], json!([]));
    assert_eq!(oracle["exactDecoded"], "0");
    assert_eq!(oracle["padded"], json!([0, 0]));
    assert_eq!(oracle["paddedDecoded"], "0");
    assert_eq!(oracle["nonzeroTrailingBytes"], json!([9, 7]));
    assert_eq!(oracle["nonzeroTrailingDecoded"], "0");
    assert_eq!(oracle["value1Rejected"], true);
    assert_eq!(oracle["boolRejected"], true);

    let metadata: Value = serde_json::from_reader(File::open(directory.join("noctium.json"))?)?;
    let entries = metadata["contracts"][0]["entrypoints"].as_array().unwrap();
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0]["name"], "inspect");
    assert_eq!(entries[1]["name"], "decodePadded");
    let load = |entry: &str| -> Result<(Plan, IrSource)> {
        let stem = format!("ZeroOnlyUintCodec.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
            IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?,
        ))
    };
    let (plan, relation) = load("inspect")?;
    assert_eq!(plan.circuit.inputs.len(), 1);
    assert_eq!(plan.circuit.inputs[0].name, "value");
    assert_eq!(plan.circuit.inputs[0].ty, "UIntRange<1>");
    assert_eq!(
        plan.returns
            .iter()
            .map(|ret| ret.ty.as_str())
            .collect::<Vec<_>>(),
        ["Bytes<0>", "UIntRange<1>", "Bytes<2>", "UIntRange<1>"]
    );
    let state = create_state(&plan, &BTreeMap::new())?;
    let run = |input: Value| {
        prepare(
            &plan,
            &BTreeMap::from([("value".into(), input)]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let execution = run(json!("0"))?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json()["exactResult"],
        json!({"kind":"bytes","values":[]})
    );
    assert_eq!(execution.returns_json()["decodedResult"], "0");
    assert_eq!(
        execution.returns_json()["paddedResult"],
        json!({"kind":"bytes","values":[0,0]})
    );
    assert_eq!(execution.returns_json()["paddedDecodedResult"], "0");
    assert!(
        run(json!("1")).is_err(),
        "value 1 passed the zero-only bound"
    );
    assert!(
        run(json!(true)).is_err(),
        "Bool passed the unsigned input boundary"
    );

    let (decode_plan, decode_relation) = load("decodePadded")?;
    assert_eq!(decode_plan.circuit.inputs[0].ty, "Bytes<2>");
    assert_eq!(decode_plan.returns[0].ty, "UIntRange<1>");
    let decode_state = create_state(&decode_plan, &BTreeMap::new())?;
    let decoded = prepare(
        &decode_plan,
        &BTreeMap::from([("frame".into(), json!({"kind":"bytes","values":[9,7]}))]),
        &decode_state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(
        check(&decoded, &decode_relation)?,
        decoded.activity_schedule
    );
    assert_eq!(decoded.returns_json()["result"], "0");
    Ok(())
}
