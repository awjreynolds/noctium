#[path = "common/refusal.rs"]
mod refusal;
#[path = "common/wire_frames.rs"]
mod wire_frames;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{CheckedCircuit, Plan, check, create_state, load_circuit, prepare};
use refusal::refused_in;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use wire_frames::wire_frames;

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
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["inputType"], "Uint<0..1>");
    assert_eq!(oracle["exclusiveBound"], "1");
    assert_eq!(
        oracle["outputTypes"],
        json!(["Bytes<2>", "Uint<0..1>", "Bytes<4>", "Uint<0..1>"])
    );
    assert_eq!(oracle["exact"], json!([0, 0]));
    assert_eq!(oracle["exactDecoded"], "0");
    assert_eq!(oracle["padded"], json!([0, 0, 0, 0]));
    assert_eq!(oracle["paddedDecoded"], "0");
    assert_eq!(oracle["nonzeroTrailingBytes"], json!([0, 0, 9, 7]));
    assert_eq!(oracle["nonzeroTrailingDecoded"], "0");
    assert_eq!(oracle["value1Rejected"], true);
    assert_eq!(oracle["boolRejected"], true);
    assert_eq!(oracle["otherVersionRejected"], true);

    let metadata: Value = serde_json::from_reader(File::open(directory.join("noctium.json"))?)?;
    let entries = metadata["contracts"][0]["entrypoints"].as_array().unwrap();
    assert_eq!(entries.len(), 2);
    assert_eq!(entries[0]["name"], "inspect");
    assert_eq!(entries[1]["name"], "decodePadded");
    let load = |entry: &str| -> Result<(Plan, CheckedCircuit)> {
        let stem = format!("ZeroOnlyUintCodec.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
            load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?,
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
        ["Bytes<2>", "UIntRange<1>", "Bytes<4>", "UIntRange<1>"]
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
        json!({"kind":"bytes","values":[0,0]})
    );
    assert_eq!(execution.returns_json()["decodedResult"], "0");
    assert_eq!(
        execution.returns_json()["paddedResult"],
        json!({"kind":"bytes","values":[0,0,0,0]})
    );
    assert_eq!(execution.returns_json()["paddedDecodedResult"], "0");
    refused_in(
        "value 1 passed the zero-only bound",
        run(json!("1")),
        "invalid input 'value': unsigned value outside declared type",
    );
    refused_in(
        "Bool passed the unsigned input boundary",
        run(json!(true)),
        "invalid input 'value': unsigned input requires decimal string",
    );

    let (decode_plan, decode_relation) = load("decodePadded")?;
    assert_eq!(decode_plan.circuit.inputs[0].ty, "Bytes<4>");
    assert_eq!(decode_plan.returns[0].ty, "UIntRange<1>");
    let decode_state = create_state(&decode_plan, &BTreeMap::new())?;
    let decode = |frame: &[u8]| {
        prepare(
            &decode_plan,
            &BTreeMap::from([("frame".into(), json!({"kind":"bytes","values":frame}))]),
            &decode_state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let (accepted, padded_frames) = wire_frames("zeroUInt")?;
    let decoded = decode(&accepted)?;
    assert_eq!(
        check(&decoded, &decode_relation)?,
        decoded.activity_schedule
    );
    assert_eq!(decoded.returns_json()["result"], "0");
    for padded in padded_frames
        .iter()
        .map(Vec::as_slice)
        .chain([&[0, 0, 9, 7][..]])
    {
        refused_in(
            "nonzero padding was decoded",
            decode(padded),
            "helper assertion failed",
        );
    }
    refused_in(
        "another version was decoded",
        decode(&[0, 1, 0, 0]),
        "helper assertion failed",
    );
    Ok(())
}
