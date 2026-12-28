#[path = "common/exact.rs"]
mod exact;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Expr, Plan, Value, artifacts, check, create_state, load_circuit, prepare,
};
use num_bigint::BigUint;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

fn load(directory: &std::path::Path, entry: &str) -> Result<(Plan, CheckedCircuit, Json)> {
    let stem = format!("TwoByteUintCodec.{entry}");
    let plan_bytes = fs::read(directory.join(format!("{stem}.impact.json")))?;
    let relation_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
    let plan_json = serde_json::from_slice(&plan_bytes)?;
    Ok((
        serde_json::from_slice(&plan_bytes)?,
        load_circuit(relation_bytes.as_slice())?,
        plan_json,
    ))
}

#[test]
#[ignore = "requires fresh TwoByteUintCodec artifacts in NOCTIUM_TWO_BYTE_UINT_CODEC_DIR"]
fn two_byte_uint_codec_matches_compact_and_checks_bounds() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_TWO_BYTE_UINT_CODEC_DIR")?);
    let oracle: Json = serde_json::from_str(include_str!(
        "../../tests/two-byte-uint-codec-evidence.json"
    ))?;
    assert_eq!(oracle["compiler"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["outputType"], "Uint<0..257>");
    assert_eq!(oracle["accepted"].as_array().unwrap().len(), 2);
    assert_eq!(
        oracle["invalidBytes"],
        json!([[0, 0, 1, 1], [0, 0, 255, 1], [1, 0, 255, 0], [0, 1, 255, 0]])
    );
    assert_eq!(oracle["numeric257Rejected"], true);
    assert_eq!(oracle["shortCompileStatus"], 255);
    assert_eq!(oracle["shortTargetOutputs"], 0);
    assert!(
        oracle["shortDiagnostic"]
            .as_str()
            .unwrap()
            .contains("actual serialized size 4 exceeds specified length 3")
    );
    assert_eq!(
        oracle["sourceSha256"],
        artifacts::digest(include_bytes!(
            "../../tests/compact/TwoByteUintCodec.compact"
        ))
    );

    let (encode, encode_relation, encode_json) = load(&directory, "encode")?;
    let (decode, decode_relation, decode_json) = load(&directory, "decode")?;
    for plan in [&encode_json, &decode_json] {
        assert_eq!(plan["target"], "midnight-ledger-10-zkir-4.0.0-rc.2");
        assert_eq!(plan["targetProfile"]["ledger"], "10.1.0.0-rc.2");
        assert_eq!(plan["targetProfile"]["zkir"], "4.0.0-rc.2");
    }
    assert_eq!(encode.circuit.inputs[0].ty, "UIntRange<257>");
    assert_eq!(encode.returns[0].ty, "Bytes<4>");
    assert_eq!(encode.returns[1].ty, "UIntRange<257>");
    assert_eq!(decode.circuit.inputs[0].ty, "Bytes<4>");
    assert_eq!(decode.returns[0].ty, "UIntRange<257>");
    let encode_state = create_state(&encode, &BTreeMap::new())?;
    let decode_state = create_state(&decode, &BTreeMap::new())?;
    let encode_input = |value: &str| BTreeMap::from([("value".into(), json!(value))]);
    let decode_input =
        |bytes: Vec<u8>| BTreeMap::from([("wire".into(), json!({"kind":"bytes","values":bytes}))]);

    for accepted in oracle["accepted"].as_array().unwrap() {
        let value = accepted["input"].as_str().unwrap();
        let bytes: Vec<u8> = accepted["wire"]
            .as_array()
            .unwrap()
            .iter()
            .map(|v| v.as_u64().unwrap() as u8)
            .collect();
        let encoded = prepare(
            &encode,
            &encode_input(value),
            &encode_state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(
            check(&encoded, &encode_relation)?,
            encoded.activity_schedule
        );
        assert_eq!(
            encoded.returns_json()["wire"],
            json!({"kind":"bytes","values":bytes})
        );
        assert_eq!(encoded.returns_json()["decodedValue"], value);
        assert_eq!(
            encoded.returns()[1].1,
            Value::UInt {
                number: BigUint::from(value.parse::<u16>()?),
                maximum: BigUint::from(256u16),
            }
        );
        let decoded = prepare(
            &decode,
            &decode_input(bytes),
            &decode_state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(
            check(&decoded, &decode_relation)?,
            decoded.activity_schedule
        );
        assert_eq!(decoded.returns_json()["decodedValue"], value);
    }

    let admission_error = prepare(
        &encode,
        &encode_input("257"),
        &encode_state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .err()
    .expect("numeric 257 must fail typed input admission");
    assert_eq!(
        format!("{admission_error:#}"),
        "invalid input 'value': unsigned value outside declared type"
    );
    for bytes in [[0, 0, 1, 1], [0, 0, 255, 1], [1, 0, 255, 0], [0, 1, 255, 0]] {
        exact::refused(
            prepare(
                &decode,
                &decode_input(bytes.to_vec()),
                &decode_state,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            ),
            if bytes[..2] == [0, 0] {
                "unsigned value outside declared type"
            } else {
                "helper assertion failed"
            },
        );
    }

    let original = prepare(
        &encode,
        &encode_input("256"),
        &encode_state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    let mut changed_plan = encode.clone();
    changed_plan.returns[1].expression = Expr::Uint {
        maximum: "256".into(),
        value: "255".into(),
    };
    let changed = prepare(
        &changed_plan,
        &encode_input("256"),
        &encode_state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_ne!(changed.returns_json(), original.returns_json());
    exact::refused(
        check(&changed, &encode_relation),
        "native circuit assertion or preimage check failed",
    );
    Ok(())
}
