#[path = "common/refusal.rs"]
mod refusal;
#[path = "common/wire_frames.rs"]
mod wire_frames;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{CheckedCircuit, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;
use wire_frames::wire_frames;

fn artifact_root() -> Result<PathBuf> {
    Ok(std::env::var("NOCTIUM_FRAMED_RECORD_VECTOR_CODEC_DIR")?.into())
}

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes","values":value})
}

fn readings() -> Json {
    json!({"kind":"vector","items":[
        {"kind":"struct","id":"FramedRecordVectorCodec.Reading","fields":[
            {"name":"active","value":{"kind":"bool","value":true}},
            {"name":"count","value":{"kind":"uint","maximum":"65535","value":"258"}}
        ]},
        {"kind":"struct","id":"FramedRecordVectorCodec.Reading","fields":[
            {"name":"active","value":{"kind":"bool","value":false}},
            {"name":"count","value":{"kind":"uint","maximum":"65535","value":"513"}}
        ]}
    ]})
}

fn reading_inputs() -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("readings.0.active".into(), json!("1")),
        ("readings.0.count".into(), json!("258")),
        ("readings.1.active".into(), json!("0")),
        ("readings.1.count".into(), json!("513")),
    ])
}

fn load(root: &std::path::Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let name = format!("FramedRecordVectorCodec.Codec.{entry}");
    let plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    Ok((plan, circuit))
}

fn run(plan: &Plan, inputs: BTreeMap<String, Json>) -> Result<noctium_runtime::Execution> {
    prepare(
        plan,
        &inputs,
        &create_state(plan, &BTreeMap::new())?,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

#[test]
#[ignore = "requires fresh FramedRecordVectorCodec Lean artifacts"]
fn framed_record_vector_matches_compact_and_rejects_changed_binding() -> Result<()> {
    let root = artifact_root()?;
    let (canonical, padded_frames) = wire_frames("readings")?;
    let expected = readings();

    let (encode_plan, encode_circuit) = load(&root, "encodeReadings")?;
    let encoded = run(&encode_plan, reading_inputs())?;
    check(&encoded, &encode_circuit)?;
    assert_eq!(encoded.returns_json()["encoding"], bytes(&canonical));

    let mut oversized = reading_inputs();
    oversized.insert("readings.0.count".into(), json!("65536"));
    refused(
        run(&encode_plan, oversized),
        "unsigned value outside declared type",
    );

    let (transcode_plan, transcode_circuit) = load(&root, "transcode")?;
    let transcode = |frame: &[u8]| {
        run(
            &transcode_plan,
            BTreeMap::from([("frame".into(), bytes(frame))]),
        )
    };
    let result = transcode(&canonical)?;
    check(&result, &transcode_circuit)?;
    assert_eq!(result.returns_json()["encoding"], bytes(&canonical));
    for padded in &padded_frames {
        refused(transcode(padded), "unsigned value outside declared type");
    }
    refused(
        transcode(&canonical[..8]),
        "invalid input 'frame': byte input length mismatch",
    );
    refused(
        transcode(&[0, 0, 1, 2, 1, 0, 1, 2, 0, 0]),
        "invalid input 'frame': byte input length mismatch",
    );
    refused(
        transcode(&[0, 1, 1, 2, 1, 0, 1, 2, 0]),
        "helper assertion failed",
    );
    refused(
        transcode(&[0, 0, 2, 2, 1, 0, 1, 2, 0]),
        "unsigned value outside declared type",
    );

    let (decode_plan, decode_circuit) = load(&root, "decodeReadings")?;
    let inputs = BTreeMap::from([("frame".into(), bytes(&canonical))]);
    let mut decoded = run(&decode_plan, inputs.clone())?;
    check(&decoded, &decode_circuit)?;
    assert_eq!(decoded.returns_json()["readings"], expected);
    // The fourth byte is the low byte of the first count. The last byte is only padding.
    assert_eq!(decoded.preimage.private_transcript[3], Fr::from(2u64));
    decoded.preimage.private_transcript[3] = Fr::from(3u64);
    refused(
        decoded.preimage.check(decode_circuit.as_ir()),
        "Communications commitment mismatch",
    );

    let mut wrong_binding = decode_plan;
    wrong_binding.return_views[0].fields.swap(0, 1);
    refused(
        run(&wrong_binding, inputs),
        "composite return fields are out of order",
    );
    Ok(())
}
