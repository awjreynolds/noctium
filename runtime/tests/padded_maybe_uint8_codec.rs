#[path = "common/refusal.rs"]
mod refusal;
#[path = "common/wire_frames.rs"]
mod wire_frames;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{CheckedCircuit, Expr, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use wire_frames::wire_frames;

fn artifact_root() -> Result<PathBuf> {
    Ok(std::env::var("NOCTIUM_PADDED_MAYBE_UINT8_CODEC_DIR")?.into())
}

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes","values":value})
}

fn maybe(is_some: bool, value: u8) -> Json {
    json!({"kind":"struct","id":"PaddedMaybeUInt8Codec.MaybeUInt8","fields":[
        {"name":"is_some","value":{"kind":"bool","value":is_some}},
        {"name":"value","value":{"kind":"uint","maximum":"255","value":value.to_string()}}
    ]})
}

fn load(root: &std::path::Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let name = format!("PaddedMaybeUInt8Codec.Codec.{entry}");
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

fn encode_inputs(is_some: bool, value: u8) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "value.is_some".into(),
            json!(if is_some { "1" } else { "0" }),
        ),
        ("value.value".into(), json!(value.to_string())),
    ])
}

fn frame_inputs(frame: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([("frame".into(), bytes(frame))])
}

#[test]
#[ignore = "requires fresh PaddedMaybeUInt8Codec Lean artifacts"]
fn padded_maybe_uint8_matches_compact_and_rejects_changed_binding() -> Result<()> {
    let root = artifact_root()?;

    let (encode_plan, encode_circuit) = load(&root, "encodeMaybe")?;
    for (is_some, value, expected) in [
        (false, 0, [0, 0, 0, 0, 0]),
        (false, 17, [0, 0, 0, 17, 0]),
        (true, 17, [0, 0, 1, 17, 0]),
    ] {
        let encoded = run(&encode_plan, encode_inputs(is_some, value))?;
        check(&encoded, &encode_circuit)?;
        assert_eq!(encoded.returns_json()["encoding"], bytes(&expected));
    }

    let (decode_plan, decode_circuit) = load(&root, "decodeMaybe")?;
    let (transcode_plan, transcode_circuit) = load(&root, "transcode")?;
    for (is_some, name) in [(false, "absentUInt8"), (true, "presentUInt8")] {
        let (frame, padded_frames) = wire_frames(name)?;
        let decoded = run(&decode_plan, frame_inputs(&frame))?;
        check(&decoded, &decode_circuit)?;
        assert_eq!(decoded.returns_json()["decoded"], maybe(is_some, 17));

        let transcoded = run(&transcode_plan, frame_inputs(&frame))?;
        check(&transcoded, &transcode_circuit)?;
        assert_eq!(transcoded.returns_json()["encoding"], bytes(&frame));
        for padded in &padded_frames {
            for plan in [&decode_plan, &transcode_plan] {
                refused(
                    run(plan, frame_inputs(padded)),
                    "unsigned value outside declared type",
                );
            }
        }

        if !is_some {
            let mut changed = decode_plan.clone();
            assert_eq!(changed.returns[1].name, "noctium_if_local_1");
            changed.returns[1].expression = Expr::Constant { value: "18".into() };
            let altered = run(&changed, frame_inputs(&frame))?;
            assert_eq!(altered.returns_json()["decoded"], maybe(false, 18));
            assert_ne!(
                altered.preimage.communications_commitment,
                decoded.preimage.communications_commitment
            );
            refused(
                altered.preimage.check(decode_circuit.as_ir()),
                "Communications commitment mismatch",
            );
            refused(
                check(&altered, &decode_circuit),
                "native circuit assertion or preimage check failed",
            );
        }
    }

    refused(
        run(&decode_plan, frame_inputs(&[0, 0, 2, 17, 0])),
        "unsigned value outside declared type",
    );
    refused(
        run(&decode_plan, frame_inputs(&[1, 0, 1, 17, 0])),
        "helper assertion failed",
    );
    refused(
        run(&decode_plan, frame_inputs(&[0, 0, 0, 17])),
        "invalid input 'frame': byte input length mismatch",
    );
    Ok(())
}
