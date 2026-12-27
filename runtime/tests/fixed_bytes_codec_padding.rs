#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, artifacts, check, create_state, prepare, zkir::IrSource};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

#[test]
#[ignore = "requires fresh FixedBytesCodecPadding artifacts and the pinned Compact oracle"]
fn fixed_bytes_codec_padding_matches_compact_and_rejects_short_frame() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_FIXED_BYTES_CODEC_PADDING_DIR")?);
    let oracle: Json = serde_json::from_slice(&fs::read(env::var(
        "NOCTIUM_FIXED_BYTES_CODEC_PADDING_COMPACT",
    )?)?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["shortFrameRejected"], true);
    assert_eq!(oracle["otherVersionRejected"], true);
    assert_eq!(oracle["reverseCompileStatus"], 255);
    assert_eq!(oracle["reverseTargetOutputs"], 0);
    assert_eq!(
        oracle["reverseDiagnostic"],
        "actual serialized size 35 exceeds specified length 34 for type Bytes<33>"
    );
    assert_eq!(
        oracle["sourceSha256"],
        artifacts::digest(include_bytes!(
            "../../tests/compact/FixedBytesCodecPadding.compact"
        ))
    );
    assert_eq!(
        oracle["invalidSourceSha256"],
        artifacts::digest(include_bytes!(
            "../../tests/compact/FixedBytesCodecPaddingInvalid.compact"
        ))
    );

    let plan_bytes = fs::read(directory.join("FixedBytesCodecPadding.normalize.impact.json"))?;
    let relation_bytes = fs::read(directory.join("FixedBytesCodecPadding.normalize.zkir"))?;
    assert_eq!(
        artifacts::digest(&plan_bytes),
        "f0105dc82b9a4987078b84d839adc0adbc8227b25a026412990d20b7558243a6"
    );
    assert_eq!(
        artifacts::digest(&relation_bytes),
        "ad6f56b98ad93c471894f3b3b0f3941bd07e852573b81744c8b818ba83052243"
    );
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let relation = IrSource::load(relation_bytes.as_slice())?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    assert_eq!(
        plan.target_profile.as_ref().unwrap()["ledger"],
        "10.1.0.0-rc.2"
    );
    assert_eq!(plan.target_profile.as_ref().unwrap()["zkir"], "4.0.0-rc.2");
    assert_eq!(plan.circuit.inputs.len(), 1);
    assert_eq!(plan.circuit.inputs[0].name, "frame");
    assert_eq!(plan.circuit.inputs[0].ty, "Bytes<35>");
    assert_eq!(
        plan.returns
            .iter()
            .map(|r| (r.name.as_str(), r.ty.as_str()))
            .collect::<Vec<_>>(),
        [
            ("decodedValue", "Bytes<32>"),
            ("canonicalFrame", "Bytes<35>")
        ]
    );

    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |frame: &[u8]| {
        prepare(
            &plan,
            &BTreeMap::from([("frame".into(), json!({"kind":"bytes", "values":frame}))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let prefix: Vec<u8> = (0..30).chain([128, 255]).collect();
    let serialized = |version: [u8; 2], padding: u8| [&version[..], &prefix, &[padding]].concat();
    let canonical = serialized([0, 0], 0);
    let accepted_cases = oracle["accepted"].as_array().unwrap();
    assert_eq!(accepted_cases.len(), 2);
    for (padding, accepted) in [37u8, 241].into_iter().zip(accepted_cases) {
        let frame = serialized([0, 0], padding);
        assert_eq!(accepted["frame"], json!(frame));
        assert_eq!(accepted["decoded"], json!(prefix));
        assert_eq!(accepted["canonical"], json!(canonical));
        refused(execute(&frame), "helper assertion failed");
    }
    let execution = execute(&canonical)?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json()["decodedValue"],
        json!({"kind":"bytes", "values":prefix})
    );
    assert_eq!(
        execution.returns_json()["canonicalFrame"],
        json!({"kind":"bytes", "values":canonical})
    );
    for version in [[1, 0], [0, 1]] {
        let error = execute(&serialized(version, 0))
            .err()
            .expect("another version rejected");
        assert_eq!(format!("{error:#}"), "helper assertion failed");
    }
    let error = execute(&prefix).err().expect("32-byte frame rejected");
    assert_eq!(
        format!("{error:#}"),
        "invalid input 'frame': byte input length mismatch"
    );
    Ok(())
}
