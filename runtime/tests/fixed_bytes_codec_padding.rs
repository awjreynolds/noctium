#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{artifacts, check, create_state, prepare, zkir::IrSource, Plan};
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

#[test]
#[ignore = "requires fresh FixedBytesCodecPadding artifacts and the pinned Compact oracle"]
fn fixed_bytes_codec_padding_matches_compact_and_rejects_short_frame() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_FIXED_BYTES_CODEC_PADDING_DIR")?);
    let oracle: Json = serde_json::from_slice(&fs::read(env::var(
        "NOCTIUM_FIXED_BYTES_CODEC_PADDING_COMPACT",
    )?)?)?;
    assert!(oracle["compiler"]
        .as_str()
        .unwrap()
        .starts_with("0.36.1 (7fa3a117c"));
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["shortFrameRejected"], true);
    assert_eq!(oracle["reverseCompileStatus"], 255);
    assert_eq!(oracle["reverseTargetOutputs"], 0);
    assert_eq!(
        oracle["reverseDiagnostic"],
        "actual serialized size 33 exceeds specified length 32 for type Bytes<33>"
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
        "1ecd67ccfc1e4404ae3e80cdb77024e3df66614e55c4688c75d49ceb15fd1e6c"
    );
    assert_eq!(
        artifacts::digest(&relation_bytes),
        "b4dd67138a52bab75c1cedc52ee6b72de6a13b9c028eb15ffece2ae056e3d868"
    );
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let relation = IrSource::load(relation_bytes.as_slice())?;
    assert_eq!(plan.target.as_deref(), Some("midnight-ledger-9-zkir-3.2.1"));
    assert_eq!(plan.target_profile.as_ref().unwrap()["ledger"], "9.1.0.1");
    assert_eq!(plan.target_profile.as_ref().unwrap()["zkir"], "3.2.1");
    assert_eq!(plan.circuit.inputs.len(), 1);
    assert_eq!(plan.circuit.inputs[0].name, "frame");
    assert_eq!(plan.circuit.inputs[0].ty, "Bytes<33>");
    assert_eq!(
        plan.returns
            .iter()
            .map(|r| (r.name.as_str(), r.ty.as_str()))
            .collect::<Vec<_>>(),
        [
            ("decodedValue", "Bytes<32>"),
            ("canonicalFrame", "Bytes<33>")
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
    let mut canonical = prefix.clone();
    canonical.push(0);
    let accepted_cases = oracle["accepted"].as_array().unwrap();
    assert_eq!(accepted_cases.len(), 2);
    for (padding, accepted) in [37u8, 241].into_iter().zip(accepted_cases) {
        let mut frame = prefix.clone();
        frame.push(padding);
        assert_eq!(accepted["frame"], json!(frame));
        assert_eq!(accepted["decoded"], json!(prefix));
        assert_eq!(accepted["canonical"], json!(canonical));
        let execution = execute(&frame)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json()["decodedValue"],
            json!({"kind":"bytes", "values":prefix})
        );
        assert_eq!(
            execution.returns_json()["canonicalFrame"],
            json!({"kind":"bytes", "values":canonical})
        );
    }
    let error = execute(&prefix).err().expect("32-byte frame rejected");
    assert_eq!(
        format!("{error:#}"),
        "invalid input 'frame': byte input length mismatch"
    );
    Ok(())
}
