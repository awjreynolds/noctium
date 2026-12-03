#![cfg(feature = "zkir-321")]

use noctium_runtime::{artifacts, check, create_state, prepare, zkir::IrSource, Plan};
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes", "values":value})
}

#[test]
#[ignore = "requires fresh AlignedByteConcat artifacts in NOCTIUM_ALIGNED_BYTE_CONCAT_DIR"]
fn aligned_byte_concat_preserves_the_last_byte_and_binds_the_return() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ALIGNED_BYTE_CONCAT_DIR")
            .expect("NOCTIUM_ALIGNED_BYTE_CONCAT_DIR"),
    );
    let stem = "AlignedByteConcat.joinTail";
    let oracle: Option<Json> = std::env::var_os("NOCTIUM_ALIGNED_BYTE_CONCAT_COMPACT")
        .map(|path| -> anyhow::Result<Json> { Ok(serde_json::from_slice(&fs::read(path)?)?) })
        .transpose()?;
    if let Some(oracle) = &oracle {
        assert!(oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.36.1 (7fa3a117c"));
        assert_eq!(oracle["runtime"], "0.21.0");
        assert_eq!(
            oracle["sourceSha256"],
            artifacts::digest(include_bytes!(
                "../../tests/compact/AlignedByteConcat.compact"
            ))
        );
        assert_eq!(oracle["shortFrontRejected"], true);
        assert_eq!(oracle["shortSourceRejected"], true);
        assert_eq!(oracle["tightReturnStatus"], 255);
        assert_eq!(oracle["tightReturnArtifacts"], 0);
        assert_eq!(
            oracle["tightReturnDiagnostic"],
            "actual return type Bytes<32> and declared return type Bytes<31>"
        );
    }
    let plan_bytes = fs::read(directory.join(format!("{stem}.impact.json")))?;
    let relation_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
    if oracle.is_some() {
        assert_eq!(
            artifacts::digest(&plan_bytes),
            "73d99d50b95241d7f70991ed830e5554142baf78f9f7d20328950105669894e2"
        );
        assert_eq!(
            artifacts::digest(&relation_bytes),
            "45c70ed2375e1a03aa5b69f592749cbef2ffaa5e29eda4a35e35005af40b4543"
        );
    }
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit = IrSource::load(relation_bytes.as_slice())?;
    assert_eq!(plan.circuit.inputs[0].ty, "Bytes<31>");
    assert_eq!(plan.circuit.inputs[1].ty, "Bytes<2>");
    assert_eq!(plan.returns[0].ty, "Bytes<32>");
    let initial = create_state(&plan, &BTreeMap::new())?;
    let front: Vec<u8> = (1..=31).collect();
    if let Some(oracle) = &oracle {
        assert_eq!(oracle["front"], json!(front));
        assert_eq!(oracle["cases"].as_array().unwrap().len(), 3);
    }
    let execute = |front: &[u8], source: &[u8]| {
        prepare(
            &plan,
            &BTreeMap::from([
                ("front".into(), bytes(front)),
                ("sourceBytes".into(), bytes(source)),
            ]),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    for (index, (source, selected)) in [([0, 32], 32), ([129, 32], 32), ([0, 255], 255)]
        .into_iter()
        .enumerate()
    {
        let mut expected = front.clone();
        expected.push(selected);
        if let Some(oracle) = &oracle {
            let oracle_case = &oracle["cases"][index];
            assert_eq!(oracle_case["sourceBytes"], json!(source));
            assert_eq!(oracle_case["joined"], json!(expected));
        }
        let mut execution = execute(&front, &source)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json().get("joinedResult"),
            Some(&bytes(&expected))
        );
        assert!(!execution.preimage.public_transcript_outputs.is_empty());
        let original = execution.preimage.public_transcript_outputs[0];
        execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
        assert!(check(&execution, &circuit).is_err());
    }
    for (label, short_front, short_source) in [
        ("front", &front[..30], &[0, 32][..]),
        ("sourceBytes", front.as_slice(), &[32][..]),
    ] {
        let error = execute(short_front, short_source)
            .err()
            .expect("short Bytes input rejected");
        assert_eq!(
            format!("{error:#}"),
            format!("invalid input '{label}': byte input length mismatch")
        );
    }
    Ok(())
}
