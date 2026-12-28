#[path = "common/exact.rs"]
mod exact;
use noctium_runtime::{Plan, artifacts, check, create_state, load_circuit, prepare};
use serde_json::{Value as Json, json};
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
    let compact = std::env::var_os("NOCTIUM_ALIGNED_BYTE_CONCAT_COMPACT").expect(
        "set NOCTIUM_ALIGNED_BYTE_CONCAT_COMPACT to the output of tests/compact/aligned-byte-concat.mjs",
    );
    let oracle: Json = serde_json::from_slice(&fs::read(compact)?)?;
    let compiler = oracle["compiler"].as_str().unwrap();
    assert!(compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle["runtime"], "0.23.0");
    let source = include_bytes!("../../tests/compact/AlignedByteConcat.compact");
    assert_eq!(oracle["sourceSha256"], artifacts::digest(source));
    assert_eq!(oracle["shortFrontRejected"], true);
    assert_eq!(oracle["shortSourceRejected"], true);
    assert_eq!(oracle["tightReturnStatus"], 255);
    assert_eq!(oracle["tightReturnArtifacts"], 0);
    assert_eq!(
        oracle["tightReturnDiagnostic"],
        "actual return type Bytes<32> and declared return type Bytes<31>"
    );
    let plan_bytes = fs::read(directory.join(format!("{stem}.impact.json")))?;
    let relation_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
    assert_eq!(
        artifacts::digest(&plan_bytes),
        "eedb3da3692d896807b3a8880dd78596bfd44f1885ae15d86629f12ba2b58350"
    );
    assert_eq!(
        artifacts::digest(&relation_bytes),
        "df604c1822d13c53879d3c588d41ceef729a10f4dc498720a9cc12943b9abb36"
    );
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit = load_circuit(relation_bytes.as_slice())?;
    assert_eq!(plan.circuit.inputs[0].ty, "Bytes<31>");
    assert_eq!(plan.circuit.inputs[1].ty, "Bytes<2>");
    assert_eq!(plan.returns[0].ty, "Bytes<32>");
    let initial = create_state(&plan, &BTreeMap::new())?;
    let front: Vec<u8> = (1..=31).collect();
    assert_eq!(oracle["front"], json!(front));
    assert_eq!(oracle["cases"].as_array().unwrap().len(), 3);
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
        let oracle_case = &oracle["cases"][index];
        assert_eq!(oracle_case["sourceBytes"], json!(source));
        assert_eq!(oracle_case["joined"], json!(expected));
        let mut execution = execute(&front, &source)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json().get("joinedResult"),
            Some(&bytes(&expected))
        );
        assert!(!execution.preimage.public_transcript_outputs.is_empty());
        let original = execution.preimage.public_transcript_outputs[0];
        execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
        exact::refused(
            check(&execution, &circuit),
            "native circuit assertion or preimage check failed",
        );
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
