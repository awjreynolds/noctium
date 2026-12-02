#![cfg(feature = "zkir-321")]

use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, field_value, prepare, zkir::IrSource};
use serde::Deserialize;
use serde_json::json;
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
struct CompactOracle {
    compiler: String,
    runtime: String,
    payload: Vec<u8>,
    tail: Vec<u8>,
    terminal: Vec<u8>,
}

#[test]
#[ignore = "requires fresh FixedByteSlice artifacts and compact.json in NOCTIUM_FIXED_BYTE_SLICE_DIR"]
fn fixed_byte_slice_matches_compact_across_the_packing_boundary() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_FIXED_BYTE_SLICE_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.36.1 (7fa3a117c"));
    assert_eq!(oracle.runtime, "0.21.0");
    let payload: Vec<u8> = (1..=30).chain([0, 128, 255]).collect();
    assert_eq!(oracle.payload, payload);
    assert_eq!(oracle.tail, [0, 128, 255]);
    assert!(oracle.terminal.is_empty());

    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("FixedByteSlice.windows.impact.json"),
    )?)?;
    let relation = IrSource::load(File::open(directory.join("FixedByteSlice.windows.zkir"))?)?;
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref()
    ));
    assert_eq!(plan.circuit.inputs.len(), 1);
    let input = &plan.circuit.inputs[0];
    assert_eq!(input.name, "payload");
    assert_eq!(input.ty, "Bytes<33>");
    assert_eq!(input.visibility, "public");
    let return_types: Vec<_> = plan
        .returns
        .iter()
        .map(|output| (output.name.as_str(), output.ty.as_str()))
        .collect();
    assert_eq!(
        return_types,
        [("tail", "Bytes<3>"), ("terminal", "Bytes<0>")]
    );

    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |plan: &Plan, payload: &[u8]| {
        prepare(
            plan,
            &BTreeMap::from([("payload".into(), json!({"kind":"bytes", "values":payload}))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let execution = execute(&plan, &payload)?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("tail".into(), json!({"kind":"bytes", "values":oracle.tail})),
            (
                "terminal".into(),
                json!({"kind":"bytes", "values":oracle.terminal})
            ),
        ])
    );

    let mut low_chunk = [0; 32];
    low_chunk[..31].copy_from_slice(&payload[..31]);
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        [Fr::from(0xff80u64), Fr::from_le_bytes(&low_chunk).unwrap()]
    );
    assert!(execution.preimage.inputs.is_empty());
    let (commitment, randomness) = execution
        .preimage
        .communications_commitment
        .expect("prepared communication commitment");
    assert_eq!(
        commitment,
        onchain_runtime::communication_commitment(
            AlignedValue::concat(std::iter::empty::<&AlignedValue>()),
            field_value(Fr::from(0xff8000u64)),
            randomness,
        )
    );

    let wrong_width = execute(&plan, &payload[..32])
        .err()
        .expect("Bytes<32> supplied for Bytes<33>");
    assert!(format!("{wrong_width:#}").contains("byte input length mismatch"));

    let mut changed_plan = plan;
    changed_plan.returns[0].expression = Expr::BytesLiteral {
        length: 3,
        values: vec![0, 128, 254],
    };
    let changed = execute(&changed_plan, &payload)?;
    let error = check(&changed, &relation).expect_err("changed bound tail passed");
    assert!(
        error
            .to_string()
            .contains("native circuit assertion or preimage check failed")
    );
    Ok(())
}
