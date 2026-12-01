#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, prepare, zkir::IrSource};
use serde::Deserialize;
use serde_json::json;
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
struct CompactOracle {
    compiler: String,
    runtime: String,
    cases: [CompactCase; 2],
}

#[derive(Deserialize)]
struct CompactCase {
    payload: Vec<u8>,
    result: [u8; 3],
}

#[test]
#[ignore = "requires fresh PrivateBytes33Projection artifacts and compact.json in NOCTIUM_PRIVATE_BYTES33_DIR"]
fn private_bytes33_projection_matches_compact() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_PRIVATE_BYTES33_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.36.1 (7fa3a117c"));
    assert_eq!(oracle.runtime, "0.21.0");
    assert_eq!(
        oracle.cases.each_ref().map(|case| case.result),
        [[30, 0xa5, 0x5a], [30, 0, 0xff]]
    );

    let stem = "PrivateBytes33Projection.project";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref()
    ));
    let names = ["byte30", "byte31", "byte32"];
    assert_eq!(plan.circuit.inputs.len(), 1);
    let input = &plan.circuit.inputs[0];
    assert_eq!(input.name, "payload");
    assert_eq!(input.ty, "Bytes<33>");
    assert_eq!(input.visibility, "private");
    assert_eq!(
        plan.returns
            .iter()
            .map(|output| (output.name.as_str(), output.ty.as_str()))
            .collect::<Vec<_>>(),
        names.map(|name| (name, "UIntRange<256>"))
    );

    let initial = create_state(&plan, &BTreeMap::new())?;
    let execute = |plan: &Plan, payload: &[u8]| {
        prepare(
            plan,
            &BTreeMap::from([("payload".into(), json!({"kind":"bytes", "values":payload}))]),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    for case in &oracle.cases {
        assert_eq!(case.payload.len(), 33);
        let execution = execute(&plan, &case.payload)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        let expected = names
            .into_iter()
            .zip(case.result)
            .map(|(name, byte)| (name.to_owned(), json!(byte.to_string())))
            .collect();
        assert_eq!(execution.returns_json(), expected);
        assert!(execution.preimage.inputs.is_empty());
        assert!(execution.preimage.public_transcript_inputs.is_empty());
        assert!(execution.preimage.public_transcript_outputs.is_empty());
        assert_eq!(
            execution.preimage.private_transcript,
            case.payload
                .iter()
                .map(|&byte| Fr::from(u64::from(byte)))
                .collect::<Vec<_>>()
        );

        for (index, byte) in case.result.into_iter().enumerate() {
            // Prepare a coherent host result and commitment for one changed, in-range byte.
            let mut changed_plan = plan.clone();
            changed_plan.returns[index].expression = Expr::Uint {
                maximum: "255".into(),
                value: (byte ^ 1).to_string(),
            };
            let changed = execute(&changed_plan, &case.payload)?;
            let error = check(&changed, &relation).expect_err("changed projection passed");
            assert!(
                error
                    .to_string()
                    .contains("native circuit assertion or preimage check failed")
            );
        }
    }

    let short = execute(&plan, &oracle.cases[0].payload[..32])
        .err()
        .expect("Bytes<32> witness passed as Bytes<33>");
    assert!(format!("{short:#}").contains("byte input length mismatch"));
    Ok(())
}
