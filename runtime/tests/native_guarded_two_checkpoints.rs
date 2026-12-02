#![cfg(feature = "zkir-321")]

use noctium_runtime::{Plan, artifacts, check, create_state, prepare, zkir::IrSource};
use onchain_runtime::{context::QueryContext, ops::Op};
use serde_json::json;
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires fresh GuardedTwoCheckpoints artifacts in NOCTIUM_TWO_CHECKPOINTS_DIR"]
fn two_guarded_markers_bind_ordered_writes_and_return() -> anyhow::Result<()> {
    let artifacts = PathBuf::from(
        std::env::var_os("NOCTIUM_TWO_CHECKPOINTS_DIR")
            .expect("set NOCTIUM_TWO_CHECKPOINTS_DIR to fresh Lean emission"),
    );
    let receipt: serde_json::Value = serde_json::from_str(include_str!(
        "../../docs/development/guarded-two-checkpoints-localnet-receipt.json"
    ))?;
    let plan_bytes = fs::read(artifacts.join("GuardedTwoCheckpoints.apply.impact.json"))?;
    let circuit_bytes = fs::read(artifacts.join("GuardedTwoCheckpoints.apply.zkir"))?;
    assert_eq!(receipt["planSha256"], artifacts::digest(&plan_bytes));
    assert_eq!(receipt["circuitSha256"], artifacts::digest(&circuit_bytes));
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit = IrSource::load(circuit_bytes.as_slice())?;
    let state = |first, middle, last| {
        create_state(
            &plan,
            &BTreeMap::from([
                ("firstMark".into(), json!(first)),
                ("middleMark".into(), json!(middle)),
                ("lastMark".into(), json!(last)),
            ]),
        )
    };
    let initial = state("0", "0", "0")?;
    let first_prefix = state("1", "0", "0")?;
    let second_prefix = state("1", "2", "0")?;
    let expected = state("1", "2", "3")?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    for first_enabled in [false, true] {
        for second_enabled in [false, true] {
            let execution = prepare(
                &plan,
                &BTreeMap::from([
                    ("firstEnabled".into(), json!(first_enabled)),
                    ("secondEnabled".into(), json!(second_enabled)),
                ]),
                &initial,
                parameters,
                address,
            )?;
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            assert_eq!(execution.after.state, expected);
            assert_eq!(execution.returns_json()["current"], json!("3"));

            let mut expected_steps = [
                Some((false, &first_prefix)),
                first_enabled.then_some((true, &first_prefix)),
                Some((false, &second_prefix)),
                second_enabled.then_some((true, &second_prefix)),
                Some((false, &expected)),
            ]
            .into_iter()
            .flatten();
            for (index, op) in execution.program.iter().enumerate() {
                if matches!(op, Op::Ins { .. } | Op::Ckpt) {
                    let (is_checkpoint, expected_state) = expected_steps
                        .next()
                        .expect("unexpected write or checkpoint");
                    assert_eq!(matches!(op, Op::Ckpt), is_checkpoint);
                    let prefix = QueryContext::new(initial.clone(), address)
                        .query(
                            &execution.program[..=index],
                            None,
                            &parameters.cost_model.runtime_cost_model,
                        )
                        .expect("write or checkpoint prefix should execute");
                    assert_eq!(prefix.context.state.get_ref(), expected_state.get_ref());
                }
            }
            assert!(
                expected_steps.next().is_none(),
                "missing write or checkpoint"
            );

            let marker_positions: Vec<_> = execution
                .preimage
                .public_transcript_inputs
                .iter()
                .enumerate()
                .filter_map(|(index, field)| (*field == Fr::from(0xffu64)).then_some(index))
                .collect();
            assert_eq!(
                marker_positions.len(),
                first_enabled as usize + second_enabled as usize
            );
            for case in receipt["cases"].as_array().expect("missing receipt cases") {
                if case["firstEnabled"] == first_enabled && case["secondEnabled"] == second_enabled
                {
                    assert_eq!(case["markerPositions"], json!(marker_positions));
                }
            }
            for position in marker_positions {
                let mut altered = execution.preimage.clone();
                altered.public_transcript_inputs[position] = Fr::from(0u64);
                assert!(altered.check(&circuit).is_err());
            }
            let mut altered_return = execution.preimage.clone();
            let returned = altered_return.public_transcript_outputs.last_mut().unwrap();
            assert_eq!(*returned, Fr::from(3u64));
            *returned = *returned + Fr::from(1u64);
            assert!(altered_return.check(&circuit).is_err());
        }
    }
    Ok(())
}
