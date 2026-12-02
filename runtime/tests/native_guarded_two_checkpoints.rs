#![cfg(feature = "zkir-321")]

use noctium_runtime::{Plan, check, create_state, prepare, zkir::IrSource};
use onchain_runtime::ops::Op;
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
    let plan: Plan = serde_json::from_slice(&fs::read(
        artifacts.join("GuardedTwoCheckpoints.apply.impact.json"),
    )?)?;
    let circuit = IrSource::load(fs::File::open(
        artifacts.join("GuardedTwoCheckpoints.apply.zkir"),
    )?)?;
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
    let expected = state("1", "2", "3")?;

    for first_enabled in [false, true] {
        for second_enabled in [false, true] {
            let execution = prepare(
                &plan,
                &BTreeMap::from([
                    ("firstEnabled".into(), json!(first_enabled)),
                    ("secondEnabled".into(), json!(second_enabled)),
                ]),
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            )?;
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            assert_eq!(execution.after.state, expected);
            assert_eq!(execution.returns_json()["current"], json!("3"));

            let ordered: Vec<_> = execution
                .program
                .iter()
                .filter(|op| matches!(op, Op::Ins { .. } | Op::Ckpt))
                .map(|op| matches!(op, Op::Ckpt))
                .collect();
            let mut expected_order = vec![false];
            if first_enabled {
                expected_order.push(true);
            }
            expected_order.push(false);
            if second_enabled {
                expected_order.push(true);
            }
            expected_order.push(false);
            assert_eq!(ordered, expected_order);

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
