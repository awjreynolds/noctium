#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{check, create_state, prepare, zkir::IrSource, Plan};
use serde_json::json;
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires fresh ReadableConditionalField artifacts in NOCTIUM_READABLE_CONDITIONAL_FIELD_DIR"]
fn explicit_field_arms_match_selected_native_relation() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_READABLE_CONDITIONAL_FIELD_DIR")?);
    for (entrypoint, choice, expected) in [
        ("fieldFirst", true, "400"),
        ("fieldFirst", false, "255"),
        ("uintFirst", true, "255"),
        ("uintFirst", false, "400"),
    ] {
        let stem = format!("ReadableConditionalField.{entrypoint}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
        assert_eq!(plan.returns[0].ty, "Native");
        let state = create_state(&plan, &BTreeMap::new())?;
        let execution = prepare(
            &plan,
            &BTreeMap::from([
                ("choice".into(), json!(choice)),
                ("small".into(), json!("255")),
                ("large".into(), json!("400")),
            ]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), json!(expected))])
        );
        let mut changed = execution.preimage.clone();
        assert!(!changed.public_transcript_outputs.is_empty());
        changed.public_transcript_outputs[0] =
            changed.public_transcript_outputs[0] + Fr::from(1u64);
        assert!(changed.check(&relation).is_err());
    }
    Ok(())
}
