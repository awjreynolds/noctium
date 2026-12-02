#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, prepare, zkir::IrSource};
use serde_json::json;
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh ReadableConditionalField artifacts in NOCTIUM_READABLE_CONDITIONAL_FIELD_DIR"]
fn explicit_field_arms_match_selected_native_relation() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_READABLE_CONDITIONAL_FIELD_DIR")?);
    for (entrypoint, choice, expected) in [
        ("fieldFirst", true, 400),
        ("fieldFirst", false, 255),
        ("uintFirst", true, 255),
        ("uintFirst", false, 400),
    ] {
        let stem = format!("ReadableConditionalField.{entrypoint}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
        assert_eq!(plan.returns[0].ty, "Native");
        let state = create_state(&plan, &BTreeMap::new())?;
        let inputs = BTreeMap::from([
            ("choice".into(), json!(choice)),
            ("small".into(), json!("255")),
            ("large".into(), json!("400")),
        ]);
        let execute = |plan: &Plan| {
            prepare(
                plan,
                &inputs,
                &state,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
        };
        let execution = execute(&plan)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), json!(expected.to_string()))])
        );

        let mut changed_plan = plan.clone();
        let changed_value = (expected + 1).to_string();
        changed_plan
            .returns
            .iter_mut()
            .find(|value| value.name == "result")
            .expect("selected result")
            .expression = Expr::Constant {
            value: changed_value.clone(),
        };
        let changed = execute(&changed_plan)?;
        assert_eq!(changed.returns_json()["result"], json!(changed_value));
        let (original_commitment, original_randomness) =
            execution.preimage.communications_commitment.unwrap();
        let (changed_commitment, changed_randomness) =
            changed.preimage.communications_commitment.unwrap();
        assert_eq!(changed_randomness, original_randomness);
        assert_ne!(changed_commitment, original_commitment);
        assert!(
            changed.preimage.check(&relation).is_err(),
            "{entrypoint} with choice {choice} accepted a changed bound result"
        );
        assert!(check(&changed, &relation).is_err());
    }
    Ok(())
}
