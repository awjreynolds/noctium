#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{check, create_state, prepare, zkir::IrSource, Plan};
use serde_json::json;
use std::{collections::BTreeMap, fs, path::PathBuf};

#[test]
#[ignore = "requires fresh FixedByteIndexDiagnostic outputs"]
fn emitted_fixed_byte_index_returns_99() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_FIXED_BYTE_INDEX_DIR")
            .expect("set NOCTIUM_FIXED_BYTE_INDEX_DIR to fresh compiler outputs"),
    );
    let stem = "FixedByteIndexDiagnostic.selected";
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(fs::read(directory.join(format!("{stem}.zkir")))?.as_slice())?;
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref()
    ));
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| (input.name.as_str(), input.ty.as_str()))
            .collect::<Vec<_>>(),
        [("source", "Bytes<3>")]
    );
    assert_eq!(
        plan.returns
            .iter()
            .map(|output| (output.name.as_str(), output.ty.as_str()))
            .collect::<Vec<_>>(),
        [("result", "UIntRange<256>")]
    );

    let initial = create_state(&plan, &BTreeMap::new())?;
    let inputs = BTreeMap::from([(
        "source".into(),
        json!({"kind": "bytes", "values": [0x11, 0x2a, 0x63]}),
    )]);
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("result".into(), json!("99"))])
    );
    Ok(())
}
