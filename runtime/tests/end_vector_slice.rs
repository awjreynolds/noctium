use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, check, create_state, prepare, zkir::IrSource};
use serde_json::json;
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh EndVectorSlice artifacts in NOCTIUM_END_VECTOR_SLICE_DIR"]
fn terminal_empty_vector_slice_preserves_type_and_checks_discarded_input() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_END_VECTOR_SLICE_DIR")?);
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("EndVectorSlice.terminal.impact.json"),
    )?)?;
    let relation = IrSource::load(File::open(directory.join("EndVectorSlice.terminal.zkir"))?)?;
    let oracle: serde_json::Value =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert_eq!(oracle["terminal"], json!([]));
    assert!(
        oracle["wrongTypeDiagnostic"]
            .as_str()
            .unwrap()
            .contains("terminal argument 1")
    );
    assert_eq!(plan.circuit.inputs.len(), 2);
    assert_eq!(plan.circuit.inputs[0].name, "payload.0");
    assert_eq!(plan.circuit.inputs[1].name, "payload.1");
    assert!(
        plan.circuit
            .inputs
            .iter()
            .all(|input| input.visibility == "public")
    );
    assert!(
        plan.circuit.outputs.is_empty(),
        "empty vector emitted a flattened result field"
    );
    assert!(
        plan.returns.is_empty(),
        "empty vector emitted a flattened return field"
    );
    assert_eq!(plan.return_views.len(), 1);
    let view = &plan.return_views[0];
    assert_eq!(view.name, "result");
    assert!(view.fields.is_empty());
    assert_eq!(
        view.schema["layout"],
        json!({
            "kind":"vector",
            "length":0,
            "element":{"kind":"scalar","leaf":{"kind":"uint","maximum":"255"}}
        })
    );

    let state = create_state(&plan, &BTreeMap::new())?;
    let inputs = |second: &str| {
        BTreeMap::from([
            ("payload.0".into(), json!("1")),
            ("payload.1".into(), json!(second)),
        ])
    };
    let execution = prepare(
        &plan,
        &inputs("255"),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json()["result"],
        json!({"kind":"vector","items":[]})
    );

    let invalid = prepare(
        &plan,
        &inputs("256"),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    let error = check(&invalid, &relation)
        .expect_err("native relation accepted an out-of-range discarded vector element");
    assert!(format!("{error:#}").contains("native circuit assertion or preimage check failed"));
    Ok(())
}
