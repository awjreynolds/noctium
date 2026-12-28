#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh NominalAmountDefault artifacts in NOCTIUM_NOMINAL_DEFAULT_DIR"]
fn nominal_uint_default_return_binds_typed_zero() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_NOMINAL_DEFAULT_DIR")?);
    let stem = "NominalUInt.NominalAmountDefault.readDefault";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;

    assert_eq!(plan.circuit.inputs.len(), 1);
    assert_eq!(plan.circuit.inputs[0].name, "input");
    assert_eq!(plan.circuit.inputs[0].ty, "UIntRange<256>");
    assert_eq!(plan.returns.len(), 1);
    assert_eq!(plan.returns[0].name, "value");
    assert_eq!(plan.returns[0].ty, "UIntRange<256>");

    let state = create_state(&plan, &BTreeMap::new())?;
    let inputs = BTreeMap::from([("input".into(), json!("37"))]);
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
    assert_eq!(execution.returns_json()["value"], json!("0"));
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);

    let mut altered = plan.clone();
    altered.returns[0].expression = Expr::Uint {
        maximum: "255".into(),
        value: "1".into(),
    };
    let altered_execution = execute(&altered)?;
    assert_eq!(altered_execution.returns_json()["value"], json!("1"));
    refused(
        altered_execution.preimage.check(relation.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
