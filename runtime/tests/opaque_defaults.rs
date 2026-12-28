#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_OPAQUE_DEFAULTS_DIR"]
fn opaque_defaults_return_typed_empty_values_and_bind_them() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_OPAQUE_DEFAULTS_DIR").expect("NOCTIUM_OPAQUE_DEFAULTS_DIR"),
    );
    let mut plan: Plan = serde_json::from_reader(File::open(
        directory.join("OpaqueDefaults.defaults.impact.json"),
    )?)?;
    let circuit = load_circuit(File::open(directory.join("OpaqueDefaults.defaults.zkir"))?)?;
    assert!(plan.circuit.inputs.is_empty());
    assert!(plan.state.is_empty());

    let state = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &BTreeMap::new(),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            (
                "textValue".into(),
                json!({"kind":"opaqueString","value":""}),
            ),
            (
                "bytesValue".into(),
                json!({"kind":"opaqueBytes","values":[]}),
            ),
        ])
    );
    let (original_commitment, _) = execution.preimage.communications_commitment.unwrap();

    let return_value = plan
        .returns
        .iter_mut()
        .find(|output| output.name == "textValue")
        .expect("textValue return");
    return_value.ty = "Bool".into();
    return_value.expression = Expr::Bool { value: true };
    let changed = prepare(
        &plan,
        &BTreeMap::new(),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    let (changed_commitment, _) = changed.preimage.communications_commitment.unwrap();
    assert_ne!(changed_commitment, original_commitment);
    refused(
        changed.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
