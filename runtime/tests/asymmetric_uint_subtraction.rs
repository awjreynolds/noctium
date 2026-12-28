#[path = "common/public_value.rs"]
mod public_value;
#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Execution, Plan, Value, check, create_state, load_circuit, prepare,
};
use public_value::with_public_value;
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::Path};
use transient_crypto::curve::Fr;

fn fixture(directory: &Path) -> anyhow::Result<(Plan, CheckedCircuit)> {
    let stem = "AsymmetricUintSubtraction.subtractAsymmetric";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref(),
    ));
    let circuit = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| (input.name.as_str(), input.ty.as_str()))
            .collect::<Vec<_>>(),
        [("left", "UIntRange<256>"), ("right", "UIntRange<65536>")],
    );
    let [result] = plan.returns.as_slice() else {
        panic!("expected one bounded result");
    };
    assert_eq!(result.name, "difference");
    assert_eq!(result.ty, "UIntRange<256>");
    Ok((plan, circuit))
}

fn run(plan: &Plan, left: u16, right: u16) -> anyhow::Result<Execution> {
    let inputs = BTreeMap::from([
        ("left".into(), json!(left.to_string())),
        ("right".into(), json!(right.to_string())),
    ]);
    let state = create_state(plan, &BTreeMap::new())?;
    prepare(
        plan,
        &inputs,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

#[test]
#[ignore = "requires fresh AsymmetricUintSubtraction artifacts in NOCTIUM_ASYMMETRIC_UINT_SUB_DIR"]
fn asymmetric_uint_subtraction_binds_left_maximum_and_rejects_changed_output() -> anyhow::Result<()>
{
    let directory = std::path::PathBuf::from(
        std::env::var_os("NOCTIUM_ASYMMETRIC_UINT_SUB_DIR")
            .expect("NOCTIUM_ASYMMETRIC_UINT_SUB_DIR"),
    );
    let (plan, circuit) = fixture(&directory)?;
    for (left, right, expected) in [(255u16, 0u16, 255u32), (255, 255, 0)] {
        let execution = run(&plan, left, right)?;
        check(&execution, &circuit)?;
        assert_eq!(
            execution.returns(),
            &[(
                "difference".into(),
                Value::UInt {
                    number: expected.into(),
                    maximum: 255u32.into(),
                },
            )]
        );
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("difference".into(), json!(expected.to_string()))]),
        );
        if expected == 255 {
            let mut changed = execution.preimage.clone();
            let outputs = &mut changed.public_transcript_outputs;
            let positions = outputs
                .iter()
                .enumerate()
                .filter_map(|(index, value)| (*value == Fr::from(255u64)).then_some(index))
                .collect::<Vec<_>>();
            let [position] = positions.as_slice() else {
                panic!("expected one bound public output of 255");
            };
            outputs[*position] = Fr::from(254u64);
            refused(
                changed.check(circuit.as_ir()),
                "Public transcript input mismatch",
            );
        }
    }
    refused(run(&plan, 255, 256), "unsigned subtraction underflow");
    let underflow = with_public_value(
        &run(&plan, 255, 10)?.preimage,
        Fr::from(10u64),
        Fr::from(256u64),
    );
    refused(underflow.check(circuit.as_ir()), "Bit bound failed");
    Ok(())
}
