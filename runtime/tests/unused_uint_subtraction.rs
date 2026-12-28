#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Execution, Plan, Value, check, create_state, load_circuit, prepare,
};
use refusal::{refused, refused_in};
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::Path};
use transient_crypto::curve::Fr;

fn fixture(directory: &Path, entry: &str) -> anyhow::Result<(Plan, CheckedCircuit)> {
    let stem = format!("UnusedUintSubtraction.{entry}");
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
        if entry == "guarded" {
            vec![
                ("left", "UIntRange<256>"),
                ("right", "UIntRange<256>"),
                ("enabled", "Bool"),
            ]
        } else {
            vec![("left", "UIntRange<256>"), ("right", "UIntRange<256>")]
        },
    );
    assert_eq!(plan.returns.len(), 1);
    assert_eq!(plan.returns[0].name, "result");
    assert_eq!(plan.returns[0].ty, "UIntRange<256>");
    Ok((plan, circuit))
}

fn run(plan: &Plan, left: u8, right: u8, enabled: Option<bool>) -> anyhow::Result<Execution> {
    let mut inputs = BTreeMap::from([
        ("left".into(), json!(left.to_string())),
        ("right".into(), json!(right.to_string())),
    ]);
    if let Some(enabled) = enabled {
        inputs.insert("enabled".into(), json!(enabled));
    }
    let state = create_state(plan, &BTreeMap::new())?;
    prepare(
        plan,
        &inputs,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

fn accepted(
    plan: &Plan,
    circuit: &CheckedCircuit,
    left: u8,
    right: u8,
    enabled: Option<bool>,
) -> anyhow::Result<Execution> {
    let execution = run(plan, left, right, enabled)?;
    check(&execution, circuit)?;
    assert_eq!(
        execution.returns(),
        &[(
            "result".into(),
            Value::UInt {
                number: 7u32.into(),
                maximum: 255u32.into()
            },
        )]
    );
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("result".into(), json!("7"))])
    );
    Ok(execution)
}

#[test]
#[ignore = "requires fresh UnusedUintSubtraction artifacts in NOCTIUM_UNUSED_UINT_SUB_DIR"]
fn discarded_underflow_and_guard_are_bound_by_native_relations() -> anyhow::Result<()> {
    let directory = std::path::PathBuf::from(
        std::env::var_os("NOCTIUM_UNUSED_UINT_SUB_DIR").expect("NOCTIUM_UNUSED_UINT_SUB_DIR"),
    );
    let (discard_plan, discard_circuit) = fixture(&directory, "discard")?;
    let (guarded_plan, guarded_circuit) = fixture(&directory, "guarded")?;
    accepted(&discard_plan, &discard_circuit, 0, 0, None)?;
    accepted(&discard_plan, &discard_circuit, 255, 0, None)?;
    refused_in(
        "discarded underflow",
        run(&discard_plan, 3, 5, None)?
            .preimage
            .check(discard_circuit.as_ir()),
        "Bit bound failed",
    );

    let inactive = accepted(&guarded_plan, &guarded_circuit, 3, 5, Some(false))?;
    let inactive_control = accepted(&guarded_plan, &guarded_circuit, 255, 0, Some(false))?;
    let active = accepted(&guarded_plan, &guarded_circuit, 255, 0, Some(true))?;
    refused_in(
        "guarded underflow",
        run(&guarded_plan, 3, 5, Some(true)),
        "unsigned subtraction underflow",
    );
    let mut replaced = active.preimage.clone();
    assert_eq!(
        replaced.private_transcript,
        [Fr::from(255u64), Fr::from(0u64)]
    );
    replaced.private_transcript = vec![Fr::from(3u64), Fr::from(5u64)];
    refused(replaced.check(guarded_circuit.as_ir()), "Bit bound failed");

    // The public guard is a relation input. Changing it for a valid inactive
    // call with underflowing operands must make the original witness invalid.
    let guard_positions = inactive_control
        .preimage
        .public_transcript_inputs
        .iter()
        .enumerate()
        .filter_map(|(index, value)| {
            (active.preimage.public_transcript_inputs[index] != *value).then_some(index)
        })
        .collect::<Vec<_>>();
    assert_eq!(
        guard_positions.len(),
        2,
        "expected two public guard bindings"
    );
    for position in guard_positions {
        assert_eq!(
            inactive.preimage.public_transcript_inputs[position],
            Fr::from(0u64)
        );
        let mut altered_guard = inactive.preimage.clone();
        altered_guard.public_transcript_inputs[position] = Fr::from(1u64);
        refused(
            altered_guard.check(guarded_circuit.as_ir()),
            "Public transcript input mismatch",
        );
    }

    let mut altered_result = inactive.preimage.clone();
    assert!(!altered_result.public_transcript_outputs.is_empty());
    altered_result.public_transcript_outputs[0] =
        altered_result.public_transcript_outputs[0] + Fr::from(1u64);
    refused(
        altered_result.check(guarded_circuit.as_ir()),
        "Bit bound failed",
    );
    Ok(())
}
