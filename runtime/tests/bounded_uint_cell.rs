#![cfg(feature = "zkir-321")]

use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Execution, Plan, Value, check, create_state, prepare, zkir::IrSource};
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::Path};
use transient_crypto::curve::Fr;

fn fixture(directory: &Path, entry: &str) -> anyhow::Result<(Plan, IrSource)> {
    let stem = format!("BoundedUintCell.{entry}");
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref(),
    ));
    let circuit = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, circuit))
}

fn assert_bounded_result(execution: &Execution, plan: &Plan) {
    let [result] = plan.returns.as_slice() else {
        panic!("expected one entrypoint return");
    };
    assert_eq!(result.name, "result");
    assert_eq!(result.ty, "UIntRange<511>");
    assert_eq!(
        execution.returns(),
        &[(
            "result".into(),
            Value::UInt {
                number: 510u32.into(),
                maximum: 510u32.into(),
            },
        )],
    );
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("result".into(), json!("510"))]),
    );
}

#[test]
#[ignore = "requires fresh BoundedUintCell artifacts in NOCTIUM_BOUNDED_UINT_CELL_DIR"]
fn bounded_sum_cell_binds_its_write_and_reads_back_the_checked_return() -> anyhow::Result<()> {
    let directory = std::path::PathBuf::from(
        std::env::var_os("NOCTIUM_BOUNDED_UINT_CELL_DIR").expect("NOCTIUM_BOUNDED_UINT_CELL_DIR"),
    );
    let (store_plan, store_circuit) = fixture(&directory, "storeSum")?;
    let (read_plan, read_circuit) = fixture(&directory, "readSum")?;
    assert_eq!(
        store_plan
            .circuit
            .inputs
            .iter()
            .map(|input| (input.name.as_str(), input.ty.as_str()))
            .collect::<Vec<_>>(),
        [("left", "UIntRange<256>"), ("right", "UIntRange<256>")],
    );
    let [cell] = store_plan.state.as_slice() else {
        panic!("expected one Cell");
    };
    assert_eq!(cell.name, "total");
    assert_eq!(cell.kind, json!({"cell": "UIntRange<511>"}));

    let address = ContractAddress::default();
    let initial = create_state(&store_plan, &BTreeMap::from([("total".into(), json!("0"))]))?;
    let mut write = prepare(
        &store_plan,
        &BTreeMap::from([
            ("left".into(), json!("255")),
            ("right".into(), json!("255")),
        ]),
        &initial,
        &INITIAL_PARAMETERS,
        address,
    )?;
    check(&write, &store_circuit)?;
    assert_bounded_result(&write, &store_plan);

    let read = prepare(
        &read_plan,
        &BTreeMap::new(),
        &write.after.state,
        &INITIAL_PARAMETERS,
        address,
    )?;
    check(&read, &read_circuit)?;
    assert_bounded_result(&read, &read_plan);
    assert_eq!(read.after.state, write.after.state);

    // Identify the single public write payload. The return commitment and the
    // rest of the execution still come from the accepted call.
    let public_writes = &mut write.preimage.public_transcript_inputs;
    let payload = Fr::from(510u64);
    let bindings = public_writes
        .iter()
        .enumerate()
        .filter_map(|(index, &field)| (field == payload).then_some(index))
        .collect::<Vec<_>>();
    let [binding] = bindings.as_slice() else {
        panic!("expected exactly one public write payload of 510");
    };
    public_writes[*binding] = Fr::from(509u64);
    let error = check(&write, &store_circuit).expect_err("the changed write binding must fail");
    assert_eq!(
        error.to_string(),
        "native circuit assertion or preimage check failed",
    );
    Ok(())
}
