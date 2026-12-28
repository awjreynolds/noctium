#[path = "common/refusal.rs"]
mod refusal;

use anyhow::{Context, Result};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Plan, check, constructor::deployment_state, load_files, prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::{env, fs, path::PathBuf};

fn artifacts(name: &str) -> Result<(Plan, CheckedCircuit)> {
    let directory =
        PathBuf::from(env::var("NOCTIUM_LANGUAGE_DIR")?).join(name.split('.').next().unwrap());
    let read = |suffix: &str| fs::read(directory.join(suffix));
    load_files(
        &read("noctium.json")?,
        &read(&format!("{name}.impact.json"))?,
        &read(&format!("{name}.zkir"))?,
    )
}

fn run(
    pair: &(Plan, CheckedCircuit),
    state: &ChargedState<Db>,
    inputs: Json,
) -> Result<ChargedState<Db>> {
    let call = prepare(
        &pair.0,
        &serde_json::from_value(inputs)?,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress(HashOutput([4; 32])),
    )?;
    check(&call, &pair.1)?;
    Ok(call.after.state)
}

fn first_cell(state: &ChargedState<Db>) -> Result<Vec<u8>> {
    let StateValue::Array(root) = state.get_ref() else {
        anyhow::bail!("missing root")
    };
    let first = root.get(0).context("missing first cell")?;
    let StateValue::Cell(value) = &*first else {
        anyhow::bail!("expected a cell")
    };
    Ok(value.value.0[0].0.clone())
}

#[test]
#[ignore = "requires freshly emitted UIntOrder in NOCTIUM_LANGUAGE_DIR"]
fn circuit_and_ledger_failures_name_the_active_source_assertion() -> Result<()> {
    let pair = artifacts("UIntOrder.Limits.check")?;
    let state = deployment_state(&pair.0, &[("initial".into(), json!("256"))].into())?;
    run(&pair, &state, json!({"a":"255","b":"256"}))?;
    refusal::refused(
        run(&pair, &state, json!({"a":"1","b":"1"})),
        "tests/UIntOrder.lean:12:3: expected a smaller left operand",
    );
    refusal::refused(
        run(&pair, &state, json!({"a":"1","b":"257"})),
        "tests/UIntOrder.lean:46:5: ledger limit exceeded",
    );
    Ok(())
}

#[test]
#[ignore = "requires freshly emitted SourceFunctions in NOCTIUM_LANGUAGE_DIR"]
fn repeated_helpers_read_each_write_and_reject_only_active_failures() -> Result<()> {
    let pair = artifacts("SourceFunctions.Accumulator.applyBoth")?;
    let state = deployment_state(&pair.0, &[("initial".into(), json!("10"))].into())?;
    let call = |first, second, enabled| {
        run(
            &pair,
            &state,
            json!({"first":first,"second":second,"enabled":enabled}),
        )
    };
    assert_eq!(first_cell(&call("3", "7", true)?)?, [20]);
    assert_eq!(first_cell(&call("3", "0", false)?)?, [13]);
    for failure in [call("0", "7", true), call("3", "0", true)] {
        refusal::refused(failure, "tests/SourceFunctions.lean:76:5: zero delta");
        assert_eq!(first_cell(&state)?, [10]);
    }
    Ok(())
}

#[test]
#[ignore = "requires freshly emitted EnumState in NOCTIUM_LANGUAGE_DIR"]
fn enum_constructor_inputs_and_storage_are_bounded() -> Result<()> {
    let pair = artifacts("EnumState.Workflow.store")?;
    let init = |n: &str| deployment_state(&pair.0, &[("initial".into(), json!(n))].into());
    refusal::refused(init("3"), "unsigned value outside declared type");
    for n in 0..3u8 {
        let state = init(&n.to_string())?;
        let bytes = if n == 0 { vec![] } else { vec![n] };
        assert_eq!(first_cell(&state)?, bytes);
        for next in [n, (n + 1) % 3] {
            let stored = run(&pair, &state, json!({"p":next.to_string(),"q":"0"}))?;
            let bytes = if next == 0 { vec![] } else { vec![next] };
            assert_eq!(first_cell(&stored)?, bytes);
        }
        refusal::refused(
            run(&pair, &state, json!({"p":"3","q":"0"})),
            "unsigned value outside declared type",
        );
    }
    Ok(())
}
