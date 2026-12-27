use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{check, constructor::deployment_state, load_files, prepare};
use serde_json::json;
use std::{collections::BTreeMap, env, fs, path::PathBuf};

#[test]
#[ignore = "requires the emitted NumberedMembers plan and circuit"]
fn numbered_set_schedule_and_returns() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_NUMBERED_DIR")?);
    let read = |suffix: &str| fs::read(directory.join(suffix));
    let (plan, circuit) = load_files(
        &read("noctium.json")?,
        &read("NumberedMembers.exercise.impact.json")?,
        &read("NumberedMembers.exercise.zkir")?,
    )?;
    let state = deployment_state(&plan, &BTreeMap::new())?;
    let call = prepare(
        &plan,
        &BTreeMap::from([("x".into(), json!("7"))]),
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&call, &circuit)?, call.activity_schedule);
    assert_eq!(
        json!(call.returns_json()),
        json!({
            "empty":true,"counterValue":"1","original":"0","roundA":"1","roundB":"1",
            "included":true,"sizeResult":"3","less":true,"added":"5","subtracted":"4",
            "maximum":"12","removed":false,"result":"9"
        })
    );
    Ok(())
}
