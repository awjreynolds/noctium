#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{check, create_state, prepare, zkir::IrSource, Db, Execution, Plan};
use onchain_runtime::state::ChargedState;
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn fixture(directory: &PathBuf, entrypoint: &str) -> Result<(Plan, IrSource)> {
    let stem = format!("SelectedRecordListReset.{entrypoint}");
    Ok((
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?,
        IrSource::load(fs::read(directory.join(format!("{stem}.zkir")))?.as_slice())?,
    ))
}

fn inputs(owner: u8, sibling: u8, missing: u8, enabled: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "owner".into(),
            json!({"kind":"bytes", "values":vec![owner; 32]}),
        ),
        (
            "sibling".into(),
            json!({"kind":"bytes", "values":vec![sibling; 32]}),
        ),
        (
            "missing".into(),
            json!({"kind":"bytes", "values":vec![missing; 32]}),
        ),
        ("enabled".into(), json!(enabled)),
    ])
}

fn run(operation: &(Plan, IrSource), state: &ChargedState<Db>) -> Result<Execution> {
    let execution = prepare(
        &operation.0,
        &inputs(1, 2, 3, false),
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(
        check(&execution, &operation.1)?,
        execution.activity_schedule
    );
    Ok(execution)
}

#[test]
#[ignore = "requires fresh SelectedRecordListReset artifacts in NOCTIUM_SELECTED_RECORD_LIST_RESET_DIR"]
fn selected_record_list_reset_matches_compact_and_rejects_missing_owner() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_SELECTED_RECORD_LIST_RESET_DIR")?);
    let seed = fixture(&directory, "seed")?;
    let inspect = fixture(&directory, "inspect")?;
    let reset = fixture(&directory, "resetSelected")?;
    let inactive = fixture(&directory, "inactiveReset")?;
    let missing = fixture(&directory, "queryMissing")?;
    let empty = create_state(&seed.0, &BTreeMap::from([("records".into(), json!([]))]))?;

    let seeded = run(&seed, &empty)?;
    let before = run(&inspect, &seeded.after.state)?;
    assert_eq!(before.after.state, seeded.after.state);
    assert_eq!(
        before.returns_json(),
        BTreeMap::from([
            ("selectedIsEmpty".into(), json!(false)),
            ("selectedLength".into(), json!("2")),
            ("selectedHasHead".into(), json!(true)),
            ("selectedFirst".into(), json!("65535")),
            ("selectedActive".into(), json!(false)),
            ("selectedTag".into(), json!("23")),
            ("siblingIsEmpty".into(), json!(false)),
            ("siblingLength".into(), json!("1")),
            ("siblingHasHead".into(), json!(true)),
            ("siblingFirst".into(), json!("1025")),
            ("siblingActive".into(), json!(true)),
            ("siblingTag".into(), json!("31")),
        ])
    );

    let reset_result = run(&reset, &seeded.after.state)?;
    let after = run(&inspect, &reset_result.after.state)?;
    assert_eq!(after.after.state, reset_result.after.state);
    assert_eq!(after.returns_json()["selectedIsEmpty"], json!(true));
    assert_eq!(after.returns_json()["selectedLength"], json!("0"));
    assert_eq!(after.returns_json()["selectedHasHead"], json!(false));
    assert_eq!(after.returns_json()["selectedFirst"], json!("0"));
    assert_eq!(after.returns_json()["selectedActive"], json!(false));
    assert_eq!(after.returns_json()["selectedTag"], json!("0"));
    for name in [
        "siblingIsEmpty",
        "siblingLength",
        "siblingHasHead",
        "siblingFirst",
        "siblingActive",
        "siblingTag",
    ] {
        assert_eq!(after.returns_json()[name], before.returns_json()[name]);
    }

    let skipped = run(&inactive, &reset_result.after.state)?;
    assert_eq!(skipped.after.state, reset_result.after.state);
    assert!(prepare(
        &missing.0,
        &inputs(1, 2, 3, false),
        &skipped.after.state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .is_err());

    let mut altered_count = before.preimage.clone();
    assert!(altered_count.public_transcript_outputs.len() > 7);
    assert_eq!(altered_count.public_transcript_outputs[7], Fr::from(2u64));
    altered_count.public_transcript_outputs[7] = Fr::from(3u64);
    assert!(altered_count.check(&inspect.1).is_err());
    Ok(())
}
