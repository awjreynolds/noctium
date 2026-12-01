#![cfg(feature = "zkir-321")]

use anyhow::Result;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{check, create_state, prepare, zkir::IrSource, Db, Expr, Plan};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn inputs(member: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([(
        "memberValue".into(),
        json!({"kind":"bytes","values":member}),
    )])
}

fn fixture(directory: &std::path::Path, entry: &str) -> Result<(Plan, IrSource)> {
    let stem = format!("ZeroWidthSet.{entry}");
    Ok((
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?,
        IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?,
    ))
}

fn snapshot(state: &ChargedState<Db>) -> Json {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Map(set) = slots.get(0).expect("members slot") else {
        panic!("expected root Set map")
    };
    assert!(set.size() <= 1, "Bytes0 has one possible member");
    let key: AlignedValue = [0u8; 0].into();
    let marker = set.get(&key);
    let present = marker.is_some();
    assert_eq!(present, set.size() == 1);
    if let Some(marker) = marker {
        assert!(
            matches!(&*marker, StateValue::Null),
            "Set value must be Null"
        );
    }
    json!({
        "members": if present { json!([[]]) } else { json!([]) },
        "size": set.size().to_string(),
        "empty": set.size() == 0,
    })
}

#[test]
#[ignore = "requires fresh selected-profile ZeroWidthSet artifacts and pinned Compact output"]
fn native_zero_width_set_matches_compact_and_binds_result() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ZERO_WIDTH_SET_DIR")
            .expect("set NOCTIUM_ZERO_WIDTH_SET_DIR to fresh compiler output"),
    );
    let oracle: Json = serde_json::from_slice(&fs::read(
        std::env::var_os("NOCTIUM_ZERO_WIDTH_SET_COMPACT")
            .expect("set NOCTIUM_ZERO_WIDTH_SET_COMPACT to pinned runner output"),
    )?)?;
    assert_eq!(oracle["compact"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["oneByte"], "rejected-before-write");
    let steps = oracle["steps"].as_array().expect("Compact lifecycle steps");
    assert_eq!(steps.len(), 5);

    let inspect = fixture(&directory, "readMember")?;
    let insert = fixture(&directory, "addMember")?;
    let remove = fixture(&directory, "deleteMember")?;
    for (plan, _) in [&inspect, &insert, &remove] {
        assert_eq!(plan.state.len(), 1);
        assert_eq!(plan.state[0].name, "members");
        assert_eq!(plan.returns.len(), 2);
    }
    let mut state = create_state(&insert.0, &BTreeMap::from([("members".into(), json!([]))]))?;
    assert_eq!(steps[0]["name"], "initial");
    assert_eq!(snapshot(&state), steps[0]["snapshot"]);

    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    for (index, name, operation) in [
        (0, "initial", &inspect),
        (1, "insert", &insert),
        (2, "reinsert", &insert),
        (3, "remove", &remove),
        (4, "absentRemove", &remove),
    ] {
        assert_eq!(steps[index]["name"], name);
        let before = state.clone();
        let execution = prepare(&operation.0, &inputs(&[]), &state, parameters, address)?;
        assert_eq!(
            check(&execution, &operation.1)?,
            execution.activity_schedule
        );
        let returns = execution.returns_json();
        assert_eq!(
            json!([returns["containsMember"], returns["memberCount"]]),
            steps[index]["result"],
            "{name} bound result",
        );
        state = execution.after.state;
        assert_eq!(
            snapshot(&state),
            steps[index]["snapshot"],
            "{name} exact Set state"
        );
        if matches!(name, "initial" | "reinsert" | "absentRemove") {
            assert_eq!(state, before, "{name} must preserve native state");
        }
    }

    let before_invalid = state.clone();
    assert!(prepare(&insert.0, &inputs(&[7]), &state, parameters, address).is_err());
    assert_eq!(
        state, before_invalid,
        "wrong-width input must reject before write"
    );

    let mut changed = inspect.0.clone();
    changed.returns[0].expression = Expr::Bool { value: true };
    let altered = prepare(&changed, &inputs(&[]), &state, parameters, address)?;
    assert_eq!(altered.returns_json()["containsMember"], json!(true));
    assert!(
        check(&altered, &inspect.1).is_err(),
        "changed bound result must reject"
    );
    Ok(())
}
