#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context as _, Result};
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{CheckedCircuit, Db, Expr, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

fn owner(value: u8) -> Json {
    let raw = [value; 32];
    json!({"kind":"bytes", "values":raw.as_slice()})
}

fn member(active: bool, amount: u16) -> AlignedValue {
    AlignedValue::concat(&[AlignedValue::from(active), AlignedValue::from(amount)])
}

fn snapshot(state: &ChargedState<Db>) -> Json {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("state array");
    };
    let Some(StateValue::Map(owners)) = slots.get(0) else {
        panic!("owner Map");
    };
    let selected_key: AlignedValue = [0x11u8; 32].into();
    let sibling_key: AlignedValue = [0x22u8; 32].into();
    let selected = owners.get(&selected_key).expect("initialized A");
    let sibling = owners.get(&sibling_key).expect("initialized B");
    let StateValue::Map(selected) = &*selected else {
        panic!("A Set");
    };
    let StateValue::Map(sibling) = &*sibling else {
        panic!("B Set");
    };
    let a = [(false, 513), (true, 513), (true, 515)]
        .into_iter()
        .filter(|(active, amount)| selected.get(&member(*active, *amount)).is_some())
        .map(|(active, amount)| format!("{active}:{amount}"))
        .collect::<Vec<_>>();
    let b = [(true, 514)]
        .into_iter()
        .filter(|(active, amount)| sibling.get(&member(*active, *amount)).is_some())
        .map(|(active, amount)| format!("{active}:{amount}"))
        .collect::<Vec<_>>();
    assert_eq!(a.len(), selected.size());
    assert_eq!(b.len(), sibling.size());
    json!({"owners":owners.size().to_string(), "initializedA":true,
        "a":a, "b":b, "countA":selected.size().to_string(),
        "countB":sibling.size().to_string()})
}

fn checked(
    plan: &Plan,
    relation: &CheckedCircuit,
    inputs: &BTreeMap<String, Json>,
    state: &ChargedState<Db>,
) -> Result<(ChargedState<Db>, BTreeMap<String, Json>)> {
    let execution = prepare(
        plan,
        inputs,
        state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .with_context(|| format!("prepare {}", plan.returns.len()))?;
    assert_eq!(
        check(&execution, relation).with_context(|| format!("check {}", plan.returns.len()))?,
        execution.activity_schedule
    );
    Ok((execution.after.state.clone(), execution.returns_json()))
}

#[test]
#[ignore = "requires fresh NestedRecordSetReset artifacts and compact.json"]
fn selected_record_set_reset_preserves_sibling_and_binds_count() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_NESTED_RECORD_SET_RESET_DIR")?);
    let compact: Json = serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert_eq!(compact["compiler"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");
    let load = |entry: &str| -> Result<(Plan, CheckedCircuit)> {
        let stem = format!("NestedRecordSetReset.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
            load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?,
        ))
    };
    let (init, init_relation) = load("initOwner")?;
    let (seed, seed_relation) = load("seed")?;
    let (reset, reset_relation) = load("resetSelected")?;
    let mut state = create_state(&reset, &BTreeMap::from([("buckets".into(), json!([]))]))?;
    for value in [0x11, 0x22] {
        state = checked(
            &init,
            &init_relation,
            &BTreeMap::from([("owner".into(), owner(value))]),
            &state,
        )?
        .0;
    }
    let seed_inputs = |owner_byte, active, amount: u64| {
        BTreeMap::from([
            ("owner".into(), owner(owner_byte)),
            ("active".into(), json!(active)),
            ("amount".into(), json!(amount.to_string())),
        ])
    };
    for (owner_byte, active, amount) in [(0x11, true, 513), (0x11, false, 513), (0x22, true, 514)] {
        state = checked(
            &seed,
            &seed_relation,
            &seed_inputs(owner_byte, active, amount),
            &state,
        )?
        .0;
    }
    assert_eq!(snapshot(&state), compact["seeded"]);
    let seeded = state.clone();
    let reset_inputs = |owner_byte, enabled, active, amount: u64| {
        BTreeMap::from([
            ("owner".into(), owner(owner_byte)),
            ("enabled".into(), json!(enabled)),
            ("active".into(), json!(active)),
            ("amount".into(), json!(amount.to_string())),
        ])
    };
    let inputs_a = reset_inputs(0x11, false, true, 513);
    let (disabled_a, returns) = checked(&reset, &reset_relation, &inputs_a, &state)?;
    assert_eq!(returns["contains"], json!(true));
    assert_eq!(returns["selectedCount"], json!("2"));
    assert_eq!(snapshot(&disabled_a), compact["seeded"]);
    let inputs_b = reset_inputs(0x22, false, true, 514);
    let (disabled_b, returns) = checked(&reset, &reset_relation, &inputs_b, &disabled_a)?;
    assert_eq!(returns["contains"], json!(true));
    assert_eq!(returns["selectedCount"], json!("1"));
    assert_eq!(snapshot(&disabled_b), compact["seeded"]);
    let clear_inputs = reset_inputs(0x11, true, true, 513);
    let (cleared, returns) = checked(&reset, &reset_relation, &clear_inputs, &disabled_b)?;
    assert_eq!(returns["contains"], json!(false));
    assert_eq!(returns["selectedCount"], json!("0"));
    assert_eq!(snapshot(&cleared), compact["cleared"]);
    let (absent, returns) = checked(
        &reset,
        &reset_relation,
        &reset_inputs(0x11, false, false, 513),
        &cleared,
    )?;
    assert_eq!(returns["contains"], json!(false));
    assert_eq!(returns["selectedCount"], json!("0"));
    assert_eq!(snapshot(&absent), compact["cleared"]);
    let reinserted = checked(
        &seed,
        &seed_relation,
        &seed_inputs(0x11, true, 515),
        &absent,
    )?
    .0;
    assert_eq!(snapshot(&reinserted), compact["reinserted"]);

    let mut wrong_width = clear_inputs.clone();
    let short_owner = [0x11u8; 31];
    wrong_width.insert(
        "owner".into(),
        json!({"kind":"bytes", "values":short_owner.as_slice()}),
    );
    refused(
        prepare(
            &reset,
            &wrong_width,
            &seeded,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "invalid input 'owner': byte input length mismatch",
    );
    assert_eq!(snapshot(&seeded), compact["seeded"]);
    let mut changed_count = reset.clone();
    changed_count.returns[1].expression = Expr::Uint {
        maximum: u64::MAX.to_string(),
        value: "1".into(),
    };
    let execution = prepare(
        &changed_count,
        &clear_inputs,
        &seeded,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    refused(
        execution.preimage.check(reset_relation.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
