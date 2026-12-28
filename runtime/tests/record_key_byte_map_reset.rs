#[path = "common/exact.rs"]
mod exact;
use anyhow::{Context, Result};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, check, create_state, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, fs, path::PathBuf};

type Fixture = (Plan, CheckedCircuit);

fn fixture(name: &str) -> Result<Fixture> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_RECORD_KEY_BYTE_MAP_RESET_DIR")
            .context("set NOCTIUM_RECORD_KEY_BYTE_MAP_RESET_DIR to fresh selected artifacts")?,
    );
    let stem = format!("RecordKeyByteMapReset.{name}");
    let plan = serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, circuit))
}

fn byte_json(value: &[u8]) -> Json {
    json!({"kind": "bytes", "values": value})
}

fn aligned_bytes(value: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(value)]),
        Alignment::singleton(AlignmentAtom::Bytes {
            length: value.len() as u32,
        }),
    )
    .unwrap()
}

fn owner(byte: u8) -> [u8; 32] {
    [byte; 32]
}

fn id(last: u8) -> [u8; 33] {
    let mut value = [3; 33];
    value[32] = last;
    value
}

fn digest(last: u8) -> [u8; 33] {
    let mut value = [6; 33];
    value[32] = last;
    value
}

fn record_key(last: u8) -> AlignedValue {
    AlignedValue::concat(&[aligned_bytes(&[7]), aligned_bytes(&id(last))])
}

fn profile(label: u8, last: u8) -> AlignedValue {
    AlignedValue::concat(&[aligned_bytes(&[label]), aligned_bytes(&digest(last))])
}

fn lookup_inputs(who: u8, last: u8) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), byte_json(&owner(who))),
        ("tag".into(), byte_json(&[7])),
        ("id".into(), byte_json(&id(last))),
    ])
}

fn store_inputs(who: u8, last: u8, label: u8, digest_last: u8) -> BTreeMap<String, Json> {
    let mut inputs = lookup_inputs(who, last);
    inputs.insert("label".into(), byte_json(&[label]));
    inputs.insert("digest".into(), byte_json(&digest(digest_last)));
    inputs
}

fn clear_inputs(who: u8, active: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), byte_json(&owner(who))),
        ("active".into(), json!(active)),
    ])
}

fn run(
    fixture: &Fixture,
    inputs: &BTreeMap<String, Json>,
    state: &ChargedState<Db>,
) -> Result<Execution> {
    let execution = prepare(
        &fixture.0,
        inputs,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &fixture.1)?, execution.activity_schedule);
    Ok(execution)
}

fn tagged_bytes(state: &ChargedState<Db>) -> Result<Vec<u8>> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes)?;
    Ok(bytes)
}

fn check_structure(
    state: &ChargedState<Db>,
    compact: &Json,
    step: &str,
    selected_entries: &[(u8, u8, u8)],
    has_missing: bool,
) -> Result<()> {
    let expected = &compact["counts"][step];
    let StateValue::Array(slots) = state.get_ref() else {
        anyhow::bail!("expected contract state slots");
    };
    let Some(StateValue::Map(owners)) = slots.get(0) else {
        anyhow::bail!("expected owner Map");
    };
    assert_eq!(owners.size(), expected["owners"].as_u64().unwrap() as usize);
    let selected = owners
        .get(&aligned_bytes(&owner(1)))
        .context("selected owner retained")?;
    let StateValue::Map(selected) = &*selected else {
        anyhow::bail!("expected selected child Map");
    };
    assert_eq!(
        selected.size(),
        expected["selected"].as_u64().unwrap() as usize
    );
    for &(key_last, label, digest_last) in selected_entries {
        let value = selected
            .get(&record_key(key_last))
            .context("selected record retained")?;
        let StateValue::Cell(value) = &*value else {
            anyhow::bail!("expected selected Profile record cell");
        };
        assert_eq!(**value, profile(label, digest_last));
    }
    for key_last in [4, 5] {
        if !selected_entries.iter().any(|entry| entry.0 == key_last) {
            assert!(selected.get(&record_key(key_last)).is_none());
        }
    }
    let sibling = owners
        .get(&aligned_bytes(&owner(2)))
        .context("sibling owner retained")?;
    let StateValue::Map(sibling) = &*sibling else {
        anyhow::bail!("expected sibling child Map");
    };
    assert_eq!(
        sibling.size(),
        expected["sibling"].as_u64().unwrap() as usize
    );
    let sibling_value = sibling
        .get(&record_key(4))
        .context("complete sibling record retained")?;
    let StateValue::Cell(sibling_value) = &*sibling_value else {
        anyhow::bail!("expected sibling Profile record cell");
    };
    assert_eq!(**sibling_value, profile(21, 6));
    let missing = owners.get(&aligned_bytes(&owner(3)));
    assert_eq!(missing.is_some(), has_missing);
    if let Some(missing) = missing {
        let StateValue::Map(missing) = &*missing else {
            anyhow::bail!("expected missing owner's empty child Map");
        };
        assert_eq!(
            missing.size(),
            expected["missing"].as_u64().unwrap() as usize
        );
    }
    Ok(())
}

fn check_lookup(
    fixture: &Fixture,
    state: &ChargedState<Db>,
    who: u8,
    key_last: u8,
    expected: &Json,
) -> Result<()> {
    let before = tagged_bytes(state)?;
    let result = run(fixture, &lookup_inputs(who, key_last), state)?;
    assert_eq!(
        Json::Object(result.returns_json().into_iter().collect()),
        *expected
    );
    assert_eq!(tagged_bytes(&result.after.state)?, before);
    Ok(())
}

#[test]
#[ignore = "requires fresh RecordKeyByteMapReset artifacts and pinned Compact output JSON"]
fn record_key_byte_map_reset_matches_compact() -> Result<()> {
    let compact_path = std::env::var_os("NOCTIUM_RECORD_KEY_BYTE_MAP_RESET_COMPACT")
        .context("set NOCTIUM_RECORD_KEY_BYTE_MAP_RESET_COMPACT to pinned Compact output JSON")?;
    let compact: Json = serde_json::from_slice(&fs::read(compact_path)?)?;
    assert_eq!(compact["fixture"], "RecordKeyByteMapReset");
    assert_eq!(compact["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");

    let store = fixture("store")?;
    let clear = fixture("clearSelected")?;
    let lookup = fixture("lookup")?;
    let mut state = create_state(&store.0, &BTreeMap::from([("profiles".into(), json!([]))]))?;
    for (who, key_last, label, digest_last) in [(1, 4, 11, 4), (1, 5, 12, 5), (2, 4, 21, 6)] {
        state = run(
            &store,
            &store_inputs(who, key_last, label, digest_last),
            &state,
        )?
        .after
        .state;
    }
    check_structure(&state, &compact, "seeded", &[(4, 11, 4), (5, 12, 5)], false)?;
    check_lookup(&lookup, &state, 1, 4, &compact["profiles"]["first"])?;
    check_lookup(&lookup, &state, 1, 5, &compact["profiles"]["second"])?;
    check_lookup(&lookup, &state, 2, 4, &compact["profiles"]["sibling"])?;

    let seeded_bytes = tagged_bytes(&state)?;
    state = run(&clear, &clear_inputs(1, false), &state)?.after.state;
    assert_eq!(tagged_bytes(&state)?, seeded_bytes);
    assert_eq!(compact["disabledTaggedBytesPreserved"], true);
    check_structure(
        &state,
        &compact,
        "inactive",
        &[(4, 11, 4), (5, 12, 5)],
        false,
    )?;

    state = run(&clear, &clear_inputs(1, true), &state)?.after.state;
    check_structure(&state, &compact, "cleared", &[], false)?;
    let cleared_bytes = tagged_bytes(&state)?;
    exact::refused(
        run(&lookup, &lookup_inputs(1, 4), &state),
        "missing map path key",
    );
    assert_eq!(tagged_bytes(&state)?, cleared_bytes);
    assert_eq!(compact["clearedStrictReadRejected"], true);
    check_lookup(&lookup, &state, 2, 4, &compact["profiles"]["sibling"])?;

    state = run(&store, &store_inputs(1, 4, 13, 7), &state)?.after.state;
    check_structure(&state, &compact, "afterReinsert", &[(4, 13, 7)], false)?;
    check_lookup(&lookup, &state, 1, 4, &compact["profiles"]["reinserted"])?;
    check_lookup(&lookup, &state, 2, 4, &compact["profiles"]["sibling"])?;

    let before_missing = tagged_bytes(&state)?;
    state = run(&clear, &clear_inputs(3, false), &state)?.after.state;
    assert_eq!(tagged_bytes(&state)?, before_missing);
    assert_eq!(compact["disabledMissingTaggedBytesPreserved"], true);
    state = run(&clear, &clear_inputs(3, true), &state)?.after.state;
    check_structure(&state, &compact, "afterMissing", &[(4, 13, 7)], true)?;
    check_lookup(&lookup, &state, 1, 4, &compact["profiles"]["reinserted"])?;
    check_lookup(&lookup, &state, 2, 4, &compact["profiles"]["sibling"])?;
    Ok(())
}
