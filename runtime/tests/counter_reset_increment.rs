#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{Db, Plan, check, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use refusal::refused_in;
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use storage::{arena::Sp, storage::HashMap};

fn counter(value: u64) -> StateValue<Db> {
    StateValue::Cell(Sp::new(AlignedValue::from(value)))
}

fn seeded_state() -> ChargedState<Db> {
    let spenders = HashMap::new()
        .insert(AlignedValue::from([7u8; 32]), counter(u64::MAX))
        .insert(AlignedValue::from([9u8; 32]), counter(9));
    let owners = HashMap::new().insert(AlignedValue::from([4u8; 32]), StateValue::Map(spenders));
    ChargedState::new(StateValue::Array(
        vec![counter(10), StateValue::Map(owners)].into(),
    ))
}

fn value(state: &ChargedState<Db>, path: &[u8]) -> AlignedValue {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected root state slots")
    };
    if path.is_empty() {
        let StateValue::Cell(cell) = slots.get(0).expect("total") else {
            panic!("expected root Counter")
        };
        return (**cell).clone();
    }
    let StateValue::Map(owners) = slots.get(1).expect("epochs") else {
        panic!("expected owner Map")
    };
    let StateValue::Map(spenders) = &*owners
        .get(&AlignedValue::from([4u8; 32]))
        .expect("selected owner")
    else {
        panic!("expected spender Map")
    };
    let StateValue::Cell(cell) = &*spenders
        .get(&AlignedValue::from([path[0]; 32]))
        .expect("selected spender")
    else {
        panic!("expected nested Counter")
    };
    (**cell).clone()
}

fn tagged(state: ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state,
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn inputs(plan: &Plan, owner: u8, enabled: bool) -> BTreeMap<String, Json> {
    plan.circuit
        .inputs
        .iter()
        .map(|input| {
            let value = match input.name.as_str() {
                "owner" => json!({"kind":"bytes","values":vec![owner;32]}),
                "spender" => json!({"kind":"bytes","values":vec![7u8;32]}),
                "enabled" => json!(enabled),
                other => panic!("unexpected input {other}"),
            };
            (input.name.clone(), value)
        })
        .collect()
}

#[test]
#[ignore = "requires fresh selected-profile CounterResetIncrement artifacts and pinned Compact output"]
fn reset_then_increment_selected_maximum_counter() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_COUNTER_RESET_INCREMENT_DIR")?);
    let plan: Plan = serde_json::from_slice(&fs::read(
        directory.join("CounterResetIncrement.resetThenIncrease.impact.json"),
    )?)?;
    let relation = load_circuit(
        fs::read(directory.join("CounterResetIncrement.resetThenIncrease.zkir"))?.as_slice(),
    )?;
    let compact: Json = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
    assert_eq!(compact["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(compact["runtime"], "0.23.0");
    assert_eq!(
        compact["initial"],
        json!({
            "total":"10", "selected":u64::MAX.to_string(), "sibling":"9"
        })
    );
    assert_eq!(compact["enabled"]["returns"], json!(["10", "1"]));
    assert_eq!(
        compact["enabled"]["state"],
        json!({"total":"10", "selected":"1", "sibling":"9"})
    );
    assert_eq!(
        compact["rejected"],
        json!({
            "disabledOverflow":true,"missingOwner":true,"originalStatePreserved":true
        })
    );

    let initial = seeded_state();
    let before = tagged(initial.clone());
    assert_eq!(value(&initial, &[]), AlignedValue::from(10u64));
    assert_eq!(value(&initial, &[7]), AlignedValue::from(u64::MAX));
    assert_eq!(value(&initial, &[9]), AlignedValue::from(9u64));
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    exact::refused(
        prepare(
            &plan,
            &inputs(&plan, 4, false),
            &initial,
            parameters,
            address,
        ),
        "native state prefix rejected",
    );
    assert_eq!(tagged(initial.clone()), before);
    exact::refused(
        prepare(
            &plan,
            &inputs(&plan, 8, true),
            &initial,
            parameters,
            address,
        ),
        "native state prefix rejected",
    );
    assert_eq!(tagged(initial.clone()), before);

    let execution = prepare(
        &plan,
        &inputs(&plan, 4, true),
        &initial,
        parameters,
        address,
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("totalValue".into(), json!("10")),
            ("epochValue".into(), json!("1")),
        ])
    );
    assert_eq!(
        value(&execution.after.state, &[]),
        AlignedValue::from(10u64)
    );
    assert_eq!(
        value(&execution.after.state, &[7]),
        AlignedValue::from(1u64)
    );
    assert_eq!(
        value(&execution.after.state, &[9]),
        AlignedValue::from(9u64)
    );
    assert_eq!(tagged(initial), before);

    let mut changed = execution;
    changed.preimage.public_transcript_outputs[1] = 2u64.into();
    refused_in(
        "changed bound public output must reject",
        changed.preimage.check(relation.as_ir()),
        "Public transcript input mismatch",
    );
    Ok(())
}
