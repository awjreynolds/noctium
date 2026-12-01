#![cfg(feature = "zkir-321")]

use base_crypto::{fab::AlignedValue, hash::HashOutput};
use coin_structure::{
    coin::{Info as ShieldedCoinInfo, Nonce, ShieldedTokenType},
    contract::ContractAddress,
    transfer::Recipient,
};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Plan, check, create_state, prepare, prepare_with_context, zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, StateValue},
};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

type Fixture = (Plan, IrSource);

fn fixture(name: &str) -> Fixture {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_FIVE_PARENT_BOOKED_COIN_MAP_DIR")
            .expect("set NOCTIUM_FIVE_PARENT_BOOKED_COIN_MAP_DIR to fresh Lean emission"),
    );
    let stem = format!("FiveParentBookedCoinMap.{name}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit =
        IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, circuit)
}

fn bytes(value: u8) -> Json {
    json!({"kind": "bytes", "values": vec![value; 32]})
}

fn coin(nonce: u8) -> ShieldedCoinInfo {
    ShieldedCoinInfo {
        nonce: Nonce(HashOutput([nonce; 32])),
        type_: ShieldedTokenType(HashOutput([8; 32])),
        value: 5,
    }
}

fn path(owner: u8, group: u8) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), bytes(owner)),
        ("group".into(), bytes(group)),
    ])
}

fn store_inputs(
    owner: u8,
    group: u8,
    key: u8,
    coin: &ShieldedCoinInfo,
    own: u8,
) -> BTreeMap<String, Json> {
    let mut inputs = path(owner, group);
    inputs.insert("key".into(), bytes(key));
    inputs.insert("nonce".into(), bytes(coin.nonce.0.0[0]));
    inputs.insert("color".into(), bytes(coin.type_.0.0[0]));
    inputs.insert("amount".into(), json!(coin.value.to_string()));
    inputs.insert("isContract".into(), json!(true));
    inputs.insert("recipient".into(), bytes(own));
    inputs
}

fn at(state: &ChargedState<Db>, keys: &[u8]) -> StateValue<Db> {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected state slots")
    };
    let mut value = slots.get(0).expect("coins slot").clone();
    for key in keys {
        let StateValue::Map(ref entries) = value else {
            panic!("expected Map at {keys:?}")
        };
        value = (*entries
            .get(&AlignedValue::from([*key; 32]))
            .expect("initialized key"))
        .clone();
    }
    value
}

fn booked_context(
    state: ChargedState<Db>,
    own: ContractAddress,
    coin: &ShieldedCoinInfo,
    recipient: ContractAddress,
    index: Option<u64>,
) -> QueryContext<Db> {
    let mut context = QueryContext::new(state, own);
    if let Some(index) = index {
        context.call_context.com_indices = context
            .call_context
            .com_indices
            .insert(coin.commitment(&Recipient::Contract(recipient)), index);
    }
    context
}

#[test]
#[ignore = "requires fresh FiveParentBookedCoinMap artifacts"]
fn five_parent_booked_insert_and_overwrite_match_reference() {
    let setup = fixture("setup");
    let store = fixture("store");
    let mut state = create_state(&setup.0, &BTreeMap::from([("coins".into(), json!([]))])).unwrap();
    for owner in [1, 2] {
        let execution = prepare(
            &setup.0,
            &path(owner, 9),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress(HashOutput([7; 32])),
        )
        .unwrap();
        assert_eq!(
            check(&execution, &setup.1).unwrap(),
            execution.activity_schedule
        );
        state = execution.after.state;
    }
    let selected = [1, 9, 9, 9, 9];
    let sibling = [2, 9, 9, 9, 9];
    let sibling_before = at(&state, &sibling);
    let own = ContractAddress(HashOutput([7; 32]));
    for (nonce, index) in [(30, 0), (31, 0)] {
        let coin = coin(nonce);
        let mut keys = selected.to_vec();
        keys.push(3);
        let inputs = store_inputs(1, 9, 3, &coin, 7);
        let context = booked_context(state.clone(), own, &coin, own, Some(index));
        let execution =
            prepare_with_context(&store.0, &inputs, context, &INITIAL_PARAMETERS).unwrap();
        assert_eq!(
            check(&execution, &store.1).unwrap(),
            execution.activity_schedule
        );
        let stored_value = at(&execution.after.state, &keys);
        let StateValue::Cell(stored) = &stored_value else {
            panic!("expected qualified coin at selected key")
        };
        assert_eq!(**stored, AlignedValue::from(coin.qualify(index)));
        assert_eq!(at(&execution.after.state, &sibling), sibling_before);
        assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);
        state = execution.after.state;
    }

    let rejected = coin(32);
    let inputs = store_inputs(1, 9, 3, &rejected, 7);
    for context in [
        booked_context(state.clone(), own, &rejected, own, None),
        booked_context(
            state.clone(),
            own,
            &rejected,
            ContractAddress(HashOutput([10; 32])),
            Some(2),
        ),
    ] {
        assert!(prepare_with_context(&store.0, &inputs, context, &INITIAL_PARAMETERS).is_err());
    }
    let missing = booked_context(state.clone(), own, &rejected, own, Some(2));
    assert!(
        prepare_with_context(
            &store.0,
            &store_inputs(3, 9, 3, &rejected, 7),
            missing,
            &INITIAL_PARAMETERS,
        )
        .is_err()
    );
    assert_eq!(at(&state, &sibling), sibling_before);
    let selected_map = at(&state, &selected);
    let StateValue::Map(selected_leaves) = &selected_map else {
        panic!("expected selected leaf Map")
    };
    assert!(selected_leaves.contains_key(&AlignedValue::from([3u8; 32])));
    assert!(!selected_leaves.contains_key(&AlignedValue::from([4u8; 32])));
}
