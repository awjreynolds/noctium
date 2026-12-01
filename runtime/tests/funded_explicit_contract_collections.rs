#![cfg(feature = "zkir-321")]

use base_crypto::{fab::AlignedValue, hash::HashOutput};
use coin_structure::{
    coin::{Info as ShieldedCoinInfo, Nonce},
    contract::ContractAddress,
    transfer::Recipient,
};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Db, Plan, check, create_state, prepare_with_context, zkir::IrSource};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, StateValue},
};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn bytes(value: &[u8; 32]) -> Json {
    json!({"kind":"bytes", "values":value})
}

fn inputs(coin: &ShieldedCoinInfo, recipient: ContractAddress) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("domain".into(), bytes(&[1; 32])),
        ("nonce".into(), bytes(&coin.nonce.0.0)),
        ("color".into(), bytes(&coin.type_.0.0)),
        ("recipient".into(), bytes(&recipient.0.0)),
    ])
}

fn collection_state(state: &ChargedState<Db>, expected: &[AlignedValue], set_count: usize) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("state slots missing")
    };
    let StateValue::Cell(cell) = slots.get(0).unwrap() else {
        panic!("coin Cell missing")
    };
    assert_eq!(**cell, expected[0]);
    let StateValue::Map(members) = slots.get(1).unwrap() else {
        panic!("coin Set missing")
    };
    assert_eq!(members.iter().count(), set_count);
    for coin in expected {
        assert!(members.contains_key(coin));
    }
    let mut list = slots.get(2).unwrap();
    for (index, expected_coin) in expected.iter().enumerate() {
        let StateValue::Array(node) = list else {
            panic!("coin List node missing")
        };
        let StateValue::Cell(head) = node.get(0).unwrap() else {
            panic!("coin List head missing")
        };
        assert_eq!(**head, *expected_coin);
        let StateValue::Cell(length) = node.get(2).unwrap() else {
            panic!("coin List length missing")
        };
        assert_eq!(
            **length,
            AlignedValue::from((expected.len() - index) as u64)
        );
        list = node.get(1).unwrap();
    }
}

#[test]
#[ignore = "requires fresh FundedExplicitContractCollections artifacts"]
fn explicit_contract_booking_matches_all_root_collection_roles() {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_FUNDED_EXPLICIT_CONTRACT_COLLECTIONS_DIR")
            .expect("set NOCTIUM_FUNDED_EXPLICIT_CONTRACT_COLLECTIONS_DIR"),
    );
    let stem = "FundedExplicitContractCollections.book";
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit =
        IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    let zero = bytes(&[0; 32]);
    let state_config = BTreeMap::from([
        (
            "coinSlot".into(),
            json!({"nonce":zero.clone(), "color":zero,
            "value":"0", "mtIndex":"0"}),
        ),
        ("coinSet".into(), json!([])),
        ("coinList".into(), json!([])),
        ("seedPot".into(), json!([])),
    ]);
    let mut state = create_state(&plan, &state_config).unwrap();
    let own = ContractAddress(HashOutput([7; 32]));
    let recipient = ContractAddress(HashOutput([8; 32]));
    let wrong = ContractAddress(HashOutput([9; 32]));
    let domain = [1; 32];
    let color = own.custom_shielded_token_type(HashOutput(domain));
    let first = ShieldedCoinInfo {
        nonce: Nonce(HashOutput([2; 32])),
        type_: color,
        value: 5,
    };
    let second = ShieldedCoinInfo {
        nonce: Nonce(HashOutput([3; 32])),
        type_: color,
        value: 5,
    };
    let execute =
        |state: &ChargedState<Db>, coin: &ShieldedCoinInfo, booked: Option<ContractAddress>| {
            let mut context = QueryContext::new(state.clone(), own);
            if let Some(booked) = booked {
                context.call_context.com_indices = context
                    .call_context
                    .com_indices
                    .insert(coin.commitment(&Recipient::Contract(booked)), 41);
            }
            prepare_with_context(
                &plan,
                &inputs(coin, recipient),
                context,
                &INITIAL_PARAMETERS,
            )
        };
    assert!(execute(&state, &first, None).is_err());
    assert!(execute(&state, &first, Some(wrong)).is_err());
    let first_run = execute(&state, &first, Some(recipient)).unwrap();
    assert_eq!(
        check(&first_run, &circuit).unwrap(),
        first_run.activity_schedule
    );
    let first_effects = &first_run.guaranteed.as_ref().unwrap().effects;
    assert_eq!(first_effects.claimed_shielded_receives.size(), 0);
    assert_eq!(first_effects.shielded_mints.size(), 1);
    state = first_run.after.state;
    let first_value = AlignedValue::from(first.qualify(41));
    collection_state(&state, &[first_value.clone()], 1);

    let second_run = execute(&state, &second, Some(recipient)).unwrap();
    assert_eq!(
        check(&second_run, &circuit).unwrap(),
        second_run.activity_schedule
    );
    state = second_run.after.state;
    let second_value = AlignedValue::from(second.qualify(41));
    collection_state(&state, &[second_value.clone(), first_value.clone()], 2);
    let repeat = execute(&state, &first, Some(recipient)).unwrap();
    assert_eq!(check(&repeat, &circuit).unwrap(), repeat.activity_schedule);
    state = repeat.after.state;
    collection_state(
        &state,
        &[
            first_value,
            second_value,
            AlignedValue::from(first.qualify(41)),
        ],
        2,
    );
}
