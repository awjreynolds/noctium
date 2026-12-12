#![cfg(feature = "zkir-321")]

use base_crypto::{
    fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom},
    hash::HashOutput,
};
use coin_structure::{
    coin::{Info, Nonce, PublicKey, ShieldedTokenType},
    contract::ContractAddress,
    transfer::Recipient,
};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    BookedCoinMapKey, Db, Expr, Instruction, MODULUS, PathPart, Plan, check, create_state,
    field_value, prepare, prepare_with_context, zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, StateValue},
};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

type Inputs = BTreeMap<String, Json>;

fn fixture(name: &str) -> anyhow::Result<(Plan, IrSource)> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_TYPED_BOOKED_COIN_KEYS_DIR")?);
    let stem = format!("TypedBookedCoinKeys.{name}");
    Ok((
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
        IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?,
    ))
}

fn own() -> ContractAddress {
    ContractAddress(HashOutput([7; 32]))
}

fn owners(owner: u8, list_owner: bool) -> Inputs {
    BTreeMap::from([
        ("owner".into(), json!(owner.to_string())),
        ("listOwner".into(), json!(list_owner)),
    ])
}

fn initialized(owners_to_create: &[(u8, bool)]) -> anyhow::Result<ChargedState<Db>> {
    let (plan, circuit) = fixture("setup")?;
    let empty = plan
        .state
        .iter()
        .map(|slot| (slot.name.clone(), json!([])))
        .collect();
    let mut state = create_state(&plan, &empty)?;
    for &(owner, list_owner) in owners_to_create {
        let execution = prepare(
            &plan,
            &owners(owner, list_owner),
            &state,
            &INITIAL_PARAMETERS,
            own(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        state = execution.after.state;
    }
    Ok(state)
}

fn booking(
    state: &ChargedState<Db>,
    nonce: u8,
    index: u64,
    is_contract: bool,
) -> (Inputs, QueryContext<Db>, AlignedValue) {
    let coin = Info {
        nonce: Nonce(HashOutput([nonce; 32])),
        type_: ShieldedTokenType(HashOutput([8; 32])),
        value: 5,
    };
    let address = HashOutput([9; 32]);
    let recipient = if is_contract {
        Recipient::Contract(ContractAddress(address))
    } else {
        Recipient::User(PublicKey(address))
    };
    let mut context = QueryContext::new(state.clone(), own());
    context.call_context.com_indices = context
        .call_context
        .com_indices
        .insert(coin.commitment(&recipient), index);
    let bytes = |n: u8| json!({"kind":"bytes","values":vec![n;32]});
    let mut inputs = owners(1, false);
    inputs.extend([
        ("key".into(), json!("13")),
        ("byteKey".into(), bytes(17)),
        ("nonce".into(), bytes(nonce)),
        ("color".into(), bytes(8)),
        ("amount".into(), json!("5")),
        ("isContract".into(), json!(is_contract)),
        ("recipient".into(), bytes(9)),
    ]);
    (inputs, context, AlignedValue::from(coin.qualify(index)))
}

fn field(n: u64) -> AlignedValue {
    field_value(Fr::from(n))
}

fn record_key(group: u64, active: bool) -> AlignedValue {
    AlignedValue::concat(
        [
            field(group),
            field(u64::from(active)),
            AlignedValue::from(*b"AB"),
        ]
        .iter(),
    )
}

fn at(state: &ChargedState<Db>, slot: usize, path: &[AlignedValue]) -> StateValue<Db> {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected state array")
    };
    let mut current = slots.get(slot).unwrap().clone();
    for key in path {
        let StateValue::Map(entries) = &current else {
            panic!("expected Map at slot {slot}")
        };
        current = (*entries.get(key).expect("missing initialized key")).clone();
    }
    current
}

fn assert_list(value: &StateValue<Db>, expected: &[AlignedValue]) {
    let StateValue::Array(node) = value else {
        panic!("expected List node")
    };
    let StateValue::Cell(size) = node.get(2).unwrap() else {
        panic!("expected List length")
    };
    assert_eq!(**size, AlignedValue::from(expected.len() as u64));
    if let Some((head, tail)) = expected.split_first() {
        let StateValue::Cell(first) = node.get(0).unwrap() else {
            panic!("expected List head")
        };
        assert_eq!(**first, *head);
        assert_list(node.get(1).unwrap(), tail);
    } else {
        assert!(matches!(node.get(0), Some(StateValue::Null)));
        assert!(matches!(node.get(1), Some(StateValue::Null)));
    }
}

#[test]
#[ignore = "requires fresh TypedBookedCoinKeys artifacts"]
fn declared_keys_preserve_bookings_and_siblings() -> anyhow::Result<()> {
    let (plan, circuit) = fixture("store")?;
    let empty = initialized(&[(1, false), (2, true)])?;
    let (mut sibling_inputs, sibling_context, sibling_coin) = booking(&empty, 29, 33, false);
    sibling_inputs.extend(owners(2, true));
    sibling_inputs.insert("key".into(), json!("23"));
    sibling_inputs.insert(
        "byteKey".into(),
        json!({"kind":"bytes","values":vec![21;32]}),
    );
    let seeded =
        prepare_with_context(&plan, &sibling_inputs, sibling_context, &INITIAL_PARAMETERS)?;
    assert_eq!(check(&seeded, &circuit)?, seeded.activity_schedule);
    let initial = seeded.after.state;
    assert_list(
        &at(&initial, 4, &[field(1)]),
        std::slice::from_ref(&sibling_coin),
    );
    let StateValue::Map(members) = &at(&initial, 3, &[field(2)]) else {
        panic!("expected sibling Set")
    };
    assert!(members.get(&sibling_coin).is_some());
    let mut state = initial.clone();
    let mut list = Vec::new();
    for (nonce, index, is_contract) in [(30, 0, false), (31, 41, true), (31, 41, true)] {
        let (inputs, context, qualified) = booking(&state, nonce, index, is_contract);
        let execution = prepare_with_context(&plan, &inputs, context, &INITIAL_PARAMETERS)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 0);
        state = execution.after.state;
        for (slot, path) in [
            (0, vec![field(13)]),
            (1, vec![AlignedValue::from([17u8; 32])]),
            (2, vec![field(1), field(13)]),
            (5, vec![record_key(13, false)]),
        ] {
            let StateValue::Cell(stored) = &at(&state, slot, &path) else {
                panic!("expected coin")
            };
            assert_eq!(**stored, qualified);
            let StateValue::Map(entries) = &at(&state, slot, &path[..path.len() - 1]) else {
                unreachable!()
            };
            assert_eq!(entries.size(), if slot == 2 { 1 } else { 2 });
        }
        list.insert(0, qualified);
        let StateValue::Map(members) = &at(&state, 3, &[field(1)]) else {
            panic!("expected Set")
        };
        assert_eq!(members.size(), list.len().min(2));
        for member in &list {
            assert!(
                matches!(members.get(member), Some(value) if matches!(*value, StateValue::Null))
            );
        }
        assert_list(&at(&state, 4, &[field(0)]), &list);
        for (slot, path) in [
            (0, vec![field(23)]),
            (1, vec![AlignedValue::from([21u8; 32])]),
            (2, vec![field(2), field(23)]),
            (5, vec![record_key(23, true)]),
        ] {
            let StateValue::Cell(stored) = &at(&state, slot, &path) else {
                panic!("expected sibling coin")
            };
            assert_eq!(**stored, sibling_coin);
        }
        for (slot, sibling) in [(3, 2), (4, 1)] {
            assert_eq!(
                at(&state, slot, &[field(sibling)]),
                at(&initial, slot, &[field(sibling)])
            );
        }
    }
    Ok(())
}

fn reject(plan: &Plan, inputs: &Inputs, context: QueryContext<Db>) -> String {
    let error = prepare_with_context(plan, inputs, context, &INITIAL_PARAMETERS)
        .err()
        .expect("invalid booked insertion succeeded");
    format!("{error:#}")
}

#[test]
#[ignore = "requires fresh TypedBookedCoinKeys artifacts"]
fn payload_and_path_errors_reject_before_commit() -> anyhow::Result<()> {
    let (plan, _) = fixture("store")?;
    let state = initialized(&[(1, false)])?;
    let (inputs, context, _) = booking(&state, 30, 41, false);
    for (name, invalid, expected) in [
        ("key", json!(MODULUS), "Native input out of range"),
        (
            "byteKey",
            json!({"kind":"bytes","values":vec![17;31]}),
            "byte input length mismatch",
        ),
        ("listOwner", json!(2), "Bool input requires boolean"),
        ("owner", json!("3"), "missing map path key"),
        ("listOwner", json!(true), "missing map path key"),
        (
            "isContract",
            json!(true),
            "absent from the current transaction",
        ),
    ] {
        let mut bad = inputs.clone();
        bad.insert(name.into(), invalid);
        let error = reject(&plan, &bad, context.clone());
        assert!(error.contains(expected), "{name}: {error}");
    }
    let no_booking = QueryContext::new(state.clone(), own());
    assert!(reject(&plan, &inputs, no_booking).contains("absent from the current transaction"));
    fn selected_key(plan: &mut Plan, slot: u32) -> &mut PathPart {
        plan.operations
            .iter_mut()
            .find_map(|op| match op {
                Instruction::InsertShieldedCoinMap { slot: s, keys, .. }
                | Instruction::InsertShieldedCoinSetTo { slot: s, keys, .. }
                | Instruction::ListPushFrontCoinTo { slot: s, keys, .. }
                    if *s == slot =>
                {
                    keys.first_mut()
                }
                _ => None,
            })
            .expect("typed key")
    }
    for slot in 2..5 {
        let mut bad = plan.clone();
        let part = selected_key(&mut bad, slot);
        part.alignment = "bytes32".into();
        let error = reject(&bad, &inputs, context.clone());
        assert!(error.contains("alignment mismatch"), "{error}");
    }
    for (slot, message) in [
        (3, "missing map path key"),
        (4, "noncanonical Bool map key"),
    ] {
        let mut bad = plan.clone();
        let key = selected_key(&mut bad, slot);
        key.expression = Expr::Constant { value: "3".into() };
        let error = reject(&bad, &inputs, context.clone());
        assert!(error.contains(message), "{error}");
    }
    for (slot, name, expected) in [
        (0, "byteKey", "bytes have no numeric scalar encoding"),
        (1, "key", "map key type mismatch"),
        (5, "byteKey", "record field type mismatch"),
    ] {
        let mut bad = plan.clone();
        let key = bad
            .operations
            .iter_mut()
            .find_map(|op| match op {
                Instruction::InsertShieldedCoinMap { slot: s, key, .. } if *s == slot => Some(key),
                _ => None,
            })
            .unwrap();
        let expression = Expr::Reference { name: name.into() };
        match key {
            BookedCoinMapKey::Scalar(value) => *value = expression,
            BookedCoinMapKey::Record { expressions, .. } => expressions[0] = expression,
        }
        let error = reject(&bad, &inputs, context.clone());
        assert!(error.contains(expected), "{error}");
    }
    let mut bad_schema = plan.clone();
    bad_schema.state[5].kind["tree"]["map"][0]["composite"]["id"] = json!("DifferentRecord");
    let error = reject(&bad_schema, &inputs, context);
    assert!(
        error.contains("booked coin record key differs from state schema"),
        "{error}"
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh TypedBookedCoinKeys artifacts"]
fn ordinary_map_constructors_cannot_assign_coin_indices() -> anyhow::Result<()> {
    let (plan, _) = fixture("store")?;
    let bytes = |value: u8| json!({"tag":"bytes32Literal","values":vec![value;32]});
    let fields = json!([
        bytes(31), bytes(8),
        {"tag":"uint","maximum":u128::MAX.to_string(),"value":"5"},
        {"tag":"uint","maximum":u64::MAX.to_string(),"value":"41"}
    ]);
    for (slot, action) in [
        (
            1,
            json!({
                "kind":"insertRecordMap", "state":"byteCoins", "key":bytes(17), "fields":fields
            }),
        ),
        (
            5,
            json!({
                "kind":"insertRecordKeyMap", "state":"recordCoins",
                "fields":[
                    {"tag":"constant","value":"13"},
                    {"tag":"bool","value":false},
                    {"tag":"bytesLiteral","length":2,"values":[65,66]}
                ],
                "value":{"kind":"record", "fields":fields}
            }),
        ),
    ] {
        let mut forged = plan.clone();
        forged.constructor = Some(serde_json::from_value(json!({
            "parameters":[], "initializers":[], "actions":[action]
        }))?);
        let error = noctium_runtime::construct_state(&forged, &BTreeMap::new())
            .err()
            .expect("ordinary constructor must not create a qualified coin");
        assert_eq!(
            error.to_string(),
            "qualified coin Map writes require a current booking"
        );

        // The same values and keys still initialize an ordinary record.
        forged.state[slot].kind["tree"]["map"][1]["composite"]["fields"][3]["name"] =
            json!("revision");
        let state = noctium_runtime::construct_state(&forged, &BTreeMap::new())?;
        let StateValue::Map(entries) = &at(&state, slot, &[]) else {
            unreachable!()
        };
        assert_eq!(entries.size(), 1);
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh TypedBookedCoinKeys artifacts"]
fn list_and_set_check_their_own_booking_and_recipient() -> anyhow::Result<()> {
    let initial = initialized(&[(1, false)])?;
    for (entry, label) in [
        ("storeList", "qualified coin List"),
        ("storeSet", "shielded coin Set"),
    ] {
        let (plan, circuit) = fixture(entry)?;
        for is_contract in [false, true] {
            let (mut inputs, context, _) = booking(&initial, 31, 41, is_contract);
            let execution =
                prepare_with_context(&plan, &inputs, context.clone(), &INITIAL_PARAMETERS)?;
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            let expected = format!("{label} commitment is absent from the current transaction");
            let no_booking = QueryContext::new(initial.clone(), own());
            let error = reject(&plan, &inputs, no_booking);
            assert!(error.contains(&expected), "{error}");
            inputs.insert("isContract".into(), json!(!is_contract));
            let error = reject(&plan, &inputs, context);
            assert!(error.contains(&expected), "{error}");
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh TypedBookedCoinKeys artifacts"]
fn opaque_keys_preserve_distinct_declared_types() -> anyhow::Result<()> {
    let (plan, circuit) = fixture("storeOpaque")?;
    let state = initialized(&[])?;
    let (mut inputs, context, qualified) = booking(&state, 32, 42, true);
    inputs.retain(|name, _| !matches!(name.as_str(), "owner" | "listOwner" | "key" | "byteKey"));
    inputs.insert(
        "binaryKey".into(),
        json!({"kind":"opaqueBytes","values":[0,255,1]}),
    );
    inputs.insert(
        "textKey".into(),
        json!({"kind":"opaqueString","value":"coin-α"}),
    );
    let execution = prepare_with_context(&plan, &inputs, context.clone(), &INITIAL_PARAMETERS)?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    for (slot, bytes) in [(6, vec![0, 255, 1]), (7, "coin-α".as_bytes().to_vec())] {
        let key = AlignedValue::new(
            FabValue(vec![ValueAtom(bytes)]),
            Alignment::singleton(AlignmentAtom::Compress),
        )
        .unwrap();
        let StateValue::Cell(stored) = &at(&execution.after.state, slot, &[key]) else {
            panic!("expected opaque-keyed coin")
        };
        assert_eq!(**stored, qualified);
    }
    for (name, invalid) in [
        ("binaryKey", json!({"kind":"opaqueBytes","values":[1,0]})),
        (
            "textKey",
            json!({"kind":"opaqueString","value":"coin\u{0}"}),
        ),
    ] {
        let mut bad = inputs.clone();
        bad.insert(name.into(), invalid);
        let error = reject(&plan, &bad, context.clone());
        assert!(error.contains("trailing zero"), "{error}");
    }
    let mut wrong = plan.clone();
    let key = wrong
        .operations
        .iter_mut()
        .find_map(|op| match op {
            Instruction::InsertShieldedCoinMap { slot: 6, key, .. } => Some(key),
            _ => None,
        })
        .unwrap();
    *key = BookedCoinMapKey::Scalar(Expr::Reference {
        name: "textKey".into(),
    });
    let error = reject(&wrong, &inputs, context);
    assert!(error.contains("map key type mismatch"), "{error}");
    Ok(())
}
