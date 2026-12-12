#![cfg(feature = "zkir-321")]

#[path = "common/shielded_results.rs"]
mod shielded_results;

use anyhow::Result;
use base_crypto::{fab::AlignedValue, hash::HashOutput};
use coin_structure::{
    coin::{Commitment, Info, Nonce, PublicKey, ShieldedTokenType},
    contract::ContractAddress,
    transfer::Recipient,
};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Expr, Instruction, Plan, ShieldedAction, check, prepare_with_context, zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, StateValue},
};
use serde_json::{Value as Json, json};
use shielded_results::{oracle, result_value};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use storage::{arena::Sp, storage::HashMap};

fn fixture(entry: &str) -> Result<(Plan, IrSource)> {
    let root = PathBuf::from(env::var("NOCTIUM_SHIELDED_OPERATIONS_DIR")?);
    let open =
        |suffix: &str| fs::File::open(root.join(format!("ShieldedOperations.{entry}.{suffix}")));
    Ok((
        serde_json::from_reader(open("impact.json")?)?,
        IrSource::load(open("zkir")?)?,
    ))
}

fn bytes(value: HashOutput) -> Json {
    json!({"kind":"bytes","values":value.0})
}

fn coin(nonce: u8, value: u128) -> Info {
    Info {
        nonce: Nonce(HashOutput([nonce; 32])),
        type_: ShieldedTokenType(HashOutput([1; 32])),
        value,
    }
}

fn state(source: Option<Info>) -> ChargedState<Db> {
    let mut map = HashMap::default();
    for (coin, index) in [(Some(coin(9, 23)), 13), (source, 17)] {
        if let Some(coin) = coin {
            map = map.insert(
                AlignedValue::from(coin.nonce),
                StateValue::Cell(Sp::new(AlignedValue::from(coin.qualify(index)))),
            );
        }
    }
    ChargedState::new(StateValue::Array(vec![StateValue::Map(map)].into()))
}

fn booked(source: Option<Info>, bookings: &[Commitment]) -> QueryContext<Db> {
    let mut context = QueryContext::new(state(source), ContractAddress::default());
    for (index, commitment) in bookings.iter().enumerate() {
        context.call_context.com_indices = context
            .call_context
            .com_indices
            .insert(*commitment, 29 + index as u64);
    }
    context
}

#[test]
#[ignore = "requires fresh ShieldedOperations artifacts"]
fn guarded_receive_stages_in_order_without_storing_or_deduplicating_outputs() -> Result<()> {
    let (plan, relation) = fixture("receive")?;
    let owner = Recipient::Contract(ContractAddress::default());
    let first = coin(2, 5);
    let other = coin(3, 7);
    for (second, active) in [
        (other, true),
        (first, true),
        (other, false),
        (coin(4, u128::MAX), true),
    ] {
        let mut inputs = BTreeMap::from([
            ("nonceA".into(), bytes(first.nonce.0)),
            ("nonceB".into(), bytes(second.nonce.0)),
            ("color".into(), bytes(first.type_.0)),
            ("amountA".into(), json!("5")),
            ("amountB".into(), json!(second.value.to_string())),
            ("active".into(), json!(active)),
        ]);
        let mut coins = vec![first];
        let mut bookings = vec![first.commitment(&owner)];
        if active {
            coins.push(second);
            if second != first {
                bookings.push(second.commitment(&owner));
            }
        }
        let context = booked(None, &bookings);
        let run = |inputs: &BTreeMap<_, _>, ctx| {
            prepare_with_context(&plan, inputs, ctx, &INITIAL_PARAMETERS)
        };
        let execution = run(&inputs, context.clone())?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert!(execution.returns().is_empty() && execution.returns_json().is_empty());
        assert_eq!(execution.after.state, context.state);
        let expected: Vec<_> = coins
            .into_iter()
            .map(|coin| ShieldedAction::Output {
                coin,
                recipient: owner.clone(),
            })
            .collect();
        assert_eq!(execution.shielded_actions(), expected);
        let effects = &execution.after.effects;
        assert_eq!(effects.claimed_shielded_receives.size(), bookings.len());
        assert!(
            bookings
                .iter()
                .all(|c| effects.claimed_shielded_receives.member(c))
        );
        assert_eq!(effects.claimed_nullifiers.size(), 0);
        assert_eq!(effects.claimed_shielded_spends.size(), 0);
        let wrong = second.commitment(&Recipient::User(PublicKey(HashOutput([0; 32]))));
        assert!(run(&inputs, booked(None, &[wrong])).is_err());
        if active && second != first {
            assert!(run(&inputs, booked(None, &[bookings[0], wrong])).is_err());
            let mut overlap = context.clone();
            overlap.call_context.com_indices =
                overlap.call_context.com_indices.insert(bookings[1], 29);
            let error = run(&inputs, overlap)
                .err()
                .expect("distinct output bookings overlapped");
            assert!(format!("{error:#}").contains("shielded bookings overlap"));
        }
        inputs.insert(
            "amountA".into(),
            json!("340282366920938463463374607431768211456"),
        );
        assert!(run(&inputs, context).is_err());
    }
    Ok(())
}

fn sorted(claims: impl Iterator<Item = HashOutput>) -> Json {
    let mut digests: Vec<_> = claims.map(|v| hex::encode(v.0)).collect();
    digests.sort();
    json!(digests)
}

fn send_case(
    plan: &Plan,
    relation: &IrSource,
    immediate: bool,
    case: &Json,
    recipient: Recipient,
    equal_bytes: bool,
) -> Result<()> {
    let source = coin(2, 5);
    let owner = Recipient::Contract(ContractAddress::default());
    let amount: u128 = case["amount"].as_str().unwrap().parse()?;
    let (is_contract, target) = match &recipient {
        Recipient::Contract(address) => (true, address.0),
        Recipient::User(key) => (false, key.0),
    };
    let mut inputs = BTreeMap::from([
        ("nonce".into(), bytes(source.nonce.0)),
        ("sendAmount".into(), json!(amount.to_string())),
        ("isContract".into(), json!(is_contract)),
        ("recipient".into(), bytes(target)),
    ]);
    let mut bookings = vec![];
    if immediate {
        inputs.insert("amount".into(), json!("5"));
        inputs.insert("color".into(), bytes(source.type_.0));
        bookings.push(source.commitment(&owner));
    }
    let mut actions = vec![ShieldedAction::Input {
        coin: source.qualify(if immediate { 0 } else { 17 }),
        immediate,
    }];
    let sent = source.evolve_from(b"midnight:kernel:nonce_evolve", amount, source.type_);
    bookings.push(sent.commitment(&recipient));
    actions.push(ShieldedAction::Output {
        coin: sent,
        recipient: recipient.clone(),
    });
    if amount < source.value {
        let change = source.evolve_from(
            b"midnight:kernel:nonce_evolve/2",
            source.value - amount,
            source.type_,
        );
        bookings.push(change.commitment(&owner));
        actions.push(ShieldedAction::Output {
            coin: change,
            recipient: owner.clone(),
        });
    }
    let initial = (!immediate).then_some(source);
    let context = booked(initial, &bookings);
    let run = |plan: &Plan, inputs: &BTreeMap<_, _>, ctx| {
        prepare_with_context(plan, inputs, ctx, &INITIAL_PARAMETERS)
    };
    let execution = run(plan, &inputs, context.clone())?;
    assert_eq!(check(&execution, relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("result".into(), result_value(&case["result"]))])
    );
    assert_eq!(execution.shielded_actions(), actions);
    assert_eq!(execution.after.state.get_ref(), state(None).get_ref());
    let effects = &execution.after.effects;
    assert_eq!(
        sorted(effects.claimed_nullifiers.iter().map(|v| v.0)),
        case["claimedNullifiers"]
    );
    if equal_bytes {
        assert!(
            effects
                .claimed_shielded_spends
                .member(&sent.commitment(&recipient))
        );
        assert!(
            !effects
                .claimed_shielded_receives
                .member(&sent.commitment(&recipient))
        );
        assert_ne!(
            sent.commitment(&recipient),
            sent.commitment(&Recipient::Contract(ContractAddress(target)))
        );
        assert_eq!(effects.claimed_shielded_spends.size(), actions.len() - 1);
        assert_eq!(
            effects.claimed_shielded_receives.size(),
            usize::from(amount < source.value)
        );
    } else {
        assert_eq!(
            sorted(effects.claimed_shielded_spends.iter().map(|v| v.0)),
            case["claimedShieldedSpends"]
        );
        assert_eq!(
            sorted(effects.claimed_shielded_receives.iter().map(|v| v.0)),
            case["claimedShieldedReceives"]
        );
    }
    assert!(
        run(plan, &inputs, execution.after.clone()).is_err(),
        "reused input"
    );
    for i in 0..bookings.len() {
        for other in &bookings[..i] {
            let mut overlap = context.clone();
            let index = *overlap.call_context.com_indices.get(other).unwrap();
            overlap.call_context.com_indices =
                overlap.call_context.com_indices.insert(bookings[i], index);
            let error = run(plan, &inputs, overlap)
                .err()
                .expect("input or output booking overlapped");
            assert!(format!("{error:#}").contains("shielded bookings overlap"));
        }
        let mut wrong = bookings.clone();
        wrong[i] = Commitment(HashOutput([0xff; 32]));
        assert!(
            run(plan, &inputs, booked(initial, &wrong)).is_err(),
            "wrong booking {i}"
        );
    }

    // Change one field of the staged output, leaving its original claim intact.
    for change_nonce in [false, true] {
        let mut changed = plan.clone();
        let Some(Instruction::OutputShielded {
            nonce, recipient, ..
        }) = changed
            .operations
            .iter_mut()
            .find(|i| matches!(i, Instruction::OutputShielded { .. }))
        else {
            panic!("missing sent output")
        };
        let field = if change_nonce { nonce } else { recipient };
        *field = Expr::Reference {
            name: "nonce".into(),
        };
        assert!(run(&changed, &inputs, context.clone()).is_err());
    }
    let mut changed = plan.clone();
    let Some(Instruction::SpendShieldedInput { mt_index, .. }) = changed
        .operations
        .iter_mut()
        .find(|i| matches!(i, Instruction::SpendShieldedInput { .. }))
    else {
        panic!("missing spend")
    };
    *mt_index = Expr::Uint {
        maximum: u64::MAX.to_string(),
        value: "1".into(),
    };
    assert!(run(&changed, &inputs, context.clone()).is_err());

    // Leave the descriptors intact and change only an active receive claim.
    for (index, active) in [recipient == owner, amount < source.value]
        .into_iter()
        .enumerate()
    {
        if !active {
            continue;
        }
        let mut changed = plan.clone();
        let digest = changed
            .operations
            .iter_mut()
            .filter_map(|op| {
                let Instruction::Guarded { operation, .. } = op else {
                    return None;
                };
                match operation.as_mut() {
                    Instruction::ClaimShielded { digest, .. } => Some(digest),
                    _ => None,
                }
            })
            .nth(index)
            .expect("missing guarded receive");
        *digest = Expr::Reference {
            name: "nonce".into(),
        };
        let altered = run(&changed, &inputs, context.clone())?;
        assert_eq!(altered.shielded_actions(), execution.shielded_actions());
        assert_eq!(altered.returns_json(), execution.returns_json());
        assert!(check(&altered, relation).is_err());
    }

    let mut changed = plan.clone();
    let leaf = changed.return_views[0].fields.last().unwrap();
    changed
        .returns
        .iter_mut()
        .find(|ret| ret.name == *leaf)
        .unwrap()
        .expression = Expr::Constant { value: "6".into() };
    let altered = run(&changed, &inputs, context.clone())?;
    assert_ne!(altered.returns_json(), execution.returns_json());
    assert_eq!(altered.shielded_actions(), execution.shielded_actions());
    assert!(check(&altered, relation).is_err());

    if amount == 5 {
        let mut over = inputs.clone();
        over.insert("sendAmount".into(), json!("6"));
        let mut funded = bookings;
        funded.push(
            source
                .evolve_from(b"midnight:kernel:nonce_evolve", 6, source.type_)
                .commitment(&recipient),
        );
        assert!(run(plan, &over, booked(initial, &funded)).is_err());
        assert_eq!(context.state.get_ref(), state(initial).get_ref());
        assert_eq!(context.effects.claimed_nullifiers.size(), 0);
        check(&run(plan, &inputs, context)?, relation)?;
    }
    Ok(())
}

fn sends(entry: &str, immediate: bool) -> Result<()> {
    let (plan, relation) = fixture(entry)?;
    let oracle = oracle()?;
    assert_eq!(
        oracle["overspendRejected"],
        json!(["self", "other", "wallet"])
    );
    for case in oracle["cases"].as_array().unwrap() {
        let recipient = match case["recipient"].as_str().unwrap() {
            "self" => Recipient::Contract(ContractAddress::default()),
            "other" => Recipient::Contract(ContractAddress(HashOutput([4; 32]))),
            "wallet" => Recipient::User(PublicKey(HashOutput([3; 32]))),
            _ => unreachable!(),
        };
        send_case(&plan, &relation, immediate, case, recipient, false)?;
        if case["recipient"] == "wallet" {
            for target in [0, 4] {
                send_case(
                    &plan,
                    &relation,
                    immediate,
                    case,
                    Recipient::User(PublicKey(HashOutput([target; 32]))),
                    true,
                )?;
            }
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh ShieldedOperations artifacts"]
fn qualified_send_matches_all_recipients_and_inclusive_amounts() -> Result<()> {
    sends("send", false)
}

#[test]
#[ignore = "requires fresh ShieldedOperations artifacts"]
fn immediate_send_matches_all_recipients_and_inclusive_amounts() -> Result<()> {
    sends("sendImmediate", true)
}
