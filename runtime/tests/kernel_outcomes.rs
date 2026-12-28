#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{PublicAddress, ShieldedTokenType, TokenType, UnshieldedTokenType, UserAddress},
    contract::ContractAddress,
};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Instruction, Plan, check, create_state, load_circuit, prepare_with_context,
};
use onchain_runtime::context::{ClaimedUnshieldedSpendsKey, QueryContext};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

fn fixture(var: &str, stem: &str) -> Result<(Plan, CheckedCircuit)> {
    let dir = PathBuf::from(env::var(var)?);
    let open = |ext: &str| File::open(dir.join(format!("{stem}.{ext}")));
    Ok((
        serde_json::from_reader(open("impact.json")?)?,
        load_circuit(open("zkir")?)?,
    ))
}

fn bytes(value: HashOutput) -> Json {
    json!({"kind":"bytes","values":value.0})
}

fn hash(value: &Json) -> HashOutput {
    HashOutput(
        hex::decode(value.as_str().unwrap())
            .unwrap()
            .try_into()
            .unwrap(),
    )
}

fn context(plan: &Plan, address: ContractAddress) -> Result<QueryContext<Db>> {
    Ok(QueryContext::new(
        create_state(plan, &BTreeMap::new())?,
        address,
    ))
}

#[test]
#[ignore = "requires freshly emitted NativeUnshieldedSend"]
fn consecutive_sends_credit_only_contract_self() -> Result<()> {
    let (plan, ir) = fixture("NOCTIUM_UNSHIELDED_SEND_DIR", "NativeUnshieldedSend.send")?;
    let own = ContractAddress(HashOutput([9; 32]));
    let other = ContractAddress(HashOutput([23; 32]));
    let color = HashOutput([1; 32]);
    let token = TokenType::Unshielded(UnshieldedTokenType(color));
    let mut source = context(&plan, own)?;
    let amounts = [
        (PublicAddress::Contract(own), 7u128),
        (PublicAddress::Contract(other), 5),
        (PublicAddress::User(UserAddress(own.0)), 3),
    ];
    for (target, amount) in &amounts {
        let (is_contract, recipient) = match target {
            PublicAddress::Contract(address) => (true, address.0),
            PublicAddress::User(address) => (false, address.0),
        };
        let args = BTreeMap::from([
            ("color".into(), bytes(color)),
            ("amount".into(), json!(amount.to_string())),
            ("recipient".into(), bytes(recipient)),
            ("isContract".into(), json!(is_contract)),
        ]);
        let call = prepare_with_context(&plan, &args, source, &INITIAL_PARAMETERS)?;
        check(&call, &ir)?;
        source = call.after;
    }
    let effects = source.effects;
    assert_eq!(effects.unshielded_outputs.get(&token).as_deref(), Some(&15));
    assert_eq!(effects.unshielded_inputs.get(&token).as_deref(), Some(&7));
    assert_eq!(effects.claimed_unshielded_spends.size(), 3);
    for (target, amount) in amounts {
        let key = ClaimedUnshieldedSpendsKey(token, target);
        assert_eq!(
            effects.claimed_unshielded_spends.get(&key).as_deref(),
            Some(&amount)
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires freshly emitted ComposedReceiveUnshielded and BalanceReceiveSameCall"]
fn receive_accumulates_by_color_without_changing_the_starting_balance() -> Result<()> {
    let (plan, ir) = fixture(
        "NOCTIUM_COMPOSED_RECEIVE_U64_ENDPOINT_DIR",
        "ComposedReceiveUnshielded.receive",
    )?;
    let (snapshot, snapshot_ir) = fixture(
        "NOCTIUM_BALANCE_RECEIVE_DIR",
        "BalanceReceiveSameCall.inspect",
    )?;
    let color = HashOutput(std::array::from_fn(|i| (i + 1) as u8));
    let other = HashOutput([2; 32]);
    let token = TokenType::Unshielded(UnshieldedTokenType(color));
    let second = TokenType::Unshielded(UnshieldedTokenType(other));
    let mut source = context(&plan, ContractAddress::default())?;
    source.call_context.balance = source.call_context.balance.insert(token, 17);
    let args = BTreeMap::from([
        ("color".into(), bytes(color)),
        ("expected".into(), json!("17")),
        ("enabled".into(), json!(true)),
    ]);
    let read = prepare_with_context(&snapshot, &args, source.clone(), &INITIAL_PARAMETERS)?;
    check(&read, &snapshot_ir)?;
    assert_eq!(read.returns_json()["before"], "17");
    assert_eq!(read.returns_json()["after"], "17");
    assert_eq!(
        read.after.effects.unshielded_inputs.get(&token).as_deref(),
        Some(&7)
    );
    let run = |amount: &str, next: HashOutput, enabled| {
        let inputs = BTreeMap::from([
            ("firstColor".into(), bytes(color)),
            ("secondColor".into(), bytes(next)),
            ("firstAmount".into(), json!(amount)),
            ("secondAmount".into(), json!("3")),
            ("secondEnabled".into(), json!(enabled)),
        ]);
        prepare_with_context(&plan, &inputs, source.clone(), &INITIAL_PARAMETERS)
    };
    for (first, next, enabled, total, separate) in [
        (2, color, true, 5, None),
        (2, other, true, 2, Some(3)),
        (2, color, false, 2, None),
        (u128::MAX, color, false, u128::MAX, None),
    ] {
        let call = run(&first.to_string(), next, enabled)?;
        check(&call, &ir)?;
        let effects = call.after.effects;
        assert_eq!(
            effects.unshielded_inputs.get(&token).as_deref(),
            Some(&total)
        );
        assert_eq!(
            effects.unshielded_inputs.get(&second).as_deref(),
            separate.as_ref()
        );
        assert_eq!(call.after.call_context.balance, source.call_context.balance);
        assert_eq!(call.after.state, source.state);
    }
    refused(
        run("340282366920938463463374607431768211456", color, false),
        "invalid input 'firstAmount': unsigned value outside declared type",
    );
    Ok(())
}

#[test]
#[ignore = "requires freshly emitted NativeStandaloneMints"]
fn standalone_mint_totals_reject_a_substituted_namespace() -> Result<()> {
    let issuer = ContractAddress(HashOutput([9; 32]));
    let (plan, ir) = fixture(
        "NOCTIUM_STANDALONE_MINTS_DIR",
        "NativeStandaloneMints.record",
    )?;
    let domain = HashOutput(std::array::from_fn(|i| i as u8));
    let args = BTreeMap::from([
        ("domain".into(), bytes(domain)),
        ("amount".into(), json!("17")),
        ("enabled".into(), json!(true)),
        ("addSecond".into(), json!(true)),
    ]);
    let initial = context(&plan, issuer)?;
    let run = |p| prepare_with_context(p, &args, initial.clone(), &INITIAL_PARAMETERS);
    let recorded = run(&plan)?;
    check(&recorded, &ir)?;
    assert_eq!(recorded.after.state, initial.state);
    let totals = &recorded.after.effects;
    assert_eq!(totals.unshielded_mints.get(&domain).as_deref(), Some(&19));
    assert_eq!(totals.shielded_mints.get(&domain).as_deref(), Some(&19));
    let mut altered = plan.clone();
    let unshielded = altered
        .operations
        .iter_mut()
        .find_map(|op| match op {
            Instruction::Guarded { operation, .. }
                if matches!(operation.as_ref(), Instruction::MintUnshielded { .. }) =>
            {
                Some(operation.as_mut())
            }
            _ => None,
        })
        .unwrap();
    let Instruction::MintUnshielded { domain, amount } = unshielded else {
        unreachable!()
    };
    *unshielded = Instruction::MintShielded {
        domain: domain.clone(),
        amount: amount.clone(),
    };
    let altered = run(&altered)?;
    refused(
        altered.preimage.check(ir.as_ir()),
        "Public transcript input mismatch",
    );

    Ok(())
}

#[test]
#[ignore = "requires freshly emitted NativeTaggedAccumulation and NativeTaggedSettlement"]
fn funded_calls_bind_issuer_totals_to_each_finalized_namespace() -> Result<()> {
    let settlement: Json = serde_json::from_str(include_str!(
        "../../docs/development/native-tagged-settlement-localnet-receipt.json"
    ))?;
    // The last step is the finalized call. It names each balance by token kind and color.
    let settled = settlement["steps"].as_array().unwrap().last().unwrap();
    let balances = settled["balances"].as_object().unwrap();
    assert_eq!(balances.len(), 2);
    let color = balances
        .keys()
        .find_map(|token| token.strip_prefix("unshielded:"))
        .unwrap();
    let settled_balances = json!({
        "unshielded": balances[&format!("unshielded:{color}")],
        "shielded": balances[&format!("shielded:{color}")],
    });
    let domain = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let undeployed = ContractAddress(HashOutput([9; 32]));
    let settled_issuer = ContractAddress(hash(&settled["contractAddress"]));
    assert_eq!(
        settled_issuer.custom_unshielded_token_type(domain).0,
        hash(&json!(color))
    );
    for (var, stem, issuer, balances) in [
        (
            "NOCTIUM_TAGGED_ACCUMULATION_DIR",
            "NativeTaggedAccumulation.settle",
            undeployed,
            json!({"unshielded":"17", "shielded":"23"}),
        ),
        (
            "NOCTIUM_SETTLEMENT_DIR",
            "NativeTaggedSettlement.settle",
            settled_issuer,
            settled_balances,
        ),
    ] {
        let color = issuer.custom_unshielded_token_type(domain);
        let (plan, ir) = fixture(var, stem)?;
        let mut args = BTreeMap::from([("domain".into(), bytes(domain))]);
        if stem == "NativeTaggedAccumulation.settle" {
            args.insert("wrongAmount".into(), json!(false));
        }
        let call =
            prepare_with_context(&plan, &args, context(&plan, issuer)?, &INITIAL_PARAMETERS)?;
        check(&call, &ir)?;
        let effects = call.after.effects;
        for (token, name, expected) in [
            (TokenType::Unshielded(color), "unshielded", 24u128),
            (
                TokenType::Shielded(ShieldedTokenType(color.0)),
                "shielded",
                30,
            ),
        ] {
            let input = *effects.unshielded_inputs.get(&token).unwrap();
            let output = *effects.unshielded_outputs.get(&token).unwrap();
            let claim = ClaimedUnshieldedSpendsKey(token, PublicAddress::Contract(issuer));
            assert_eq!(
                effects.claimed_unshielded_spends.get(&claim).as_deref(),
                Some(&expected)
            );
            assert_eq!((input, output), (expected, 7));
            assert_eq!(balances[name], (input - output).to_string());
        }
    }
    Ok(())
}
