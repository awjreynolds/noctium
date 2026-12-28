#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{PublicAddress, TokenType, UnshieldedTokenType, UserAddress},
    contract::ContractAddress,
};
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare_with_context};
use onchain_runtime::context::{ClaimedUnshieldedSpendsKey, QueryContext};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes", "values":value})
}

#[test]
#[ignore = "requires fresh Lean output in NOCTIUM_UNSHIELDED_MINT_RECIPIENT_DIR"]
fn recipient_mint_returns_color_and_credits_only_contract_self() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_UNSHIELDED_MINT_RECIPIENT_DIR")
            .expect("NOCTIUM_UNSHIELDED_MINT_RECIPIENT_DIR"),
    );
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("NativeUnshieldedMintRecipient.mint.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("NativeUnshieldedMintRecipient.mint.zkir"),
    )?)?;
    let receive_plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("NativeUnshieldedMintRecipient.acceptMint.impact.json"),
    )?)?;
    let receive_circuit = load_circuit(fs::File::open(
        directory.join("NativeUnshieldedMintRecipient.acceptMint.zkir"),
    )?)?;

    let params = &ledger::structure::INITIAL_PARAMETERS;
    let domain = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let own = ContractAddress(HashOutput([9; 32]));
    let context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, own);
    let amount = 7u64;
    let expected_color = HashOutput([
        0xd1, 0x25, 0x5d, 0x23, 0xad, 0xb5, 0xb1, 0x8d, 0x3f, 0x55, 0x8f, 0x31, 0xfe, 0xfb, 0x9d,
        0x06, 0xc1, 0x8e, 0x38, 0xf7, 0x71, 0xd0, 0x50, 0x6c, 0x24, 0x6f, 0x59, 0x98, 0x3d, 0x6d,
        0x9d, 0xa7,
    ]);
    let token = TokenType::Unshielded(UnshieldedTokenType(expected_color));
    let other = ContractAddress(HashOutput([23; 32]));
    let inputs = |is_contract: bool, recipient: &[u8; 32], enabled: bool| {
        BTreeMap::from([
            ("domain".into(), bytes(&domain.0)),
            ("amount".into(), json!(amount.to_string())),
            ("isContract".into(), json!(is_contract)),
            ("recipient".into(), bytes(recipient)),
            ("enabled".into(), json!(enabled)),
        ])
    };

    for (is_contract, recipient_bytes, self_credit) in [
        (true, [9; 32], true),
        (true, [23; 32], false),
        (false, [9; 32], false),
    ] {
        let recipient = HashOutput(recipient_bytes);
        let execution = prepare_with_context(
            &plan,
            &inputs(is_contract, &recipient.0, true),
            context.clone(),
            params,
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["color"], bytes(&expected_color.0));

        let effects = context
            .query(
                &execution.program,
                None,
                &params.cost_model.runtime_cost_model,
            )?
            .context
            .effects;
        let target = if is_contract {
            PublicAddress::Contract(ContractAddress(recipient))
        } else {
            PublicAddress::User(UserAddress(recipient))
        };
        assert_eq!(
            effects.unshielded_mints.get(&domain).map(|value| *value),
            Some(amount)
        );
        assert_eq!(effects.unshielded_mints.size(), 1);
        assert_eq!(effects.unshielded_inputs.size(), usize::from(self_credit));
        assert_eq!(
            effects.unshielded_inputs.get(&token).map(|value| *value),
            self_credit.then_some(amount as u128)
        );
        assert_eq!(effects.unshielded_outputs.size(), 0);
        assert_eq!(effects.claimed_unshielded_spends.size(), 1);
        assert_eq!(
            effects
                .claimed_unshielded_spends
                .get(&ClaimedUnshieldedSpendsKey(token, target))
                .map(|value| *value),
            Some(amount as u128)
        );
    }

    let inactive = prepare_with_context(
        &plan,
        &inputs(true, &own.0.0, false),
        context.clone(),
        params,
    )?;
    assert_eq!(check(&inactive, &circuit)?, inactive.activity_schedule);
    assert_eq!(inactive.returns_json()["color"], bytes(&[0; 32]));
    let inactive_effects = context
        .query(
            &inactive.program,
            None,
            &params.cost_model.runtime_cost_model,
        )?
        .context
        .effects;
    assert_eq!(inactive_effects.unshielded_mints.size(), 0);
    assert_eq!(inactive_effects.unshielded_inputs.size(), 0);
    assert_eq!(inactive_effects.unshielded_outputs.size(), 0);
    assert_eq!(inactive_effects.claimed_unshielded_spends.size(), 0);

    let changed_domain = HashOutput(std::array::from_fn(|index| (index + 2) as u8));
    let mut changed_inputs = inputs(true, &other.0.0, true);
    changed_inputs.insert("domain".into(), bytes(&changed_domain.0));
    let changed = prepare_with_context(&plan, &changed_inputs, context.clone(), params)?;
    assert_eq!(check(&changed, &circuit)?, changed.activity_schedule);
    assert_ne!(changed.returns_json()["color"], bytes(&expected_color.0));
    assert_eq!(
        changed
            .after
            .effects
            .unshielded_mints
            .get(&changed_domain)
            .map(|value| *value),
        Some(amount)
    );

    for enabled in [true, false] {
        let receiving = prepare_with_context(
            &receive_plan,
            &BTreeMap::from([
                ("color".into(), bytes(&expected_color.0)),
                ("amount".into(), json!(amount.to_string())),
                ("enabled".into(), json!(enabled)),
            ]),
            QueryContext::new(create_state(&receive_plan, &BTreeMap::new())?, other),
            params,
        )?;
        assert_eq!(
            check(&receiving, &receive_circuit)?,
            receiving.activity_schedule
        );
        assert_eq!(
            receiving
                .after
                .effects
                .unshielded_inputs
                .get(&token)
                .map(|value| *value),
            enabled.then_some(u128::from(amount))
        );
        assert_eq!(
            receiving.after.effects.unshielded_inputs.size(),
            usize::from(enabled)
        );
    }

    // Reconcile the two checked effects at the funded issuer and recipient.
    // The recipient must be the address in the issuer's spend key, even
    // when a different destination produces a valid issuer call in isolation.
    let receipt: Json = serde_json::from_str(include_str!(
        "../../docs/development/native-unshielded-other-contract-mint-localnet-receipt.json"
    ))?;
    let address = |role: &str| {
        let raw = hex::decode(receipt[role].as_str().unwrap()).unwrap();
        ContractAddress(HashOutput(raw.try_into().unwrap()))
    };
    let issuer = address("issuerAddress");
    let destination = address("recipientAddress");
    let funded_color = issuer.custom_unshielded_token_type(domain);
    let funded_token = TokenType::Unshielded(funded_color);
    assert_eq!(hex::encode(domain.0), receipt["domain"]);
    assert_eq!(hex::encode(funded_color.0.0), receipt["color"]);
    assert_eq!(receipt["amount"], amount.to_string());
    let credit = prepare_with_context(
        &receive_plan,
        &BTreeMap::from([
            ("color".into(), bytes(&funded_color.0.0)),
            ("amount".into(), json!(amount.to_string())),
            ("enabled".into(), json!(true)),
        ]),
        QueryContext::new(create_state(&receive_plan, &BTreeMap::new())?, destination),
        params,
    )?;
    check(&credit, &receive_circuit)?;
    let accepted = *credit
        .after
        .effects
        .unshielded_inputs
        .get(&funded_token)
        .unwrap();
    assert_eq!(accepted, u128::from(amount));
    assert_eq!(receipt["recipientBalance"], accepted.to_string());
    assert_eq!(receipt["issuerBalance"], "0");
    for (target, matches) in [
        (destination, true),
        (ContractAddress(HashOutput([41; 32])), false),
    ] {
        let mint = prepare_with_context(
            &plan,
            &inputs(true, &target.0.0, true),
            QueryContext::new(create_state(&plan, &BTreeMap::new())?, issuer),
            params,
        )?;
        check(&mint, &circuit)?;
        let effects = mint.after.effects;
        assert_eq!(effects.unshielded_inputs.size(), 0);
        assert_eq!(effects.claimed_unshielded_spends.size(), 1);
        let key = ClaimedUnshieldedSpendsKey(funded_token, PublicAddress::Contract(destination));
        assert_eq!(
            effects.claimed_unshielded_spends.get(&key).as_deref(),
            matches.then_some(&accepted)
        );
    }
    assert_eq!(receipt["mismatchedDestinationRejected"], true);

    let mut forged = prepare_with_context(
        &plan,
        &inputs(true, &own.0.0, true),
        context.clone(),
        params,
    )?
    .preimage;
    forged.public_transcript_inputs =
        prepare_with_context(&plan, &inputs(false, &own.0.0, true), context, params)?
            .preimage
            .public_transcript_inputs
            .clone();
    refused(
        forged.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    Ok(())
}
