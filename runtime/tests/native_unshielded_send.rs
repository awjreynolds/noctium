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
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires generated artifacts in NOCTIUM_UNSHIELDED_SEND_DIR"]
fn unshielded_send_credits_only_the_current_contract() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_UNSHIELDED_SEND_DIR").expect("NOCTIUM_UNSHIELDED_SEND_DIR"),
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("NativeUnshieldedSend.send.impact.json"),
    )?)?;
    let circuit = load_circuit(File::open(
        directory.join("NativeUnshieldedSend.send.zkir"),
    )?)?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let own = ContractAddress(HashOutput([9; 32]));
    let context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, own);
    let color = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let token = TokenType::Unshielded(UnshieldedTokenType(color));

    for (is_contract, recipient, self_credit) in [
        (true, own.0, true),
        (true, HashOutput([23; 32]), false),
        (false, own.0, false),
        (false, HashOutput(std::array::from_fn(|i| i as u8)), false),
    ] {
        let inputs = BTreeMap::from([
            ("color".into(), json!({"kind": "bytes", "values": color.0})),
            ("amount".into(), json!("7")),
            ("isContract".into(), json!(is_contract)),
            (
                "recipient".into(),
                json!({"kind": "bytes", "values": recipient.0}),
            ),
        ]);
        let mut execution = prepare_with_context(&plan, &inputs, context.clone(), params)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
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
            effects.unshielded_inputs.iter().count(),
            usize::from(self_credit)
        );
        assert_eq!(
            effects.unshielded_inputs.get(&token).map(|value| *value),
            self_credit.then_some(7)
        );
        assert_eq!(effects.unshielded_outputs.iter().count(), 1);
        assert_eq!(
            effects.unshielded_outputs.get(&token).map(|value| *value),
            Some(7)
        );
        assert_eq!(effects.claimed_unshielded_spends.iter().count(), 1);
        assert_eq!(
            effects
                .claimed_unshielded_spends
                .get(&ClaimedUnshieldedSpendsKey(token, target))
                .map(|value| *value),
            Some(7)
        );

        if self_credit {
            // The public prologue reads the type tag after the two color fields and amount.
            assert_eq!(
                execution.preimage.public_transcript_outputs[3],
                Fr::from(1u64)
            );
            execution.preimage.public_transcript_outputs[3] = Fr::from(0u64);
            refused(
                execution.preimage.check(circuit.as_ir()),
                "Public transcript input mismatch",
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires generated artifacts in NOCTIUM_UNSHIELDED_SEND_DIR"]
fn unshielded_send_preserves_full_width_and_recipient_tag() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_UNSHIELDED_SEND_DIR").expect("NOCTIUM_UNSHIELDED_SEND_DIR"),
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("NativeUnshieldedSend.send.impact.json"),
    )?)?;
    let circuit = load_circuit(File::open(
        directory.join("NativeUnshieldedSend.send.zkir"),
    )?)?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let own = ContractAddress(HashOutput([9; 32]));
    let context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, own);
    let color = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let token = TokenType::Unshielded(UnshieldedTokenType(color));

    for (is_contract, recipient, self_credit) in [
        (true, own.0, true),
        (true, HashOutput([23; 32]), false),
        (false, own.0, false),
        (false, HashOutput(std::array::from_fn(|i| i as u8)), false),
    ] {
        let inputs = BTreeMap::from([
            ("color".into(), json!({"kind": "bytes", "values": color.0})),
            ("amount".into(), json!(u128::MAX.to_string())),
            ("isContract".into(), json!(is_contract)),
            (
                "recipient".into(),
                json!({"kind": "bytes", "values": recipient.0}),
            ),
        ]);
        let mut execution = prepare_with_context(&plan, &inputs, context.clone(), params)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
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
            effects.unshielded_inputs.iter().count(),
            usize::from(self_credit)
        );
        assert_eq!(
            effects.unshielded_inputs.get(&token).map(|value| *value),
            self_credit.then_some(u128::MAX)
        );
        assert_eq!(effects.unshielded_outputs.iter().count(), 1);
        assert_eq!(
            effects.unshielded_outputs.get(&token).map(|value| *value),
            Some(u128::MAX)
        );
        assert_eq!(effects.claimed_unshielded_spends.iter().count(), 1);
        assert_eq!(
            effects
                .claimed_unshielded_spends
                .get(&ClaimedUnshieldedSpendsKey(token, target))
                .map(|value| *value),
            Some(u128::MAX)
        );

        let overflow = BTreeMap::from([
            (
                "amount".into(),
                json!("340282366920938463463374607431768211456"),
            ),
            ("color".into(), json!({"kind": "bytes", "values": color.0})),
            ("isContract".into(), json!(is_contract)),
            (
                "recipient".into(),
                json!({"kind": "bytes", "values": recipient.0}),
            ),
        ]);
        let rejected = prepare_with_context(&plan, &overflow, context.clone(), params);
        assert!(matches!(rejected, Err(error)
            if format!("{error:#}").contains("unsigned value outside declared type")));

        if self_credit {
            assert_eq!(
                execution.preimage.public_transcript_outputs[3],
                Fr::from(1u64)
            );
            execution.preimage.public_transcript_outputs[3] = Fr::from(0u64);
            refused(
                execution.preimage.check(circuit.as_ir()),
                "Public transcript input mismatch",
            );
        }
    }
    Ok(())
}
