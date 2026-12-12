#![cfg(feature = "zkir-321")]

use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{PublicAddress, TokenType, UserAddress},
    contract::ContractAddress,
};
use noctium_runtime::{Plan, check, create_state, prepare_with_context, zkir::IrSource};
use onchain_runtime::context::{ClaimedUnshieldedSpendsKey, QueryContext};
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires generated artifacts in NOCTIUM_RECIPIENT_COLLISION_DIR"]
fn tagged_recipient_collision_preserves_separate_spend_keys() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_RECIPIENT_COLLISION_DIR")
            .expect("NOCTIUM_RECIPIENT_COLLISION_DIR"),
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("TaggedRecipientCollision.distribute.impact.json"),
    )?)?;
    let circuit = IrSource::load(File::open(
        directory.join("TaggedRecipientCollision.distribute.zkir"),
    )?)?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let receipt: serde_json::Value = serde_json::from_str(include_str!(
        "../../docs/development/tagged-recipient-collision-localnet-receipt.json"
    ))?;
    let address = |role: &str| {
        let raw = hex::decode(receipt[role]["address"].as_str().unwrap()).unwrap();
        ContractAddress(HashOutput(raw.try_into().unwrap()))
    };
    let own = address("issuer");
    let other_a = address("otherA");
    let other_b = address("otherB");
    let domain = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let color = own.custom_unshielded_token_type(domain);
    assert_eq!(receipt["transaction"]["color"], hex::encode(color.0.0));
    let token = TokenType::Unshielded(color);
    let context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, own);
    let bytes = |value: [u8; 32]| json!({"kind": "bytes", "values": value});
    let inputs = |skipped, same_bytes_is_contract| {
        BTreeMap::from([
            ("domain".into(), bytes(domain.0)),
            ("ownBytes".into(), bytes(own.0.0)),
            ("otherA".into(), bytes(other_a.0.0)),
            ("otherB".into(), bytes(other_b.0.0)),
            ("skipped".into(), json!(skipped)),
            ("sameBytesIsContract".into(), json!(same_bytes_is_contract)),
        ])
    };
    for (skipped, same_bytes_is_contract) in [(false, false), (true, false), (false, true)] {
        let mut execution = prepare_with_context(
            &plan,
            &inputs(skipped, same_bytes_is_contract),
            context.clone(),
            params,
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert!(execution.returns_json().is_empty());
        let effects = context
            .query(
                &execution.program,
                None,
                &params.cost_model.runtime_cost_model,
            )?
            .context
            .effects;
        assert_eq!(
            effects.unshielded_mints.get(&domain).map(|value| *value),
            Some(10)
        );
        assert_eq!(effects.unshielded_mints.size(), 1);
        assert_eq!(
            effects.unshielded_inputs.get(&token).map(|value| *value),
            Some(if same_bytes_is_contract { 20 } else { 17 })
        );
        assert_eq!(effects.unshielded_inputs.size(), 1);
        assert_eq!(
            effects.unshielded_outputs.get(&token).map(|value| *value),
            Some(if skipped { 28 } else { 17 })
        );
        assert_eq!(effects.unshielded_outputs.size(), 1);
        assert_eq!(
            effects.claimed_unshielded_spends.size(),
            4 - usize::from(same_bytes_is_contract) + usize::from(skipped)
        );
        for (recipient, amount) in [
            (
                PublicAddress::Contract(own),
                if same_bytes_is_contract { 20u128 } else { 17 },
            ),
            (PublicAddress::Contract(other_a), 5),
            (PublicAddress::Contract(other_b), 2),
        ] {
            assert_eq!(
                effects
                    .claimed_unshielded_spends
                    .get(&ClaimedUnshieldedSpendsKey(token, recipient))
                    .map(|value| *value),
                Some(amount),
            );
        }
        assert_eq!(
            effects
                .claimed_unshielded_spends
                .get(&ClaimedUnshieldedSpendsKey(
                    token,
                    PublicAddress::User(UserAddress(own.0))
                ))
                .map(|value| *value),
            (!same_bytes_is_contract).then_some(3)
        );
        assert_eq!(
            effects
                .claimed_unshielded_spends
                .get(&ClaimedUnshieldedSpendsKey(
                    token,
                    PublicAddress::User(UserAddress(other_b.0))
                ))
                .map(|value| *value),
            skipped.then_some(11),
        );
        if !skipped && !same_bytes_is_contract {
            let receive: Plan = serde_json::from_reader(File::open(
                directory.join("TaggedRecipientCollision.accept.impact.json"),
            )?)?;
            let relation = IrSource::load(File::open(
                directory.join("TaggedRecipientCollision.accept.zkir"),
            )?)?;
            let inputs = *effects.unshielded_inputs.get(&token).unwrap();
            let outputs = *effects.unshielded_outputs.get(&token).unwrap();
            assert_eq!(receipt["issuer"]["finalBalance"], (inputs - outputs).to_string());
            for (role, destination) in [("otherA", other_a), ("otherB", other_b)] {
                let key = ClaimedUnshieldedSpendsKey(token, PublicAddress::Contract(destination));
                let amount = *effects.claimed_unshielded_spends.get(&key).unwrap();
                let args = BTreeMap::from([
                    ("color".into(), bytes(color.0.0)),
                    ("amount".into(), json!(amount.to_string())),
                ]);
                let credited = prepare_with_context(
                    &receive, &args,
                    QueryContext::new(create_state(&receive, &BTreeMap::new())?, destination), params,
                )?;
                check(&credited, &relation)?;
                let balance = *credited.after.effects.unshielded_inputs.get(&token).unwrap();
                assert_eq!(receipt[role]["finalBalance"], balance.to_string());
            }
            assert_eq!(receipt["userOutputConfirmed"], true);
            // This public field is the recipient type tag after the four Bytes32 and skip inputs.
            assert_eq!(
                execution.preimage.public_transcript_outputs[9],
                Fr::from(0u64)
            );
            execution.preimage.public_transcript_outputs[9] = Fr::from(1u64);
            assert!(
                check(&execution, &circuit).is_err(),
                "a substituted contract tag reused the user-tagged statement"
            );
        }
    }
    Ok(())
}
