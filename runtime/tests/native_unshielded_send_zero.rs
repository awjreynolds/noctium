#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context, ensure};
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{PublicAddress, TokenType, UnshieldedTokenType},
    contract::ContractAddress,
};
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare_with_context};
use onchain_runtime::context::{ClaimedUnshieldedSpendsKey, QueryContext};
use refusal::{refused, refused_in};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires generated artifacts in NOCTIUM_UNSHIELDED_SEND_ZERO_DIR"]
fn active_zero_and_inactive_self_send_match_compact() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_UNSHIELDED_SEND_ZERO_DIR")
            .context("NOCTIUM_UNSHIELDED_SEND_ZERO_DIR")?,
    );
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let fixture: Value = serde_json::from_slice(&fs::read(
        root.join("tests/unshielded-send-zero-compact.json"),
    )?)?;
    let plan_bytes = fs::read(directory.join("NativeUnshieldedSendZero.send.impact.json"))?;
    let circuit_bytes = fs::read(directory.join("NativeUnshieldedSendZero.send.zkir"))?;
    let sha = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
    ensure!(
        sha(&plan_bytes) == fixture["native"]["impactPlanSha256"],
        "Impact plan differs from retained identity"
    );
    ensure!(
        sha(&circuit_bytes) == fixture["native"]["circuitSha256"],
        "ZKIR differs from retained identity"
    );
    ensure!(
        sha(&fs::read(root.join("tests/NativeUnshieldedSendZero.lean"))?)
            == fixture["native"]["sourceSha256"],
        "Lean source differs from retained identity"
    );
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit = load_circuit(circuit_bytes.as_slice())?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let own = ContractAddress(HashOutput([9; 32]));
    let context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, own);
    let color = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let token = TokenType::Unshielded(UnshieldedTokenType(color));
    let target = PublicAddress::Contract(own);
    ensure!(
        fixture["context"]["color"] == hex::encode(color.0),
        "fixture color differs"
    );
    ensure!(
        fixture["context"]["contractAddress"] == hex::encode(own.0.0),
        "fixture address differs"
    );
    ensure!(
        fixture["context"]["recipient"] == hex::encode(own.0.0),
        "fixture recipient differs"
    );

    let call_inputs = |active: bool, amount: &str| {
        BTreeMap::from([
            ("active".into(), json!(active)),
            ("color".into(), json!({"kind": "bytes", "values": color.0})),
            ("amount".into(), json!(amount)),
            (
                "recipient".into(),
                json!({"kind": "bytes", "values": own.0.0}),
            ),
        ])
    };
    let cases = fixture["cases"].as_array().context("missing cases")?;
    let inventory = cases
        .iter()
        .map(|case| json!([case["name"], case["active"], case["amount"]]))
        .collect::<Vec<_>>();
    assert_eq!(
        inventory,
        [
            json!(["active-zero", true, "0"]),
            json!(["inactive-zero", false, "0"]),
            json!(["active-seven", true, "7"]),
        ]
    );
    for case in cases {
        let active = case["active"].as_bool().context("missing active")?;
        let amount_str = case["amount"].as_str().context("missing amount")?;
        let amount: u128 = amount_str.parse()?;
        let mut execution = prepare_with_context(
            &plan,
            &call_inputs(active, amount_str),
            context.clone(),
            params,
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.preimage.public_transcript_outputs[0],
            Fr::from(u64::from(active))
        );
        let result = context.query(
            &execution.program,
            None,
            &params.cost_model.runtime_cost_model,
        )?;
        assert_eq!(result.context.state.get_ref(), context.state.get_ref());
        let effects = &result.context.effects;
        let expected_count = usize::from(active);
        assert_eq!(effects.unshielded_inputs.iter().count(), expected_count);
        assert_eq!(effects.unshielded_outputs.iter().count(), expected_count);
        assert_eq!(
            effects.claimed_unshielded_spends.iter().count(),
            expected_count
        );
        assert_eq!(
            effects.unshielded_inputs.get(&token).map(|value| *value),
            active.then_some(amount)
        );
        assert_eq!(
            effects.unshielded_outputs.get(&token).map(|value| *value),
            active.then_some(amount)
        );
        assert_eq!(
            effects
                .claimed_unshielded_spends
                .get(&ClaimedUnshieldedSpendsKey(token, target))
                .map(|value| *value),
            active.then_some(amount),
        );
        let entry = |value: u128| json!([{"tag":"unshielded","raw":hex::encode(color.0)}, value.to_string()]);
        let observed = if active {
            json!({
                "unshieldedInputs": [entry(amount)],
                "unshieldedOutputs": [entry(amount)],
                "claimedUnshieldedSpends": [[[
                    {"tag":"unshielded","raw":hex::encode(color.0)},
                    {"tag":"contract","address":hex::encode(own.0.0)}
                ], amount.to_string()]],
            })
        } else {
            json!({"unshieldedInputs": [], "unshieldedOutputs": [], "claimedUnshieldedSpends": []})
        };
        assert_eq!(
            observed, case["effects"],
            "tagged Compact effect keys differ"
        );

        execution.preimage.public_transcript_outputs[0] = Fr::from(u64::from(!active));
        refused_in(
            "changed bound guard passed",
            execution.preimage.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );
    }

    let mut wrong_active = call_inputs(true, "0");
    wrong_active.insert("active".into(), json!("true"));
    refused(
        prepare_with_context(&plan, &wrong_active, context.clone(), params),
        "invalid input 'active': Bool input requires boolean",
    );
    let mut wrong_recipient = call_inputs(true, "0");
    wrong_recipient.insert(
        "recipient".into(),
        json!({"kind":"bytes","values":vec![9u8;31]}),
    );
    refused(
        prepare_with_context(&plan, &wrong_recipient, context, params),
        "invalid input 'recipient': byte input length mismatch",
    );
    Ok(())
}
