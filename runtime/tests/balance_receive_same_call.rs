#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{TokenType, UnshieldedTokenType},
    contract::ContractAddress,
};
use noctium_runtime::{Db, Plan, check, create_state, load_circuit, prepare_with_context};
use onchain_runtime::{context::QueryContext, state::ChargedState};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn color() -> HashOutput {
    HashOutput(std::array::from_fn(|index| (index + 1) as u8))
}

fn context(state: &ChargedState<Db>, starting: Option<u128>) -> QueryContext<Db> {
    let mut context = QueryContext::new(state.clone(), ContractAddress::default());
    if let Some(starting) = starting {
        context.call_context.balance = context.call_context.balance.insert(
            TokenType::Unshielded(UnshieldedTokenType(color())),
            starting,
        );
    }
    context
}

fn inputs(enabled: bool, expected: u128) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("color".into(), json!({"kind":"bytes", "values":color().0})),
        ("enabled".into(), json!(enabled)),
        ("expected".into(), json!(expected.to_string())),
    ])
}

#[test]
#[ignore = "requires fresh BalanceReceiveSameCall artifacts and pinned Compact output"]
fn same_call_balance_is_starting_balance_and_rejection_preserves_context() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_BALANCE_RECEIVE_DIR")?);
    let oracle: Json = serde_json::from_reader(fs::File::open(env::var(
        "NOCTIUM_BALANCE_RECEIVE_COMPACT",
    )?)?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let rows = oracle["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    let stem = "BalanceReceiveSameCall.inspect";
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let relation = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let cost = &params.cost_model.runtime_cost_model;
    let token = TokenType::Unshielded(UnshieldedTokenType(color()));
    for row in rows {
        let starting = row["starting"]
            .as_str()
            .map(str::parse::<u128>)
            .transpose()?;
        let enabled = row["enabled"].as_bool().unwrap();
        let expected: u128 = row["result"][0].as_str().unwrap().parse()?;
        assert_eq!(row["result"][1], row["result"][0]);
        assert_eq!(
            row["inputEffects"],
            if enabled {
                json!([[hex::encode(color().0), "7"]])
            } else {
                json!([])
            }
        );
        let source = context(&state, starting);
        let execution =
            prepare_with_context(&plan, &inputs(enabled, expected), source.clone(), params)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            serde_json::to_value(execution.returns_json())?,
            json!({"before":expected.to_string(), "after":expected.to_string()})
        );
        assert_eq!(execution.after.state, state);
        let effects = source
            .query(&execution.program, None, cost)?
            .context
            .effects;
        assert_eq!(
            effects.unshielded_inputs.iter().count(),
            usize::from(enabled)
        );
        assert_eq!(
            effects.unshielded_inputs.get(&token).map(|amount| *amount),
            enabled.then_some(7)
        );
        assert_eq!(effects.unshielded_outputs.iter().count(), 0);
        assert_eq!(effects.claimed_unshielded_spends.iter().count(), 0);
        if row["name"] == "active" {
            let mut changed = execution.preimage.clone();
            let returned = changed.public_transcript_outputs.last_mut().unwrap();
            *returned = *returned + Fr::from(1u64);
            refused(changed.check(relation.as_ir()), "Failed direct assertion");
        }
    }
    assert_eq!(oracle["rejectedExpectation"], "24");
    assert_eq!(oracle["originalStateRetry"], true);
    let original = context(&state, Some(17));
    let rejected = prepare_with_context(&plan, &inputs(true, 24), original.clone(), params)?;
    refused(
        rejected.preimage.check(relation.as_ir()),
        "Failed direct assertion",
    );
    assert_eq!(original.state, state);
    assert_eq!(original.effects.unshielded_inputs.iter().count(), 0);
    assert_eq!(original.effects.unshielded_outputs.iter().count(), 0);
    assert_eq!(original.effects.claimed_unshielded_spends.iter().count(), 0);
    let retried = prepare_with_context(&plan, &inputs(true, 17), original.clone(), params)?;
    assert_eq!(check(&retried, &relation)?, retried.activity_schedule);
    assert_eq!(
        serde_json::to_value(retried.returns_json())?,
        json!({"before":"17", "after":"17"})
    );
    let effects = original
        .query(&retried.program, None, cost)?
        .context
        .effects;
    assert_eq!(
        effects.unshielded_inputs.get(&token).map(|amount| *amount),
        Some(7)
    );
    Ok(())
}
