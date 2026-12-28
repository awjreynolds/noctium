#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{ShieldedTokenType, TokenType, UnshieldedTokenType},
    contract::ContractAddress,
};
use noctium_runtime::{
    Db, Execution, Plan, check, create_state, load_circuit, prepare_with_context,
};
use onchain_runtime::{context::QueryContext, state::ChargedState};
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, env, fs, path::PathBuf};

fn color() -> HashOutput {
    HashOutput(std::array::from_fn(|index| (index + 1) as u8))
}

fn context(
    state: &ChargedState<Db>,
    unshielded: Option<u128>,
    shielded: Option<u128>,
) -> QueryContext<Db> {
    let mut result = QueryContext::new(state.clone(), ContractAddress::default());
    let color = color();
    let balances = &mut result.call_context.balance;
    if let Some(value) = unshielded {
        *balances = balances.insert(TokenType::Unshielded(UnshieldedTokenType(color)), value);
    }
    if let Some(value) = shielded {
        *balances = balances.insert(TokenType::Shielded(ShieldedTokenType(color)), value);
    }
    result
}

#[expect(
    clippy::too_many_arguments,
    reason = "Vary the shielded and unshielded balances independently"
)]
fn prepare(
    plan: &Plan,
    state: &ChargedState<Db>,
    unshielded: Option<u128>,
    shielded: Option<u128>,
    is_unshielded: bool,
    limit: u128,
    enabled: bool,
    read_exact: bool,
) -> anyhow::Result<Execution> {
    let inputs = BTreeMap::from([
        ("color".into(), json!({"kind":"bytes", "values":color().0})),
        ("isUnshielded".into(), json!(is_unshielded)),
        ("limit".into(), json!(limit.to_string())),
        ("enabled".into(), json!(enabled)),
        ("readExact".into(), json!(read_exact)),
    ]);
    prepare_with_context(
        plan,
        &inputs,
        context(state, unshielded, shielded),
        &ledger::structure::INITIAL_PARAMETERS,
    )
}

#[test]
#[ignore = "requires generated NativeTokenBalanceTransition artifacts in NOCTIUM_BALANCE_TRANSITION_DIR"]
fn prepared_balance_reads_bind_exact_amount_or_predicate_truth() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_BALANCE_TRANSITION_DIR").expect("NOCTIUM_BALANCE_TRANSITION_DIR"),
    );
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("NativeTokenBalanceTransition.inspect.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("NativeTokenBalanceTransition.inspect.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::from([("recorded".into(), json!("99"))]))?;
    let cost = &ledger::structure::INITIAL_PARAMETERS
        .cost_model
        .runtime_cost_model;
    let checked = |execution: Execution| -> anyhow::Result<Execution> {
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        Ok(execution)
    };

    let below = checked(prepare(
        &plan,
        &state,
        Some(17),
        Some(23),
        true,
        20,
        true,
        false,
    )?)?;
    assert_eq!(
        serde_json::to_value(below.returns_json())?,
        json!({"exactAmount":"0","belowLimit":true,"aboveLimit":false})
    );
    assert!(
        context(&state, Some(18), Some(23))
            .query(&below.program, None, cost)
            .is_ok()
    );
    refused(
        context(&state, Some(20), Some(23)).query(&below.program, None, cost),
        "mismatch between expected",
    );

    let before_18 = checked(prepare(
        &plan,
        &state,
        Some(17),
        Some(23),
        true,
        18,
        true,
        false,
    )?)?;
    assert_eq!(before_18.returns_json()["belowLimit"], true);
    refused(
        context(&state, Some(18), Some(23)).query(&before_18.program, None, cost),
        "mismatch between expected",
    );
    let at_18 = checked(prepare(
        &plan,
        &state,
        Some(18),
        Some(23),
        true,
        18,
        true,
        false,
    )?)?;
    assert_eq!(at_18.returns_json()["belowLimit"], false);

    let above = checked(prepare(
        &plan,
        &state,
        Some(17),
        Some(23),
        false,
        20,
        true,
        false,
    )?)?;
    assert_eq!(above.returns_json()["aboveLimit"], json!(true));
    assert!(
        context(&state, Some(18), Some(24))
            .query(&above.program, None, cost)
            .is_ok()
    );
    refused(
        context(&state, Some(18), Some(20)).query(&above.program, None, cost),
        "mismatch between expected",
    );

    let exact = checked(prepare(
        &plan,
        &state,
        Some(17),
        Some(23),
        true,
        20,
        true,
        true,
    )?)?;
    assert_eq!(exact.returns_json()["exactAmount"], json!("17"));
    assert!(
        context(&state, Some(17), Some(24))
            .query(&exact.program, None, cost)
            .is_ok()
    );
    refused(
        context(&state, Some(18), Some(23)).query(&exact.program, None, cost),
        "mismatch between expected",
    );

    let absent = checked(prepare(&plan, &state, None, Some(23), true, 1, true, true)?)?;
    assert_eq!(
        serde_json::to_value(absent.returns_json())?,
        json!({"exactAmount":"0","belowLimit":true,"aboveLimit":false})
    );
    let equal = checked(prepare(
        &plan,
        &state,
        Some(20),
        Some(23),
        true,
        20,
        true,
        true,
    )?)?;
    assert_eq!(equal.returns_json()["belowLimit"], json!(false));
    assert_eq!(equal.returns_json()["aboveLimit"], json!(false));
    let maximum = checked(prepare(
        &plan,
        &state,
        Some(u64::MAX as u128),
        Some(23),
        true,
        u64::MAX as u128,
        true,
        true,
    )?)?;
    assert_eq!(
        maximum.returns_json()["exactAmount"],
        json!(u64::MAX.to_string())
    );
    refused(
        prepare(
            &plan,
            &state,
            Some(u64::MAX as u128 + 1),
            Some(23),
            true,
            20,
            true,
            false,
        ),
        "native balance comparisons require UInt64 operands",
    );
    refused(
        prepare(
            &plan,
            &state,
            Some(17),
            Some(23),
            true,
            u64::MAX as u128 + 1,
            true,
            false,
        ),
        "native balance comparisons require UInt64 operands",
    );
    let inactive = checked(prepare(
        &plan,
        &state,
        Some(17),
        Some(23),
        true,
        u128::MAX,
        false,
        false,
    )?)?;
    assert_eq!(
        serde_json::to_value(inactive.returns_json())?,
        json!({"exactAmount":"0","belowLimit":false,"aboveLimit":false})
    );
    assert!(
        context(&state, Some(u128::MAX), Some(24))
            .query(&inactive.program, None, cost)
            .is_ok()
    );
    Ok(())
}
