use crate::expression::{Environment, Expr};
use crate::plan::Plan;
use crate::plan::diagnostics::{AssertionDiagnostic, AssertionSpan};
use crate::preparation_refusal::{CastRange, PreparationRefusal, StateRejected, UnsignedUnderflow};
use crate::refusal::refused_in;
use crate::{RefusedCall, Value, construct_state, evaluate, prepare_refused};
use ledger::structure::INITIAL_PARAMETERS;
use onchain_runtime::context::QueryContext;
use serde_json::json;
use std::collections::BTreeMap;

const PLAN: &str =
    include_str!("../../../tests/fixtures/refused-calls/321/Token.debit.impact.json");

#[derive(serde::Deserialize)]
struct Assertions {
    guards: Vec<Expr>,
}

fn debit(account: &str, amount: &str) -> RefusedCall {
    let mut plan: Plan = serde_json::from_str(PLAN).unwrap();
    let messages = ["unknown account", "insufficient balance"];
    let Assertions { guards } = serde_json::from_str(PLAN).unwrap();
    assert_eq!(guards.len(), messages.len());
    let rows = guards.into_iter().zip(messages).zip(1..);
    plan.circuit.diagnostics = rows
        .map(|((guard, message), line)| {
            let span = AssertionSpan {
                file: "Contract.lean".into(),
                line,
                column: 5,
            };
            let message = message.into();
            (guard, AssertionDiagnostic { message, span })
        })
        .collect();
    let arguments = BTreeMap::from([("owner".into(), json!("7")), ("supply".into(), json!("20"))]);
    let state = construct_state(&plan, &arguments).unwrap();
    let inputs = BTreeMap::from([
        ("account".into(), json!(account)),
        ("amount".into(), json!(amount)),
    ]);
    let context = QueryContext::new(state, Default::default());
    prepare_refused(&plan, &inputs, context, &INITIAL_PARAMETERS, true).unwrap()
}

#[test]
fn a_refused_call_tells_which_assertions_are_false() {
    for (account, amount, first, alone) in [
        ("7", "20", None, false),
        ("7", "21", Some(("insufficient balance", 2)), true),
        ("8", "0", Some(("unknown account", 1)), true),
        ("8", "21", Some(("unknown account", 1)), false),
    ] {
        let call = debit(account, amount);
        let place = call.assertion_site().map(|(_, line, _)| line);
        assert_eq!(
            call.assertion_message().zip(place),
            first,
            "{account} {amount}"
        );
        assert_eq!(call.fails_one_assertion(), alone, "{account} {amount}");
    }
}

#[test]
fn only_a_missing_value_is_replaced_for_a_refused_call() {
    let replaced = |environment: &Environment, error: anyhow::Error| {
        environment.or_harmless(Err(error), || Ok(0)).is_ok()
    };
    let strict = Environment::new();
    let refused = strict.clone().of_refused_call();
    let missing: [fn() -> anyhow::Error; 4] = [
        || UnsignedUnderflow.into(),
        || CastRange(256_u32.into()).into(),
        || StateRejected("no such map").into(),
        || PreparationRefusal::MissingKey.into(),
    ];
    for error in missing {
        assert!(replaced(&refused, error()), "{}", error());
        assert!(!replaced(&strict, error()), "{}", error());
    }
    for error in [
        PreparationRefusal::DuplicateKey.into(),
        PreparationRefusal::EmptyList.into(),
        PreparationRefusal::CounterUnderflow.into(),
        PreparationRefusal::WrongCaller.into(),
        anyhow::anyhow!("unknown reference"),
    ] {
        let text = error.to_string();
        assert!(!replaced(&refused, error), "{text}");
    }
}

#[test]
fn a_refused_subtraction_and_cast_give_zero() {
    let read = |value: serde_json::Value| -> Expr { serde_json::from_value(value).unwrap() };
    let reference = |name: &str| json!({"tag": "reference", "name": name});
    let number = |value: u32| Value::UInt {
        number: value.into(),
        maximum: 65535_u32.into(),
    };
    let mut strict = Environment::new();
    strict.insert("less".into(), number(5));
    strict.insert("more".into(), number(300));
    let refused = strict.clone().of_refused_call();
    for (reason, expression, zero) in [
        (
            "unsigned subtraction underflow",
            json!({"tag": "usub", "left": reference("less"), "right": reference("more"),
                "maximum": "65535"}),
            number(0),
        ),
        (
            "unsigned value outside declared type",
            json!({"tag": "cast", "type": "UIntRange<256>", "value": reference("more")}),
            Value::UInt {
                number: 0_u32.into(),
                maximum: 255_u32.into(),
            },
        ),
    ] {
        let expression = read(expression);
        refused_in(reason, evaluate(&expression, &strict), reason);
        assert_eq!(
            format!("{:?}", evaluate(&expression, &refused).unwrap()),
            format!("{zero:?}")
        );
    }
}
