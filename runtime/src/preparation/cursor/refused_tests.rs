use crate::expression::Expr;
use crate::plan::Plan;
use crate::plan::diagnostics::{AssertionDiagnostic, AssertionSpan};
use crate::{RefusedCall, construct_state, prepare_refused};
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
