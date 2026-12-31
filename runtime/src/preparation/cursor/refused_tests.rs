use crate::expression::{Environment, Expr};
use crate::plan::Plan;
use crate::plan::diagnostics::{AssertionDiagnostic, AssertionSpan};
use crate::preparation_refusal::{CastRange, PreparationRefusal, StateRejected, UnsignedUnderflow};
use crate::refusal::refused_in;
use crate::{RefusedCall, Value, construct_state, evaluate, prepare_refused};
use ledger::structure::INITIAL_PARAMETERS;
use onchain_runtime::context::QueryContext;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;

const PLAN: &str =
    include_str!("../../../tests/fixtures/refused-calls/321/Token.debit.impact.json");

#[derive(serde::Deserialize)]
struct Assertions {
    guards: Vec<Expr>,
}

/// Returns the two conditions of the entry, each at its own line.
fn named() -> Vec<(Expr, AssertionDiagnostic)> {
    let messages = ["unknown account", "insufficient balance"];
    let Assertions { guards } = serde_json::from_str(PLAN).unwrap();
    assert_eq!(guards.len(), messages.len());
    let rows = guards.into_iter().zip(messages).zip(1..);
    rows.map(|((guard, message), line)| {
        let span = AssertionSpan {
            file: "Contract.lean".into(),
            line,
            column: 5,
        };
        let message = message.into();
        (guard, AssertionDiagnostic { message, span })
    })
    .collect()
}

fn debit(account: &str, amount: &str) -> RefusedCall {
    let mut plan: Plan = serde_json::from_str(PLAN).unwrap();
    plan.circuit.diagnostics = named();
    refused_debit(&plan, account, amount)
}

fn debit_case(
    plan: &Plan,
    account: &str,
    amount: &str,
) -> (BTreeMap<String, Json>, QueryContext<crate::Db>) {
    let arguments = BTreeMap::from([("owner".into(), json!("7")), ("supply".into(), json!("20"))]);
    let state = construct_state(plan, &arguments).unwrap();
    let inputs = BTreeMap::from([
        ("account".into(), json!(account)),
        ("amount".into(), json!(amount)),
    ]);
    let context = QueryContext::new(state, Default::default());
    (inputs, context)
}

fn refused_debit(plan: &Plan, account: &str, amount: &str) -> RefusedCall {
    let (inputs, context) = debit_case(plan, account, amount);
    prepare_refused(plan, &inputs, context, &INITIAL_PARAMETERS, true, None).unwrap()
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
        assert_eq!(
            call.fails_an_assertion(),
            first.is_some(),
            "{account} {amount}"
        );
    }
}

#[test]
fn copies_of_one_assertion_count_as_one_place() {
    let mut plan: Plan = serde_json::from_str(PLAN).unwrap();
    plan.circuit.diagnostics = [named(), named()].concat();
    assert!(refused_debit(&plan, "7", "21").fails_one_assertion());
    assert!(!refused_debit(&plan, "8", "21").fails_one_assertion());
}

#[test]
fn a_condition_without_a_known_text_is_judged_too() {
    let mut plan: Plan = serde_json::from_str(PLAN).unwrap();
    let conditions: serde_json::Value = serde_json::from_str(PLAN).unwrap();
    assert!(!refused_debit(&plan, "7", "21").fails_an_assertion());
    plan.circuit.unnamed_conditions = conditions["guards"].as_array().unwrap().clone();
    assert!(!refused_debit(&plan, "7", "20").fails_an_assertion());
    let refused = refused_debit(&plan, "7", "21");
    assert!(refused.fails_an_assertion() && !refused.fails_one_assertion());
    plan.circuit.unnamed_conditions = vec![json!({"tag": "unknown"})];
    assert!(!refused_debit(&plan, "7", "21").fails_an_assertion());
}

fn name(name: &str) -> Json {
    json!({"tag": "reference", "name": name})
}

fn equal(left: Json, right: Json) -> Json {
    json!({"tag": "eq", "left": left, "right": right})
}

fn small_cast() -> Json {
    json!({"tag": "cast", "type": "UIntRange<10>", "value": name("amount")})
}

/// Returns whether a debit of 12 from an account with 20 makes the condition false.
fn condition_fails(condition: &Json) -> bool {
    let output = |field: &str, ty: &str, expression: Json| {
        json!({
            "visibility": "public", "name": field, "type": ty, "expression": expression,
        })
    };
    let mut plan: Json = serde_json::from_str(PLAN).unwrap();
    let circuit = &mut plan["circuit"];
    circuit["sharedBindings"] = json!([["small", small_cast()], ["whole", name("amount")]]);
    circuit["outputs"] = json!([
        output("part", "UIntRange<10>", name("small")),
        output("again", "UIntRange<10>", name("part")),
        output("direct", "UIntRange<10>", small_cast()),
        output("plain", "UIntRange<4294967296>", name("whole")),
    ]);
    let mut plan: Plan = serde_json::from_value(plan).unwrap();
    plan.circuit.unnamed_conditions = vec![condition.clone()];
    refused_debit(&plan, "7", "12").fails_an_assertion()
}

#[test]
fn a_condition_is_false_only_without_a_replaced_value() {
    let below = json!({"tag": "usub", "left": name("amount"), "right": name("available"),
        "maximum": "4294967295"});
    let no = json!({"tag": "bool", "value": false});
    let not_zero = |value: Json| {
        let native = json!({"tag": "cast", "type": "Native", "value": value});
        let zero = equal(native, json!({"tag": "constant", "value": "0"}));
        equal(zero, json!({"tag": "bool", "value": false}))
    };
    let bound =
        |value: Json, body: Json| json!({"tag": "let", "name": "x", "value": value, "body": body});
    let listed = |value: Json, body: Json| {
        json!({
            "tag": "lets", "bindings": [["x", value], ["y", name("x")]], "body": body,
        })
    };
    let checked = |condition: Json| {
        json!({
            "tag": "assertThen", "condition": condition, "body": {"tag": "bool", "value": true},
        })
    };
    for replaced in [
        not_zero(small_cast()),
        not_zero(below),
        bound(small_cast(), not_zero(name("x"))),
        listed(small_cast(), not_zero(name("y"))),
        not_zero(name("part")),
        not_zero(name("again")),
        not_zero(name("direct")),
        checked(not_zero(small_cast())),
        bound(
            checked(not_zero(small_cast())),
            json!({"tag": "bool", "value": true}),
        ),
        json!({"tag": "inv", "value": {"tag": "constant", "value": "0"}}),
    ] {
        assert!(!condition_fails(&replaced), "{replaced}");
    }
    let is_available = |value: &str| equal(name(value), name("available"));
    for alone in [
        no.clone(),
        bound(small_cast(), no.clone()),
        listed(small_cast(), no.clone()),
        bound(small_cast(), bound(name("amount"), is_available("x"))),
        checked(no.clone()),
        bound(checked(no.clone()), json!({"tag": "bool", "value": true})),
        bound(small_cast(), checked(no)),
        is_available("plain"),
        is_available("amount"),
    ] {
        assert!(condition_fails(&alone), "{alone}");
    }
}

#[test]
fn a_failed_cast_that_fits_its_bits_is_named() {
    let largest = json!({"tag": "uint", "maximum": "9", "value": "9"});
    let mut plan: Plan = serde_json::from_str(PLAN).unwrap();
    plan.circuit.unnamed_conditions = vec![equal(small_cast(), largest)];
    for (amount, named) in [("9", false), ("10", true), ("15", true), ("16", false)] {
        let refused = refused_debit(&plan, "7", amount);
        assert_eq!(refused.replaced_like_an_assertion(), named, "{amount}");
        assert!(!refused.fails_an_assertion(), "{amount}");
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
        || {
            let maximum = 255_u32.into();
            let fits_bits = false;
            CastRange { maximum, fits_bits }.into()
        },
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

fn project_message(
    plan: &Plan,
    account: &str,
    amount: &str,
    reason: Option<&str>,
) -> Option<String> {
    let (inputs, context) = debit_case(plan, account, amount);
    let strict = crate::prepare_with_context(plan, &inputs, context.clone(), &INITIAL_PARAMETERS);
    match reason {
        Some(reason) => refused_in("strict preparation", strict, reason),
        None => drop(strict.unwrap()),
    }
    let bytes = include_bytes!("../../../tests/fixtures/refused-calls/321/Token.debit.zkir");
    let circuit = crate::load_circuit(&bytes[..]).unwrap();
    crate::preparation::refused_assertion(plan, &inputs, context, &INITIAL_PARAMETERS, &circuit)
}

#[test]
fn project_debit_names_only_the_failed_balance_guard() {
    let mut plan: Plan = serde_json::from_str(PLAN).unwrap();
    plan.circuit.diagnostics = named();
    assert_eq!(project_message(&plan, "7", "20", None), None);
    assert_eq!(
        project_message(&plan, "7", "21", Some("unsigned subtraction underflow")).as_deref(),
        Some("insufficient balance")
    );
    plan.circuit.diagnostics.pop();
    assert_eq!(
        project_message(&plan, "7", "21", Some("unsigned subtraction underflow")),
        None
    );
}

#[test]
fn project_missing_read_returns_only_contract_text() {
    let mut plan: Plan = serde_json::from_str(PLAN).unwrap();
    plan.circuit.diagnostics = named();
    for input in &mut plan.circuit.inputs {
        input.visibility = "private".into();
    }
    assert_eq!(
        project_message(
            &plan,
            "834521",
            "invalid-witness",
            Some("invalid input 'amount'")
        ),
        None
    );
    assert_eq!(
        project_message(&plan, "834521", "37091", Some("missing map path key")).as_deref(),
        Some("unknown account")
    );
}

#[test]
fn project_cast_names_a_false_guard_only() {
    let mut source: Json = serde_json::from_str(PLAN).unwrap();
    source["operations"][14]["expression"]["value"] = small_cast();
    let mut plan: Plan = serde_json::from_value(source).unwrap();
    plan.circuit.diagnostics = named();
    assert_eq!(
        project_message(
            &plan,
            "7",
            "12",
            Some("unsigned value outside declared type")
        ),
        None
    );
    assert_eq!(
        project_message(
            &plan,
            "7",
            "21",
            Some("unsigned value outside declared type")
        )
        .as_deref(),
        Some("insufficient balance")
    );
}
