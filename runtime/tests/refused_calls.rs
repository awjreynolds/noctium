#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, RefusedCall, construct_state, load_circuit, prepare,
    prepare_refused, prepare_replay, prepare_with_context,
};
use onchain_runtime::context::QueryContext;
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;

const PLAN: &str = include_str!("fixtures/refused-calls/321/Token.debit.impact.json");
const CIRCUIT: &[u8] = include_bytes!("fixtures/refused-calls/321/Token.debit.zkir");
const OWNER: u64 = 7;
const STRANGER: u64 = 8;

fn plan() -> Plan {
    serde_json::from_str(PLAN).unwrap()
}

fn circuit() -> CheckedCircuit {
    load_circuit(CIRCUIT).unwrap()
}

fn context(plan: &Plan) -> QueryContext<Db> {
    let arguments = BTreeMap::from([
        ("owner".into(), json!(OWNER.to_string())),
        ("supply".into(), json!("20")),
    ]);
    let state = construct_state(plan, &arguments).unwrap();
    QueryContext::new(state, ContractAddress::default())
}

fn debit(account: u64, amount: u64) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("account".into(), json!(account.to_string())),
        ("amount".into(), json!(amount.to_string())),
    ])
}

fn harmless(plan: &Plan, inputs: &BTreeMap<String, Json>) -> RefusedCall {
    prepare_refused(plan, inputs, context(plan), &INITIAL_PARAMETERS, true).unwrap()
}

fn strict(plan: &Plan, inputs: &BTreeMap<String, Json>) -> [anyhow::Result<Execution>; 3] {
    let start = context(plan);
    let params = &INITIAL_PARAMETERS;
    [
        prepare_replay(plan, inputs, start.clone(), params, true),
        prepare_with_context(plan, inputs, start.clone(), params),
        prepare(
            plan,
            inputs,
            &start.state,
            params,
            ContractAddress::default(),
        ),
    ]
}

#[test]
fn the_circuit_accepts_an_accepted_call_from_both_paths() {
    let (plan, circuit) = (plan(), circuit());
    for amount in [0, 1, 20] {
        let inputs = debit(OWNER, amount);
        let call = harmless(&plan, &inputs);
        for execution in strict(&plan, &inputs) {
            let strict = execution.unwrap().preimage;
            let values = (
                strict.public_transcript_outputs.len(),
                strict.private_transcript.len(),
            );
            assert_eq!(call.values(), values, "{amount}");
            strict.check(circuit.as_ir()).unwrap();
        }
        call.judge(&circuit).unwrap();
        assert_eq!(call.assertion_message(), None);
        assert!(!call.fails_one_assertion());
    }
}

#[test]
fn only_the_path_of_a_refused_call_goes_on() {
    let plan = plan();
    for (account, amount, reason) in [
        (OWNER, 21, "unsigned subtraction underflow"),
        (STRANGER, 0, "missing map path key"),
        (STRANGER, 21, "missing map path key"),
    ] {
        let inputs = debit(account, amount);
        for (path, execution) in strict(&plan, &inputs).into_iter().enumerate() {
            refused_in(format!("{account} {amount} {path}"), execution, reason);
        }
        harmless(&plan, &inputs);
    }
}

#[test]
fn the_circuit_refuses_and_the_call_tells_which_assertions_are_false() {
    let (plan, circuit) = (plan(), circuit());
    for (account, amount, text, alone) in [
        (OWNER, 21, "insufficient balance", true),
        (STRANGER, 0, "unknown account", true),
        (STRANGER, 21, "unknown account", false),
    ] {
        let call = harmless(&plan, &debit(account, amount));
        assert_eq!(call.assertion_message(), Some(text), "{account} {amount}");
        assert_eq!(call.fails_one_assertion(), alone, "{account} {amount}");
        refused(call.judge(&circuit), "Failed direct assertion");
    }
}
