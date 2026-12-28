#[path = "common/input.rs"]
mod input;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use input::input_path;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{CheckedCircuit, Db, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused_in;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs};

fn fixture() -> (Plan, CheckedCircuit) {
    let directory = input_path(
        "NOCTIUM_BOUNDED_SCALARS_REPLAY_DIR",
        "the ledger output of examples/BoundedScalars.lean",
    );
    let plan: Plan = serde_json::from_slice(
        &fs::read(directory.join("BoundedScalars.apply.impact.json")).unwrap(),
    )
    .unwrap();
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref(),
    ));
    let circuit = load_circuit(
        fs::read(directory.join("BoundedScalars.apply.zkir"))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    (plan, circuit)
}

fn inputs(expected: u64, left: u64, right: u64) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("expected".into(), json!(expected.to_string())),
        ("left".into(), json!(left.to_string())),
        ("right".into(), json!(right.to_string())),
    ])
}

fn total(state: &ChargedState<Db>, expected: u64) {
    let StateValue::Array(cells) = state.get_ref() else {
        panic!("expected contract state array")
    };
    let StateValue::Cell(value) = cells.get(0).unwrap() else {
        panic!("expected total Cell")
    };
    assert_eq!(
        **value,
        AlignedValue::from(u16::try_from(expected).unwrap())
    );
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ModeledStep {
    expected: u64,
    left: u64,
    right: u64,
    prior: u64,
    accepted: bool,
    next: u64,
}

fn decoded_total(state: &ChargedState<Db>) -> u64 {
    let StateValue::Array(cells) = state.get_ref() else {
        panic!("expected contract state array")
    };
    assert_eq!(cells.len(), 1);
    let StateValue::Cell(value) = cells.get(0).unwrap() else {
        panic!("expected total Cell")
    };
    (0u16..=510)
        .find(|amount| **value == AlignedValue::from(*amount))
        .expect("expected a canonical BoundedScalars total")
        .into()
}

#[test]
#[ignore = "needs fresh BoundedScalars.apply output and the history of the Lean model"]
fn bounded_scalars_history_matches_the_lean_model() {
    let path = input_path(
        "NOCTIUM_BOUNDED_SCALARS_HISTORY",
        "the history.json of tests/scalars/bounded-history.sh",
    );
    let (plan, circuit) = fixture();
    let rows: Vec<ModeledStep> = serde_json::from_slice(&fs::read(path).unwrap()).unwrap();
    assert!(!rows.is_empty(), "expected a nonempty Lean history");
    let mut state = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))])).unwrap();
    for (index, row) in rows.iter().enumerate() {
        assert_eq!(
            decoded_total(&state),
            row.prior,
            "history step {index} prior"
        );
        let before = state.clone();
        let execution = prepare(
            &plan,
            &inputs(row.expected, row.left, row.right),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
        .expect("canonical history frame must reach the native checker");
        assert_eq!(
            state, before,
            "history step {index} changed the entering state"
        );
        assert!(execution.returns().is_empty() && execution.returns_json().is_empty());

        let checked = check(&execution, &circuit);
        match (row.accepted, checked) {
            (true, Ok(activity)) => {
                assert_eq!(activity, vec![None; 8], "history step {index} activity");
                state = execution.after.state;
            }
            (true, Err(error)) => panic!("history step {index} failed: {error}"),
            (false, Ok(_)) => panic!("history step {index} unexpectedly succeeded"),
            (false, Err(error)) => {
                assert_eq!(
                    error.to_string(),
                    "native circuit assertion or preimage check failed",
                    "history step {index} refusal",
                );
            }
        }
        assert_eq!(decoded_total(&state), row.next, "history step {index} next");
    }
    println!(
        "BoundedScalars native processor matched {} Lean history steps.",
        rows.len()
    );
}

fn checked_call(
    plan: &Plan,
    circuit: &CheckedCircuit,
    state: &ChargedState<Db>,
    expected: u64,
    left: u64,
    right: u64,
) -> noctium_runtime::Execution {
    let execution = prepare(
        plan,
        &inputs(expected, left, right),
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    assert_eq!(
        check(&execution, circuit).unwrap(),
        execution.activity_schedule
    );
    assert!(
        execution.returns().is_empty(),
        "apply has no committed call returns"
    );
    assert!(execution.returns_json().is_empty());
    execution
}

#[test]
#[ignore = "requires freshly emitted BoundedScalars.apply Impact and ZKIR in NOCTIUM_BOUNDED_SCALARS_REPLAY_DIR"]
fn zero_sum_replay_then_positive_write_and_state_rejection_match_native_321() {
    let (plan, circuit) = fixture();
    let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))])).unwrap();
    total(&initial, 0);

    let first_zero = checked_call(&plan, &circuit, &initial, 0, 0, 0);
    total(&first_zero.after.state, 0);
    let second_zero = checked_call(&plan, &circuit, &first_zero.after.state, 0, 0, 0);
    total(&second_zero.after.state, 0);

    let two = checked_call(&plan, &circuit, &second_zero.after.state, 2, 1, 1);
    total(&two.after.state, 2);

    // A sum of 3 satisfies the circuit in a fresh zero state. The same inputs
    // fail only after the prior accepted call writes 2 and the state guard runs.
    let valid_three = checked_call(&plan, &circuit, &initial, 3, 1, 2);
    total(&valid_three.after.state, 3);

    let state_before_rejection = two.after.state.clone();
    let stale = prepare(
        &plan,
        &inputs(3, 1, 2),
        &two.after.state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .expect("the stale state must reach the native checker");
    refused_in(
        "native checker must reject the state guard",
        stale.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    assert_eq!(two.after.state, state_before_rejection);
    total(&two.after.state, 2);
    println!(
        "{}",
        json!({
            "nativeRelease": noctium_runtime::profile::RELEASE,
            "acceptedCalls": 3,
            "acceptedDecodedStateTotals": ["0", "0", "2"],
            "committedCallReturns": [],
            "sumThreeCircuitAcceptedFromZeroState": true,
            "sumThreeAfterStateTwoRejectedAt": "checker",
            "lastAcceptedTotalAfterRejection": "2",
            "privateInputObservations": false
        })
    );
}

#[test]
#[ignore = "requires freshly emitted BoundedScalars.apply Impact and ZKIR in NOCTIUM_BOUNDED_SCALARS_REPLAY_DIR"]
fn bounded_scalar_255_plus_255_is_checked_and_wrong_public_sum_is_rejected() {
    let (plan, circuit) = fixture();
    let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))])).unwrap();
    total(&initial, 0);

    let accepted = checked_call(&plan, &circuit, &initial, 510, 255, 255);
    total(&accepted.after.state, 510);

    // Use the same fresh state so the state guard passes. Only the public sum
    // differs, and the native checker must reject the false value.
    let execution = prepare(
        &plan,
        &inputs(509, 255, 255),
        &initial,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .expect("the mismatched public sum must reach the native checker");
    assert!(execution.returns().is_empty());
    assert!(execution.returns_json().is_empty());
    let error = check(&execution, &circuit)
        .expect_err("native checker must reject expected 509 for the sum 510");
    assert_eq!(
        error.to_string(),
        "native circuit assertion or preimage check failed"
    );
    total(&initial, 0);

    println!(
        "{}",
        json!({
            "nativeRelease": noctium_runtime::profile::RELEASE,
            "acceptedVector": {"expected": "510", "left": "255", "right": "255"},
            "acceptedDecodedStateTotal": "510",
            "committedCallReturns": [],
            "wrongExpectedVector": {"expected": "509", "left": "255", "right": "255"},
            "wrongExpectedRejectedAt": "checker",
            "wrongExpectedCheckerError": error.to_string(),
            "originalTotalAfterRejection": "0"
        })
    );
}
