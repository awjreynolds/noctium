#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{CheckedCircuit, Db, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused_in;
use serde_json::{Value as Json, json};
use std::{
    collections::BTreeMap,
    env,
    path::{Path, PathBuf},
};
use storage::arena::Sp;

fn artifacts() -> PathBuf {
    env::var_os("NOCTIUM_COUNTER_COMPARE_DIR")
        .map(PathBuf::from)
        .expect("set fresh outputs in NOCTIUM_COUNTER_COMPARE_DIR")
}

fn fixture(directory: &Path, entry: &str) -> (Plan, CheckedCircuit) {
    let stem = format!("CounterCompare.{entry}");
    let plan = serde_json::from_slice(
        &std::fs::read(directory.join(format!("{stem}.impact.json"))).unwrap(),
    )
    .unwrap();
    let circuit = load_circuit(
        std::fs::read(directory.join(format!("{stem}.zkir")))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    (plan, circuit)
}

fn inputs(enabled: bool, threshold: u64) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "owner".into(),
            json!({"kind":"bytes", "values":vec![1u8; 32]}),
        ),
        (
            "spender".into(),
            json!({"kind":"bytes", "values":vec![2u8; 32]}),
        ),
        ("threshold".into(), json!(threshold.to_string())),
        ("enabled".into(), json!(enabled)),
    ])
}

fn assert_below(execution: &noctium_runtime::Execution, expected: bool) {
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("below".into(), json!(expected))])
    );
}

fn counter_at(state: &ChargedState<Db>, expected: u64) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected contract state array")
    };
    let StateValue::Cell(value) = slots.get(0).unwrap() else {
        panic!("expected standalone counter cell")
    };
    assert_eq!(**value, AlignedValue::from(expected));
}

#[test]
#[ignore = "requires fresh CounterCompare ledger outputs in NOCTIUM_COUNTER_COMPARE_DIR"]
fn counter_comparison_checks_bounds_nested_guards_and_read_after_write() {
    let directory = artifacts();
    let oracle: Json =
        serde_json::from_slice(&std::fs::read(directory.join("compact.json")).unwrap()).unwrap();
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["standaloneReadAfterIncrement"], 300);
    assert_eq!(oracle["nestedReadAfterSeed"], 300);
    assert_eq!(oracle["inactiveMissingPath"], false);
    assert_eq!(oracle["activeMissingPathRejected"], true);
    let maximum = u64::MAX;
    let outside = (u128::from(maximum) + 1).to_string();
    assert_eq!(
        oracle["boundary"],
        json!([
            {"seed": (maximum - 300).to_string(), "after": maximum.to_string(), "threshold": maximum.to_string(), "below": false},
            {"seed": (maximum - 301).to_string(), "after": (maximum - 1).to_string(), "threshold": maximum.to_string(), "below": true},
        ])
    );
    assert_eq!(oracle["invalidThreshold"]["value"], outside);
    assert_eq!(
        oracle["invalidThreshold"]["rootDiagnostic"],
        format!(
            "CompactError: type error: inspect argument 1 (argument 2 as invoked from Typescript) at CounterCompare.compact line 7 char 1; expected value of type Uint<0..{outside}> but received {outside}n"
        )
    );
    assert_eq!(
        oracle["invalidThreshold"]["disabledNestedDiagnostic"],
        format!(
            "CompactError: type error: inspectNested argument 3 (argument 4 as invoked from Typescript) at CounterCompare.compact line 22 char 1; expected value of type Uint<0..{outside}> but received {outside}n"
        )
    );
    assert_eq!(oracle["invalidThreshold"]["absentOwner"], true);
    assert_eq!(oracle["invalidThreshold"]["statePreserved"], true);
    let (inspect, inspect_circuit) = fixture(&directory, "inspect");
    let (seed, seed_circuit) = fixture(&directory, "seedNested");
    let (inspect_nested, nested_circuit) = fixture(&directory, "inspectNested");
    let initial = create_state(
        &inspect,
        &BTreeMap::from([("total".into(), json!("0")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    for (threshold, expected) in [(301, true), (300, false), (299, false), (u64::MAX, true)] {
        let execution = prepare(
            &inspect,
            &inputs(true, threshold),
            &initial,
            parameters,
            address,
        )
        .unwrap();
        check(&execution, &inspect_circuit).unwrap();
        assert_below(&execution, expected);
        counter_at(&execution.after.state, 300);
    }

    for (seed, after, below) in [
        (maximum - 300, maximum, false),
        (maximum - 301, maximum - 1, true),
    ] {
        let seeded_state = create_state(
            &inspect,
            &BTreeMap::from([
                ("total".into(), json!(seed.to_string())),
                ("epochs".into(), json!([])),
            ]),
        )
        .unwrap();
        let execution = prepare(
            &inspect,
            &inputs(true, maximum),
            &seeded_state,
            parameters,
            address,
        )
        .unwrap();
        check(&execution, &inspect_circuit).unwrap();
        assert_below(&execution, below);
        counter_at(&execution.after.state, after);
    }

    let mut invalid_threshold = inputs(false, 0);
    invalid_threshold.insert("threshold".into(), json!(outside));
    for plan in [&inspect, &inspect_nested] {
        let error = prepare(plan, &invalid_threshold, &initial, parameters, address)
            .err()
            .expect("UInt64 threshold overflow rejected before mutation");
        assert_eq!(
            format!("{error:#}"),
            "invalid input 'threshold': unsigned value outside declared type"
        );
    }
    counter_at(&initial, 0);

    let seeded = prepare(&seed, &inputs(true, 301), &initial, parameters, address).unwrap();
    check(&seeded, &seed_circuit).unwrap();
    let seeded_state = seeded.after.state;
    for (threshold, expected) in [(301, true), (300, false), (299, false), (u64::MAX, true)] {
        let execution = prepare(
            &inspect_nested,
            &inputs(true, threshold),
            &seeded_state,
            parameters,
            address,
        )
        .unwrap();
        check(&execution, &nested_circuit).unwrap();
        assert_below(&execution, expected);
    }

    let inactive_missing = prepare(
        &inspect_nested,
        &inputs(false, 301),
        &initial,
        parameters,
        address,
    )
    .unwrap();
    check(&inactive_missing, &nested_circuit).unwrap();
    assert_below(&inactive_missing, false);
    refused_in(
        "active comparison of a missing nested counter must fail",
        prepare(
            &inspect_nested,
            &inputs(true, 301),
            &initial,
            parameters,
            address,
        ),
        "missing map path key",
    );

    let StateValue::Array(slots) = initial.get_ref() else {
        panic!("expected contract state array")
    };
    let malformed_counter = StateValue::Cell(Sp::new(AlignedValue::from([0u8; 4])));
    let malformed = ChargedState::new(StateValue::Array(
        slots.insert(0, malformed_counter).unwrap(),
    ));
    refused_in(
        "a Counter value with non-Bytes8 alignment must fail",
        prepare(
            &inspect,
            &inputs(true, 301),
            &malformed,
            parameters,
            address,
        ),
        "state cell alignment or encoding mismatch",
    );
}
