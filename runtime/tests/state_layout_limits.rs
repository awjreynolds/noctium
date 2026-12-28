use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan, check, constructor::construct_state, load_circuit, prepare,
};
use onchain_runtime::{
    context::QueryContext,
    ops::{Key, Op},
    state::{ChargedState, StateValue},
};
use serde_json::json;
use std::{collections::BTreeMap, path::PathBuf};

fn call(contract: &str, name: &str, enabled: bool, before: &ChargedState<Db>) -> Execution {
    let (plan, circuit) = files(contract, name);
    let given = BTreeMap::from([
        ("enabled", json!(enabled)),
        ("key", json!("7")),
        ("v", json!("3")),
        ("w", json!("5")),
    ]);
    let inputs = plan
        .circuit
        .inputs
        .iter()
        .map(|input| (input.name.clone(), given[input.name.as_str()].clone()))
        .collect();
    let address = ContractAddress::default();
    let execution = prepare(&plan, &inputs, before, &INITIAL_PARAMETERS, address).unwrap();
    let activity = check(&execution, &load_circuit(circuit.as_slice()).unwrap()).unwrap();
    assert_eq!(activity, execution.activity_schedule, "{contract} {name}");
    let ledger = QueryContext::new(before.clone(), address)
        .query(
            &execution.program,
            None,
            &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
        )
        .unwrap();
    assert!(
        ledger.context.state == execution.after.state,
        "{contract} {name}"
    );
    execution
}

fn files(contract: &str, name: &str) -> (Plan, Vec<u8>) {
    let directory = std::env::var_os("NOCTIUM_STATE_LAYOUT_LIMITS_DIR").unwrap();
    let read = |suffix: &str| {
        std::fs::read(PathBuf::from(&directory).join(format!("{contract}.{name}.{suffix}")))
            .unwrap()
    };
    (
        serde_json::from_slice(&read("impact.json")).unwrap(),
        read("zkir"),
    )
}

fn entries(value: &StateValue<Db>) -> Vec<StateValue<Db>> {
    let StateValue::Array(entries) = value else {
        panic!("root array")
    };
    entries.iter_deref().cloned().collect()
}

fn fields(state: &ChargedState<Db>) -> Vec<StateValue<Db>> {
    entries(state.get_ref())
        .iter()
        .flat_map(entries)
        .flat_map(|segment| entries(&segment))
        .collect()
}

fn paths(execution: &Execution) -> Vec<Vec<AlignedValue>> {
    let paths = execution.program.iter().filter_map(|op| match op {
        Op::Idx { path, .. } => Some(
            path.iter_deref()
                .map(|key| match key {
                    Key::Value(value) => value.clone().into(),
                    Key::Stack => panic!("dynamic key"),
                })
                .collect(),
        ),
        _ => None,
    });
    paths.collect()
}

fn exercise(contract: &str, total: usize, kinds: &[&str], first: [u8; 3], last: [u8; 3]) {
    let (plan, _) = files(contract, "put");
    assert_eq!(plan.state.len(), total);
    let initial = construct_state(&plan, &BTreeMap::new()).unwrap();
    let untouched = fields(&initial);
    assert_eq!(untouched.len(), total);
    let count = kinds.len();
    let results = |execution: &Execution, name: &str| {
        let results = execution.returns_json();
        for kind in kinds {
            assert_eq!(results[&format!("first{kind}Out")], json!("3"), "{name}");
            assert_eq!(results[&format!("last{kind}Out")], json!("5"), "{name}");
        }
    };

    let skipped = call(contract, "putWhen", false, &initial);
    assert!(skipped.after.state == initial, "{contract}");
    for name in ["put", "putWhen"] {
        let written = call(contract, name, true, &initial).after.state;
        let now = fields(&written);
        assert!(now[count..total - count] == untouched[count..total - count]);
        for index in (0..count).chain(total - count..total) {
            assert!(now[index] != untouched[index], "{contract} {name} {index}");
        }
        let read = call(contract, "get", true, &written);
        results(&read, name);
        let paths = paths(&read);
        let reached = |keys: [u8; 3]| {
            let keys = keys.map(AlignedValue::from);
            paths.iter().any(|path| path.starts_with(&keys))
        };
        assert!(reached(first) && reached(last), "{contract} {name}");
    }
}

#[test]
#[ignore = "requires fresh StateLayoutLimits outputs in NOCTIUM_STATE_LAYOUT_LIMITS_DIR"]
fn last_field_of_257_is_written_and_read_at_its_own_place() {
    for kind in ["Cell", "Counter", "Map"] {
        let contract = format!("Limit257{kind}");
        exercise(&contract, 257, &[kind], [0, 0, 0], [1, 14, 14]);
    }
}

#[test]
#[ignore = "requires fresh StateLayoutLimits outputs in NOCTIUM_STATE_LAYOUT_LIMITS_DIR"]
fn last_fields_of_the_largest_root_are_written_and_read_at_their_own_places() {
    let kinds = ["Cell", "Counter", "Map"];
    exercise("Limit3375", 3375, &kinds, [0, 0, 0], [14, 14, 14]);
}
