#![cfg(feature = "zkir-321")]

use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan, Value, check, create_state, field_decimal, merkle::merkle_tree_at,
    prepare, zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, ContractState};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};
use transient_crypto::curve::Fr;

type Fixture = (Plan, IrSource);
const SELECTED_OLDER: &str =
    "35694116202192454536022596311527311726911393046632366691736512928127990181458";
const SELECTED_CURRENT: &str =
    "43255733095889618944899004626731089536968130961663576341034568413599165973978";
const SIBLING_OLDER: &str =
    "41830261633013520496114566649937662965097454842589595769535814924226835009754";
const SIBLING_CURRENT: &str =
    "41401761279269228839014711970817765271911967275992629490414869813010685877305";

fn fixture(name: &str) -> Fixture {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_GUARDED_NESTED_HISTORY_DIR")
            .expect("set NOCTIUM_GUARDED_NESTED_HISTORY_DIR to fresh Lean emission"),
    );
    let stem = format!("GuardedNestedHistory.{name}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit =
        IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, circuit)
}

fn path(bucket: u64) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "owner".into(),
            json!({"kind":"bytes", "values":vec![7u8; 32]}),
        ),
        ("bucket".into(), json!(bucket.to_string())),
    ])
}

fn run(fixture: &Fixture, inputs: BTreeMap<String, Json>, state: &ChargedState<Db>) -> Execution {
    let execution = prepare(
        &fixture.0,
        &inputs,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap_or_else(|error| panic!("{}: {error}", fixture.0.entrypoint));
    assert_eq!(
        check(&execution, &fixture.1).unwrap(),
        execution.activity_schedule
    );
    execution
}

fn snapshot(plan: &Plan, state: &ChargedState<Db>, bucket: u64) -> (String, u64, BTreeSet<String>) {
    let tree = merkle_tree_at(
        &plan.state,
        state,
        "archives",
        &[Value::Bytes(vec![7; 32]), Value::Native(Fr::from(bucket))],
    )
    .unwrap();
    let view = tree.view().unwrap();
    let roots = tree
        .historic_roots()
        .unwrap()
        .map(|root| field_decimal(root.unwrap()))
        .collect();
    (field_decimal(view.root), view.first_free, roots)
}

fn state_bytes(state: &ChargedState<Db>) -> Vec<u8> {
    let mut contract = ContractState::<Db>::default();
    contract.data = state.clone();
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

#[test]
#[ignore = "requires fresh GuardedNestedHistory artifacts in NOCTIUM_GUARDED_NESTED_HISTORY_DIR"]
fn guarded_nested_history_clear_and_read_match_compact() {
    let setup = fixture("setup");
    let append = fixture("append");
    let clear = fixture("guardedClear");
    let inspect = fixture("inspect");
    let mut state =
        create_state(&setup.0, &BTreeMap::from([("archives".into(), json!([]))])).unwrap();
    for bucket in [1, 2] {
        state = run(&setup, path(bucket), &state).after.state;
    }
    for (bucket, leaf) in [(1, 1), (1, 2), (2, 3), (2, 4)] {
        let mut inputs = path(bucket);
        inputs.insert("leaf".into(), json!(leaf.to_string()));
        state = run(&append, inputs, &state).after.state;
    }
    let selected_before = (
        SELECTED_CURRENT.into(),
        2,
        BTreeSet::from(["0".into(), SELECTED_OLDER.into(), SELECTED_CURRENT.into()]),
    );
    let sibling = (
        SIBLING_CURRENT.into(),
        2,
        BTreeSet::from(["0".into(), SIBLING_OLDER.into(), SIBLING_CURRENT.into()]),
    );
    assert_eq!(snapshot(&setup.0, &state, 1), selected_before);
    assert_eq!(snapshot(&setup.0, &state, 2), sibling);

    let inspect_root = |state: &ChargedState<Db>, bucket, root: &str, enabled, expected| {
        let mut inputs = path(bucket);
        inputs.insert("digest".into(), json!(root));
        inputs.insert("enabled".into(), json!(enabled));
        let result = run(&inspect, inputs, state);
        assert_eq!(result.returns_json()["knownRoot"], json!(expected));
        assert_eq!(state_bytes(&result.after.state), state_bytes(state));
        result
    };
    for root in [SELECTED_OLDER, SELECTED_CURRENT] {
        inspect_root(&state, 1, root, true, true);
    }
    for root in [SIBLING_OLDER, SIBLING_CURRENT] {
        inspect_root(&state, 2, root, true, true);
    }

    let before_inactive = state_bytes(&state);
    for bucket in [1, 3] {
        let mut inputs = path(bucket);
        inputs.insert("enabled".into(), json!(false));
        state = run(&clear, inputs, &state).after.state;
    }
    inspect_root(&state, 3, "0", false, false);
    assert_eq!(state_bytes(&state), before_inactive);
    assert_eq!(snapshot(&clear.0, &state, 1), selected_before);
    assert_eq!(snapshot(&clear.0, &state, 2), sibling);

    let mut inputs = path(1);
    inputs.insert("enabled".into(), json!(true));
    state = run(&clear, inputs, &state).after.state;
    assert_eq!(
        snapshot(&clear.0, &state, 1),
        (
            SELECTED_CURRENT.into(),
            2,
            BTreeSet::from([SELECTED_CURRENT.into()])
        )
    );
    assert_eq!(snapshot(&clear.0, &state, 2), sibling);
    inspect_root(&state, 1, SELECTED_OLDER, true, false);
    let mut current = inspect_root(&state, 1, SELECTED_CURRENT, true, true);
    current.preimage.public_transcript_outputs[0] = Fr::from(0u64);
    assert!(check(&current, &inspect.1).is_err());
    for root in [SIBLING_OLDER, SIBLING_CURRENT] {
        inspect_root(&state, 2, root, true, true);
    }

    let before_invalid = state_bytes(&state);
    for (fixture, read) in [(&clear, false), (&inspect, true)] {
        let mut inputs = path(3);
        inputs.insert("enabled".into(), json!(true));
        if read {
            inputs.insert("digest".into(), json!("0"));
        }
        assert!(
            prepare(
                &fixture.0,
                &inputs,
                &state,
                &INITIAL_PARAMETERS,
                ContractAddress::default()
            )
            .is_err()
        );
    }
    assert_eq!(state_bytes(&state), before_invalid);
}
