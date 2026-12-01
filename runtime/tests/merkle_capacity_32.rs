#![cfg(feature = "zkir-321")]

use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan, check, create_state, field_decimal, merkle::merkle_tree_at, prepare,
    zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, ContractState};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

type Fixture = (Plan, IrSource);
const CAPACITY: u64 = 1u64 << 32;
const COMPACT_ROOT: &str =
    "19077718745605806572905452015122295515188945295115612528740143227908455995381";

fn fixture(entry: &str) -> Fixture {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_MERKLE_CAPACITY_32_ARTIFACTS")
            .expect("set NOCTIUM_MERKLE_CAPACITY_32_ARTIFACTS to fresh Lean output"),
    );
    let stem = format!("NativeMerkleCapacity32.{entry}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let relation =
        IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, relation)
}

fn run(fixture: &Fixture, args: BTreeMap<String, Json>, state: &ChargedState<Db>) -> Execution {
    let execution = prepare(
        &fixture.0,
        &args,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    check(&execution, &fixture.1).unwrap();
    execution
}

fn snapshot(plan: &Plan, state: &ChargedState<Db>) -> (String, u64) {
    let view = merkle_tree_at(&plan.state, state, "claims", &[])
        .unwrap()
        .view()
        .unwrap();
    (field_decimal(view.root), view.first_free)
}

fn state_digest(state: &ChargedState<Db>) -> String {
    let mut contract = ContractState::<Db>::default();
    contract.data = state.clone();
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    hex::encode(Sha256::digest(bytes))
}

#[test]
#[ignore = "requires fresh depth-32 Lean artifacts"]
fn sparse_last_index_matches_compact_and_rejects_capacity_index() {
    let write = fixture("writeHashIndex");
    let full = fixture("fullStatus");
    let root = fixture("checkCurrent");
    let initial = create_state(&write.0, &BTreeMap::from([("claims".into(), json!([]))])).unwrap();
    assert_eq!(snapshot(&write.0, &initial), ("0".into(), 0));
    assert_eq!(
        run(&full, BTreeMap::new(), &initial).returns_json()["fullStatus"],
        false
    );
    let initial_digest = state_digest(&initial);
    assert_eq!(
        initial_digest,
        "380cafa47ee97b698b938da646b308ec4a66ed820e09f8c22e6f7450393206c5"
    );

    let hash = json!({"kind":"bytes", "values":vec![7u8; 32]});
    let args = |index: u64| {
        BTreeMap::from([
            ("position".into(), json!(index.to_string())),
            ("leafHash".into(), hash.clone()),
        ])
    };
    let written = run(&write, args(CAPACITY - 1), &initial);
    assert_eq!(written.returns_json()["fullStatus"], true);
    let state = written.after.state;
    assert_eq!(snapshot(&write.0, &state), (COMPACT_ROOT.into(), CAPACITY));
    assert_eq!(
        run(&full, BTreeMap::new(), &state).returns_json()["fullStatus"],
        true
    );

    let check_root = |expected: &str| {
        run(
            &root,
            BTreeMap::from([("expectedRoot".into(), json!(expected))]),
            &state,
        )
    };
    let mut current = check_root(COMPACT_ROOT);
    assert_eq!(current.returns_json()["isValid"], true);
    assert_eq!(current.after.state, state);
    current.preimage.public_transcript_outputs[0] = 0u64.into();
    assert!(check(&current, &root.1).is_err());
    let stale = check_root("0");
    assert_eq!(stale.returns_json()["isValid"], false);
    assert_eq!(stale.after.state, state);

    let full_digest = state_digest(&state);
    assert_eq!(
        full_digest,
        "b4b475f3dfbf623cc23b5440195beda64fa798323c7eb8438634fe69e55a0c4b"
    );
    assert!(
        prepare(
            &write.0,
            &args(CAPACITY),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default()
        )
        .is_err()
    );
    assert_eq!(state_digest(&state), full_digest);
    println!("initial state SHA-256: {initial_digest}; full state SHA-256: {full_digest}");
}
