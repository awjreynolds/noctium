#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, check, create_state, field_decimal, load_circuit,
    merkle::merkle_tree_at, prepare,
};
use onchain_runtime::state::{ChargedState, ContractState};
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};
use transient_crypto::curve::Fr;

type Fixture = (Plan, CheckedCircuit);
const CAPACITY: u64 = 1u64 << 32;
const FIRST_ROOT: &str =
    "19077718745605806572905452015122295515188945295115612528740143227908455995381";
const REPLACEMENT_ROOT: &str =
    "22174383597535431107094911161420349685232379322192533895252496450637060229853";
const EMPTY_STATE_SHA256: &str = "3b8e6d836116fe39a2a7496b42db6008f45ae96ab998cdcd0b3939546043c688";
const FULL_STATE_SHA256: &str = "a6a7851634fec940a8f186935350050e7794158ae4b61f62acc422a549e35597";

fn fixture(entry: &str) -> Fixture {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_HISTORIC_MERKLE_CAPACITY_32_ARTIFACTS")
            .expect("set NOCTIUM_HISTORIC_MERKLE_CAPACITY_32_ARTIFACTS to fresh Lean output"),
    );
    let stem = format!("NativeHistoricMerkleCapacity32.{entry}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let relation =
        load_circuit(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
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
    .unwrap_or_else(|error| panic!("{}: {error}", fixture.0.entrypoint));
    assert_eq!(
        check(&execution, &fixture.1).unwrap(),
        execution.activity_schedule
    );
    execution
}

fn snapshot(plan: &Plan, state: &ChargedState<Db>) -> (String, u64, BTreeSet<String>) {
    let tree = merkle_tree_at(&plan.state, state, "claims", &[]).unwrap();
    let view = tree.view().unwrap();
    let history = tree
        .historic_roots()
        .unwrap()
        .map(|root| field_decimal(root.unwrap()))
        .collect();
    (field_decimal(view.root), view.first_free, history)
}

fn state_digest(state: &ChargedState<Db>) -> String {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    hex::encode(Sha256::digest(bytes))
}

fn hash(byte: u8) -> Json {
    json!({"kind": "bytes", "values": vec![byte; 32]})
}

fn write_args(index: u64, byte: u8) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("position".into(), json!(index.to_string())),
        ("leafHash".into(), hash(byte)),
    ])
}

#[test]
#[ignore = "requires fresh depth-32 HistoricMerkleTree Lean artifacts"]
fn sparse_last_index_replacement_retains_history_and_rejects_capacity_index() {
    let write = fixture("writeHashIndex");
    let full = fixture("fullStatus");
    let root = fixture("checkDigest");
    let initial = create_state(&write.0, &BTreeMap::from([("claims".into(), json!([]))])).unwrap();
    assert_eq!(
        snapshot(&write.0, &initial),
        ("0".into(), 0, BTreeSet::from(["0".into()]))
    );
    assert_eq!(
        run(&full, BTreeMap::new(), &initial).returns_json()["fullStatus"],
        false
    );
    let initial_digest = state_digest(&initial);
    assert_eq!(initial_digest, EMPTY_STATE_SHA256);

    let first = run(&write, write_args(CAPACITY - 1, 7), &initial);
    assert_eq!(first.returns_json()["fullStatus"], true);
    let first_state = first.after.state;
    assert_eq!(
        snapshot(&write.0, &first_state),
        (
            FIRST_ROOT.into(),
            CAPACITY,
            BTreeSet::from(["0".into(), FIRST_ROOT.into()])
        )
    );
    assert_eq!(
        run(&full, BTreeMap::new(), &first_state).returns_json()["fullStatus"],
        true
    );

    let replacement = run(&write, write_args(CAPACITY - 1, 9), &first_state);
    assert_eq!(replacement.returns_json()["fullStatus"], true);
    let state = replacement.after.state;
    assert_eq!(
        snapshot(&write.0, &state),
        (
            REPLACEMENT_ROOT.into(),
            CAPACITY,
            BTreeSet::from(["0".into(), FIRST_ROOT.into(), REPLACEMENT_ROOT.into()])
        )
    );
    assert_eq!(
        run(&full, BTreeMap::new(), &state).returns_json()["fullStatus"],
        true
    );

    for (digest, expected) in [
        ("0", true),
        (FIRST_ROOT, true),
        (REPLACEMENT_ROOT, true),
        ("1", false),
    ] {
        let before = state_digest(&state);
        let mut read = run(
            &root,
            BTreeMap::from([("expectedRoot".into(), json!(digest))]),
            &state,
        );
        assert_eq!(read.returns_json()["knownRoot"], expected);
        assert_eq!(state_digest(&read.after.state), before);
        read.preimage.public_transcript_outputs[0] = Fr::from(u64::from(!expected));
        refused(
            read.preimage.check(root.1.as_ir()),
            "Public transcript input mismatch",
        );
    }

    let known_args = BTreeMap::from([("expectedRoot".into(), json!(FIRST_ROOT))]);
    let mut altered_root = run(&root, known_args.clone(), &state);
    let root_position = altered_root
        .preimage
        .public_transcript_inputs
        .iter()
        .position(|value| field_decimal(*value) == FIRST_ROOT)
        .unwrap();
    altered_root.preimage.public_transcript_inputs[root_position] = Fr::from(1u64);
    refused(
        altered_root.preimage.check(root.1.as_ir()),
        "Public transcript input mismatch",
    );

    let mut altered_history = run(&root, known_args, &state);
    // The last public operation field records the bound historic Map membership result.
    let member_result = altered_history
        .preimage
        .public_transcript_inputs
        .last_mut()
        .unwrap();
    assert_eq!(*member_result, Fr::from(1u64));
    *member_result = Fr::from(0u64);
    refused(
        altered_history.preimage.check(root.1.as_ir()),
        "Public transcript input mismatch",
    );

    let full_digest = state_digest(&state);
    assert_eq!(full_digest, FULL_STATE_SHA256);
    for before in [&initial, &state] {
        refused(
            prepare(
                &write.0,
                &write_args(CAPACITY, 7),
                before,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            ),
            "MerkleTree insertion index exceeds its capacity",
        );
    }
    assert_eq!(state_digest(&initial), initial_digest);
    assert_eq!(state_digest(&state), full_digest);
    println!("initial state SHA-256: {initial_digest}; full state SHA-256: {full_digest}");
}
