#[path = "common/exact.rs"]
mod exact;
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
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};
use transient_crypto::curve::Fr;

type Fixture = (Plan, CheckedCircuit);

const TYPED_ROOT: &str =
    "32121849224502573120456996613973845860299411674212731692234388880461037453934";
const HASH1_ROOT: &str =
    "5239557583621083361313474542848221206948705065650197455676438161239631743317";
const HASH2_ROOT: &str =
    "18801120977653588167933052140344483269179034014971607970594050671411536968834";
const HASH3_ROOT: &str =
    "42904483007832945886679338389503530522924842737330983631039678751639062592244";

fn fixture(name: &str) -> Fixture {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_HISTORIC_BYTES_APPEND_DIR")
            .expect("set NOCTIUM_HISTORIC_BYTES_APPEND_DIR to fresh Lean emission"),
    );
    let stem = format!("HistoricBytesAppend.{name}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit =
        load_circuit(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, circuit)
}

fn bytes(values: Vec<u8>) -> Json {
    json!({"kind":"bytes", "values":values})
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
        execution.activity_schedule,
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

fn state_bytes(state: &ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

#[test]
#[ignore = "requires fresh HistoricBytesAppend artifacts in NOCTIUM_HISTORIC_BYTES_APPEND_DIR"]
fn typed_bytes4_and_prehashed_history_match_compact_through_capacity() {
    let typed = fixture("appendTyped");
    let hashed = fixture("appendHash");
    let fullness = fixture("fullness");
    let inspect = fixture("inspect");
    let mut state =
        create_state(&typed.0, &BTreeMap::from([("claims".into(), json!([]))])).unwrap();
    assert_eq!(
        snapshot(&typed.0, &state),
        ("0".into(), 0, BTreeSet::from(["0".into()]))
    );

    let steps = [
        (
            &typed,
            BTreeMap::from([("leaf".into(), bytes(vec![1, 2, 3, 4]))]),
            TYPED_ROOT,
        ),
        (
            &hashed,
            BTreeMap::from([("leafHash".into(), bytes(vec![1; 32]))]),
            HASH1_ROOT,
        ),
        (
            &hashed,
            BTreeMap::from([("leafHash".into(), bytes(vec![2; 32]))]),
            HASH2_ROOT,
        ),
        (
            &hashed,
            BTreeMap::from([("leafHash".into(), bytes(vec![3; 32]))]),
            HASH3_ROOT,
        ),
    ];
    let mut retained = BTreeSet::from(["0".to_owned()]);
    for (index, (operation, inputs, root)) in steps.into_iter().enumerate() {
        state = run(operation, inputs, &state).after.state;
        retained.insert(root.into());
        assert_eq!(
            snapshot(&operation.0, &state),
            (root.into(), index as u64 + 1, retained.clone())
        );

        let mut status = run(&fullness, BTreeMap::new(), &state);
        let full = index == 3;
        assert_eq!(status.returns_json()["fullStatus"], json!(full));
        assert_eq!(status.after.state, state);
        status.preimage.public_transcript_outputs[0] = Fr::from(u64::from(!full));
        refused(
            status.preimage.check(fullness.1.as_ir()),
            "Public transcript input mismatch",
        );

        for old_root in &retained {
            let inspection = run(
                &inspect,
                BTreeMap::from([("digest".into(), json!(old_root))]),
                &state,
            );
            assert_eq!(inspection.returns_json()["knownRoot"], json!(true));
            assert_eq!(inspection.after.state, state);
        }
    }

    let full_bytes = state_bytes(&state);
    for (operation, inputs) in [
        (
            &typed,
            BTreeMap::from([("leaf".into(), bytes(vec![5, 6, 7, 8]))]),
        ),
        (
            &hashed,
            BTreeMap::from([("leafHash".into(), bytes(vec![4; 32]))]),
        ),
    ] {
        exact::refused(
            prepare(
                &operation.0,
                &inputs,
                &state,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            ),
            "MerkleTree is full",
        );
    }
    assert_eq!(state_bytes(&state), full_bytes);
}
