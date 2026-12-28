#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, Value, check, create_state, field_decimal, load_circuit,
    merkle::merkle_tree_at, prepare,
};
use onchain_runtime::state::{ChargedState, ContractState};
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

type Fixture = (Plan, CheckedCircuit);

const ADJACENT_ROOT: &str =
    "32523408379149808358889668876048890612289254413277665160154548678954358565515";
const SPARSE_ROOT: &str =
    "10452680645904796123390721677728708388797954792558339208556227626794351905918";
const OVERWRITE_ROOT: &str =
    "42461770989093077189077489492328073742759247043559568169565801638199728456676";
const DEFAULT_ROOT: &str =
    "47354459476585361182113146871063476059659029307970663891983824495447019402387";

fn fixture(name: &str) -> Fixture {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ORDINARY_INDEXED_RESET_DIR")
            .expect("set NOCTIUM_ORDINARY_INDEXED_RESET_DIR to fresh Lean emission"),
    );
    let stem = format!("OrdinaryIndexedReset.{name}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit =
        load_circuit(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, circuit)
}

fn owner(byte: u8) -> Json {
    json!({"kind":"bytes", "values":vec![byte; 32]})
}

fn inputs(byte: u8) -> BTreeMap<String, Json> {
    BTreeMap::from([("owner".into(), owner(byte))])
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

fn snapshot(plan: &Plan, state: &ChargedState<Db>, byte: u8) -> (String, u64) {
    let tree = merkle_tree_at(
        &plan.state,
        state,
        "ordinary",
        &[Value::Bytes(vec![byte; 32])],
    )
    .unwrap();
    let view = tree.view().unwrap();
    (field_decimal(view.root), view.first_free)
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
#[ignore = "requires fresh OrdinaryIndexedReset artifacts in NOCTIUM_ORDINARY_INDEXED_RESET_DIR"]
fn selected_ordinary_indexed_transitions_match_compact_and_preserve_adjacent_tree() {
    let setup = fixture("setup");
    let seed = fixture("seedAdjacent");
    let sparse = fixture("sparseHash");
    let overwrite = fixture("overwrite");
    let default_index = fixture("defaultIndex");
    let inspect = fixture("inspect");
    let reset = fixture("fullReset");
    let state = create_state(&setup.0, &BTreeMap::from([("ordinary".into(), json!([]))])).unwrap();
    let state = run(&setup, inputs(7), &state).after.state;
    let state = run(&setup, inputs(8), &state).after.state;
    let mut state = run(
        &seed,
        BTreeMap::from([("owner".into(), owner(8)), ("leaf".into(), json!("9"))]),
        &state,
    )
    .after
    .state;
    let initial_bytes = state_bytes(&state);
    assert_eq!(snapshot(&setup.0, &state, 7), ("0".into(), 0));
    assert_eq!(snapshot(&setup.0, &state, 8), (ADJACENT_ROOT.into(), 1));

    let steps = [
        (
            &sparse,
            BTreeMap::from([
                ("owner".into(), owner(7)),
                ("position".into(), json!("3")),
                ("leafHash".into(), owner(1)),
            ]),
            SPARSE_ROOT,
        ),
        (
            &overwrite,
            BTreeMap::from([
                ("owner".into(), owner(7)),
                ("position".into(), json!("3")),
                ("leaf".into(), json!("256")),
            ]),
            OVERWRITE_ROOT,
        ),
        (
            &default_index,
            BTreeMap::from([("owner".into(), owner(7)), ("position".into(), json!("3"))]),
            DEFAULT_ROOT,
        ),
    ];
    let mut previous_root = "0";
    for (operation, input, expected_root) in steps {
        state = run(operation, input, &state).after.state;
        assert_eq!(snapshot(&operation.0, &state, 7), (expected_root.into(), 4));
        assert_eq!(snapshot(&operation.0, &state, 8), (ADJACENT_ROOT.into(), 1));
        for (root, known) in [(expected_root, true), (previous_root, false)] {
            let inspection = run(
                &inspect,
                BTreeMap::from([("owner".into(), owner(7)), ("digest".into(), json!(root))]),
                &state,
            );
            assert_eq!(inspection.returns_json()["knownRoot"], json!(known));
            assert_eq!(inspection.returns_json()["fullStatus"], json!(true));
            assert_eq!(state_bytes(&inspection.after.state), state_bytes(&state));
            let mut altered = inspection.preimage;
            altered.public_transcript_outputs[0] = Fr::from(u64::from(!known));
            refused(
                altered.check(inspect.1.as_ir()),
                "Public transcript input mismatch",
            );
        }
        previous_root = expected_root;
    }

    let before_invalid = state_bytes(&state);
    exact::refused(
        prepare(
            &sparse.0,
            &BTreeMap::from([
                ("owner".into(), owner(7)),
                ("position".into(), json!("4")),
                ("leafHash".into(), owner(1)),
            ]),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "MerkleTree insertion index exceeds its capacity",
    );
    assert_eq!(state_bytes(&state), before_invalid);
    assert_eq!(snapshot(&sparse.0, &state, 8), (ADJACENT_ROOT.into(), 1));

    state = run(&reset, inputs(7), &state).after.state;
    assert_eq!(snapshot(&reset.0, &state, 7), ("0".into(), 0));
    assert_eq!(snapshot(&reset.0, &state, 8), (ADJACENT_ROOT.into(), 1));
    assert_eq!(state_bytes(&state), initial_bytes);
    for (root, known) in [("0", true), (DEFAULT_ROOT, false)] {
        let inspection = run(
            &inspect,
            BTreeMap::from([("owner".into(), owner(7)), ("digest".into(), json!(root))]),
            &state,
        );
        assert_eq!(inspection.returns_json()["knownRoot"], json!(known));
        assert_eq!(inspection.returns_json()["fullStatus"], json!(false));
    }
}
