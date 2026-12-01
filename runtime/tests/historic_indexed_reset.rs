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

const SIBLING_ROOT: &str =
    "28130625729914575041647056173685745844593451559868206617144826111893468892246";
const SPARSE_ROOT: &str =
    "10452680645904796123390721677728708388797954792558339208556227626794351905918";
const OVERWRITE_ROOT: &str =
    "37049034657631538534125023346234662007108901194743428177221019308589788329754";
const DEFAULT_ROOT: &str =
    "31531746152641474672310551214440789247373272895024557126281554636265513890127";

fn fixture(name: &str) -> Fixture {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_HISTORIC_INDEXED_RESET_DIR")
            .expect("set NOCTIUM_HISTORIC_INDEXED_RESET_DIR to fresh Lean emission"),
    );
    let stem = format!("HistoricIndexedReset.{name}");
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit =
        IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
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

fn snapshot(plan: &Plan, state: &ChargedState<Db>, byte: u8) -> (String, u64, BTreeSet<String>) {
    let tree = merkle_tree_at(
        &plan.state,
        state,
        "archives",
        &[Value::Bytes(vec![byte; 32])],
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
#[ignore = "requires fresh HistoricIndexedReset artifacts in NOCTIUM_HISTORIC_INDEXED_RESET_DIR"]
fn selected_historic_indexed_transitions_match_compact_and_preserve_sibling() {
    let setup = fixture("setup");
    let seed = fixture("seedSibling");
    let sparse = fixture("sparseHash");
    let overwrite = fixture("overwrite");
    let default_index = fixture("defaultIndex");
    let inspect = fixture("inspect");
    let reset = fixture("fullReset");
    let state = create_state(&setup.0, &BTreeMap::from([("archives".into(), json!([]))])).unwrap();
    let state = run(&setup, inputs(7), &state).after.state;
    let state = run(&setup, inputs(8), &state).after.state;
    let mut state = run(&seed, inputs(8), &state).after.state;
    let initial_bytes = state_bytes(&state);
    let sibling = (
        SIBLING_ROOT.to_owned(),
        1,
        BTreeSet::from(["0".into(), SIBLING_ROOT.into()]),
    );
    assert_eq!(
        snapshot(&setup.0, &state, 7),
        ("0".into(), 0, BTreeSet::from(["0".into()]))
    );
    assert_eq!(snapshot(&setup.0, &state, 8), sibling);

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
                ("leaf".into(), json!(true)),
            ]),
            OVERWRITE_ROOT,
        ),
        (
            &default_index,
            BTreeMap::from([("owner".into(), owner(7)), ("position".into(), json!("3"))]),
            DEFAULT_ROOT,
        ),
    ];
    let mut retained = BTreeSet::from(["0".to_owned()]);
    for (operation, input, expected_root) in steps {
        state = run(operation, input, &state).after.state;
        retained.insert(expected_root.into());
        assert_eq!(
            snapshot(&operation.0, &state, 7),
            (expected_root.into(), 4, retained.clone())
        );
        assert_eq!(snapshot(&operation.0, &state, 8), sibling);
        for root in &retained {
            let inspection = run(
                &inspect,
                BTreeMap::from([("owner".into(), owner(7)), ("digest".into(), json!(root))]),
                &state,
            );
            assert_eq!(inspection.returns_json()["knownRoot"], json!(true));
            assert_eq!(inspection.returns_json()["fullStatus"], json!(true));
            assert_eq!(state_bytes(&inspection.after.state), state_bytes(&state));
            let mut altered = inspection.preimage;
            altered.public_transcript_outputs[0] = Fr::from(0u64);
            assert!(altered.check(&inspect.1).is_err());
        }
    }

    let before_invalid = state_bytes(&state);
    assert!(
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
        )
        .is_err()
    );
    assert_eq!(state_bytes(&state), before_invalid);
    assert_eq!(snapshot(&sparse.0, &state, 8), sibling);

    state = run(&reset, inputs(7), &state).after.state;
    assert_eq!(
        snapshot(&reset.0, &state, 7),
        ("0".into(), 0, BTreeSet::from(["0".into()]))
    );
    assert_eq!(snapshot(&reset.0, &state, 8), sibling);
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
