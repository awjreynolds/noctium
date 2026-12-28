#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, Value, artifacts, check,
    collection_ffi::noctium_ledger_collection_page,
    create_state, field_decimal, load_circuit,
    merkle::merkle_tree_at,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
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
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn c_history_page(
    plan: &[u8],
    snapshot: &[u8],
    owner_byte: u8,
    offset: usize,
    wrong_digest: bool,
    expected_status: i32,
) -> Json {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": if wrong_digest { "0".repeat(64) } else { artifacts::digest(snapshot) },
        "name": "archives",
        "keys": [{"type":"Bytes<32>","value":owner(owner_byte)}],
        "offset": offset,
        "limit": 1
    }))
    .unwrap();
    let original = snapshot.to_vec();
    let mut token = 99u64;
    let status = unsafe {
        noctium_ledger_collection_page(
            request.as_ptr(),
            request.len(),
            plan.as_ptr(),
            plan.len(),
            snapshot.as_ptr(),
            snapshot.len(),
            &mut token,
        )
    };
    assert_eq!(
        status,
        expected_status,
        "{}",
        String::from_utf8_lossy(&request)
    );
    assert_eq!(snapshot, original);
    if expected_status != OK {
        assert_eq!(token, 0);
        return Json::Null;
    }
    let mut length = 0;
    assert_eq!(
        unsafe { noctium_native_result_length(token, &mut length) },
        OK
    );
    let mut output = vec![0; length];
    let mut written = 0;
    assert_eq!(
        unsafe { noctium_native_result_copy(token, output.as_mut_ptr(), length, &mut written) },
        OK
    );
    assert_eq!(written, length);
    assert_eq!(noctium_native_result_free(token), OK);
    serde_json::from_slice(&output).unwrap()
}

fn c_history_pages(
    plan: &[u8],
    snapshot: &[u8],
    owner_byte: u8,
    expected_root: &str,
    expected_cursor: &str,
    expected_roots: &BTreeSet<String>,
) -> Vec<Json> {
    let mut pages = Vec::new();
    let mut roots = BTreeSet::new();
    for offset in 0..expected_roots.len() {
        let page = c_history_page(plan, snapshot, owner_byte, offset, false, OK);
        assert_eq!(page["abiVersion"], 1);
        assert_eq!(page["kind"], "historicMerkleTree");
        assert_eq!(page["root"], expected_root);
        assert_eq!(page["firstFree"], expected_cursor);
        let entries = page["entries"].as_array().unwrap();
        assert_eq!(entries.len(), 1);
        assert!(roots.insert(entries[0].as_str().unwrap().to_owned()));
        let next = (offset + 1 < expected_roots.len()).then_some(offset + 1);
        assert_eq!(page.get("nextOffset"), Some(&json!(next)));
        pages.push(page);
    }
    assert_eq!(&roots, expected_roots);
    assert_eq!(pages.len(), expected_roots.len());
    pages
}

#[test]
#[ignore = "requires fresh HistoricIndexedReset artifacts and pinned Compact output"]
fn historic_indexed_overwrite_retains_roots_through_c_snapshot_pages() {
    let compact: Json = serde_json::from_slice(
        &fs::read(
            std::env::var_os("NOCTIUM_HISTORIC_INDEXED_RESET_COMPACT")
                .expect("set NOCTIUM_HISTORIC_INDEXED_RESET_COMPACT to pinned Compact output"),
        )
        .unwrap(),
    )
    .unwrap();
    for (index, root) in [SPARSE_ROOT, OVERWRITE_ROOT, DEFAULT_ROOT]
        .into_iter()
        .enumerate()
    {
        assert_eq!(compact["steps"][index]["root"], root);
    }
    let setup = fixture("setup");
    let seed = fixture("seedSibling");
    let sparse = fixture("sparseHash");
    let overwrite = fixture("overwrite");
    let default_index = fixture("defaultIndex");
    let reset = fixture("fullReset");
    let plan = fs::read(
        PathBuf::from(std::env::var_os("NOCTIUM_HISTORIC_INDEXED_RESET_DIR").unwrap())
            .join("HistoricIndexedReset.setup.impact.json"),
    )
    .unwrap();
    let mut state =
        create_state(&setup.0, &BTreeMap::from([("archives".into(), json!([]))])).unwrap();
    state = run(&setup, inputs(7), &state).after.state;
    state = run(&setup, inputs(8), &state).after.state;
    state = run(&seed, inputs(8), &state).after.state;
    let initial_bytes = state_bytes(&state);
    let sibling_roots = BTreeSet::from(["0".into(), SIBLING_ROOT.into()]);
    assert_eq!(compact["sibling"]["root"], SIBLING_ROOT);
    assert_eq!(compact["sibling"]["cursor"], "1");
    assert_eq!(compact["sibling"]["history"], json!(["0", SIBLING_ROOT]));

    let steps = [
        (
            &sparse,
            BTreeMap::from([
                ("owner".into(), owner(7)),
                ("position".into(), json!("3")),
                ("leafHash".into(), owner(1)),
            ]),
        ),
        (
            &overwrite,
            BTreeMap::from([
                ("owner".into(), owner(7)),
                ("position".into(), json!("3")),
                ("leaf".into(), json!(true)),
            ]),
        ),
        (
            &default_index,
            BTreeMap::from([("owner".into(), owner(7)), ("position".into(), json!("3"))]),
        ),
    ];
    for (operation, input) in steps {
        state = run(operation, input, &state).after.state;
    }
    let selected_roots = BTreeSet::from([
        "0".into(),
        SPARSE_ROOT.into(),
        OVERWRITE_ROOT.into(),
        DEFAULT_ROOT.into(),
    ]);
    let before_reset = state_bytes(&state);
    assert_eq!(
        snapshot(&setup.0, &state, 7),
        (DEFAULT_ROOT.into(), 4, selected_roots.clone())
    );
    assert_eq!(
        snapshot(&setup.0, &state, 8),
        (SIBLING_ROOT.into(), 1, sibling_roots.clone())
    );
    c_history_pages(&plan, &before_reset, 7, DEFAULT_ROOT, "4", &selected_roots);
    let sibling_pages = c_history_pages(&plan, &before_reset, 8, SIBLING_ROOT, "1", &sibling_roots);
    assert_eq!(
        c_history_page(&plan, &before_reset, 9, 0, false, INVALID_ARGUMENT),
        Json::Null
    );
    assert_eq!(
        c_history_page(&plan, &before_reset, 7, 0, true, INVALID_ARGUMENT),
        Json::Null
    );
    assert_eq!(state_bytes(&state), before_reset);

    state = run(&reset, inputs(7), &state).after.state;
    let after_reset = state_bytes(&state);
    assert_eq!(compact["reset"]["root"], "0");
    assert_eq!(compact["reset"]["cursor"], "0");
    assert_eq!(compact["reset"]["history"], json!(["0"]));
    assert_eq!(
        snapshot(&reset.0, &state, 7),
        ("0".into(), 0, BTreeSet::from(["0".into()]))
    );
    assert_eq!(after_reset, initial_bytes);
    let reset_pages = c_history_pages(
        &plan,
        &after_reset,
        7,
        "0",
        "0",
        &BTreeSet::from(["0".into()]),
    );
    assert_eq!(reset_pages[0]["nextOffset"], Json::Null);
    assert_eq!(
        c_history_pages(&plan, &after_reset, 8, SIBLING_ROOT, "1", &sibling_roots),
        sibling_pages
    );
    assert_eq!(state_bytes(&state), after_reset);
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
            refused(
                altered.check(inspect.1.as_ir()),
                "Public transcript input mismatch",
            );
        }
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
