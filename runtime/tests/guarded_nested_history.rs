#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
#[path = "common/saved_files.rs"]
mod saved_files;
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
use saved_files::{export_or_compare, swift_fixture};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};
use transient_crypto::curve::Fr;

type Fixture = (Plan, CheckedCircuit);
const SELECTED_OLDER: &str =
    "35694116202192454536022596311527311726911393046632366691736512928127990181458";
const SELECTED_CURRENT: &str =
    "43255733095889618944899004626731089536968130961663576341034568413599165973978";
const SIBLING_OLDER: &str =
    "41830261633013520496114566649937662965097454842589595769535814924226835009754";
const SIBLING_CURRENT: &str =
    "41401761279269228839014711970817765271911967275992629490414869813010685877305";

fn fixture_directory() -> PathBuf {
    PathBuf::from(
        std::env::var_os("NOCTIUM_GUARDED_NESTED_HISTORY_DIR")
            .expect("set NOCTIUM_GUARDED_NESTED_HISTORY_DIR to fresh Lean emission"),
    )
}

fn fixture_plan_bytes(name: &str) -> Vec<u8> {
    fs::read(fixture_directory().join(format!("GuardedNestedHistory.{name}.impact.json"))).unwrap()
}

fn fixture(name: &str) -> Fixture {
    let directory = fixture_directory();
    let stem = format!("GuardedNestedHistory.{name}");
    let plan = serde_json::from_slice(&fixture_plan_bytes(name)).unwrap();
    let circuit =
        load_circuit(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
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
    state: &ChargedState<Db>,
    bucket: u64,
    offset: usize,
    expected_status: i32,
) -> Json {
    let snapshot = state_bytes(state);
    let original = snapshot.clone();
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": artifacts::digest(&snapshot),
        "name": "archives",
        "keys": [
            {"type":"Bytes<32>","value":{"kind":"bytes","values":vec![7u8; 32]}},
            {"type":"Native","value":bucket.to_string()}
        ],
        "offset": offset,
        "limit": 1
    }))
    .unwrap();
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

fn assert_c_history_pages(
    plan: &[u8],
    state: &ChargedState<Db>,
    bucket: u64,
    root: &str,
    expected: &BTreeSet<String>,
) -> Vec<Json> {
    let mut members = BTreeSet::new();
    let mut pages = Vec::with_capacity(expected.len() + 1);
    for offset in 0..expected.len() {
        let page = c_history_page(plan, state, bucket, offset, OK);
        assert_eq!(page["root"], root);
        assert_eq!(page["firstFree"], "2");
        let entries = page["entries"].as_array().unwrap();
        assert_eq!(entries.len(), 1);
        members.insert(entries[0].as_str().unwrap().to_owned());
        assert_eq!(
            page["nextOffset"],
            if offset + 1 < expected.len() {
                json!(offset + 1)
            } else {
                Json::Null
            }
        );
        pages.push(page);
    }
    assert_eq!(&members, expected);
    let terminal = c_history_page(plan, state, bucket, expected.len(), OK);
    assert_eq!(terminal["root"], root);
    assert_eq!(terminal["firstFree"], "2");
    assert_eq!(terminal["entries"], json!([]));
    assert_eq!(terminal["nextOffset"], Json::Null);
    pages.push(terminal);
    pages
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
    let c_plan = fixture_plan_bytes("setup");
    assert_eq!(snapshot(&setup.0, &state, 1), selected_before);
    assert_eq!(snapshot(&setup.0, &state, 2), sibling);
    assert_c_history_pages(&c_plan, &state, 1, SELECTED_CURRENT, &selected_before.2);
    let sibling_pages = assert_c_history_pages(&c_plan, &state, 2, SIBLING_CURRENT, &sibling.2);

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
    assert_c_history_pages(&c_plan, &state, 1, SELECTED_CURRENT, &selected_before.2);
    assert_eq!(
        assert_c_history_pages(&c_plan, &state, 2, SIBLING_CURRENT, &sibling.2),
        sibling_pages
    );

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
    assert_c_history_pages(
        &c_plan,
        &state,
        1,
        SELECTED_CURRENT,
        &BTreeSet::from([SELECTED_CURRENT.into()]),
    );
    assert_eq!(
        assert_c_history_pages(&c_plan, &state, 2, SIBLING_CURRENT, &sibling.2),
        sibling_pages
    );
    inspect_root(&state, 1, SELECTED_OLDER, true, false);
    let mut current = inspect_root(&state, 1, SELECTED_CURRENT, true, true);
    current.preimage.public_transcript_outputs[0] = Fr::from(0u64);
    refused(
        current.preimage.check(inspect.1.as_ir()),
        "Public transcript input mismatch",
    );
    for root in [SIBLING_OLDER, SIBLING_CURRENT] {
        inspect_root(&state, 2, root, true, true);
    }

    let before_invalid = state_bytes(&state);
    export_or_compare(
        "NOCTIUM_SWIFT_GUARDED_HISTORY_FIXTURE",
        &swift_fixture("GuardedNestedHistory"),
        &[
            ("plan.impact.json", &c_plan),
            ("before.state", &before_inactive),
            ("after.state", &before_invalid),
        ],
    );
    assert_eq!(
        c_history_page(&c_plan, &state, 3, 0, INVALID_ARGUMENT),
        Json::Null
    );
    for (fixture, read) in [(&clear, false), (&inspect, true)] {
        let mut inputs = path(3);
        inputs.insert("enabled".into(), json!(true));
        if read {
            inputs.insert("digest".into(), json!("0"));
        }
        exact::refused(
            prepare(
                &fixture.0,
                &inputs,
                &state,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            ),
            "missing map path key",
        );
    }
    assert_eq!(state_bytes(&state), before_invalid);
}
