#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, artifacts, check,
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
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

type Fixture = (Plan, CheckedCircuit);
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

fn state_bytes(state: &ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn state_digest(state: &ChargedState<Db>) -> String {
    hex::encode(Sha256::digest(state_bytes(state)))
}

fn collection_page(plan: &[u8], state: &[u8], request: &Json, status: i32) -> Option<Json> {
    let request = serde_json::to_vec(request).unwrap();
    let mut token = 99;
    assert_eq!(
        unsafe {
            noctium_ledger_collection_page(
                request.as_ptr(),
                request.len(),
                plan.as_ptr(),
                plan.len(),
                state.as_ptr(),
                state.len(),
                &mut token,
            )
        },
        status
    );
    if status != OK {
        assert_eq!(token, 0, "rejected collection page must not return a token");
        return None;
    }
    let mut length = 0;
    assert_eq!(
        unsafe { noctium_native_result_length(token, &mut length) },
        OK
    );
    let mut bytes = vec![0; length];
    let mut written = 0;
    assert_eq!(
        unsafe { noctium_native_result_copy(token, bytes.as_mut_ptr(), length, &mut written) },
        OK
    );
    assert_eq!(written, length);
    assert_eq!(noctium_native_result_free(token), OK);
    Some(serde_json::from_slice(&bytes).unwrap())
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
        "c08e1c8b178e805f825e22f600d3b95ca4fc1f2db572ac41c73db3c208b4a627"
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
    refused(
        current.preimage.check(root.1.as_ir()),
        "Public transcript input mismatch",
    );
    let stale = check_root("0");
    assert_eq!(stale.returns_json()["isValid"], false);
    assert_eq!(stale.after.state, state);

    let full_digest = state_digest(&state);
    assert_eq!(
        full_digest,
        "0d9f4b027bf9614689ba3f8e50028bbb2de4a371b54ec06533210857c66e2a54"
    );
    for before in [&initial, &state] {
        refused(
            prepare(
                &write.0,
                &args(CAPACITY),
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

#[test]
#[ignore = "requires fresh depth-32 Lean artifacts"]
fn terminal_cursor_survives_typed_collection_snapshot_page() {
    let write = fixture("writeHashIndex");
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_MERKLE_CAPACITY_32_ARTIFACTS")
            .expect("set NOCTIUM_MERKLE_CAPACITY_32_ARTIFACTS to fresh Lean output"),
    );
    let plan_bytes =
        fs::read(directory.join("NativeMerkleCapacity32.writeHashIndex.impact.json")).unwrap();
    let initial = create_state(&write.0, &BTreeMap::from([("claims".into(), json!([]))])).unwrap();
    assert_eq!(snapshot(&write.0, &initial), ("0".into(), 0));
    assert_eq!(
        state_digest(&initial),
        "c08e1c8b178e805f825e22f600d3b95ca4fc1f2db572ac41c73db3c208b4a627"
    );
    let written = run(
        &write,
        BTreeMap::from([
            ("position".into(), json!((CAPACITY - 1).to_string())),
            (
                "leafHash".into(),
                json!({"kind":"bytes","values":vec![7u8;32]}),
            ),
        ]),
        &initial,
    );
    let full = written.after.state;
    assert_eq!(snapshot(&write.0, &full), (COMPACT_ROOT.into(), CAPACITY));
    assert_eq!(
        state_digest(&full),
        "0d9f4b027bf9614689ba3f8e50028bbb2de4a371b54ec06533210857c66e2a54"
    );

    for (state, root, first_free) in [(&initial, "0", "0"), (&full, COMPACT_ROOT, "4294967296")] {
        let state_bytes = state_bytes(state);
        let request = |offset| {
            json!({
                "abiVersion":1,
                "planSha256":artifacts::digest(&plan_bytes),
                "stateSha256":artifacts::digest(&state_bytes),
                "name":"claims", "keys":[], "offset":offset, "limit":1,
            })
        };
        let expected = json!({
            "abiVersion":1, "kind":"merkleTree", "root":root,
            "firstFree":first_free, "entries":[], "nextOffset":null,
        });
        assert_eq!(
            collection_page(&plan_bytes, &state_bytes, &request(0), OK),
            Some(expected.clone())
        );
        assert_eq!(
            collection_page(&plan_bytes, &state_bytes, &request(1), OK),
            Some(expected)
        );

        let mut wrong_plan = request(0);
        wrong_plan["planSha256"] = json!("00".repeat(32));
        assert_eq!(
            collection_page(&plan_bytes, &state_bytes, &wrong_plan, INVALID_ARGUMENT),
            None
        );
        let mut wrong_state = request(0);
        wrong_state["stateSha256"] = json!("00".repeat(32));
        assert_eq!(
            collection_page(&plan_bytes, &state_bytes, &wrong_state, INVALID_ARGUMENT),
            None
        );
        let mut unexpected_parent = request(0);
        unexpected_parent["keys"] = json!([{"type":"Native","value":"0"}]);
        assert_eq!(
            collection_page(
                &plan_bytes,
                &state_bytes,
                &unexpected_parent,
                INVALID_ARGUMENT
            ),
            None
        );
    }
}
