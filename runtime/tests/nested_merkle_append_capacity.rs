#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, check, create_state, field_decimal, field_value,
    load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{curve::Fr, fab::AlignedValueExt, merkle_tree::leaf_hash};

type Fixture = (Plan, CheckedCircuit);
type TreePath = (u8, u64);

fn fixture(entry: &str) -> Fixture {
    let artifacts =
        PathBuf::from(std::env::var_os("NOCTIUM_NESTED_MERKLE_APPEND_CAPACITY_DIR").unwrap());
    let stem = format!("NestedMerkleAppendCapacity.{entry}");
    (
        serde_json::from_slice(&fs::read(artifacts.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap(),
        load_circuit(fs::File::open(artifacts.join(format!("{stem}.zkir"))).unwrap()).unwrap(),
    )
}

fn path_args((owner, bucket): TreePath) -> BTreeMap<String, Value> {
    BTreeMap::from([
        (
            "owner".into(),
            json!({"kind": "bytes", "values": vec![owner; 32]}),
        ),
        ("bucket".into(), json!(bucket.to_string())),
    ])
}

fn field_args(path: TreePath, leaf: u64) -> BTreeMap<String, Value> {
    let mut args = path_args(path);
    args.insert("leaf".into(), json!(leaf.to_string()));
    args
}

fn hash_args(path: TreePath, leaf: u64) -> BTreeMap<String, Value> {
    let mut args = path_args(path);
    let digest = leaf_hash(&Fr::from(leaf));
    args.insert(
        "leafHash".into(),
        json!({"kind": "bytes", "values": digest.0}),
    );
    args
}

fn evaluate(
    plan: &Plan,
    args: BTreeMap<String, Value>,
    state: &ChargedState<Db>,
) -> anyhow::Result<Execution> {
    prepare(
        plan,
        &args,
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

fn run(
    (plan, relation): &Fixture,
    args: BTreeMap<String, Value>,
    state: &ChargedState<Db>,
) -> Execution {
    let execution =
        evaluate(plan, args, state).unwrap_or_else(|error| panic!("{}: {error}", plan.entrypoint));
    check(&execution, relation).unwrap_or_else(|error| panic!("{}: {error}", plan.entrypoint));
    execution
}

fn stored_tree(state: &ChargedState<Db>, (owner, bucket): TreePath) -> StateValue<Db> {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected contract state array");
    };
    let StateValue::Map(owners) = slots.get(0).unwrap() else {
        panic!("expected outer map");
    };
    let parent = owners.get(&AlignedValue::from([owner; 32])).unwrap();
    let StateValue::Map(buckets) = &*parent else {
        panic!("expected inner map");
    };
    (*buckets.get(&field_value(Fr::from(bucket))).unwrap()).clone()
}

fn observe(
    full_status: &Fixture,
    state: &ChargedState<Db>,
    path: TreePath,
    cursor: usize,
    root: &str,
) -> Execution {
    let StateValue::Array(ref tree) = stored_tree(state, path) else {
        panic!("expected tree array");
    };
    let StateValue::BoundedMerkleTree(digest) = tree.get(0).unwrap() else {
        panic!("expected bounded tree");
    };
    let StateValue::Cell(count) = tree.get(1).unwrap() else {
        panic!("expected cursor");
    };
    let mut fields = Vec::new();
    count.value_only_field_repr(&mut fields);
    assert_eq!(fields.len(), 1);
    assert_eq!(field_decimal(fields[0]), cursor.to_string());
    assert_eq!(field_decimal(digest.root().unwrap().0), root);

    let call = run(full_status, path_args(path), state);
    assert_eq!(call.returns_json()["atCapacity"], cursor == 4);
    assert_eq!(&call.after.state, state);
    call
}

#[test]
#[ignore = "requires fresh Lean output in NOCTIUM_NESTED_MERKLE_APPEND_CAPACITY_DIR"]
fn nested_ordinary_merkle_appends_match_compact_through_capacity() {
    let setup = fixture("setup");
    let append_field = fixture("appendField");
    let append_hash = fixture("appendHash");
    let full_status = fixture("fullStatus");
    let initial = create_state(&setup.0, &BTreeMap::from([("trees".into(), json!([]))])).unwrap();
    let selected = (7, 1);
    let neighbor = (7, 2);
    let mut state = run(&setup, path_args(selected), &initial).after.state;
    state = run(&setup, path_args(neighbor), &state).after.state;
    state = run(&append_field, field_args(neighbor, 42), &state)
        .after
        .state;

    // Roots observed with the pinned Compact compiler and runtime.
    let neighbor_root =
        "10331939366271545237452004071260690939627982635227036793954054120018566678965";
    observe(&full_status, &state, neighbor, 1, neighbor_root);
    let neighbor_before = stored_tree(&state, neighbor);
    observe(&full_status, &state, selected, 0, "0");

    for missing in [(8, 1), (7, 3)] {
        exact::refused(
            evaluate(&append_field.0, field_args(missing, 1), &state),
            "missing map path key",
        );
        exact::refused(
            evaluate(&append_hash.0, hash_args(missing, 1), &state),
            "missing map path key",
        );
        exact::refused(
            evaluate(&full_status.0, path_args(missing), &state),
            "missing map path key",
        );
    }

    let typed = run(&append_field, field_args(selected, 1), &state)
        .after
        .state;
    let prehashed = run(&append_hash, hash_args(selected, 1), &state)
        .after
        .state;
    assert_eq!(typed, prehashed);
    state = typed;
    observe(
        &full_status,
        &state,
        selected,
        1,
        "35694116202192454536022596311527311726911393046632366691736512928127990181458",
    );

    let expected = [
        (
            256,
            "3108064602250087932849685537609505610917619604654870607400867470586739912422",
        ),
        (
            257,
            "15364540750842816357742733744505688053773037722965458235157269631160907165876",
        ),
        (
            65535,
            "13401371669803044480728744634507066985249665949658605691403592140862780746490",
        ),
    ];
    for (index, (leaf, root)) in expected.into_iter().enumerate() {
        state = run(&append_hash, hash_args(selected, leaf), &state)
            .after
            .state;
        let mut call = observe(&full_status, &state, selected, index + 2, root);
        assert_eq!(stored_tree(&state, neighbor), neighbor_before);
        if index + 2 == 4 {
            assert_eq!(call.preimage.public_transcript_outputs, [Fr::from(1u64)]);
            call.preimage.public_transcript_outputs[0] = Fr::from(0u64);
            refused(
                call.preimage.check(full_status.1.as_ir()),
                "Public transcript input mismatch",
            );
        }
    }
    for (plan, args) in [
        (&append_field.0, field_args(selected, 65536)),
        (&append_hash.0, hash_args(selected, 65536)),
    ] {
        let Err(error) = evaluate(plan, args, &state) else {
            panic!("{} accepted an append at capacity", plan.entrypoint);
        };
        assert!(error.to_string().contains("MerkleTree is full"), "{error}");
    }
    observe(&full_status, &state, neighbor, 1, neighbor_root);
}
