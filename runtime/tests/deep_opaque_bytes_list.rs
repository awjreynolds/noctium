#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
#[path = "common/saved_files.rs"]
mod saved_files;
use anyhow::{Context, Result};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Expr, Plan, artifacts, check,
    collection_ffi::noctium_ledger_collection_page,
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use refusal::refused_in;
use saved_files::{export_or_compare, swift_fixture};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::Path};

fn fixture(directory: &Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("DeepOpaqueBytesList.{entry}");
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    assert_eq!(plan.opaque_bytes_codec.as_deref(), Some("suffix-01-v1"));
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, circuit))
}

fn inputs(owner: u8, group: u8, bytes: Option<&[u8]>) -> BTreeMap<String, Json> {
    let owner_key = [owner; 32];
    let group_key = [group; 32];
    let mut inputs = BTreeMap::from([
        ("owner".into(), json!({"kind":"bytes", "values":owner_key})),
        ("group".into(), json!({"kind":"bytes", "values":group_key})),
    ]);
    if let Some(bytes) = bytes {
        inputs.insert(
            "bytes".into(),
            json!({"kind":"opaqueBytes", "values":bytes}),
        );
    }
    inputs
}

fn list_at(state: &ChargedState<Db>, owner: u8, group: u8) -> StateValue<Db> {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected native state slots");
    };
    let StateValue::Map(owners) = root.get(0).expect("payloads Map slot") else {
        panic!("expected an owner Map");
    };
    let owner_value = owners
        .get(&AlignedValue::from([owner; 32]))
        .expect("owner exists");
    let StateValue::Map(groups) = &*owner_value else {
        panic!("expected a group Map");
    };
    (*groups
        .get(&AlignedValue::from([group; 32]))
        .expect("group exists"))
    .clone()
}

fn assert_compress_list(mut list: &StateValue<Db>, items: &[Vec<u8>]) {
    for bytes in items {
        let StateValue::Array(node) = list else {
            panic!("expected a native List node");
        };
        let StateValue::Cell(head) = node.get(0).expect("List head slot") else {
            panic!("expected a standalone FAB cell for each present item");
        };
        let mut encoded = bytes.clone();
        if !encoded.is_empty() {
            encoded.push(1);
        }
        let compress = AlignedValue::new(
            FabValue(vec![ValueAtom::from(encoded.as_slice())]),
            Alignment::singleton(AlignmentAtom::Compress),
        )
        .expect("canonical opaque Compress value");
        assert_eq!(**head, compress);
        list = node.get(1).expect("List tail slot");
    }
    let StateValue::Array(empty) = list else {
        panic!("expected the empty List sentinel");
    };
    assert!(matches!(empty.get(0), Some(StateValue::Null)));
    assert!(matches!(empty.get(1), Some(StateValue::Null)));
}

struct CPageSnapshot {
    plan: Vec<u8>,
    state: Vec<u8>,
}

impl CPageSnapshot {
    fn new(plan: Vec<u8>, state: &ChargedState<Db>) -> Self {
        let contract = ContractState::<Db> {
            data: state.clone(),
            ..Default::default()
        };
        let mut bytes = Vec::new();
        tagged_serialize(&contract, &mut bytes).expect("tagged native snapshot");
        Self { plan, state: bytes }
    }

    fn page(&self, keys: Vec<Json>, offset: usize) -> std::result::Result<Json, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(&self.plan),
            "stateSha256": artifacts::digest(&self.state),
            "name": "payloads",
            "keys": keys,
            "offset": offset,
            "limit": 1,
        }))
        .expect("C page request");
        let mut token = 0;
        let status = unsafe {
            noctium_ledger_collection_page(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status != OK {
            assert_eq!(token, 0, "failed page has no result token");
            return Err(status);
        }
        assert_ne!(token, 0, "successful page has a result token");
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
        Ok(serde_json::from_slice(&output).expect("C page JSON"))
    }
}

fn page_key(value: u8) -> Json {
    json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![value;32]}})
}

#[test]
#[ignore = "requires fresh DeepOpaqueBytesList artifacts and the pinned Compact oracle"]
fn deep_opaque_bytes_list_matches_compact_and_preserves_the_sibling_group() -> Result<()> {
    let directory = env::var("NOCTIUM_DEEP_OPAQUE_BYTES_LIST_DIR")?;
    let oracle: Json = serde_json::from_slice(&fs::read(env::var(
        "NOCTIUM_DEEP_OPAQUE_BYTES_LIST_COMPACT",
    )?)?)?;
    assert!(
        oracle["compact"]
            .as_str()
            .context("Compact compiler identity")?
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let directory = Path::new(&directory);
    let (clear, clear_circuit) = fixture(directory, "clear")?;
    let (push, push_circuit) = fixture(directory, "push")?;
    let (inspect, inspect_circuit) = fixture(directory, "inspect")?;
    let (pop, pop_circuit) = fixture(directory, "pop")?;
    let page_plan = fs::read(directory.join("DeepOpaqueBytesList.inspect.impact.json"))?;

    let owner = 0x61;
    let selected = 0x62;
    let sibling = 0x63;
    let missing_owner = 0x64;
    let missing_group = 0x65;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let initial = create_state(&clear, &BTreeMap::from([("payloads".into(), json!([]))]))?;
    let run = |plan: &Plan,
               circuit: &CheckedCircuit,
               values: &BTreeMap<String, Json>,
               state: &ChargedState<Db>| {
        let execution = prepare(plan, values, state, parameters, address)
            .expect("native List operation prepares");
        check(&execution, circuit).expect("native List relation checks");
        execution
    };

    let selected_path = inputs(owner, selected, None);
    let sibling_path = inputs(owner, sibling, None);
    let selected_clear = run(&clear, &clear_circuit, &selected_path, &initial);
    for (flag, path, state) in [
        (
            "missingOwnerRejected",
            inputs(missing_owner, selected, None),
            &initial,
        ),
        (
            "missingGroupRejected",
            inputs(owner, missing_group, None),
            &selected_clear.after.state,
        ),
    ] {
        assert_eq!(oracle[flag], true);
        exact::refused(
            prepare(&inspect, &path, state, parameters, address),
            "missing map path key",
        );
    }

    let sibling_clear = run(
        &clear,
        &clear_circuit,
        &sibling_path,
        &selected_clear.after.state,
    );
    let seeded = run(
        &push,
        &push_circuit,
        &inputs(owner, sibling, Some(&[0x80, 0, 0xfe])),
        &sibling_clear.after.state,
    );
    let empty = run(
        &push,
        &push_circuit,
        &inputs(owner, selected, Some(&[])),
        &seeded.after.state,
    );
    let binary = run(
        &push,
        &push_circuit,
        &inputs(owner, selected, Some(&[0, 0xff])),
        &empty.after.state,
    );
    let first_pop = run(&pop, &pop_circuit, &selected_path, &binary.after.state);
    let final_pop = run(&pop, &pop_circuit, &selected_path, &first_pop.after.state);

    let saved = |state| CPageSnapshot::new(page_plan.clone(), state).state;
    export_or_compare(
        "NOCTIUM_SWIFT_DEEP_OPAQUE_BYTES_LIST_FIXTURE",
        &swift_fixture("DeepOpaqueBytesList"),
        &[
            ("plan.impact.json", &page_plan),
            ("afterBinaryPush.state", &saved(&binary.after.state)),
            ("afterFinalPop.state", &saved(&final_pop.after.state)),
        ],
    );

    let sibling_list = list_at(&seeded.after.state, owner, sibling);
    for (stage, state) in [
        ("afterClear", &seeded.after.state),
        ("afterEmptyPush", &empty.after.state),
        ("afterBinaryPush", &binary.after.state),
        ("afterFirstPop", &first_pop.after.state),
        ("afterFinalPop", &final_pop.after.state),
    ] {
        assert_eq!(list_at(state, owner, sibling), sibling_list, "{stage}");
        for (group, label, path) in [
            (selected, "selected", &selected_path),
            (sibling, "sibling", &sibling_path),
        ] {
            let expected = &oracle[stage][label];
            let items: Vec<Vec<u8>> = serde_json::from_value(expected["items"].clone())?;
            assert_compress_list(&list_at(state, owner, group), &items);

            let snapshot = CPageSnapshot::new(page_plan.clone(), state);
            let before = snapshot.state.clone();
            let keys = vec![page_key(owner), page_key(group)];
            for (offset, bytes) in items.iter().enumerate() {
                assert_eq!(
                    snapshot.page(keys.clone(), offset),
                    Ok(json!({
                        "abiVersion": 1,
                        "kind": "list",
                        "entries": [{"kind":"opaqueBytes","values":bytes}],
                        "nextOffset": (offset + 1 < items.len()).then_some(offset + 1),
                    })),
                    "{stage}.{label} page {offset}"
                );
            }
            assert_eq!(
                snapshot.page(keys, items.len()),
                Ok(json!({"abiVersion":1,"kind":"list","entries":[],"nextOffset":null})),
                "{stage}.{label} exhausted page"
            );
            assert_eq!(snapshot.state, before, "{stage}.{label} snapshot bytes");

            let head = run(&inspect, &inspect_circuit, path, state);
            assert_eq!(
                head.after.state.get_ref(),
                state.get_ref(),
                "{stage}.{label}"
            );
            assert_eq!(
                head.returns_json()["bytesHead"],
                json!({
                    "kind":"struct",
                    "id":"DeepOpaqueBytesList.MaybeOpaqueBytes",
                    "fields":[
                        {"name":"is_some", "value":{"kind":"bool", "value":expected["is_some"]}},
                        {"name":"value", "value":{"kind":"opaqueBytes", "values":expected["value"]}},
                    ],
                }),
                "{stage}.{label}",
            );
        }
    }

    let snapshot = CPageSnapshot::new(page_plan, &binary.after.state);
    for keys in [
        vec![page_key(missing_owner), page_key(selected)],
        vec![page_key(owner), page_key(missing_group)],
        vec![
            page_key(owner),
            json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![selected;31]}}),
        ],
    ] {
        assert_eq!(snapshot.page(keys, 0), Err(INVALID_ARGUMENT));
    }

    let trailing = run(
        &push,
        &push_circuit,
        &inputs(owner, selected, Some(&[65, 0])),
        &binary.after.state,
    );
    assert_compress_list(
        &list_at(&trailing.after.state, owner, selected),
        &[vec![65, 0], vec![0, 0xff], vec![]],
    );
    assert_eq!(list_at(&trailing.after.state, owner, sibling), sibling_list);
    let trailing_snapshot = CPageSnapshot::new(
        fs::read(directory.join("DeepOpaqueBytesList.inspect.impact.json"))?,
        &trailing.after.state,
    );
    let trailing_before = trailing_snapshot.state.clone();
    assert_eq!(
        trailing_snapshot.page(vec![page_key(owner), page_key(selected)], 0),
        Ok(json!({
            "abiVersion": 1,
            "kind": "list",
            "entries": [{"kind":"opaqueBytes", "values":[65,0]}],
            "nextOffset": 1,
        }))
    );
    assert_eq!(trailing_snapshot.state, trailing_before);

    let mut changed_inspect = inspect.clone();
    changed_inspect
        .returns
        .iter_mut()
        .find(|output| output.name == "bytesHead_value")
        .context("typed head payload is a bound return")?
        .expression = Expr::OpaqueEmpty {
        ty: "OpaqueBytes".into(),
    };
    let changed = prepare(
        &changed_inspect,
        &selected_path,
        &binary.after.state,
        parameters,
        address,
    )?;
    assert_eq!(
        changed.returns_json()["bytesHead"]["fields"][1]["value"]["values"],
        json!([])
    );
    refused_in(
        "a substituted head payload must reject",
        changed.preimage.check(inspect_circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
