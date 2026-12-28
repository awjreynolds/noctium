#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Expr, Plan, artifacts as artifact_tools, check,
    collection_ffi::noctium_ledger_list_head,
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, ContractState, StateValue},
};
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{
    collections::BTreeMap,
    fs::File,
    path::{Path, PathBuf},
};
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

fn fixture(directory: &Path, contract: &str, entry: &str) -> (Plan, CheckedCircuit) {
    let stem = format!("{contract}.{entry}");
    let plan = serde_json::from_slice(
        &std::fs::read(directory.join(format!("{stem}.impact.json"))).unwrap(),
    )
    .unwrap();
    let circuit =
        load_circuit(File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, circuit)
}

fn inputs(text: &str, bytes: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("text".into(), json!({"kind":"opaqueString", "value":text})),
        (
            "bytes".into(),
            json!({"kind":"opaqueBytes", "values":bytes}),
        ),
    ])
}

fn compressed_text(bytes: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(bytes)]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .expect("canonical opaque Compress value")
}

fn compressed_bytes(bytes: &[u8]) -> AlignedValue {
    let mut atom = bytes.to_vec();
    if !atom.is_empty() {
        atom.push(1);
    }
    compressed_text(&atom)
}

struct ListSnapshot {
    plan: Vec<u8>,
    state: Vec<u8>,
}

impl ListSnapshot {
    fn new(plan: Vec<u8>, state: ChargedState<Db>) -> Self {
        let contract = ContractState::<Db> {
            data: state,
            ..Default::default()
        };
        let mut snapshot = Vec::new();
        tagged_serialize(&contract, &mut snapshot).expect("tagged List snapshot");
        Self {
            plan,
            state: snapshot,
        }
    }

    fn head_with_digest(&self, key: Json, state_sha256: &str) -> Result<Json, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifact_tools::digest(&self.plan),
            "stateSha256": state_sha256,
            "name": "byteArrays",
            "keys": [key],
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_list_head(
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
            assert_eq!(token, 0, "rejected List lookup produced a result token");
            return Err(status);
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
        Ok(serde_json::from_slice(&output).unwrap())
    }

    fn head(&self, key: Json) -> Result<Json, i32> {
        self.head_with_digest(key, &artifact_tools::digest(&self.state))
    }
}

fn parent_key(byte: u8, width: usize) -> Json {
    json!({"type": format!("Bytes<{width}>"),
        "value": {"kind":"bytes", "values": vec![byte; width]}})
}

fn assert_heads(execution: &Execution, present: [bool; 2], text: &str, bytes: &[u8]) {
    let returns = execution.returns_json();
    assert_eq!(
        returns["stringHead"],
        json!({
            "kind": "struct",
            "id": "OpaqueLists.MaybeOpaqueString",
            "fields": [
                {"name": "is_some", "value": {"kind": "bool", "value": present[0]}},
                {"name": "value", "value": {"kind": "opaqueString", "value": text}},
            ]
        })
    );
    assert_eq!(
        returns["bytesHead"],
        json!({
            "kind": "struct",
            "id": "OpaqueLists.MaybeOpaqueBytes",
            "fields": [
                {"name": "is_some", "value": {"kind": "bool", "value": present[1]}},
                {"name": "value", "value": {"kind": "opaqueBytes", "values": bytes}},
            ]
        })
    );
}

fn assert_stored(state: &ChargedState<Db>, plan: &Plan, name: &str, expected: &[u8]) {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected native state slots");
    };
    let slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == name)
        .expect("List state declaration");
    let StateValue::Array(node) = root.get(slot).expect("List state") else {
        panic!("expected native List node");
    };
    let StateValue::Cell(head) = node.get(0).expect("List head") else {
        panic!("expected List head cell");
    };
    let expected = if name == "byteArrays" {
        compressed_bytes(expected)
    } else {
        compressed_text(expected)
    };
    assert_eq!(**head, expected);
}

#[test]
#[ignore = "requires fresh Lean artifacts and pinned Compact output"]
fn opaque_lists_match_typed_heads_and_lifo_state() {
    let artifacts = PathBuf::from(
        std::env::var_os("NOCTIUM_OPAQUE_LISTS_DIR")
            .expect("set fresh OpaqueLists outputs in NOCTIUM_OPAQUE_LISTS_DIR"),
    );
    let oracle_path = std::env::var_os("NOCTIUM_OPAQUE_LISTS_COMPACT")
        .expect("set pinned Compact output in NOCTIUM_OPAQUE_LISTS_COMPACT");
    let oracle: Json = serde_json::from_slice(&std::fs::read(oracle_path).unwrap()).unwrap();
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["initial"], json!([false, false]));
    assert_eq!(
        oracle["afterTwoPushes"],
        json!({
            "texts": [hex::encode("é\0λ".as_bytes()), hex::encode("first\0middle".as_bytes())],
            "blobs": [hex::encode([0, 42, 0, 99]), hex::encode([0, 23, 0, 17])],
        })
    );
    assert_eq!(
        oracle["afterFirstPop"],
        json!({
            "texts": [hex::encode("first\0middle".as_bytes())],
            "blobs": [hex::encode([0, 23, 0, 17])],
        })
    );
    assert_eq!(
        oracle["afterSecondPop"],
        json!({
            "heads": [false, false], "lists": {"texts": [], "blobs": []}
        })
    );
    assert_eq!(oracle["afterEmptyPop"], json!(["array", "array"]));

    let (push, push_circuit) = fixture(&artifacts, "OpaqueLists", "push");
    let (inspect, inspect_circuit) = fixture(&artifacts, "OpaqueLists", "inspect");
    let (pop, pop_circuit) = fixture(&artifacts, "OpaqueLists", "pop");
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let state = create_state(
        &push,
        &BTreeMap::from([
            ("strings".into(), json!([])),
            ("byteArrays".into(), json!([])),
        ]),
    )
    .expect("root opaque List states create");
    let read = |state| {
        let execution = prepare(&inspect, &BTreeMap::new(), state, parameters, address)
            .expect("opaque List heads prepare");
        check(&execution, &inspect_circuit).expect("opaque List head relation checks");
        execution
    };
    let drop_head = |state| {
        let execution = prepare(&pop, &BTreeMap::new(), state, parameters, address)
            .expect("opaque List pop prepares");
        check(&execution, &pop_circuit).expect("opaque List pop relation checks");
        execution
    };

    assert_heads(&read(&state), [false, false], "", &[]);

    let first_text = "first\0middle";
    let first_bytes = [0, 23, 0, 17];
    let first = prepare(
        &push,
        &inputs(first_text, &first_bytes),
        &state,
        parameters,
        address,
    )
    .expect("first opaque List push prepares");
    check(&first, &push_circuit).expect("first opaque List push relation checks");
    let text = "é\0λ";
    let bytes = [0, 42, 0, 99];
    let mut second = prepare(
        &push,
        &inputs(text, &bytes),
        &first.after.state,
        parameters,
        address,
    )
    .expect("second opaque List push prepares");
    check(&second, &push_circuit).expect("second opaque List push relation checks");

    let mut expected_inputs = Vec::new();
    compressed_text(text.as_bytes()).value_only_field_repr(&mut expected_inputs);
    compressed_bytes(&bytes).value_only_field_repr(&mut expected_inputs);
    assert_eq!(expected_inputs.len(), 2);
    for value in expected_inputs {
        let index = second
            .preimage
            .public_transcript_inputs
            .iter()
            .position(|field| *field == value)
            .expect("opaque List value is bound through Compress");
        second.preimage.public_transcript_inputs[index] = value + Fr::from(1u64);
        refused(
            second.preimage.check(push_circuit.as_ir()),
            "Public transcript input mismatch",
        );
        second.preimage.public_transcript_inputs[index] = value;
    }

    let populated = &second.after.state;
    assert_stored(populated, &push, "strings", text.as_bytes());
    assert_stored(populated, &push, "byteArrays", &bytes);
    assert_heads(&read(populated), [true, true], text, &bytes);

    let mut altered = inspect.clone();
    altered
        .returns
        .iter_mut()
        .find(|output| output.name == "stringHead_value")
        .unwrap()
        .expression = Expr::OpaqueEmpty {
        ty: "OpaqueString".into(),
    };
    let changed = prepare(&altered, &BTreeMap::new(), populated, parameters, address)
        .expect("altered host output prepares");
    refused(
        changed.preimage.check(inspect_circuit.as_ir()),
        "Communications commitment mismatch",
    );

    let first_pop = drop_head(populated);
    assert_heads(
        &read(&first_pop.after.state),
        [true, true],
        first_text,
        &first_bytes,
    );
    let second_pop = drop_head(&first_pop.after.state);
    assert_heads(&read(&second_pop.after.state), [false, false], "", &[]);

    let empty_pop = drop_head(&second_pop.after.state);
    let result = QueryContext::new(second_pop.after.state.clone(), address)
        .query(
            &empty_pop.program,
            None,
            &parameters.cost_model.runtime_cost_model,
        )
        .unwrap();
    assert_eq!(result.context.state, second_pop.after.state);
    assert_eq!(empty_pop.after.state, second_pop.after.state);
    assert_heads(&read(&result.context.state), [false, false], "", &[]);

    exact::refused(
        prepare(&push, &inputs("bad\0", &bytes), &state, parameters, address),
        "invalid input 'text': opaque string has trailing zero bytes",
    );
    let trailing = prepare(
        &push,
        &inputs(text, &[0x41, 0]),
        &state,
        parameters,
        address,
    )
    .expect("logical trailing zero pushes");
    check(&trailing, &push_circuit).expect("trailing-zero List relation checks");
    assert_heads(&read(&trailing.after.state), [true, true], text, &[0x41, 0]);
}

#[test]
#[ignore = "requires fresh NestedOpaqueBytesList artifacts and pinned Compact output"]
fn nested_opaque_bytes_list_distinguishes_absence_from_present_empty() {
    let artifacts = PathBuf::from(
        std::env::var_os("NOCTIUM_NESTED_OPAQUE_BYTES_LIST_DIR").expect(
            "set fresh NestedOpaqueBytesList artifacts in NOCTIUM_NESTED_OPAQUE_BYTES_LIST_DIR",
        ),
    );
    let oracle_path = std::env::var_os("NOCTIUM_NESTED_OPAQUE_BYTES_LIST_COMPACT")
        .expect("set pinned Compact output in NOCTIUM_NESTED_OPAQUE_BYTES_LIST_COMPACT");
    let oracle: Json = serde_json::from_slice(&std::fs::read(oracle_path).unwrap()).unwrap();
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    for (name, byte) in [("owner", 0x11), ("sibling", 0x22), ("missingOwner", 0x33)] {
        assert_eq!(oracle[name], hex::encode([byte; 32]));
    }
    assert_eq!(oracle["siblingValue"], json!([0x80, 0, 0xfe]));
    assert_eq!(oracle["missingOwnerRejected"], true);

    let (clear, clear_circuit) = fixture(&artifacts, "NestedOpaqueBytesList", "clear");
    let (push, push_circuit) = fixture(&artifacts, "NestedOpaqueBytesList", "push");
    let (inspect, inspect_circuit) = fixture(&artifacts, "NestedOpaqueBytesList", "inspect");
    let inspect_plan_bytes =
        std::fs::read(artifacts.join("NestedOpaqueBytesList.inspect.impact.json"))
            .expect("fresh source-emitted inspect plan");
    let (pop, pop_circuit) = fixture(&artifacts, "NestedOpaqueBytesList", "pop");
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let initial = create_state(&clear, &BTreeMap::from([("byteArrays".into(), json!([]))]))
        .expect("nested opaque byte List state creates");
    let at_owner = |owner: u8, bytes: Option<&[u8]>| {
        let key = [owner; 32];
        let mut values = BTreeMap::from([("owner".into(), json!({"kind":"bytes", "values":key}))]);
        if let Some(bytes) = bytes {
            values.insert(
                "bytes".into(),
                json!({"kind":"opaqueBytes", "values": bytes}),
            );
        }
        values
    };
    let run = |plan, circuit, state, owner, bytes| {
        let execution = prepare(plan, &at_owner(owner, bytes), state, parameters, address)
            .expect("native List operation prepares");
        check(&execution, circuit).expect("native List relation checks");
        execution
    };
    exact::refused(
        prepare(
            &inspect,
            &at_owner(0x33, None),
            &initial,
            parameters,
            address,
        ),
        "missing map path key",
    );

    let owner_clear = run(&clear, &clear_circuit, &initial, 0x11, None);
    let sibling_clear = run(&clear, &clear_circuit, &owner_clear.after.state, 0x22, None);
    let seeded = run(
        &push,
        &push_circuit,
        &sibling_clear.after.state,
        0x22,
        Some(&[0x80, 0, 0xfe]),
    );
    let empty = run(&push, &push_circuit, &seeded.after.state, 0x11, Some(&[]));
    let binary = run(
        &push,
        &push_circuit,
        &empty.after.state,
        0x11,
        Some(&[0, 0xff]),
    );
    let first_pop = run(&pop, &pop_circuit, &binary.after.state, 0x11, None);
    let final_pop = run(&pop, &pop_circuit, &first_pop.after.state, 0x11, None);

    let list_for = |state: &ChargedState<Db>, owner: u8| {
        let StateValue::Array(root) = state.get_ref() else {
            panic!("expected native state slots");
        };
        let StateValue::Map(buckets) = root.get(0).expect("byteArrays Map slot") else {
            panic!("expected native owner Map");
        };
        let key = AlignedValue::from([owner; 32]);
        (*buckets.get(&key).expect("owner List exists")).clone()
    };
    let sibling_state = list_for(&seeded.after.state, 0x22);
    let sibling_bytes = [0x80, 0, 0xfe];
    for (stage, state) in [
        ("afterClear", &seeded.after.state),
        ("afterEmptyPush", &empty.after.state),
        ("afterBinaryPush", &binary.after.state),
        ("afterFirstPop", &first_pop.after.state),
        ("afterFinalPop", &final_pop.after.state),
    ] {
        assert_eq!(list_for(state, 0x22), sibling_state);
        let snapshot = ListSnapshot::new(inspect_plan_bytes.clone(), state.clone());
        let owner_head: (bool, &[u8]) = match stage {
            "afterClear" | "afterFinalPop" => (false, &[]),
            "afterEmptyPush" | "afterFirstPop" => (true, &[]),
            "afterBinaryPush" => (true, &[0, 0xff]),
            _ => unreachable!(),
        };
        for (name, owner, (present, bytes)) in [
            ("owner", 0x11, owner_head),
            ("sibling", 0x22, (true, sibling_bytes.as_slice())),
        ] {
            assert_eq!(
                oracle[stage][name],
                json!({"is_some":present,"value":bytes})
            );
            let head = run(&inspect, &inspect_circuit, state, owner, None);
            assert_eq!(head.after.state.get_ref(), state.get_ref());
            assert_eq!(
                head.returns_json()["bytesHead"],
                json!({
                    "kind": "struct",
                    "id": "NestedOpaqueBytesList.MaybeOpaqueBytes",
                    "fields": [
                        {"name": "is_some", "value": {"kind": "bool", "value": present}},
                        {"name": "value", "value": {"kind": "opaqueBytes", "values": bytes}},
                    ]
                })
            );
            let expected_c = json!({
                "abiVersion": 1, "kind": "listHead", "found": present,
                "value": if present {json!({"kind":"opaqueBytes", "values": bytes})}
                    else {Json::Null},
            });
            assert_eq!(
                snapshot.head(parent_key(owner, 32)),
                Ok(expected_c),
                "C List head differs from native execution at {stage} for {name}"
            );
            let StateValue::Array(ref list) = list_for(state, owner) else {
                panic!("expected a native List node");
            };
            match (present, list.get(0)) {
                (false, Some(StateValue::Null)) => assert!(bytes.is_empty()),
                (true, Some(StateValue::Cell(cell))) => assert_eq!(**cell, compressed_bytes(bytes)),
                _ => panic!("expected a native List head matching the expected Maybe tag"),
            }
        }
    }
    let snapshot = ListSnapshot::new(inspect_plan_bytes, seeded.after.state.clone());
    assert_eq!(snapshot.head(parent_key(0x33, 32)), Err(INVALID_ARGUMENT));
    assert_eq!(snapshot.head(parent_key(0x11, 31)), Err(INVALID_ARGUMENT));
    let wrong_digest = "0".repeat(64);
    assert_ne!(wrong_digest, artifact_tools::digest(&snapshot.state));
    assert_eq!(
        snapshot.head_with_digest(parent_key(0x11, 32), &wrong_digest),
        Err(INVALID_ARGUMENT)
    );
}
