#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, artifacts, check,
    collection_ffi::noctium_ledger_map_lookup,
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::fab::AlignedValueExt;

const COMPACT_VERSION: &str = "0.38.0 (d542da7d7 2026-12-18)";

fn artifacts() -> Result<PathBuf> {
    Ok(PathBuf::from(
        env::var_os("NOCTIUM_NESTED_OPAQUE_MAP_DIR").ok_or_else(|| {
            anyhow::anyhow!("set fresh NestedOpaqueMap artifacts in NOCTIUM_NESTED_OPAQUE_MAP_DIR")
        })?,
    ))
}

fn compact_reference() -> Result<Json> {
    let path = env::var_os("NOCTIUM_NESTED_OPAQUE_MAP_COMPACT_JSON").ok_or_else(|| {
        anyhow::anyhow!("set pinned Compact output in NOCTIUM_NESTED_OPAQUE_MAP_COMPACT_JSON")
    })?;
    Ok(serde_json::from_slice(&fs::read(path)?)?)
}

fn fixture(directory: &std::path::Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("NestedOpaqueMap.{entry}");
    let plan = serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::read(directory.join(format!("{stem}.zkir")))?.as_slice())?;
    Ok((plan, circuit))
}

fn bytes_json(value: &[u8]) -> Json {
    json!({"kind": "bytes", "values": value})
}

fn opaque_bytes_json(value: &[u8]) -> Json {
    json!({"kind": "opaqueBytes", "values": value})
}

fn opaque_string_json(value: &str) -> Json {
    json!({"kind": "opaqueString", "value": value})
}

struct CMapSnapshot {
    plan: Vec<u8>,
    state: Vec<u8>,
}

impl CMapSnapshot {
    fn new(plan: Vec<u8>, state: &ChargedState<Db>) -> Result<Self> {
        let contract = ContractState::<Db> {
            data: state.clone(),
            ..Default::default()
        };
        let mut tagged = Vec::new();
        tagged_serialize(&contract, &mut tagged)?;
        Ok(Self {
            plan,
            state: tagged,
        })
    }

    fn lookup(&self, parents: Vec<Json>, key: Json) -> std::result::Result<Json, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(&self.plan),
            "stateSha256": artifacts::digest(&self.state),
            "name": "deepStringBuckets",
            "keys": parents,
            "key": key,
        }))
        .expect("C Map lookup request");
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_map_lookup(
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
            assert_eq!(
                token, 0,
                "invalid C Map lookup did not reset the result slot"
            );
            return Err(status);
        }
        assert_ne!(token, 0, "successful C Map lookup needs a token");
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
        Ok(serde_json::from_slice(&output).expect("C Map lookup JSON"))
    }
}

fn c_parent(byte: u8, length: usize) -> Json {
    json!({"type":"Bytes<32>","value":bytes_json(&vec![byte; length])})
}

fn c_lookup(
    snapshot: &CMapSnapshot,
    owner: u8,
    group: u8,
    key: u8,
) -> std::result::Result<Json, i32> {
    snapshot.lookup(
        vec![c_parent(owner, 32), c_parent(group, 32)],
        bytes_json(&[key; 32]),
    )
}

fn owner(byte: u8) -> [u8; 32] {
    [byte; 32]
}

fn key(byte: u8) -> [u8; 32] {
    [byte; 32]
}

fn aligned_bytes32(value: &[u8; 32]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(value.as_slice())]),
        Alignment::singleton(AlignmentAtom::Bytes { length: 32 }),
    )
    .expect("canonical Bytes32 Map key")
}

fn compressed_text(value: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(value)]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .expect("canonical opaque Compress value")
}

fn compressed_bytes(value: &[u8]) -> AlignedValue {
    let mut atom = value.to_vec();
    if !atom.is_empty() {
        atom.push(1);
    }
    compressed_text(&atom)
}

fn store_bytes_inputs(owner_byte: u8, key_byte: u8, payload: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), bytes_json(&owner(owner_byte))),
        ("key".into(), bytes_json(&key(key_byte))),
        ("payload".into(), opaque_bytes_json(payload)),
    ])
}

fn store_string_inputs(owner_byte: u8, key_byte: u8, value: &str) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), bytes_json(&owner(owner_byte))),
        ("key".into(), bytes_json(&key(key_byte))),
        ("value".into(), opaque_string_json(value)),
    ])
}

fn path_inputs(owner_byte: u8, key_byte: u8) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), bytes_json(&owner(owner_byte))),
        ("key".into(), bytes_json(&key(key_byte))),
    ])
}

fn run(
    operation: &(Plan, CheckedCircuit),
    inputs: &BTreeMap<String, Json>,
    state: &ChargedState<Db>,
) -> Result<Execution> {
    let execution = prepare(
        &operation.0,
        inputs,
        state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&execution, &operation.1)?,
        execution.activity_schedule
    );
    Ok(execution)
}

fn assert_bool(execution: &Execution, expected: bool) {
    assert_eq!(
        execution.returns_json().get("found"),
        Some(&json!(expected))
    );
    assert_eq!(execution.returns().len(), 1);
    assert_eq!(execution.returns()[0].0, "found");
    assert_eq!(execution.returns()[0].1.public_json(), json!(expected));
}

fn assert_opaque_read(execution: &Execution, name: &str, expected: Json, raw: &[u8]) {
    assert_eq!(execution.returns_json().get(name), Some(&expected));
    let returns = execution.returns();
    assert_eq!(returns.len(), 1);
    assert_eq!(returns[0].0, name);
    assert_eq!(returns[0].1.public_json(), expected);

    let mut projection = Vec::new();
    let physical = if name == "payload" {
        compressed_bytes(raw)
    } else {
        compressed_text(raw)
    };
    physical.value_only_field_repr(&mut projection);
    assert!(
        execution
            .preimage
            .public_transcript_outputs
            .ends_with(&projection)
    );
}

fn assert_nested_value(
    state: &ChargedState<Db>,
    plan: &Plan,
    map_name: &str,
    path: &[u8],
    expected: &[u8],
) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected nested opaque Map state slots");
    };
    let slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == map_name)
        .expect("nested Map declaration");
    let mut entry = slots.get(slot).expect("nested Map state slot").clone();
    for byte in path {
        let StateValue::Map(entries) = &entry else {
            panic!("expected a Map along the nested opaque path");
        };
        entry = (*entries
            .get(&aligned_bytes32(&[*byte; 32]))
            .expect("nested opaque entry exists"))
        .clone();
    }
    let StateValue::Cell(value) = &entry else {
        panic!("expected an opaque value Cell at the nested Map leaf");
    };
    let physical = if map_name == "byteBuckets" {
        compressed_bytes(expected)
    } else {
        compressed_text(expected)
    };
    assert_eq!(**value, physical);
}

fn assert_bucket_sizes(
    state: &ChargedState<Db>,
    plan: &Plan,
    map_name: &str,
    expected_owner_count: usize,
    owner_one_size: usize,
    owner_two_size: usize,
) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected nested opaque Map state slots");
    };
    let slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == map_name)
        .expect("nested Map declaration");
    let StateValue::Map(owners) = slots.get(slot).expect("nested Map state slot") else {
        panic!("expected nested opaque outer Map");
    };
    assert_eq!(owners.size(), expected_owner_count);
    for (owner_byte, expected_size) in [(0x11, owner_one_size), (0x22, owner_two_size)] {
        let owner_key = aligned_bytes32(&owner(owner_byte));
        let owner_bucket = owners.get(&owner_key).expect("owner bucket exists");
        let StateValue::Map(entries) = &*owner_bucket else {
            panic!("expected inner opaque Map");
        };
        assert_eq!(entries.size(), expected_size);
    }
}

#[test]
#[ignore = "requires fresh Lean artifacts and pinned Compact output"]
fn nested_opaque_maps_match_compact_and_bind_exact_compress_payloads() -> Result<()> {
    let compact = compact_reference()?;
    assert_eq!(compact["compact"], COMPACT_VERSION);
    assert_eq!(compact["runtime"], "0.23.0");
    assert_eq!(
        compact["byteReads"],
        json!({
            "ownerOneEmpty":"", "ownerOneBinary":"0001ff", "ownerTwoSameKey":"8000fe"
        })
    );
    assert_eq!(
        compact["stringReads"],
        json!({
            "ownerOneText":"A\0B", "ownerOneSibling":"λ", "ownerTwoSameKey":"B\0C"
        })
    );
    assert_eq!(
        compact["deepStringReads"],
        json!({
            "primaryBeforeOverwrite":"A\0λ雪", "primaryAfterOverwrite":"overwritten\0é",
            "siblingGroup":"group🌙", "siblingOwner":"owner🦊"
        })
    );
    assert_eq!(
        compact["bytePresence"],
        json!({
            "ownerOneEmpty":true, "ownerOneBinary":true, "ownerTwoSameKey":true,
            "missingKey":false, "missingOwner":false
        })
    );
    assert_eq!(
        compact["stringPresence"],
        json!({
            "ownerOneText":true, "ownerOneSibling":true, "ownerTwoSameKey":true,
            "missingKey":false, "missingOwner":false
        })
    );
    assert_eq!(
        compact["missingReadsRejected"],
        json!({
            "byteChild":true, "byteOwner":true, "stringChild":true, "stringOwner":true,
            "deepStringChild":true, "deepStringGroup":true, "deepStringOwner":true
        })
    );
    let directory = artifacts()?;
    let store_bytes = fixture(&directory, "storeBytes")?;
    let has_bytes = fixture(&directory, "hasBytes")?;
    let read_bytes = fixture(&directory, "readBytes")?;
    let store_string = fixture(&directory, "storeString")?;
    let has_string = fixture(&directory, "hasString")?;
    let read_string = fixture(&directory, "readString")?;
    let store_deep = fixture(&directory, "storeDeepString")?;
    let read_deep = fixture(&directory, "readDeepString")?;

    let config = BTreeMap::from([
        ("byteBuckets".into(), json!([])),
        ("stringBuckets".into(), json!([])),
        ("deepStringBuckets".into(), json!([])),
    ]);
    let mut malformed_plan = store_deep.0.clone();
    let deep_map = malformed_plan
        .state
        .iter_mut()
        .find(|declaration| declaration.name == "deepStringBuckets")
        .expect("deep string Map declaration");
    deep_map.kind["tree"]["map"][1]["map"][1]["map"][0] = json!("Bytes<31>");
    let malformed = create_state(&malformed_plan, &config).expect_err("mixed key width rejected");
    assert!(
        malformed
            .to_string()
            .contains("OpaqueString requires a Bytes32-keyed Map leaf")
    );
    let mut state = create_state(&store_bytes.0, &config)?;
    let byte_cases: [(u8, u8, &[u8]); 3] = [
        (0x11, 0x44, &[]),
        (0x11, 0x55, &[0, 1, 0xff]),
        (0x22, 0x44, &[0x80, 0, 0xfe]),
    ];
    for (owner_byte, key_byte, payload) in byte_cases {
        let stored = run(
            &store_bytes,
            &store_bytes_inputs(owner_byte, key_byte, payload),
            &state,
        )?;
        assert!(stored.returns().is_empty());
        assert_nested_value(
            &stored.after.state,
            &store_bytes.0,
            "byteBuckets",
            &[owner_byte, key_byte],
            payload,
        );
        state = stored.after.state;
    }

    let string_cases = [
        (0x11, 0x44, "A\0B"),
        (0x11, 0x55, "λ"),
        (0x22, 0x44, "B\0C"),
    ];
    for (owner_byte, key_byte, value) in string_cases {
        let stored = run(
            &store_string,
            &store_string_inputs(owner_byte, key_byte, value),
            &state,
        )?;
        assert!(stored.returns().is_empty());
        assert_nested_value(
            &stored.after.state,
            &store_string.0,
            "stringBuckets",
            &[owner_byte, key_byte],
            value.as_bytes(),
        );
        state = stored.after.state;
    }

    assert_bucket_sizes(&state, &store_bytes.0, "byteBuckets", 2, 2, 1);
    assert_bucket_sizes(&state, &store_bytes.0, "stringBuckets", 2, 2, 1);

    let mut wrong_bytes = path_inputs(0x11, 0x44);
    wrong_bytes.insert("payload".into(), opaque_string_json("wrong kind"));
    let mut wrong_string = path_inputs(0x11, 0x44);
    wrong_string.insert("value".into(), opaque_bytes_json(b"wrong kind"));
    for (operation, inputs, reason) in [
        (
            &store_bytes,
            &wrong_bytes,
            "invalid input 'payload': invalid opaque byte object",
        ),
        (
            &store_string,
            &wrong_string,
            "invalid input 'value': invalid opaque string object",
        ),
    ] {
        exact::refused(
            prepare(
                &operation.0,
                inputs,
                &state,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            ),
            reason,
        );
    }

    for (owner_byte, key_byte, payload) in byte_cases {
        let inputs = path_inputs(owner_byte, key_byte);
        let present = run(&has_bytes, &inputs, &state)?;
        assert_bool(&present, true);
        let read = run(&read_bytes, &inputs, &state)?;
        assert_opaque_read(&read, "payload", opaque_bytes_json(payload), payload);
    }

    for (owner_byte, key_byte, value) in string_cases {
        let inputs = path_inputs(owner_byte, key_byte);
        let present = run(&has_string, &inputs, &state)?;
        assert_bool(&present, true);
        let read = run(&read_string, &inputs, &state)?;
        assert_opaque_read(&read, "value", opaque_string_json(value), value.as_bytes());
    }

    let missing_child = path_inputs(0x11, 0x66);
    let missing_owner = path_inputs(0x33, 0x44);
    let missing_byte_child = run(&has_bytes, &missing_child, &state)?;
    assert_bool(&missing_byte_child, false);
    let missing_byte_owner = run(&has_bytes, &missing_owner, &state)?;
    assert_bool(&missing_byte_owner, false);
    let missing_string_child = run(&has_string, &missing_child, &state)?;
    assert_bool(&missing_string_child, false);
    let missing_string_owner = run(&has_string, &missing_owner, &state)?;
    assert_bool(&missing_string_owner, false);

    for (operation, inputs) in [(&read_bytes, &missing_child), (&read_bytes, &missing_owner)] {
        refused(
            prepare(
                &operation.0,
                inputs,
                &state,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            ),
            "missing map path key",
        );
    }
    for (operation, inputs) in [
        (&read_string, &missing_child),
        (&read_string, &missing_owner),
    ] {
        refused(
            prepare(
                &operation.0,
                inputs,
                &state,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            ),
            "missing map path key",
        );
    }

    let deep_cases = [
        ("primaryBeforeOverwrite", [0x11, 0x77, 0x44], "A\0λ雪"),
        ("siblingGroup", [0x11, 0x88, 0x44], "group🌙"),
        ("siblingOwner", [0x22, 0x77, 0x44], "owner🦊"),
        (
            "primaryAfterOverwrite",
            [0x11, 0x77, 0x44],
            "overwritten\0é",
        ),
    ];
    let deep_inputs = |[owner_byte, group_byte, key_byte]: [u8; 3]| {
        let mut inputs = path_inputs(owner_byte, key_byte);
        inputs.insert("group".into(), bytes_json(&[group_byte; 32]));
        inputs
    };
    let deep_lookup_plan = fs::read(directory.join("NestedOpaqueMap.readDeepString.impact.json"))?;
    let mut before_overwrite = None;
    for (name, path, value) in deep_cases {
        if name == "primaryAfterOverwrite" {
            before_overwrite = Some(CMapSnapshot::new(deep_lookup_plan.clone(), &state)?);
        }
        let mut inputs = deep_inputs(path);
        inputs.insert("value".into(), opaque_string_json(value));
        let stored = run(&store_deep, &inputs, &state)?;
        assert!(stored.returns().is_empty());
        state = stored.after.state;
        let read = run(&read_deep, &deep_inputs(path), &state)?;
        assert_opaque_read(&read, "value", opaque_string_json(value), value.as_bytes());
    }
    let before_overwrite = before_overwrite.expect("populated snapshot before overwrite");
    let after_overwrite = CMapSnapshot::new(deep_lookup_plan, &state)?;
    let found = |value: &str| {
        json!({
            "abiVersion": 1, "kind": "mapLookup", "found": true,
            "value": opaque_string_json(value),
        })
    };
    assert_eq!(
        c_lookup(&before_overwrite, 0x11, 0x77, 0x44),
        Ok(found("A\0λ雪"))
    );
    assert_eq!(
        c_lookup(&after_overwrite, 0x11, 0x77, 0x44),
        Ok(found("overwritten\0é"))
    );
    for snapshot in [&before_overwrite, &after_overwrite] {
        assert_eq!(c_lookup(snapshot, 0x11, 0x88, 0x44), Ok(found("group🌙")));
        assert_eq!(c_lookup(snapshot, 0x22, 0x77, 0x44), Ok(found("owner🦊")));
    }
    assert_eq!(
        c_lookup(&after_overwrite, 0x11, 0x77, 0xaa),
        Ok(json!({"abiVersion":1,"kind":"mapLookup","found":false,"value":null}))
    );
    assert_eq!(
        c_lookup(&after_overwrite, 0x11, 0x99, 0x44),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        after_overwrite.lookup(
            vec![c_parent(0x11, 32), c_parent(0x77, 31)],
            bytes_json(&[0x44; 32])
        ),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        artifacts::digest(&after_overwrite.plan),
        "cf6c63f64cb88aa5758a844a0655a8b03542eb4d4d1105d742147dd25204d48e"
    );
    assert_eq!(
        artifacts::digest(&before_overwrite.state),
        "b348763987d1664bef530260b04ccfc1be4b8df8e0858736246cd5b5ba612031"
    );
    assert_eq!(
        artifacts::digest(&after_overwrite.state),
        "ed45c76262fdb2d67e0f8fdf6e913abd0b97d78e7bc5a9b0e1e04d6a28403d47"
    );
    for (_, path, value) in &deep_cases[1..] {
        assert_nested_value(
            &state,
            &store_deep.0,
            "deepStringBuckets",
            path,
            value.as_bytes(),
        );
        let read = run(&read_deep, &deep_inputs(*path), &state)?;
        assert_opaque_read(&read, "value", opaque_string_json(value), value.as_bytes());
        assert_eq!(read.after.state.get_ref(), state.get_ref());
    }

    for path in [[0x11, 0x77, 0xaa], [0x11, 0x99, 0x44], [0x33, 0x77, 0x44]] {
        refused(
            run(&read_deep, &deep_inputs(path), &state),
            "missing map path key",
        );
    }
    Ok(())
}
