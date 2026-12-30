use super::*;
use crate::Plan;
use base_crypto::fab::{Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use onchain_runtime::state::ChargedState;
use std::collections::BTreeMap;
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::curve::Fr;

const RAW_VALUE_BYTES: usize = 1_048_576;
const MAX_COMPRESSED_RAW_CHUNK: usize = 32_700;

#[test]
fn numbered_insert_replays_on_live_state_and_pages_by_key() -> anyhow::Result<()> {
    use coin_structure::contract::ContractAddress;
    use ledger::structure::INITIAL_PARAMETERS;
    let mut plan: crate::Plan = serde_json::from_value(json!({
        "schemaVersion":2, "entrypoint":"add", "target":crate::profile::NAME,
        "targetProfile":crate::profile::target_json(),
        "circuit":{"inputs":[{"name":"x","type":"UIntRange<256>","visibility":"public"}],
            "outputs":[],"sharedBindings":[]},
        "state":[{"name":"members","kind":{"tree":{"numberedSet":"UIntRange<256>"}}}],
        "operations":[{"op":"numberedInsert","slot":0,"advance":true,
            "key":{"alignment":"bytes:1","expression":{"tag":"reference","name":"x"}}}],
        "reads":[]
    }))?;
    let blank = crate::constructor::deployment_state(&plan, &Default::default())?;
    let prepare = |p: &crate::Plan, x: &str, state: &_| {
        crate::prepare(
            p,
            &std::collections::BTreeMap::from([("x".into(), json!(x))]),
            state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let delayed = prepare(&plan, "7", &blank)?;
    assert!(delayed.preimage.public_transcript_outputs.is_empty());
    let first = prepare(&plan, "9", &blank)?;
    let replay = first.after.query(
        &delayed.program,
        None,
        &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
    )?;
    let twice = prepare(&plan, "7", &replay.context.state)?;
    assert_eq!(twice.after.state, replay.context.state);
    let crate::Instruction::NumberedInsert { advance, .. } = &mut plan.operations[0] else {
        unreachable!()
    };
    *advance = false;
    let kept = prepare(&plan, "3", &twice.after.state)?;
    let kept = prepare(&plan, "4", &kept.after.state)?;
    let root = crate::root_layout::split_root(kept.after.state.get_ref(), 1)?;
    let schema = &plan.state[0].kind["tree"];
    let entries = numbered_entries(schema, &root[0]).unwrap();
    let schema = collection_schema(schema).unwrap().unwrap();
    let page = collection_page(entries, &schema, 0, 2).unwrap();
    assert_eq!(
        page["entries"],
        json!([{"key":"3","value":"2"},{"key":"4","value":"2"}])
    );
    assert_eq!(page["nextOffset"], 2);
    let page = collection_page(entries, &schema, 2, 2).unwrap();
    assert_eq!(
        page["entries"],
        json!([{"key":"7","value":"1"},{"key":"9","value":"0"}])
    );
    assert!(page["nextOffset"].is_null());
    plan.state[0].kind = json!({"tree":{"counter":true}});
    crate::refusal::refused(prepare(&plan, "7", &blank), "expected NumberedSet state");
    Ok(())
}

#[test]
fn typed_set_pages_preserve_distinct_compact_keys() {
    for (name, entries) in [
        (
            "OpaqueBytes",
            json!([{"kind":"opaqueBytes","values":[]},{"kind":"opaqueBytes","values":[97]},{"kind":"opaqueBytes","values":[97,1]}]),
        ),
        (
            "OpaqueString",
            json!([{"kind":"opaqueString","value":""},{"kind":"opaqueString","value":"é"}]),
        ),
        ("JubjubScalar", json!([{"kind":"jubjubScalar","value":"7"}])),
        (
            "JubjubPoint",
            json!([{"kind":"jubjubPoint","x":"0","y":"1"}]),
        ),
    ] {
        let schema = collection_schema(&json!({"set":name})).unwrap().unwrap();
        let CollectionSchema::Set { key } = &schema else {
            panic!()
        };
        let map = entries
            .as_array()
            .unwrap()
            .iter()
            .rev()
            .map(|value| (collection_map_key(key, value).unwrap(), StateValue::Null))
            .collect();
        let state = StateValue::Map(map);
        let page = collection_page(&state, &schema, 0, 10).unwrap();
        assert_eq!(page["entries"], entries, "{name}");
    }
}

fn plan_json() -> Json {
    let plan = json!({
        "schemaVersion":2,
        "target":crate::profile::NAME,
        "targetProfile":crate::profile::target_json(),
        "stateLayout":crate::state_layout::supported_json(),
        "opaqueBytesCodec":"suffix-01-v1",
        "entrypoint":"read",
        "circuit":{"inputs":[],"outputs":[],"sharedBindings":[]},
        "state":[{"name":"bytes","kind":{"cell":"OpaqueBytes"}}],
        "operations":[],"reads":[]
    });
    plan
}

fn snapshot(data: ChargedState<Db>) -> Vec<u8> {
    let state = ContractState::<Db> {
        data,
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&state, &mut bytes).unwrap();
    bytes
}

#[test]
fn collection_snapshot_accepts_one_mib_opaque_bytes_over_generic_limit() {
    let raw: Vec<u8> = (0..RAW_VALUE_BYTES)
        .map(|index| (index % 251) as u8)
        .collect();
    let mut pages = HashMap::new();
    for (index, chunk) in raw.chunks(MAX_COMPRESSED_RAW_CHUNK).enumerate() {
        let mut atom = chunk.to_vec();
        atom.push(1);
        let value = AlignedValue::new(
            FabValue(vec![ValueAtom::from(atom.as_slice())]),
            Alignment::singleton(AlignmentAtom::Compress),
        )
        .expect("chunk fits the pinned FAB Compress atom limit");
        pages = pages.insert(
            AlignedValue::from(index as u64),
            StateValue::Cell(Sp::new(value)),
        );
    }
    let opaque_bytes_sidecar =
        StateValue::Cell(Sp::new(crate::field_value(Fr::from(0x4e4f435449554d01u64))));
    let slots = vec![
        StateValue::Cell(Sp::new(AlignedValue::from(3u64))),
        StateValue::Map(pages),
        StateValue::Cell(Sp::new(AlignedValue::from(1u64))),
        opaque_bytes_sidecar,
    ];

    let state = snapshot(ChargedState::new(StateValue::Array(slots.into())));
    assert!(state.len() > MAX_BYTES);
    assert!(state.len() <= MAX_CONTRACT_STATE_BYTES);
    assert_eq!(
        unsafe { native_ffi::input(state.as_ptr(), state.len(), MAX_BYTES) }.err(),
        Some(LIMIT)
    );
    assert!(
        unsafe { native_ffi::input(state.as_ptr(), state.len(), MAX_CONTRACT_STATE_BYTES) }.is_ok()
    );

    let mut plan_json = plan_json();
    plan_json["state"] = json!([
        {"name":"pageCount", "kind":{"cell":"Native"}},
        {"name":"pages", "kind":{"map":["Native", "OpaqueBytes"]}},
        {"name":"activeVersion", "kind":{"cell":"Native"}}
    ]);
    let plan_bytes = serde_json::to_vec(&plan_json).unwrap();
    let admitted = admit_snapshot(
        SnapshotRead::Collection,
        &plan_bytes,
        &state,
        &artifacts::digest(&plan_bytes),
        &artifacts::digest(&state),
        std::iter::empty::<(&str, &Json)>(),
    )
    .expect("large tagged ContractState snapshot is admitted");
    assert_eq!(admitted.plan.state.len(), 3);
}

#[test]
fn snapshot_read_requires_opaque_plan_and_physical_state_marker() {
    let plan_json = plan_json();
    let plan: Plan = serde_json::from_value(plan_json.clone()).unwrap();
    let data = crate::create_state(
        &plan,
        &std::collections::BTreeMap::from([(
            "bytes".into(),
            json!({"kind":"opaqueBytes","values":[0,255,0]}),
        )]),
    )
    .unwrap();
    let state = snapshot(data);
    let plan_bytes = serde_json::to_vec(&plan_json).unwrap();
    let admit = |plan_bytes: &[u8], state: &[u8]| {
        admit_snapshot(
            SnapshotRead::Collection,
            plan_bytes,
            state,
            &artifacts::digest(plan_bytes),
            &artifacts::digest(state),
            std::iter::empty::<(&str, &Json)>(),
        )
    };
    assert!(admit(&plan_bytes, &state).is_ok());

    let mut legacy_plan = plan_json.clone();
    legacy_plan
        .as_object_mut()
        .unwrap()
        .remove("opaqueBytesCodec");
    let legacy_plan = serde_json::to_vec(&legacy_plan).unwrap();
    assert_eq!(admit(&legacy_plan, &state).err(), Some(INVALID_ARGUMENT));

    let old_data = ChargedState::new(StateValue::Array(
        vec![StateValue::Cell(Sp::new(
            crate::value::encoding::aligned_opaque_bytes(&Value::OpaqueBytes(vec![0, 255, 0]))
                .unwrap(),
        ))]
        .into_iter()
        .collect(),
    ));
    let old_state = snapshot(old_data);
    assert_eq!(admit(&plan_bytes, &old_state).err(), Some(INVALID_ARGUMENT));
}

#[test]
fn shared_bindings_require_schema_two_and_root_cell_read() {
    let mut plan_json = plan_json();
    plan_json
        .as_object_mut()
        .unwrap()
        .remove("opaqueBytesCodec");
    plan_json["schemaVersion"] = json!(2);
    plan_json["circuit"]["sharedBindings"] = json!([["amount", {"tag":"constant", "value":"31"}]]);
    plan_json["state"] = json!([{"name":"total", "kind":{"cell":"UIntRange<256>"}}]);
    let plan: Plan = serde_json::from_value(plan_json.clone()).unwrap();
    let state = snapshot(
        crate::create_state(&plan, &BTreeMap::from([("total".into(), json!("31"))])).unwrap(),
    );
    let encode = |plan: &Json| serde_json::to_vec(plan).unwrap();
    let admit = |read, plan: &[u8]| {
        admit_snapshot(
            read,
            plan,
            &state,
            &artifacts::digest(plan),
            &artifacts::digest(&state),
            std::iter::empty(),
        )
    };
    let valid = encode(&plan_json);
    assert!(admit(SnapshotRead::RootCell, &valid).is_ok());
    assert_eq!(
        admit(SnapshotRead::Collection, &valid).err(),
        Some(INVALID_ARGUMENT)
    );

    plan_json["schemaVersion"] = json!(1);
    assert_eq!(
        admit(SnapshotRead::RootCell, &encode(&plan_json)).err(),
        Some(INVALID_ARGUMENT)
    );

    plan_json["schemaVersion"] = json!(2);
    plan_json["circuit"]["inputs"] = json!([{
        "name": "amount", "type": "Native", "visibility": "private"
    }]);
    assert_eq!(
        admit(SnapshotRead::RootCell, &encode(&plan_json)).err(),
        Some(INVALID_ARGUMENT)
    );
}

#[test]
fn a_state_read_needs_a_plan_with_a_layout_that_this_runtime_knows() {
    let supported = plan_json();
    let plan: Plan = serde_json::from_value(supported.clone()).unwrap();
    let state = snapshot(
        crate::create_state(
            &plan,
            &BTreeMap::from([("bytes".into(), json!({"kind":"opaqueBytes","values":[7]}))]),
        )
        .unwrap(),
    );
    let admit = |plan: &Json| {
        let plan = serde_json::to_vec(plan).unwrap();
        admit_snapshot(
            SnapshotRead::RootCell,
            &plan,
            &state,
            &artifacts::digest(&plan),
            &artifacts::digest(&state),
            std::iter::empty(),
        )
        .map(drop)
    };
    assert_eq!(admit(&supported), Ok(()));
    let mut missing = supported.clone();
    missing["circuit"]
        .as_object_mut()
        .unwrap()
        .remove("sharedBindings");
    assert_eq!(admit(&missing), Err(INVALID_ARGUMENT));
    for version in [1, 3] {
        let mut other = supported.clone();
        other["schemaVersion"] = json!(version);
        assert_eq!(admit(&other), Err(INVALID_ARGUMENT));
    }
    let mut unmarked = supported.clone();
    unmarked.as_object_mut().unwrap().remove("stateLayout");
    assert_eq!(admit(&unmarked), Err(INVALID_ARGUMENT));
    let version = crate::state_layout::VERSION;
    for layout in [
        json!({"name":crate::state_layout::NAME,"version":version + 1}),
        json!({"name":crate::state_layout::NAME,"version":version - 1}),
        json!({"name":"other","version":version}),
    ] {
        let mut other = supported.clone();
        other["stateLayout"] = layout;
        assert_eq!(
            admit(&other),
            Err(INVALID_ARGUMENT),
            "{}",
            other["stateLayout"]
        );
    }
}

#[test]
fn input_only_codec_marker_matches_shared_ordinary_state() {
    let mut ordinary_json = plan_json();
    ordinary_json["state"] = json!([{"name":"counter","kind":{"cell":"Native"}}]);
    ordinary_json
        .as_object_mut()
        .unwrap()
        .remove("opaqueBytesCodec");
    let mut typed_json = ordinary_json.clone();
    typed_json["opaqueBytesCodec"] = json!("suffix-01-v1");
    typed_json["circuit"]["inputs"] = json!([{
        "name":"bytes", "type":"OpaqueBytes", "visibility":"private"
    }]);
    let ordinary: Plan = serde_json::from_value(ordinary_json.clone()).unwrap();
    let state = snapshot(
        crate::create_state(
            &ordinary,
            &std::collections::BTreeMap::from([("counter".into(), json!("0"))]),
        )
        .unwrap(),
    );
    let admit = |plan: &Json| {
        let plan_bytes = serde_json::to_vec(plan).unwrap();
        admit_snapshot(
            SnapshotRead::Collection,
            &plan_bytes,
            &state,
            &artifacts::digest(&plan_bytes),
            &artifacts::digest(&state),
            std::iter::empty::<(&str, &Json)>(),
        )
    };
    assert!(admit(&ordinary_json).is_ok());
    assert!(admit(&typed_json).is_ok());
    ordinary_json["opaqueBytesCodec"] = json!("suffix-01-v1");
    assert_eq!(admit(&ordinary_json).err(), Some(INVALID_ARGUMENT));
}

#[test]
fn page_rejections_clear_output_before_reading_snapshot() {
    for (offset, limit, expected) in [
        (MAX_OFFSET + 1, 0, LIMIT),
        (0, MAX_PAGE_SIZE + 1, LIMIT),
        (0, 0, INVALID_ARGUMENT),
        (0, 1, INVALID_ARGUMENT),
    ] {
        let request = serde_json::to_vec(&json!({
            "abiVersion":1, "planSha256":"0".repeat(64), "stateSha256":"0".repeat(64),
            "name":"flags", "keys":[], "offset":offset, "limit":limit,
        }))
        .unwrap();
        let mut token = 123;
        let status = unsafe {
            noctium_ledger_collection_page(
                request.as_ptr(),
                request.len(),
                std::ptr::null(),
                0,
                std::ptr::null(),
                0,
                &mut token,
            )
        };
        assert_eq!((status, token), (expected, 0));
    }
}

#[test]
fn initial_state_checks_schema_before_decoding_opaque_inputs() {
    let plan: Plan = serde_json::from_value(plan_json()).unwrap();
    let mut inputs = BTreeMap::new();
    for (key, reason) in [
        ("other", "initial state schema mismatch"),
        ("bytes", "missing initial state cell"),
    ] {
        let error = crate::create_state(&plan, &inputs).unwrap_err();
        assert_eq!(error.to_string(), reason);
        inputs.insert(key.into(), json!({"kind":"opaqueBytes","values":[7,8]}));
    }
    inputs.remove("other");
    assert!(crate::create_state(&plan, &inputs).is_ok());
    inputs.get_mut("bytes").unwrap()["kind"] = json!("bytes");
    assert_eq!(
        crate::create_state(&plan, &inputs).unwrap_err().to_string(),
        "invalid opaque byte object"
    );
}

fn compressed(length: usize) -> AlignedValue {
    AlignedValue {
        value: FabValue(vec![ValueAtom(vec![7; length])]),
        alignment: Alignment::singleton(AlignmentAtom::Compress),
    }
}

#[test]
fn a_page_lists_only_keys_that_a_lookup_accepts() {
    let pair = json!({"composite":{"id":"Pair","fields":[
        {"name":"left","type":"OpaqueString"},{"name":"right","type":"OpaqueString"}]}});
    let joined = |left, right| AlignedValue::concat([compressed(left), compressed(right)].iter());
    for (schema, longest, too_long) in [
        (json!("OpaqueBytes"), compressed(32_763), compressed(32_764)),
        (
            json!("OpaqueString"),
            compressed(32_764),
            compressed(32_765),
        ),
        (pair, joined(16_380, 16_378), joined(16_380, 16_379)),
    ] {
        let schema = collection_schema(&json!({ "set": schema }))
            .unwrap()
            .unwrap();
        let CollectionSchema::Set { key } = &schema else {
            panic!("expected a Set")
        };
        let page = |stored: AlignedValue| {
            let map = [(stored, StateValue::Null)].into_iter().collect();
            collection_page(&StateValue::Map(map), &schema, 0, 1)
        };
        let listed = page(longest.clone()).unwrap();
        assert_eq!(
            collection_map_key(key, &listed["entries"][0]).unwrap(),
            longest
        );
        assert_eq!(page(too_long).unwrap_err(), INVALID_ARGUMENT);
    }
}
