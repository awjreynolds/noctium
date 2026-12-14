#![cfg(feature = "zkir-330")]

use base_crypto::fab::{Alignment, AlignmentAtom};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Plan, Value, create_state, field_value, opaque_paged, prepare, profile};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serialize::{tagged_deserialize, tagged_serialize};
use serde_json::json;
use std::collections::BTreeMap;
use storage::arena::Sp;
use transient_crypto::{curve::Fr, hash::transient_commit};

fn plan() -> Plan {
    serde_json::from_value(json!({
        "schemaVersion": 1,
        "target": profile::NAME,
        "targetProfile": profile::target_json(),
        "opaqueBytesCodec": "suffix-01-v1",
        "entrypoint": "read",
        "circuit": {"inputs": [], "outputs": []},
        "state": [{"name": "bytes", "kind": {"cell": "OpaqueBytes"}}],
        "operations": [
            {"op":"dup"},
            {"op":"index", "slot":0, "pushPath":false},
            {"op":"popeq", "alignment":"compress", "expression":{"tag":"reference", "name":"stored"}}
        ],
        "reads": [{"name":"stored", "type":"OpaqueBytes"}]
    }))
    .unwrap()
}

fn initial(plan: &Plan) -> ChargedState<noctium_runtime::Db> {
    create_state(
        plan,
        &BTreeMap::from([(
            "bytes".into(),
            json!({"kind":"opaqueBytes", "values":[9,0]}),
        )]),
    )
    .unwrap()
}

fn suffix_transcript(bytes: &[u8]) -> Fr {
    let mut encoded = bytes.to_vec();
    if !encoded.is_empty() {
        encoded.push(1);
    }
    transient_commit(&encoded[..], Fr::from(encoded.len() as u64))
}

fn serialized_state(state: &ChargedState<noctium_runtime::Db>) -> Vec<u8> {
    let mut contract = ContractState::<noctium_runtime::Db>::default();
    contract.data = state.clone();
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn roundtrip_state(
    state: &ChargedState<noctium_runtime::Db>,
) -> (ChargedState<noctium_runtime::Db>, Vec<u8>) {
    let encoded = serialized_state(state);
    let mut input = encoded.as_slice();
    let contract: ContractState<noctium_runtime::Db> = tagged_deserialize(&mut input).unwrap();
    assert!(input.is_empty(), "serialized state has trailing bytes");
    assert_eq!(serialized_state(&contract.data), encoded);
    (contract.data.clone(), encoded)
}

fn source(state: &ChargedState<noctium_runtime::Db>) -> StateValue<noctium_runtime::Db> {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("missing root Array")
    };
    root.get(0).unwrap().clone()
}

fn replace_sidecar(
    state: &ChargedState<noctium_runtime::Db>,
    sidecar: StateValue<noctium_runtime::Db>,
) -> ChargedState<noctium_runtime::Db> {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("missing root Array")
    };
    ChargedState::new(StateValue::Array(root.insert(1, sidecar).unwrap()))
}

fn assert_native_read(plan: &Plan, state: &ChargedState<noctium_runtime::Db>) {
    let execution = prepare(
        plan,
        &BTreeMap::new(),
        state,
        &INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    assert_eq!(execution.after.state.get_ref(), state.get_ref());
}

#[test]
fn two_pages_publish_one_suffix_compress_field_only_after_finalize() {
    const MAX_PAGE: usize = 4_092;
    let plan = plan();
    let original = initial(&plan);
    let bytes = [vec![0x5a; MAX_PAGE], vec![0xff, 0, 0]].concat();
    let expected = suffix_transcript(&bytes);
    let raw_compact = transient_commit(&bytes[..], Fr::from(bytes.len() as u64));
    assert_ne!(
        expected, raw_compact,
        "trailing-zero suffix binding must be explicit"
    );
    let session = Fr::from(47u64);
    let (begun, _) = opaque_paged::begin_upload(
        &plan,
        &original,
        0,
        session,
        bytes.len(),
        expected,
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    assert_eq!(source(&begun), source(&original));
    assert_native_read(&plan, &begun);
    assert_eq!(
        opaque_paged::read_committed(&begun, 1, 0).unwrap(),
        Value::OpaqueBytes(vec![9, 0])
    );

    let (first, _) = opaque_paged::stage_page(
        &plan,
        &begun,
        0,
        session,
        0,
        &bytes[3..],
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    assert_eq!(source(&first), source(&original));
    assert_native_read(&plan, &first);
    assert!(opaque_paged::finalize_upload(&plan, &first, 0, session, &INITIAL_PARAMETERS).is_err());
    assert!(
        opaque_paged::stage_page(&plan, &first, 0, session, 0, &[1], &INITIAL_PARAMETERS).is_err()
    );
    assert!(
        opaque_paged::stage_page(
            &plan,
            &first,
            0,
            Fr::from(48u64),
            1,
            &bytes[..3],
            &INITIAL_PARAMETERS
        )
        .is_err()
    );
    let (second, _) = opaque_paged::stage_page(
        &plan,
        &first,
        0,
        session,
        1,
        &bytes[..3],
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    assert_eq!(source(&second), source(&original));
    let (finalized, _) =
        opaque_paged::finalize_upload(&plan, &second, 0, session, &INITIAL_PARAMETERS).unwrap();
    assert_native_read(&plan, &finalized);
    let published = source(&finalized);
    let StateValue::Cell(ref root) = published else {
        panic!("missing published root")
    };
    assert_eq!(root.alignment, Alignment::singleton(AlignmentAtom::Field));
    assert_eq!(root.value, field_value(expected).value);
    assert_eq!(
        opaque_paged::read_committed(&finalized, 1, 0).unwrap(),
        Value::OpaqueBytes(bytes)
    );
    assert!(
        opaque_paged::finalize_upload(&plan, &finalized, 0, session, &INITIAL_PARAMETERS).is_err()
    );
    assert!(
        opaque_paged::stage_page(&plan, &finalized, 0, session, 1, &[1], &INITIAL_PARAMETERS)
            .is_err()
    );
}

#[test]
fn wrong_root_missing_page_and_old_marker_reject() {
    let plan = plan();
    let original = initial(&plan);
    let session = Fr::from(61u64);
    let bytes = [vec![1; 4_092], vec![0]].concat();
    let (begun, _) = opaque_paged::begin_upload(
        &plan,
        &original,
        0,
        session,
        bytes.len(),
        Fr::from(17u64),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    let (first, _) = opaque_paged::stage_page(
        &plan,
        &begun,
        0,
        session,
        0,
        &bytes[1..],
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    assert!(opaque_paged::finalize_upload(&plan, &first, 0, session, &INITIAL_PARAMETERS).is_err());
    let (second, _) = opaque_paged::stage_page(
        &plan,
        &first,
        0,
        session,
        1,
        &bytes[..1],
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    assert!(
        opaque_paged::finalize_upload(&plan, &second, 0, session, &INITIAL_PARAMETERS).is_err()
    );
    assert_eq!(source(&second), source(&original));

    let old_321_marker = StateValue::Cell(Sp::new(field_value(Fr::from(0x4e4f435449554d01u64))));
    let old_state = replace_sidecar(&original, old_321_marker);
    assert!(
        opaque_paged::begin_upload(
            &plan,
            &old_state,
            0,
            session,
            4,
            suffix_transcript(&[1, 2, 3, 0]),
            &INITIAL_PARAMETERS
        )
        .is_err()
    );
}

#[test]
fn one_mib_roundtrips_in_bounded_reverse_order_pages() {
    const RAW_BYTES: usize = 1_048_576;
    const MAX_PAGE: usize = 4_092;
    const MAX_STATE_BYTES: usize = 2 * 1_048_576;

    let plan = plan();
    let original = initial(&plan);
    let mut bytes: Vec<u8> = (0..RAW_BYTES).map(|index| (index % 251) as u8).collect();
    *bytes.last_mut().unwrap() = 0;
    let expected = suffix_transcript(&bytes);
    let raw_transcript = transient_commit(&bytes[..], Fr::from(bytes.len() as u64));
    assert_ne!(expected, raw_transcript, "suffix-01 must bind the trailing zero");

    let session = Fr::from(73u64);
    let (mut staged, _) = opaque_paged::begin_upload(
        &plan,
        &original,
        0,
        session,
        bytes.len(),
        expected,
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    let pages = bytes.len().div_ceil(MAX_PAGE);
    assert_eq!(pages, 257);
    let wrong_order = &bytes[bytes.len() - 2 * MAX_PAGE..bytes.len() - MAX_PAGE];
    assert!(opaque_paged::stage_page(
        &plan,
        &staged,
        0,
        session,
        1,
        wrong_order,
        &INITIAL_PARAMETERS,
    )
    .is_err());
    for index in 0..pages {
        let end = bytes.len() - index * MAX_PAGE;
        let start = end.saturating_sub(MAX_PAGE);
        let (next, _) = opaque_paged::stage_page(
            &plan,
            &staged,
            0,
            session,
            index,
            &bytes[start..end],
            &INITIAL_PARAMETERS,
        )
        .unwrap();
        staged = next;
    }

    assert_eq!(source(&staged), source(&original));
    assert_eq!(
        opaque_paged::read_committed(&staged, 1, 0).unwrap(),
        Value::OpaqueBytes(vec![9, 0]),
        "staged pages stay hidden until finalization"
    );
    let (staged, staged_wire) = roundtrip_state(&staged);
    let staged_state_bytes = staged_wire.len();
    assert!(staged_state_bytes <= MAX_STATE_BYTES);
    assert_eq!(source(&staged), source(&original));
    assert_eq!(
        opaque_paged::read_committed(&staged, 1, 0).unwrap(),
        Value::OpaqueBytes(vec![9, 0])
    );
    assert_native_read(&plan, &staged);
    let (finalized, _) = opaque_paged::finalize_upload(
        &plan,
        &staged,
        0,
        session,
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    let (finalized, final_wire) = roundtrip_state(&finalized);
    let StateValue::Cell(ref root) = source(&finalized) else {
        panic!("missing published root")
    };
    assert_eq!(root.alignment, Alignment::singleton(AlignmentAtom::Field));
    assert_eq!(root.value, field_value(expected).value);
    assert_eq!(
        opaque_paged::read_committed(&finalized, 1, 0).unwrap(),
        Value::OpaqueBytes(bytes.clone())
    );
    assert_native_read(&plan, &finalized);
    assert!(opaque_paged::begin_upload(
        &plan,
        &finalized,
        0,
        session,
        RAW_BYTES,
        expected,
        &INITIAL_PARAMETERS,
    )
    .is_err());
    assert!(opaque_paged::stage_page(
        &plan,
        &finalized,
        0,
        session,
        0,
        &bytes[bytes.len() - MAX_PAGE..],
        &INITIAL_PARAMETERS,
    )
    .is_err());
    let final_state_bytes = final_wire.len();
    assert!(final_state_bytes <= MAX_STATE_BYTES);
    println!(
        "one-mib opaque state: raw={RAW_BYTES} pages={pages} staged_state={staged_state_bytes} finalized_state={final_state_bytes}"
    );
}
