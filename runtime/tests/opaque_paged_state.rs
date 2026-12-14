#![cfg(feature = "zkir-330")]

use base_crypto::fab::{Alignment, AlignmentAtom};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Plan, Value, create_state, field_value, opaque_paged, prepare, profile};
use onchain_runtime::state::{ChargedState, StateValue};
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
    let plan = plan();
    let original = initial(&plan);
    let bytes = [vec![0x5a; 32_000], vec![0xff, 0, 0]].concat();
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
        &bytes[..32_000],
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
            &bytes[32_000..],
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
        &bytes[32_000..],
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
    let (begun, _) = opaque_paged::begin_upload(
        &plan,
        &original,
        0,
        session,
        4,
        Fr::from(17u64),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    let (first, _) =
        opaque_paged::stage_page(&plan, &begun, 0, session, 0, &[1, 2], &INITIAL_PARAMETERS)
            .unwrap();
    assert!(opaque_paged::finalize_upload(&plan, &first, 0, session, &INITIAL_PARAMETERS).is_err());
    let (second, _) =
        opaque_paged::stage_page(&plan, &first, 0, session, 1, &[3, 0], &INITIAL_PARAMETERS)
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
