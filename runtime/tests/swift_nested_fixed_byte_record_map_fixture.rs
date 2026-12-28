use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::{
    CheckedCircuit, Db, Plan, artifacts, check,
    collection_ffi::noctium_ledger_collection_page,
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::collections::BTreeMap;
use storage::{arena::Sp, storage::HashMap};

const PLAN: &[u8] = include_bytes!(
    "fixtures/nested-fixed-byte-record-map/321/NestedFixedByteRecordMap.exercise.impact.json"
);
const EXERCISE: &[u8] = include_bytes!(
    "fixtures/nested-fixed-byte-record-map/321/NestedFixedByteRecordMap.exercise.zkir"
);
const INITIALIZE_PLAN: &[u8] = include_bytes!(
    "fixtures/nested-fixed-byte-record-map/321/NestedFixedByteRecordMap.initializeOwner.impact.json"
);
const INITIALIZE: &[u8] = include_bytes!(
    "fixtures/nested-fixed-byte-record-map/321/NestedFixedByteRecordMap.initializeOwner.zkir"
);

fn bytes(value: &[u8]) -> Value {
    json!({"kind":"bytes","values":value})
}

fn owner(byte: u8) -> Value {
    bytes(&[byte; 32])
}

fn id(last: u8) -> Vec<u8> {
    let mut id = vec![3; 33];
    id[32] = last;
    id
}

fn exercise_inputs(
    owner_byte: u8,
    first_id: u8,
    late_id: u8,
    first_code: u16,
    late_code: u16,
    first_accepted: bool,
    late_accepted: bool,
) -> BTreeMap<String, Value> {
    BTreeMap::from([
        ("owner".into(), owner(owner_byte)),
        ("tag".into(), bytes(&[7])),
        ("firstId".into(), bytes(&id(first_id))),
        ("lateId".into(), bytes(&id(late_id))),
        ("firstScalar".into(), json!(first_code.to_string())),
        ("lateScalar".into(), json!(late_code.to_string())),
        ("firstAccepted".into(), json!(first_accepted)),
        ("firstCode".into(), json!(first_code.to_string())),
        ("lateAccepted".into(), json!(late_accepted)),
        ("lateCode".into(), json!(late_code.to_string())),
    ])
}

fn checked(
    plan: &Plan,
    circuit: &CheckedCircuit,
    inputs: &BTreeMap<String, Value>,
    state: ChargedState<Db>,
) -> Result<ChargedState<Db>> {
    let execution = prepare(
        plan,
        inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, circuit)?, execution.activity_schedule);
    Ok(execution.after.state)
}

fn tagged(state: ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state,
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn page(
    plan: &[u8],
    state: &[u8],
    owner_key: Value,
    offset: usize,
    digest: &str,
) -> Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": digest,
        "name": "records",
        "keys": [{"type":"Bytes<32>","value":owner_key}],
        "offset": offset,
        "limit": 1,
    }))
    .unwrap();
    let mut token = 0;
    let status = unsafe {
        noctium_ledger_collection_page(
            request.as_ptr(),
            request.len(),
            plan.as_ptr(),
            plan.len(),
            state.as_ptr(),
            state.len(),
            &mut token,
        )
    };
    if status != OK {
        assert_eq!(token, 0, "rejected page returned partial output");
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

fn aligned_bytes(value: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(value)]),
        Alignment::singleton(AlignmentAtom::Bytes {
            length: value.len() as u32,
        }),
    )
    .unwrap()
}

fn synthetic_key_state(id_width: usize) -> Vec<u8> {
    let key = AlignedValue::concat(&[aligned_bytes(&[7]), aligned_bytes(&vec![3; id_width])]);
    let value = AlignedValue::concat(&[AlignedValue::from(false), AlignedValue::from(303u16)]);
    let inner = HashMap::new().insert(key, StateValue::Cell(Sp::new(value)));
    let outer = HashMap::new().insert(AlignedValue::from([1u8; 32]), StateValue::Map(inner));
    tagged(ChargedState::new(StateValue::Array(
        vec![StateValue::Map(HashMap::new()), StateValue::Map(outer)].into(),
    )))
}

#[test]
fn swift_nested_fixed_byte_record_map_matches_compact_and_rejects_bad_pages() -> Result<()> {
    check_fixture("../sdk/swift/Tests/NoctiumTests/Fixtures/NestedFixedByteRecordMap")
}

#[test]
fn runtime_nested_fixed_byte_record_map_matches_compact_and_rejects_bad_pages() -> Result<()> {
    check_fixture("tests/fixtures/snapshots/NestedFixedByteRecordMap")
}

fn check_fixture(directory: &str) -> Result<()> {
    let fixture = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join(directory);
    let oracle_bytes = std::fs::read(fixture.join("compact.json"))?;
    let oracle: Value = serde_json::from_slice(&oracle_bytes)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");

    let plan: Plan = serde_json::from_slice(PLAN)?;
    let initialize_plan: Plan = serde_json::from_slice(INITIALIZE_PLAN)?;
    let initialize = load_circuit(INITIALIZE)?;
    let exercise = load_circuit(EXERCISE)?;
    let state = create_state(
        &plan,
        &BTreeMap::from([("scalars".into(), json!([])), ("records".into(), json!([]))]),
    )?;
    let state = checked(
        &initialize_plan,
        &initialize,
        &BTreeMap::from([("owner".into(), owner(1))]),
        state,
    )?;
    let state = checked(
        &initialize_plan,
        &initialize,
        &BTreeMap::from([("owner".into(), owner(2))]),
        state,
    )?;
    let empty = tagged(state.clone());
    let state = checked(
        &plan,
        &exercise,
        &exercise_inputs(1, 3, 4, 101, 303, true, false),
        state,
    )?;
    let state = checked(
        &plan,
        &exercise,
        &exercise_inputs(2, 3, 4, 707, 909, false, true),
        state,
    )?;
    let state = checked(
        &plan,
        &exercise,
        &exercise_inputs(1, 5, 6, 505, 606, true, false),
        state,
    )?;
    let populated = tagged(state);
    let malformed = synthetic_key_state(32);
    let valid_control = synthetic_key_state(33);

    if std::env::var_os("NOCTIUM_SWIFT_NESTED_RECORD_FIXTURE_DIR").is_some() {
        std::fs::create_dir_all(&fixture)?;
        for (name, bytes) in [
            ("plan.impact.json", PLAN),
            ("empty.state", empty.as_slice()),
            ("populated.state", populated.as_slice()),
            ("malformed.state", malformed.as_slice()),
        ] {
            std::fs::write(fixture.join(name), bytes)?;
        }
    }

    for (name, expected) in [
        ("plan.impact.json", PLAN),
        ("empty.state", empty.as_slice()),
        ("populated.state", populated.as_slice()),
        ("malformed.state", malformed.as_slice()),
    ] {
        assert_eq!(
            std::fs::read(fixture.join(name))?,
            expected,
            "{name} changed"
        );
    }

    let empty_digest = artifacts::digest(&empty);
    let populated_digest = artifacts::digest(&populated);
    let malformed_digest = artifacts::digest(&malformed);
    let valid_control_digest = artifacts::digest(&valid_control);
    let empty_page = json!({"abiVersion":1,"kind":"map","entries":[],"nextOffset":null});
    assert_eq!(
        page(PLAN, &empty, owner(1), 0, &empty_digest),
        Ok(empty_page)
    );
    assert_eq!(
        page(PLAN, &empty, owner(3), 0, &empty_digest),
        Err(INVALID_ARGUMENT)
    );

    let selected = oracle["selected"].as_array().unwrap();
    assert_eq!(selected.len(), 2);
    for (offset, entry) in selected.iter().enumerate() {
        assert_eq!(
            page(PLAN, &populated, owner(1), offset, &populated_digest),
            Ok(json!({
                "abiVersion":1,"kind":"map","entries":[entry],
                "nextOffset":(offset == 0).then_some(1),
            }))
        );
    }
    assert_eq!(
        page(PLAN, &populated, owner(1), 2, &populated_digest),
        Ok(json!({
            "abiVersion":1,"kind":"map","entries":[],"nextOffset":null,
        }))
    );
    assert_eq!(
        page(PLAN, &populated, owner(2), 0, &populated_digest),
        Ok(json!({
            "abiVersion":1,"kind":"map","entries":oracle["sibling"],"nextOffset":null,
        }))
    );
    assert_eq!(
        page(PLAN, &populated, owner(3), 0, &populated_digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        page(PLAN, &valid_control, owner(1), 0, &valid_control_digest),
        Ok(json!({
            "abiVersion":1,"kind":"map","entries":[{
                "key":{"tag":bytes(&[7]),"id":bytes(&[3; 33])},
                "value":{"accepted":false,"code":"303"},
            }],"nextOffset":null,
        }))
    );
    assert_eq!(
        page(PLAN, &malformed, owner(1), 0, &malformed_digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        page(PLAN, &populated, owner(1), 0, &empty_digest),
        Err(INVALID_ARGUMENT)
    );
    Ok(())
}
