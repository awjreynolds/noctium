#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, artifacts, check,
    collection_ffi::noctium_ledger_collection_size,
    create_state, field_value, load_circuit,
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
use storage::arena::Sp;
use transient_crypto::curve::Fr;

fn fixture(directory: &std::path::Path, entrypoint: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("SelectedRecordListReset.{entrypoint}");
    Ok((
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?,
        load_circuit(fs::read(directory.join(format!("{stem}.zkir")))?.as_slice())?,
    ))
}

fn inputs(owner: u8, sibling: u8, missing: u8, enabled: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "owner".into(),
            json!({"kind":"bytes", "values":vec![owner; 32]}),
        ),
        (
            "sibling".into(),
            json!({"kind":"bytes", "values":vec![sibling; 32]}),
        ),
        (
            "missing".into(),
            json!({"kind":"bytes", "values":vec![missing; 32]}),
        ),
        ("enabled".into(), json!(enabled)),
    ])
}

fn run(operation: &(Plan, CheckedCircuit), state: &ChargedState<Db>) -> Result<Execution> {
    let execution = prepare(
        &operation.0,
        &inputs(1, 2, 3, false),
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(
        check(&execution, &operation.1)?,
        execution.activity_schedule
    );
    Ok(execution)
}

fn tagged(state: &ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn size(plan: &[u8], snapshot: &[u8], owner: u8) -> std::result::Result<Json, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": artifacts::digest(snapshot),
        "name": "records",
        "keys": [{
            "type": "Bytes<32>",
            "value": {"kind": "bytes", "values": vec![owner; 32]},
        }],
    }))
    .unwrap();
    let mut token = u64::MAX;
    let status = unsafe {
        noctium_ledger_collection_size(
            request.as_ptr(),
            request.len(),
            plan.as_ptr(),
            plan.len(),
            snapshot.as_ptr(),
            snapshot.len(),
            &mut token,
        )
    };
    if status != OK {
        assert_eq!(token, 0, "rejected size read returned a result token");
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

fn with_first_active(state: &ChargedState<Db>, active: u8) -> ChargedState<Db> {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected root state array");
    };
    let StateValue::Map(records) = root.get(0).expect("records state slot") else {
        panic!("expected records tree");
    };
    let owner = AlignedValue::from([1u8; 32]);
    let selected = records.get(&owner).expect("selected record List");
    let StateValue::Array(node) = &*selected else {
        panic!("expected selected List node");
    };
    let StateValue::Cell(count) = node.get(2).expect("selected List count") else {
        panic!("expected selected List count Cell");
    };
    assert_eq!(**count, AlignedValue::from(2u64));
    let first = AlignedValue::concat(&[
        AlignedValue::from(u16::MAX),
        AlignedValue::from(active),
        field_value(Fr::from(23u64)),
    ]);
    let mut list_node: Vec<_> = node.iter().map(|value| (*value).clone()).collect();
    list_node[0] = StateValue::Cell(Sp::new(first));
    let mut slots: Vec<_> = root.iter().map(|value| (*value).clone()).collect();
    slots[0] = StateValue::Map(
        records
            .clone()
            .insert(owner, StateValue::Array(list_node.into())),
    );
    ChargedState::new(StateValue::Array(slots.into()))
}

#[test]
#[ignore = "requires fresh SelectedRecordListReset artifacts in NOCTIUM_SELECTED_RECORD_LIST_RESET_DIR"]
fn selected_record_list_reset_matches_compact_and_rejects_missing_owner() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_SELECTED_RECORD_LIST_RESET_DIR")?);
    let seed = fixture(&directory, "seed")?;
    let inspect = fixture(&directory, "inspect")?;
    let reset = fixture(&directory, "resetSelected")?;
    let inactive = fixture(&directory, "inactiveReset")?;
    let missing = fixture(&directory, "queryMissing")?;
    let read_plan = fs::read(directory.join("SelectedRecordListReset.inspect.impact.json"))?;
    let empty = create_state(&seed.0, &BTreeMap::from([("records".into(), json!([]))]))?;

    let seeded = run(&seed, &empty)?;
    let before_snapshot = tagged(&seeded.after.state);
    let before = run(&inspect, &seeded.after.state)?;
    assert_eq!(before.after.state, seeded.after.state);
    assert_eq!(
        before.returns_json(),
        BTreeMap::from([
            ("selectedIsEmpty".into(), json!(false)),
            ("selectedLength".into(), json!("2")),
            ("selectedHasHead".into(), json!(true)),
            ("selectedFirst".into(), json!("65535")),
            ("selectedActive".into(), json!(false)),
            ("selectedTag".into(), json!("23")),
            ("siblingIsEmpty".into(), json!(false)),
            ("siblingLength".into(), json!("1")),
            ("siblingHasHead".into(), json!(true)),
            ("siblingFirst".into(), json!("1025")),
            ("siblingActive".into(), json!(true)),
            ("siblingTag".into(), json!("31")),
        ])
    );
    assert_eq!(
        size(&read_plan, &before_snapshot, 1),
        Ok(json!({"abiVersion": 1, "kind": "collectionSize", "collection": "list", "size": "2"}))
    );
    assert_eq!(
        size(&read_plan, &before_snapshot, 2),
        Ok(json!({"abiVersion": 1, "kind": "collectionSize", "collection": "list", "size": "1"}))
    );
    assert_eq!(tagged(&seeded.after.state), before_snapshot);

    let reset_result = run(&reset, &seeded.after.state)?;
    let after_snapshot = tagged(&reset_result.after.state);
    let after = run(&inspect, &reset_result.after.state)?;
    assert_eq!(after.after.state, reset_result.after.state);
    assert_eq!(after.returns_json()["selectedIsEmpty"], json!(true));
    assert_eq!(after.returns_json()["selectedLength"], json!("0"));
    assert_eq!(after.returns_json()["selectedHasHead"], json!(false));
    assert_eq!(after.returns_json()["selectedFirst"], json!("0"));
    assert_eq!(after.returns_json()["selectedActive"], json!(false));
    assert_eq!(after.returns_json()["selectedTag"], json!("0"));
    for name in [
        "siblingIsEmpty",
        "siblingLength",
        "siblingHasHead",
        "siblingFirst",
        "siblingActive",
        "siblingTag",
    ] {
        assert_eq!(after.returns_json()[name], before.returns_json()[name]);
    }
    assert_eq!(
        size(&read_plan, &after_snapshot, 1),
        Ok(json!({"abiVersion": 1, "kind": "collectionSize", "collection": "list", "size": "0"}))
    );
    assert_eq!(
        size(&read_plan, &after_snapshot, 2),
        Ok(json!({"abiVersion": 1, "kind": "collectionSize", "collection": "list", "size": "1"}))
    );
    assert_eq!(tagged(&reset_result.after.state), after_snapshot);

    let skipped = run(&inactive, &reset_result.after.state)?;
    assert_eq!(skipped.after.state, reset_result.after.state);
    assert_eq!(tagged(&skipped.after.state), after_snapshot);
    assert_eq!(size(&read_plan, &after_snapshot, 3), Err(INVALID_ARGUMENT));
    refused(
        prepare(
            &missing.0,
            &inputs(1, 2, 3, false),
            &skipped.after.state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "missing map path key",
    );

    for (active, expected) in [
        (0, size(&read_plan, &before_snapshot, 1)),
        (1, size(&read_plan, &before_snapshot, 1)),
        (2, Err(INVALID_ARGUMENT)),
    ] {
        let changed = tagged(&with_first_active(&seeded.after.state, active));
        assert_eq!(changed == before_snapshot, active == 0);
        assert_eq!(size(&read_plan, &changed, 1), expected, "active = {active}");
    }

    let mut altered_count = before.preimage.clone();
    assert!(altered_count.public_transcript_outputs.len() > 7);
    assert_eq!(altered_count.public_transcript_outputs[7], Fr::from(2u64));
    altered_count.public_transcript_outputs[7] = Fr::from(3u64);
    refused(
        altered_count.check(inspect.1.as_ir()),
        "Public transcript input mismatch",
    );
    Ok(())
}
