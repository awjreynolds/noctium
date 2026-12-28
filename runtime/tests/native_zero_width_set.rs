#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Expr, Plan, artifacts, check,
    collection_ffi::noctium_ledger_set_member,
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use std::{collections::BTreeMap, fs, path::PathBuf};
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::curve::Fr;

fn inputs(member: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([(
        "memberValue".into(),
        json!({"kind":"bytes","values":member}),
    )])
}

fn fixture(directory: &std::path::Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("ZeroWidthSet.{entry}");
    Ok((
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?,
        load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?,
    ))
}

fn snapshot(state: &ChargedState<Db>) -> Json {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Map(set) = slots.get(0).expect("members slot") else {
        panic!("expected root Set map")
    };
    assert!(set.size() <= 1, "Bytes0 has one possible member");
    let key: AlignedValue = [0u8; 0].into();
    let marker = set.get(&key);
    let present = marker.is_some();
    assert_eq!(present, set.size() == 1);
    if let Some(marker) = marker {
        assert!(
            matches!(&*marker, StateValue::Null),
            "Set value must be Null"
        );
    }
    json!({
        "members": if present { json!([[]]) } else { json!([]) },
        "size": set.size().to_string(),
        "empty": set.size() == 0,
    })
}

fn tagged_snapshot(state: ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state,
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn set_member_abi(plan: &[u8], state: &[u8], request: Json) -> (i32, Option<Json>) {
    let request = serde_json::to_vec(&request).unwrap();
    let mut token = 0;
    let status = unsafe {
        noctium_ledger_set_member(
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
        assert_eq!(
            token, 0,
            "rejected ABI request must not return a result token"
        );
        return (status, None);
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
    (status, Some(serde_json::from_slice(&bytes).unwrap()))
}

#[test]
#[ignore = "requires fresh selected-profile ZeroWidthSet artifacts and pinned Compact output"]
fn native_zero_width_set_matches_compact_and_binds_result() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ZERO_WIDTH_SET_DIR")
            .expect("set NOCTIUM_ZERO_WIDTH_SET_DIR to fresh compiler output"),
    );
    let oracle: Json = serde_json::from_slice(&fs::read(
        std::env::var_os("NOCTIUM_ZERO_WIDTH_SET_COMPACT")
            .expect("set NOCTIUM_ZERO_WIDTH_SET_COMPACT to pinned runner output"),
    )?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["oneByte"], "rejected-before-write");
    let steps = oracle["steps"].as_array().expect("Compact lifecycle steps");
    assert_eq!(steps.len(), 5);

    let inspect = fixture(&directory, "readMember")?;
    let insert = fixture(&directory, "addMember")?;
    let remove = fixture(&directory, "deleteMember")?;
    for (plan, _) in [&inspect, &insert, &remove] {
        assert_eq!(plan.state.len(), 1);
        assert_eq!(plan.state[0].name, "members");
        assert_eq!(plan.returns.len(), 2);
    }
    let mut state = create_state(&insert.0, &BTreeMap::from([("members".into(), json!([]))]))?;
    assert_eq!(steps[0]["name"], "initial");
    assert_eq!(snapshot(&state), steps[0]["snapshot"]);

    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    for (index, name, operation) in [
        (0, "initial", &inspect),
        (1, "insert", &insert),
        (2, "reinsert", &insert),
        (3, "remove", &remove),
        (4, "absentRemove", &remove),
    ] {
        assert_eq!(steps[index]["name"], name);
        let before = state.clone();
        let execution = prepare(&operation.0, &inputs(&[]), &state, parameters, address)?;
        assert_eq!(
            check(&execution, &operation.1)?,
            execution.activity_schedule
        );
        let returns = execution.returns_json();
        assert_eq!(
            json!([returns["containsMember"], returns["memberCount"]]),
            steps[index]["result"],
            "{name} bound result",
        );
        state = execution.after.state;
        assert_eq!(
            snapshot(&state),
            steps[index]["snapshot"],
            "{name} exact Set state"
        );
        if matches!(name, "initial" | "reinsert" | "absentRemove") {
            assert_eq!(state, before, "{name} must preserve native state");
        }
    }

    let before_invalid = state.clone();
    refused(
        prepare(&insert.0, &inputs(&[7]), &state, parameters, address),
        "invalid input 'memberValue': byte input length mismatch",
    );
    assert_eq!(
        state, before_invalid,
        "wrong-width input must reject before write"
    );

    let mut changed = inspect.0.clone();
    changed.returns[0].expression = Expr::Bool { value: true };
    let altered = prepare(&changed, &inputs(&[]), &state, parameters, address)?;
    assert_eq!(altered.returns_json()["containsMember"], json!(true));
    refused_in(
        "changed bound result must reject",
        altered.preimage.check(inspect.1.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh selected-profile ZeroWidthSet artifacts and pinned Compact output"]
fn zero_width_set_member_snapshot_abi_matches_compact_and_rejects_tampering() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_ZERO_WIDTH_SET_DIR")?);
    let oracle: Json =
        serde_json::from_slice(&fs::read(std::env::var("NOCTIUM_ZERO_WIDTH_SET_COMPACT")?)?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    let steps = oracle["steps"]
        .as_array()
        .expect("pinned Compact lifecycle");
    assert_eq!(steps.len(), 5);
    let read = fixture(&directory, "readMember")?;
    let add = fixture(&directory, "addMember")?;
    let delete = fixture(&directory, "deleteMember")?;
    let plan = fs::read(directory.join("ZeroWidthSet.readMember.impact.json"))?;
    let plan_sha256 = artifacts::digest(&plan);
    let mut state = create_state(&read.0, &BTreeMap::from([("members".into(), json!([]))]))?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let empty_key = json!({"kind":"bytes","values":[]});

    for (index, operation) in [None, Some(&add), Some(&add), Some(&delete), Some(&delete)]
        .into_iter()
        .enumerate()
    {
        if let Some((effect_plan, relation)) = operation {
            let prepared = prepare(effect_plan, &inputs(&[]), &state, parameters, address)?;
            assert_eq!(check(&prepared, relation)?, prepared.activity_schedule);
            state = prepared.after.state;
        }
        assert_eq!(snapshot(&state), steps[index]["snapshot"]);
        let before = state.clone();
        let inspected = prepare(&read.0, &inputs(&[]), &state, parameters, address)?;
        assert_eq!(check(&inspected, &read.1)?, inspected.activity_schedule);
        assert_eq!(
            inspected.after.state, before,
            "readMember must leave tagged state unchanged"
        );
        assert_eq!(
            json!([
                inspected.returns_json()["containsMember"],
                inspected.returns_json()["memberCount"]
            ]),
            steps[index]["result"]
        );

        let bytes = tagged_snapshot(state.clone());
        let request = json!({
            "abiVersion": 1,
            "planSha256": plan_sha256.clone(),
            "stateSha256": artifacts::digest(&bytes),
            "name": "members", "keys": [], "key": empty_key.clone(),
        });
        let (status, output) = set_member_abi(&plan, &bytes, request.clone());
        assert_eq!(status, OK);
        assert_eq!(
            output.unwrap(),
            json!({"abiVersion":1,"kind":"setMember",
            "member":steps[index]["result"][0]})
        );
        assert_eq!(
            tagged_snapshot(state.clone()),
            bytes,
            "ABI read changed supplied state"
        );
        if index == 1 {
            let mut wrong_key = request.clone();
            wrong_key["key"] = json!({"kind":"bytes","values":[7]});
            assert_eq!(set_member_abi(&plan, &bytes, wrong_key).0, INVALID_ARGUMENT);

            let mut wrong_digest = request;
            wrong_digest["stateSha256"] = json!("0".repeat(64));
            assert_eq!(
                set_member_abi(&plan, &bytes, wrong_digest).0,
                INVALID_ARGUMENT
            );
        }
    }
    assert_eq!(
        steps
            .iter()
            .map(|step| step["result"][0].as_bool().unwrap())
            .collect::<Vec<_>>(),
        [false, true, true, false, false]
    );
    let bad_marker = HashMap::new().insert(
        AlignedValue::from([0u8; 0]),
        StateValue::Cell(Sp::new(noctium_runtime::field_value(Fr::from(1u64)))),
    );
    let changed = tagged_snapshot(ChargedState::new(StateValue::Array(
        vec![StateValue::Map(bad_marker)].into(),
    )));
    let _: ContractState<Db> = tagged_deserialize(changed.as_slice())?;
    let request = json!({
        "abiVersion": 1,
        "planSha256": plan_sha256,
        "stateSha256": artifacts::digest(&changed),
        "name": "members", "keys": [], "key": empty_key,
    });
    assert_eq!(set_member_abi(&plan, &changed, request).0, INVALID_ARGUMENT);
    Ok(())
}
