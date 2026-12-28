#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Expr, Plan, artifacts, check,
    collection_ffi::noctium_ledger_list_head,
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
use std::{collections::BTreeMap, fs, path::PathBuf};
use storage::arena::Sp;

fn tagged_snapshot(state: &ChargedState<Db>) -> Result<Vec<u8>> {
    let contract = ContractState::<Db> {
        data: state.clone(),
        ..Default::default()
    };
    let mut snapshot = Vec::new();
    tagged_serialize(&contract, &mut snapshot)?;
    Ok(snapshot)
}

fn c_bytes128_head(plan: &[u8], state: &[u8]) -> std::result::Result<Json, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": artifacts::digest(state),
        "name": "bytes128",
        "keys": [],
    }))
    .unwrap();
    let mut token = u64::MAX;
    let status = unsafe {
        noctium_ledger_list_head(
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
        assert_eq!(token, 0, "rejected List head left a result token");
        return Err(status);
    }
    assert_ne!(token, 0);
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

#[test]
#[ignore = "requires fresh FixedByteListMaybe artifacts and the pinned Compact oracle"]
fn fixed_byte_list_heads_match_typed_compact_maybes() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_FIXED_BYTE_LIST_MAYBE_DIR")?);
    let oracle: Json = serde_json::from_reader(fs::File::open(std::env::var(
        "NOCTIUM_FIXED_BYTE_LIST_MAYBE_COMPACT",
    )?)?)?;
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let load = |entry: &str| -> Result<(Plan, CheckedCircuit)> {
        let stem = format!("FixedByteListMaybe.{entry}");
        Ok((
            serde_json::from_reader(fs::File::open(
                directory.join(format!("{stem}.impact.json")),
            )?)?,
            load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?,
        ))
    };
    let (mut head, head_circuit) = load("head")?;
    let (push, push_circuit) = load("push")?;
    let head_plan = fs::read(directory.join("FixedByteListMaybe.head.impact.json"))?;
    let widths = [1, 32, 128];
    let field_counts: Vec<_> = head
        .return_views
        .iter()
        .map(|view| view.fields.len())
        .collect();
    assert_eq!(json!(field_counts), oracle["nativeOutputFields"]);
    assert_eq!(json!(head.returns.len()), oracle["zkirOutputs"]);

    let address = ContractAddress::default();
    let empty = create_state(
        &head,
        &BTreeMap::from(widths.map(|width| (format!("bytes{width}"), json!([])))),
    )?;
    let added = prepare(
        &push,
        &widths
            .iter()
            .enumerate()
            .map(|(index, width)| {
                (
                    format!("byte{width}"),
                    json!({"kind": "bytes", "values": oracle["populated"][index]["value"]}),
                )
            })
            .collect(),
        &empty,
        &INITIAL_PARAMETERS,
        address,
    )?;
    check(&added, &push_circuit)?;

    let empty_snapshot = tagged_snapshot(&empty)?;
    let populated_snapshot = tagged_snapshot(&added.after.state)?;
    let expected_bytes: Vec<u8> = (0..128)
        .map(|index| ((17 * index + 5) % 256) as u8)
        .collect();
    assert_eq!(oracle["populated"][2]["value"], json!(expected_bytes));
    let empty_c = c_bytes128_head(&head_plan, &empty_snapshot);
    assert_eq!(
        empty_c,
        Ok(json!({"abiVersion": 1, "kind": "listHead", "found": false, "value": null}))
    );
    let populated_c = c_bytes128_head(&head_plan, &populated_snapshot);
    assert_eq!(
        populated_c,
        Ok(json!({
            "abiVersion": 1,
            "kind": "listHead",
            "found": true,
            "value": {"kind": "bytes", "values": expected_bytes},
        }))
    );

    let StateValue::Array(root) = added.after.state.get_ref() else {
        panic!("expected root state array");
    };
    let bytes128_slot = head
        .state
        .iter()
        .position(|declaration| declaration.name == "bytes128")
        .expect("Bytes128 List slot");
    let StateValue::Array(list) = root.get(bytes128_slot).expect("Bytes128 List") else {
        panic!("expected Bytes128 List node");
    };
    let short: [u8; 127] = std::array::from_fn(|index| ((17 * index + 5) % 256) as u8);
    let malformed_list = list
        .insert(0, StateValue::Cell(Sp::new(AlignedValue::from(short))))
        .expect("existing List head slot");
    let malformed_root = root
        .insert(bytes128_slot, StateValue::Array(malformed_list))
        .expect("existing Bytes128 List slot");
    let malformed_snapshot =
        tagged_snapshot(&ChargedState::new(StateValue::Array(malformed_root)))?;
    assert_ne!(
        artifacts::digest(&malformed_snapshot),
        artifacts::digest(&populated_snapshot)
    );
    assert_eq!(
        c_bytes128_head(&head_plan, &malformed_snapshot),
        Err(INVALID_ARGUMENT)
    );
    if let Ok(export) = std::env::var("NOCTIUM_FIXED_BYTE_LIST_MAYBE_EXPORT_DIR") {
        let export = PathBuf::from(export);
        fs::create_dir_all(&export)?;
        fs::write(export.join("empty.state"), &empty_snapshot)?;
        fs::write(export.join("populated.state"), &populated_snapshot)?;
        fs::write(export.join("malformed.state"), &malformed_snapshot)?;
        fs::write(
            export.join("empty.head.json"),
            serde_json::to_vec_pretty(empty_c.as_ref().unwrap())?,
        )?;
        fs::write(
            export.join("populated.head.json"),
            serde_json::to_vec_pretty(populated_c.as_ref().unwrap())?,
        )?;
    }

    for (state, case) in [(&empty, "empty"), (&added.after.state, "populated")] {
        let result = prepare(&head, &BTreeMap::new(), state, &INITIAL_PARAMETERS, address)?;
        check(&result, &head_circuit)?;
        let returns = result.returns_json();
        assert_eq!(returns.len(), 3);
        for (index, width) in widths.iter().enumerate() {
            let expected = &oracle[case][index];
            let view = &returns[&format!("maybe{width}")];
            assert_eq!(view["id"], format!("FixedByteListMaybe.MaybeBytes{width}"));
            assert_eq!(
                view["fields"],
                json!([
                    {"name": "is_some", "value": {"kind": "bool", "value": expected["is_some"]}},
                    {"name": "value", "value": {"kind": "bytes", "values": expected["value"]}},
                ])
            );
        }
    }

    head.returns
        .iter_mut()
        .find(|output| output.name == "maybe32_value_chunk_0")
        .expect("high chunk of the first multi-field byte return")
        .expression = Expr::Constant { value: "0".into() };
    let changed = prepare(
        &head,
        &BTreeMap::new(),
        &added.after.state,
        &INITIAL_PARAMETERS,
        address,
    )?;
    refused(
        changed.preimage.check(head_circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
