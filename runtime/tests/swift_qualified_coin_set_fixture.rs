#![cfg(feature = "zkir-321")]

use base_crypto::{fab::AlignedValue, hash::HashOutput};
use coin_structure::coin::{Info, Nonce, ShieldedTokenType};
use noctium_runtime::{
    Db, artifacts,
    collection_ffi::noctium_ledger_collection_page,
    field_value,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::curve::Fr;

fn coin(nonce: u8, value: u128) -> AlignedValue {
    AlignedValue::from(
        Info {
            nonce: Nonce(HashOutput([nonce; 32])),
            type_: ShieldedTokenType(HashOutput([1; 32])),
            value,
        }
        .qualify(0),
    )
}

fn snapshot(entries: Vec<(AlignedValue, StateValue<Db>)>) -> Vec<u8> {
    let set = entries
        .into_iter()
        .fold(HashMap::new(), |set, (key, marker)| set.insert(key, marker));
    let mut contract = ContractState::<Db>::default();
    contract.data = ChargedState::new(StateValue::Array(vec![StateValue::Map(set)].into()));
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn page(plan: &[u8], state: &[u8], offset: usize) -> Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion":1,"planSha256":artifacts::digest(plan),
        "stateSha256":artifacts::digest(state),"name":"coinSet","keys":[],
        "offset":offset,"limit":1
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
        assert_eq!(token, 0);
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

#[test]
fn export_and_replay_qualified_coin_set_pages() {
    let mut plan_template: Value = serde_json::from_slice(include_bytes!(
        "../../sdk/swift/Tests/NoctiumTests/Fixtures/RecordSet/plan.impact.json"
    ))
    .unwrap();
    plan_template["state"][0]["name"] = json!("coinSet");
    plan_template["state"][0]["kind"]["tree"]["set"]["composite"] = json!({
        "id":"QualifiedCoinSet.Coin","fields":[
            {"name":"nonce","type":"Bytes<32>"},
            {"name":"color","type":"Bytes<32>"},
            {"name":"value","type":"UIntRange<340282366920938463463374607431768211456>"},
            {"name":"mtIndex","type":"UIntRange<18446744073709551616>"}
        ]
    });
    let plan = serde_json::to_vec(&plan_template).unwrap();
    let empty = snapshot(vec![]);
    let populated = snapshot(vec![
        (coin(2, 5), StateValue::Null),
        (coin(3, 7), StateValue::Null),
    ]);
    let malformed_marker = snapshot(vec![
        (coin(2, 5), StateValue::Null),
        (coin(3, 7), StateValue::Null),
        (
            coin(4, 11),
            StateValue::Cell(Sp::new(field_value(Fr::from(1u64)))),
        ),
    ]);
    let malformed_key = snapshot(vec![
        (coin(2, 5), StateValue::Null),
        (coin(3, 7), StateValue::Null),
        (AlignedValue::from(1u64), StateValue::Null),
    ]);
    let entry = |nonce: u8, value: &str| {
        json!({
            "nonce":{"kind":"bytes","values":vec![nonce;32]},
            "color":{"kind":"bytes","values":vec![1u8;32]},
            "value":value,"mtIndex":"0"
        })
    };
    assert_eq!(
        page(&plan, &empty, 0),
        Ok(json!({"abiVersion":1,"kind":"set","entries":[],"nextOffset":null}))
    );
    assert_eq!(
        page(&plan, &populated, 0),
        Ok(json!({"abiVersion":1,"kind":"set","entries":[entry(2,"5")],"nextOffset":1}))
    );
    assert_eq!(
        page(&plan, &populated, 1),
        Ok(json!({"abiVersion":1,"kind":"set","entries":[entry(3,"7")],"nextOffset":null}))
    );
    assert_eq!(
        page(&plan, &populated, 2),
        Ok(json!({"abiVersion":1,"kind":"set","entries":[],"nextOffset":null}))
    );
    assert_eq!(page(&plan, &malformed_marker, 0), Err(INVALID_ARGUMENT));
    assert_eq!(page(&plan, &malformed_key, 0), Err(INVALID_ARGUMENT));
    if let Ok(directory) = std::env::var("NOCTIUM_SWIFT_COIN_SET_FIXTURE_DIR") {
        let directory = std::path::PathBuf::from(directory);
        assert!(directory.is_absolute());
        std::fs::create_dir_all(&directory).unwrap();
        for (name, bytes) in [
            ("plan.impact.json", &plan),
            ("empty.state", &empty),
            ("populated.state", &populated),
            ("malformed-marker.state", &malformed_marker),
            ("malformed-key.state", &malformed_key),
        ] {
            std::fs::write(directory.join(name), bytes).unwrap();
            println!("{name} {}", artifacts::digest(bytes));
        }
    }
}
