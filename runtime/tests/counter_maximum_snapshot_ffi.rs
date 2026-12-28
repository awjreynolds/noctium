#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    Db, Plan, artifacts, check, collection_ffi::noctium_ledger_counter_get, load_circuit,
    native_ffi, prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use refusal::refused_in;
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, path::PathBuf};
use storage::{arena::Sp, storage::HashMap};

fn inputs(plan: &Plan) -> BTreeMap<String, Value> {
    plan.circuit
        .inputs
        .iter()
        .map(|input| {
            let value = match input.name.as_str() {
                "owner" => json!({"kind":"bytes","values":vec![4u8; 32]}),
                "spender" => json!({"kind":"bytes","values":vec![7u8; 32]}),
                "amount" => json!("1"),
                "enabled" => json!(true),
                other => panic!("unexpected CounterAmounts input {other}"),
            };
            (input.name.clone(), value)
        })
        .collect()
}

fn counter(value: u64) -> StateValue<Db> {
    StateValue::Cell(Sp::new(AlignedValue::from(value)))
}

fn two_parent_state(selected: u64) -> ChargedState<Db> {
    let spenders = HashMap::new()
        .insert(AlignedValue::from([7u8; 32]), counter(selected))
        .insert(AlignedValue::from([9u8; 32]), counter(9));
    let owners = HashMap::new().insert(AlignedValue::from([4u8; 32]), StateValue::Map(spenders));
    ChargedState::new(StateValue::Array(
        vec![counter(10), StateValue::Map(owners)].into(),
    ))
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

fn bytes32_key(value: u8) -> Value {
    json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![value;32]}})
}

struct Snapshot<'a> {
    plan: &'a [u8],
    state: Vec<u8>,
}

impl Snapshot<'_> {
    fn read(&self, name: &str, keys: Vec<Value>, digest: Option<&str>) -> Result<Value, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(self.plan),
            "stateSha256": digest.unwrap_or(&artifacts::digest(&self.state)),
            "name": name,
            "keys": keys,
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_counter_get(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status != native_ffi::OK {
            assert_eq!(token, 0, "failed C read returned a result token");
            return Err(status);
        }

        let mut length = 0;
        assert_eq!(
            unsafe { native_ffi::noctium_native_result_length(token, &mut length) },
            native_ffi::OK
        );
        let mut output = vec![0; length];
        let mut written = 0;
        assert_eq!(
            unsafe {
                native_ffi::noctium_native_result_copy(
                    token,
                    output.as_mut_ptr(),
                    output.len(),
                    &mut written,
                )
            },
            native_ffi::OK
        );
        assert_eq!(written, length);
        assert_eq!(
            native_ffi::noctium_native_result_free(token),
            native_ffi::OK
        );
        Ok(serde_json::from_slice(&output).unwrap())
    }
}

fn assert_reads(snapshot: &Snapshot<'_>, expected: &Value) {
    for (name, keys, expected_value) in [
        ("total", vec![], &expected["total"]),
        (
            "epochs",
            vec![bytes32_key(4), bytes32_key(7)],
            &expected["selected"],
        ),
        (
            "epochs",
            vec![bytes32_key(4), bytes32_key(9)],
            &expected["sibling"],
        ),
    ] {
        assert_eq!(
            snapshot.read(name, keys, None),
            Ok(json!({"abiVersion":1,"kind":"counter","value":expected_value})),
            "C snapshot read {name}"
        );
    }
}

#[test]
#[ignore = "requires fresh CounterAmounts Ledger 10.1.0.0-rc.2 / ZKIR 4.0.0-rc.2 outputs and Compact oracle"]
fn two_parent_counter_maximum_and_rollback_match_compact_snapshot() {
    assert_eq!(native_ffi::INVALID_ARGUMENT, 1);
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_COUNTER_AMOUNTS_DIR").expect("set fresh CounterAmounts artifact path"),
    );
    let oracle_path = PathBuf::from(
        env::var_os("NOCTIUM_COUNTER_MAXIMUM_ORACLE_PATH").expect("set fresh Compact oracle path"),
    );
    let oracle: Value = serde_json::from_slice(&std::fs::read(oracle_path).unwrap()).unwrap();
    assert_eq!(oracle["compiler"], "Compact 0.38.0");
    assert_eq!(
        oracle["nestedOverflow"]["accepted"],
        json!({
            "total":"11", "selected":u64::MAX.to_string(), "sibling":"9"
        })
    );
    assert_eq!(
        oracle["nestedOverflow"]["before"],
        json!({
            "total":"10", "selected":u64::MAX.to_string(), "sibling":"9"
        })
    );
    assert_eq!(oracle["nestedOverflow"]["rejected"], true);
    assert_eq!(oracle["nestedOverflow"]["completeStatePreserved"], true);

    let plan_bytes = std::fs::read(directory.join("CounterAmounts.apply.impact.json")).unwrap();
    let plan: Plan = serde_json::from_slice(&plan_bytes).unwrap();
    let circuit = load_circuit(
        std::fs::read(directory.join("CounterAmounts.apply.zkir"))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    let start = two_parent_state(u64::MAX - 1);
    let execution = prepare(
        &plan,
        &inputs(&plan),
        &start,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    check(&execution, &circuit).unwrap();
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("totalValue".into(), json!("11")),
            ("epochValue".into(), json!(u64::MAX.to_string())),
        ])
    );
    let accepted_state = execution.after.state;
    let accepted_bytes = tagged(accepted_state.clone());
    let accepted = Snapshot {
        plan: &plan_bytes,
        state: accepted_bytes.clone(),
    };
    assert_reads(&accepted, &oracle["nestedOverflow"]["accepted"]);
    assert_eq!(
        accepted.state, accepted_bytes,
        "reads changed the accepted tagged bytes"
    );
    assert_eq!(tagged(accepted_state), accepted_bytes);

    let overflow_state = two_parent_state(u64::MAX);
    let before = tagged(overflow_state.clone());
    refused_in(
        "selected nested Counter overflow must reject",
        prepare(
            &plan,
            &inputs(&plan),
            &overflow_state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        ),
        "native state prefix rejected",
    );
    assert_eq!(
        tagged(overflow_state.clone()),
        before,
        "failed call changed tagged state"
    );
    let original = Snapshot {
        plan: &plan_bytes,
        state: before.clone(),
    };
    assert_reads(&original, &oracle["nestedOverflow"]["before"]);
    assert_eq!(
        original.read("epochs", vec![bytes32_key(4), bytes32_key(8)], None),
        Err(native_ffi::INVALID_ARGUMENT)
    );
    assert_eq!(
        original.read(
            "epochs",
            vec![bytes32_key(4), bytes32_key(7)],
            Some(&"0".repeat(64))
        ),
        Err(native_ffi::INVALID_ARGUMENT)
    );
    assert_eq!(
        original.state, before,
        "reads changed original tagged bytes"
    );
    assert_eq!(tagged(overflow_state), before);
}
