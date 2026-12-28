#[path = "common/saved_files.rs"]
mod saved_files;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    Db, Plan, artifacts, check, collection_ffi::noctium_ledger_counter_get, create_state,
    field_value, load_circuit, native_ffi, prepare, profile,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use saved_files::{export_or_compare, swift_fixture};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{
    collections::BTreeMap,
    sync::{Mutex, PoisonError},
};
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::curve::Fr;

static ONE_READ_AT_A_TIME: Mutex<()> = Mutex::new(());

struct Snapshot {
    plan: Vec<u8>,
    state: Vec<u8>,
}

impl Snapshot {
    fn new(kind: Value, state: StateValue<Db>) -> Self {
        let plan = serde_json::to_vec(&json!({
            "schemaVersion": 2,
            "entrypoint": "read",
            "circuit": {"inputs": [], "outputs": [], "sharedBindings": []},
            "reads": [],
            "operations": [],
            "target": profile::NAME,
            "targetProfile": profile::target_json(),
            "stateLayout": noctium_runtime::state_layout::supported_json(),
            "state": [{"name":"count", "kind":kind}],
        }))
        .unwrap();
        let contract = ContractState::<Db> {
            data: ChargedState::new(StateValue::Array(vec![state].into())),
            ..Default::default()
        };
        let mut state_bytes = Vec::new();
        tagged_serialize(&contract, &mut state_bytes).unwrap();
        Self {
            plan,
            state: state_bytes,
        }
    }

    fn request(
        &self,
        name: &str,
        keys: Vec<Value>,
        plan_sha256: &str,
        state_sha256: &str,
    ) -> Vec<u8> {
        serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": plan_sha256,
            "stateSha256": state_sha256,
            "name": name,
            "keys": keys,
        }))
        .unwrap()
    }

    fn call(&self, name: &str, keys: Vec<Value>) -> Result<Value, i32> {
        self.call_with_digests(
            name,
            keys,
            &artifacts::digest(&self.plan),
            &artifacts::digest(&self.state),
        )
    }

    fn call_with_digests(
        &self,
        name: &str,
        keys: Vec<Value>,
        plan_sha256: &str,
        state_sha256: &str,
    ) -> Result<Value, i32> {
        let _turn = ONE_READ_AT_A_TIME
            .lock()
            .unwrap_or_else(PoisonError::into_inner);
        let request = self.request(name, keys, plan_sha256, state_sha256);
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
            assert_eq!(token, 0);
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
        assert_eq!(written, output.len());
        assert_eq!(
            native_ffi::noctium_native_result_free(token),
            native_ffi::OK
        );
        Ok(serde_json::from_slice(&output).unwrap())
    }
}

fn counter(value: u64) -> StateValue<Db> {
    StateValue::Cell(Sp::new(AlignedValue::from(value)))
}

fn counter_schema() -> Value {
    json!({"tree":{"counter":true}})
}

fn bytes32_key(value: u8) -> Value {
    json!({"type":"Bytes<32>","value":{"kind":"bytes","values":vec![value;32]}})
}

fn source_artifact(step: &str, extension: &str) -> Vec<u8> {
    let filename = format!("NativeCounter.{step}.{extension}");
    if let Some(directory) = std::env::var_os("NOCTIUM_COUNTER_SNAPSHOT_SOURCE_DIR") {
        let directory = std::path::Path::new(&directory);
        let directory = if directory.is_absolute() {
            directory.to_path_buf()
        } else {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("..")
                .join(directory)
        };
        return std::fs::read(directory.join(filename)).unwrap();
    }
    match (step, extension) {
        ("bump", "impact.json") => {
            include_bytes!("fixtures/native-counter/321/NativeCounter.bump.impact.json").to_vec()
        }
        ("bump", "zkir") => {
            include_bytes!("fixtures/native-counter/321/NativeCounter.bump.zkir").to_vec()
        }
        ("reduce", "impact.json") => {
            include_bytes!("fixtures/native-counter/321/NativeCounter.reduce.impact.json").to_vec()
        }
        ("reduce", "zkir") => {
            include_bytes!("fixtures/native-counter/321/NativeCounter.reduce.zkir").to_vec()
        }
        ("resetCounters", "impact.json") => {
            include_bytes!("fixtures/native-counter/321/NativeCounter.resetCounters.impact.json")
                .to_vec()
        }
        ("resetCounters", "zkir") => {
            include_bytes!("fixtures/native-counter/321/NativeCounter.resetCounters.zkir").to_vec()
        }
        ("readCounters", "impact.json") => {
            include_bytes!("fixtures/native-counter/321/NativeCounter.readCounters.impact.json")
                .to_vec()
        }
        ("readCounters", "zkir") => {
            include_bytes!("fixtures/native-counter/321/NativeCounter.readCounters.zkir").to_vec()
        }
        _ => unreachable!(),
    }
}

fn source_inputs(plan: &Plan) -> BTreeMap<String, Value> {
    plan.circuit
        .inputs
        .iter()
        .map(|input| {
            let value = match input.name.as_str() {
                "owner" => json!({"kind":"bytes","values":vec![4u8;32]}),
                "spender" => json!({"kind":"bytes","values":vec![7u8;32]}),
                "enabled" => json!(true),
                other => panic!("unexpected NativeCounter input {other}"),
            };
            (input.name.clone(), value)
        })
        .collect()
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

#[test]
fn source_emitted_counter_snapshots_match_compact_getters() {
    let oracle: Value = serde_json::from_str(include_str!(
        "fixtures/native-counter-snapshot/compact-0.38.0.json"
    ))
    .unwrap();
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["snapshots"].as_array().unwrap().len(), 3);

    let bump_plan: Plan = serde_json::from_slice(&source_artifact("bump", "impact.json")).unwrap();
    let mut state = create_state(
        &bump_plan,
        &BTreeMap::from([("total".into(), json!("0")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    let read_plan = source_artifact("readCounters", "impact.json");
    let read: Plan = serde_json::from_slice(&read_plan).unwrap();
    let read_circuit = load_circuit(source_artifact("readCounters", "zkir").as_slice()).unwrap();
    let mut first_snapshot = None;
    let mut saved = vec![("plan.impact.json".to_owned(), read_plan.clone())];

    for (step, expected) in ["bump", "reduce", "resetCounters"]
        .into_iter()
        .zip(oracle["snapshots"].as_array().unwrap())
    {
        assert_eq!(expected["step"], step);
        assert_eq!(expected["readCounters"], expected["ledgerGetters"]);
        let plan: Plan = serde_json::from_slice(&source_artifact(step, "impact.json")).unwrap();
        let circuit = load_circuit(source_artifact(step, "zkir").as_slice()).unwrap();
        let execution = prepare(
            &plan,
            &source_inputs(&plan),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        check(&execution, &circuit).unwrap();
        state = execution.after.state;
        let observed = prepare(
            &read,
            &source_inputs(&read),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        check(&observed, &read_circuit).unwrap();
        assert_eq!(observed.after.state, state);
        assert_eq!(
            observed.returns_json(),
            BTreeMap::from([
                ("totalValue".into(), expected["readCounters"][0].clone()),
                ("epochValue".into(), expected["readCounters"][1].clone()),
            ])
        );

        let snapshot = Snapshot {
            plan: read_plan.clone(),
            state: tagged(state.clone()),
        };
        saved.push((format!("{step}.state"), snapshot.state.clone()));
        for (name, keys, value) in [
            ("total", vec![], expected["ledgerGetters"][0].clone()),
            (
                "epochs",
                vec![bytes32_key(4), bytes32_key(7)],
                expected["ledgerGetters"][1].clone(),
            ),
        ] {
            assert_eq!(
                snapshot.call(name, keys),
                Ok(json!({"abiVersion":1,"kind":"counter","value":value})),
                "{step} {name}"
            );
        }
        if first_snapshot.is_none() {
            first_snapshot = Some(snapshot);
        }
    }

    let files: Vec<(&str, &[u8])> = saved
        .iter()
        .map(|(name, bytes)| (name.as_str(), bytes.as_slice()))
        .collect();
    export_or_compare(
        "NOCTIUM_SWIFT_COUNTER_SNAPSHOT_FIXTURE",
        &swift_fixture("CounterSnapshot"),
        &files,
    );

    let snapshot = first_snapshot.unwrap();
    assert_eq!(
        snapshot.call_with_digests(
            "epochs",
            vec![bytes32_key(4), bytes32_key(7)],
            &artifacts::digest(&snapshot.plan),
            &"0".repeat(64),
        ),
        Err(native_ffi::INVALID_ARGUMENT)
    );
    assert_eq!(
        snapshot.call("epochs", vec![bytes32_key(8), bytes32_key(7)]),
        Err(native_ffi::INVALID_ARGUMENT)
    );
    assert_eq!(
        snapshot.call("epochs", vec![bytes32_key(4), bytes32_key(9)]),
        Err(native_ffi::INVALID_ARGUMENT)
    );
    assert_eq!(
        snapshot.call(
            "epochs",
            vec![json!({"type":"Native","value":"4"}), bytes32_key(7)]
        ),
        Err(native_ffi::INVALID_ARGUMENT)
    );
}

#[test]
fn reads_root_and_nested_counters_as_decimal_strings() {
    for value in [9_007_199_254_740_993, u64::MAX] {
        let snapshot = Snapshot::new(counter_schema(), counter(value));
        assert_eq!(
            snapshot.call("count", vec![]).unwrap(),
            json!({"abiVersion":1,"kind":"counter","value":value.to_string()})
        );
    }

    let key: AlignedValue = [7; 32].into();
    let nested = HashMap::new().insert(key, counter(9_007_199_254_740_993));
    let snapshot = Snapshot::new(
        json!({"tree":{"map":["Bytes<32>",{"counter":true}]}}),
        StateValue::Map(nested),
    );
    assert_eq!(
        snapshot.call("count", vec![bytes32_key(7)]).unwrap(),
        json!({"abiVersion":1,"kind":"counter","value":"9007199254740993"})
    );
}

#[test]
fn rejects_unpinned_wrong_type_missing_and_misaligned_counters() {
    let snapshot = Snapshot::new(counter_schema(), counter(1));
    assert_eq!(snapshot.call("count", vec![]).unwrap()["value"], "1");
    assert_eq!(
        snapshot.call("absent", vec![]),
        Err(native_ffi::INVALID_ARGUMENT)
    );
    assert_eq!(
        snapshot.call_with_digests(
            "count",
            vec![],
            &artifacts::digest(&snapshot.plan),
            &"0".repeat(64),
        ),
        Err(native_ffi::INVALID_ARGUMENT)
    );

    let scalar = Snapshot::new(
        json!({"scalar":"UIntRange<18446744073709551616>"}),
        counter(1),
    );
    assert_eq!(
        scalar.call("count", vec![]),
        Err(native_ffi::INVALID_ARGUMENT)
    );

    let misaligned = Snapshot::new(
        counter_schema(),
        StateValue::Cell(Sp::new(field_value(Fr::from(1u64)))),
    );
    assert_eq!(
        misaligned.call("count", vec![]),
        Err(native_ffi::INVALID_ARGUMENT)
    );

    let nested = Snapshot::new(
        json!({"tree":{"map":["Bytes<32>",{"counter":true}]}}),
        StateValue::Map(HashMap::new().insert(AlignedValue::from([7u8; 32]), counter(1))),
    );
    assert_eq!(
        nested.call("count", vec![bytes32_key(7)]).unwrap()["value"],
        "1"
    );
    assert_eq!(
        nested.call("count", vec![bytes32_key(8)]),
        Err(native_ffi::INVALID_ARGUMENT)
    );
    assert_eq!(
        nested.call("count", vec![json!({"type":"Native","value":"7"})]),
        Err(native_ffi::INVALID_ARGUMENT)
    );
}

#[test]
fn a_counter_read_refuses_a_plan_without_its_state_layout() {
    let snapshot = Snapshot::new(counter_schema(), counter(1));
    assert_eq!(snapshot.call("count", vec![]).unwrap()["value"], "1");
    let mut plan: Value = serde_json::from_slice(&snapshot.plan).unwrap();
    plan.as_object_mut().unwrap().remove("stateLayout").unwrap();
    let unmarked = Snapshot {
        plan: serde_json::to_vec(&plan).unwrap(),
        ..snapshot
    };
    assert_eq!(
        unmarked.call("count", vec![]),
        Err(native_ffi::INVALID_ARGUMENT)
    );
}
