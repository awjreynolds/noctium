use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan, artifacts, check,
    collection_ffi::noctium_ledger_collection_page,
    create_state, field_value, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, path::Path};
use storage::{arena::Sp, storage::HashMap};
use transient_crypto::curve::Fr;

const COLLECTION: &str = "nlm_512935148750951597_state_0";

fn checked(
    plan: &Plan,
    circuit: &CheckedCircuit,
    inputs: &BTreeMap<String, Value>,
    state: ChargedState<Db>,
) -> Result<ChargedState<Db>> {
    let execution: Execution = prepare(
        plan,
        inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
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

fn page(plan: &[u8], state: &[u8], offset: usize, digest: &str) -> Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "planSha256": artifacts::digest(plan),
        "stateSha256": digest,
        "name": COLLECTION,
        "keys": [],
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

fn malformed_selected_record() -> Vec<u8> {
    // Key 11 is selected by the first page. Its value omits Receipt.active.
    let bad_value = field_value(Fr::from(101u64));
    let first = HashMap::new().insert(
        field_value(Fr::from(11u64)),
        StateValue::Cell(Sp::new(bad_value)),
    );
    tagged(ChargedState::new(StateValue::Array(
        vec![
            StateValue::Map(HashMap::new()),
            StateValue::Map(HashMap::new()),
            StateValue::Map(HashMap::new()),
            StateValue::Map(first),
        ]
        .into(),
    )))
}

#[test]
#[ignore = "requires fresh GenericRecordMap artifacts in NOCTIUM_GENERIC_RECORD_MAP_DIR"]
fn swift_generic_record_map_fixture_matches_compact_and_rejects_bad_pages() -> Result<()> {
    check_fixture("../sdk/swift/Tests/NoctiumTests/Fixtures/GenericRecordMap")
}

#[test]
#[ignore = "requires fresh GenericRecordMap artifacts in NOCTIUM_GENERIC_RECORD_MAP_DIR"]
fn runtime_generic_record_map_fixture_matches_compact_and_rejects_bad_pages() -> Result<()> {
    check_fixture("tests/fixtures/snapshots/GenericRecordMap")
}

fn check_fixture(directory: &str) -> Result<()> {
    let generated = std::env::var("NOCTIUM_GENERIC_RECORD_MAP_DIR")?;
    let generated = Path::new(&generated);
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join(directory);
    let plan = std::fs::read(generated.join("GenericRecordMap.put.impact.json"))?;
    let circuit = load_circuit(std::fs::File::open(
        generated.join("GenericRecordMap.put.zkir"),
    )?)?;
    let parsed: Plan = serde_json::from_slice(&plan)?;
    assert_eq!(parsed.state.len(), 4);
    assert_eq!(parsed.state[3].name, COLLECTION);
    let config: BTreeMap<String, Value> = parsed
        .state
        .iter()
        .map(|state| (state.name.clone(), json!([])))
        .collect();
    let initial = create_state(&parsed, &config)?;
    let insert = |state, key: u8, amount: u16| {
        checked(
            &parsed,
            &circuit,
            &BTreeMap::from([
                ("enabled".into(), json!(true)),
                ("key".into(), json!(key.to_string())),
                ("next.amount".into(), json!(amount.to_string())),
                ("next.active".into(), json!("1")),
            ]),
            state,
        )
    };
    let populated = tagged(insert(insert(initial, 11, 101)?, 12, 303)?);
    let malformed = malformed_selected_record();
    if std::env::var_os("NOCTIUM_SWIFT_GENERIC_RECORD_MAP_FIXTURE_DIR").is_some() {
        std::fs::create_dir_all(&fixture)?;
        std::fs::write(fixture.join("plan.impact.json"), &plan)?;
        std::fs::write(fixture.join("populated.state"), &populated)?;
        std::fs::write(fixture.join("malformed.state"), &malformed)?;
    }
    for (name, expected) in [
        ("plan.impact.json", plan.as_slice()),
        ("populated.state", populated.as_slice()),
        ("malformed.state", malformed.as_slice()),
    ] {
        assert_eq!(
            std::fs::read(fixture.join(name))?,
            expected,
            "{name} changed"
        );
    }
    let oracle: Value = serde_json::from_slice(&std::fs::read(fixture.join("compact.json"))?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    let entries = oracle["entries"].as_array().unwrap();
    assert_eq!(entries.len(), 2);
    let digest = artifacts::digest(&populated);
    for (offset, entry) in entries.iter().enumerate() {
        assert_eq!(
            page(&plan, &populated, offset, &digest),
            Ok(json!({
                "abiVersion":1, "kind":"map", "entries":[entry],
                "nextOffset":(offset == 0).then_some(1),
            }))
        );
    }
    assert_eq!(
        page(&plan, &populated, 2, &digest),
        Ok(json!({
            "abiVersion":1, "kind":"map", "entries":[], "nextOffset":null,
        }))
    );
    assert_eq!(
        page(&plan, &malformed, 0, &artifacts::digest(&malformed)),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        page(&plan, &populated, 0, &artifacts::digest(&malformed)),
        Err(INVALID_ARGUMENT)
    );
    Ok(())
}
