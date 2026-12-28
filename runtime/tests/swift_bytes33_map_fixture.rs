use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Db, Execution, Plan, artifacts, check,
    collection_ffi::noctium_ledger_collection_page,
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState};
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, path::Path};

fn tagged(state: ChargedState<Db>) -> Vec<u8> {
    let contract = ContractState::<Db> {
        data: state,
        ..Default::default()
    };
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

fn page(plan: &[u8], state: &[u8], name: &str, offset: usize, digest: &str) -> Result<Value, i32> {
    let request = serde_json::to_vec(&json!({
        "abiVersion": 1, "planSha256": artifacts::digest(plan), "stateSha256": digest,
        "name": name, "keys": [], "offset": offset, "limit": 2,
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
#[ignore = "requires fresh FixedByteCollectionKeys artifacts and pinned Compact output"]
fn swift_bytes33_map_fixture_matches_compact_and_rejects_bad_digest() -> Result<()> {
    check_fixture("../sdk/swift/Tests/NoctiumTests/Fixtures/Bytes33Map")
}

#[test]
#[ignore = "requires fresh FixedByteCollectionKeys artifacts and pinned Compact output"]
fn runtime_bytes33_map_fixture_matches_compact_and_rejects_bad_digest() -> Result<()> {
    check_fixture("tests/fixtures/snapshots/Bytes33Map")
}

fn check_fixture(directory: &str) -> Result<()> {
    let generated = std::env::var("NOCTIUM_FIXED_BYTE_KEYS_DIR")?;
    let generated = Path::new(&generated);
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join(directory);
    let plan = std::fs::read(generated.join("FixedByteGenericCollectionKeys.putWide.impact.json"))?;
    let circuit = load_circuit(std::fs::File::open(
        generated.join("FixedByteGenericCollectionKeys.putWide.zkir"),
    )?)?;
    let parsed: Plan = serde_json::from_slice(&plan)?;
    let names: Vec<_> = parsed
        .state
        .iter()
        .filter(|declaration| declaration.kind.get("map") == Some(&json!(["Bytes<33>", "Native"])))
        .map(|declaration| declaration.name.as_str())
        .collect();
    assert_eq!(names.len(), 1);
    let name = names[0];
    let config: BTreeMap<String, Value> = parsed
        .state
        .iter()
        .map(|declaration| (declaration.name.clone(), json!([])))
        .collect();
    let mut state = create_state(&parsed, &config)?;
    let prefix: Vec<u8> = (1..=32).collect();
    for (suffix, value) in [(128u8, 80u8), (1, 10), (255, 255), (1, 11)] {
        let inputs: BTreeMap<String, Value> = prefix
            .iter()
            .copied()
            .chain(std::iter::once(suffix))
            .enumerate()
            .map(|(index, byte)| (format!("key.{index}"), json!(byte.to_string())))
            .chain([
                ("enabled".into(), json!(true)),
                ("next".into(), json!(value.to_string())),
            ])
            .collect();
        let execution: Execution = prepare(
            &parsed,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        state = execution.after.state;
    }
    let populated = tagged(state);
    if std::env::var_os("NOCTIUM_SWIFT_BYTES33_MAP_FIXTURE_DIR").is_some() {
        std::fs::create_dir_all(&fixture)?;
        std::fs::write(fixture.join("plan.impact.json"), &plan)?;
        std::fs::write(fixture.join("populated.state"), &populated)?;
    }
    assert_eq!(std::fs::read(fixture.join("plan.impact.json"))?, plan);
    assert_eq!(std::fs::read(fixture.join("populated.state"))?, populated);
    let oracle: Value = serde_json::from_slice(&std::fs::read(fixture.join("compact.json"))?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    let expected = oracle["bytes33PageEntries"].as_array().unwrap();
    assert_eq!(expected.len(), 3);
    let digest = artifacts::digest(&populated);
    let first = page(&plan, &populated, name, 0, &digest).unwrap();
    assert_eq!(first["abiVersion"], 1);
    assert_eq!(first["kind"], "map");
    assert_eq!(first["nextOffset"], 2);
    let second = page(&plan, &populated, name, 2, &digest).unwrap();
    assert_eq!(second["nextOffset"], Value::Null);
    let actual: Vec<Value> = [first, second]
        .iter()
        .flat_map(|page| page["entries"].as_array().unwrap())
        .map(|entry| {
            let key = &entry["key"];
            assert_eq!(key["kind"], "bytes");
            assert_eq!(key["values"].as_array().unwrap().len(), 33);
            json!({"key": key["values"], "value": entry["value"]})
        })
        .collect();
    assert_eq!(&actual, expected);
    let end = page(&plan, &populated, name, 3, &digest).unwrap();
    assert_eq!(end["entries"], json!([]));
    assert_eq!(end["nextOffset"], Value::Null);
    assert_eq!(
        page(&plan, &populated, name, 0, &"0".repeat(64)),
        Err(INVALID_ARGUMENT)
    );
    Ok(())
}
