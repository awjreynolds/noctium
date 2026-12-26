#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::{
    Db, Plan, artifacts, check, constructor::construct_state, native_ffi::INVALID_ARGUMENT,
    prepare, zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
#[path = "common/cell_snapshot.rs"]
mod cell_snapshot;
use cell_snapshot::Snapshot;
use std::{collections::BTreeMap, fs, path::PathBuf};
use storage::arena::Sp;

fn bytes(values: &[u8]) -> Json {
    json!({"kind":"bytes", "values":values})
}

fn aligned(values: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(values)]),
        Alignment::singleton(AlignmentAtom::Bytes {
            length: values.len() as u32,
        }),
    )
    .unwrap()
}

fn replace_cell(state: &ChargedState<Db>, slot: usize, value: StateValue<Db>) -> ChargedState<Db> {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected source-emitted state array")
    };
    ChargedState::new(StateValue::Array(slots.insert(slot, value).unwrap()))
}

#[test]
#[ignore = "requires fresh selected BytesStorage artifacts in NOCTIUM_BYTE_STORAGE_CELL_C_DIR"]
fn bytes_zero_cell_is_distinct_from_one_byte_zero_in_c_snapshot() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_BYTE_STORAGE_CELL_C_DIR")?);
    let plan_bytes = fs::read(directory.join("BytesStorage.update.impact.json"))?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit = IrSource::load(fs::File::open(directory.join("BytesStorage.update.zkir"))?)?;
    let empty_slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == "emptyCell")
        .unwrap();
    let initial = construct_state(&plan, &BTreeMap::new())?;
    let initial_snapshot = Snapshot::new(plan_bytes.clone(), initial.clone());
    let initial_bytes = initial_snapshot.state.clone();
    assert_eq!(
        initial_snapshot.read("emptyCell"),
        Ok(json!({"abiVersion":1,"kind":"cell","value":bytes(&[])}))
    );
    assert_eq!(
        initial_snapshot.read("oneCell"),
        Ok(json!({"abiVersion":1,"kind":"cell","value":bytes(&[0])}))
    );
    assert_eq!(initial_snapshot.state, initial_bytes);

    let inputs = BTreeMap::from([
        ("owner".into(), json!("1")),
        ("domain".into(), bytes(&[5; 32])),
        ("enabled".into(), json!(true)),
        ("empty0".into(), bytes(&[])),
        ("payload1".into(), bytes(&[7])),
        ("payload31".into(), bytes(&[1; 31])),
        ("payload32".into(), bytes(&[2; 32])),
        ("payload33".into(), bytes(&[3; 33])),
        ("payload1024".into(), bytes(&[4; 1024])),
    ]);
    let mut malformed_input = inputs.clone();
    malformed_input.insert("empty0".into(), bytes(&[0]));
    refused(
        prepare(
            &plan,
            &malformed_input,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        ),
        "invalid input 'empty0': byte input length mismatch",
    );
    assert_eq!(initial_snapshot.state, initial_bytes);

    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(execution.returns_json()["oldEmpty"], bytes(&[]));
    assert_eq!(execution.returns_json()["oldOne"], bytes(&[0]));
    assert_eq!(execution.returns_json()["newEmpty"], bytes(&[]));
    assert_eq!(execution.returns_json()["newOne"], bytes(&[7]));
    assert_eq!(initial_snapshot.state, initial_bytes);

    let updated_snapshot = Snapshot::new(plan_bytes.clone(), execution.after.state.clone());
    let updated_bytes = updated_snapshot.state.clone();
    assert_eq!(
        updated_snapshot.read("emptyCell"),
        Ok(json!({"abiVersion":1,"kind":"cell","value":bytes(&[])}))
    );
    assert_eq!(
        updated_snapshot.read("oneCell"),
        Ok(json!({"abiVersion":1,"kind":"cell","value":bytes(&[7])}))
    );
    assert_eq!(updated_snapshot.state, updated_bytes);

    for bad in [StateValue::Null, StateValue::Cell(Sp::new(aligned(&[0])))] {
        let malformed = Snapshot::new(
            plan_bytes.clone(),
            replace_cell(&execution.after.state, empty_slot, bad),
        );
        let tagged_before = malformed.state.clone();
        assert_eq!(malformed.read("emptyCell"), Err(INVALID_ARGUMENT));
        assert_eq!(malformed.state, tagged_before);
    }
    let stale_digest = "0".repeat(64);
    assert_ne!(stale_digest, artifacts::digest(&updated_snapshot.state));
    assert_eq!(
        updated_snapshot.get("emptyCell", &stale_digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(updated_snapshot.state, updated_bytes);
    Ok(())
}
