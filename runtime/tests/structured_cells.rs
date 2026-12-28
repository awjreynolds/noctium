#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{Db, Plan, check, create_state, field_decimal, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::fab::AlignedValueExt;

const PLAN: &str = include_str!("fixtures/structured-cells/321/StructuredCells.update.impact.json");
const CIRCUIT: &[u8] = include_bytes!("fixtures/structured-cells/321/StructuredCells.update.zkir");

fn inputs(enabled: bool, amount: u64) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("enabled".into(), json!(enabled)),
        ("amount".into(), json!(amount.to_string())),
    ])
}

fn balance(state: &ChargedState<Db>) -> String {
    let StateValue::Array(array) = state.get_ref() else {
        panic!("expected contract state array");
    };
    let StateValue::Cell(cell) = &*array.get(0).expect("balance cell exists") else {
        panic!("expected balance cell");
    };
    let mut fields = Vec::new();
    cell.value_only_field_repr(&mut fields);
    assert_eq!(fields.len(), 1);
    field_decimal(fields[0])
}

#[test]
fn helper_body_reads_and_writes_guarded_native_cell_state() {
    let (plan, circuit) = if let Some(directory) = std::env::var_os("NOCTIUM_STRUCTURED_CELLS_DIR")
    {
        let artifact = |extension: &str| {
            std::fs::File::open(
                std::path::Path::new(&directory)
                    .join(format!("StructuredCells.update.{extension}")),
            )
            .unwrap()
        };
        (
            serde_json::from_reader(artifact("impact.json")).unwrap(),
            load_circuit(artifact("zkir")).unwrap(),
        )
    } else {
        (
            serde_json::from_str::<Plan>(PLAN).expect("source ledger plan parses"),
            load_circuit(CIRCUIT).expect("source ZKIR parses"),
        )
    };
    let initial = create_state(&plan, &BTreeMap::from([("balance".into(), json!("3"))]))
        .expect("initial balance state parses");
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    let active = prepare(&plan, &inputs(true, 7), &initial, params, address)
        .expect("active helper branch prepares");
    check(&active, &circuit).expect("active helper branch relation checks");
    assert_eq!(balance(&active.after.state), "10");
    assert_eq!(
        active.returns_json(),
        BTreeMap::from([("result".into(), json!("10"))])
    );

    let inactive = prepare(&plan, &inputs(false, 8), &initial, params, address)
        .expect("inactive helper branch skips its narrowing cast and state effects");
    check(&inactive, &circuit).expect("inactive helper branch relation checks");
    assert_eq!(inactive.after.state, initial);
    assert_eq!(balance(&inactive.after.state), "3");
    assert_eq!(
        inactive.returns_json(),
        BTreeMap::from([("result".into(), json!("3"))])
    );

    refused(
        prepare(&plan, &inputs(true, 8), &initial, params, address),
        "unsigned value outside declared type",
    );

    // Only the guard and the reads of the active branch differ from the disabled call.
    let disabled = prepare(&plan, &inputs(false, 7), &initial, params, address)
        .expect("disabled call prepares");
    check(&disabled, &circuit).expect("disabled call relation checks");
    let mut altered_guard = disabled.preimage;
    altered_guard.private_transcript = active.preimage.private_transcript.clone();
    altered_guard.public_transcript_outputs = active.preimage.public_transcript_outputs.clone();
    refused(
        altered_guard.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
}
