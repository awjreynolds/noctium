#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::{
    CheckedCircuit, Db, Plan, artifacts as artifact_tools, check,
    collection_ffi::noctium_ledger_cell_get,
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
use std::{
    collections::BTreeMap,
    fs::File,
    path::{Path, PathBuf},
};
use storage::arena::Sp;
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

fn artifacts() -> PathBuf {
    PathBuf::from(
        std::env::var_os("NOCTIUM_OPAQUE_CELLS_DIR")
            .expect("set fresh OpaqueCells outputs in NOCTIUM_OPAQUE_CELLS_DIR"),
    )
}

fn fixture(directory: &Path, entry: &str) -> (Plan, CheckedCircuit) {
    let stem = format!("OpaqueCells.{entry}");
    let plan = serde_json::from_slice(
        &std::fs::read(directory.join(format!("{stem}.impact.json"))).unwrap(),
    )
    .unwrap();
    let circuit =
        load_circuit(File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, circuit)
}

fn write_inputs(text: &str, bytes: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "nextText".into(),
            json!({"kind":"opaqueString", "value":text}),
        ),
        (
            "nextBytes".into(),
            json!({"kind":"opaqueBytes", "values":bytes}),
        ),
    ])
}

fn compressed_text(bytes: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(bytes)]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .expect("canonical opaque Compress value")
}

fn compressed_bytes(bytes: &[u8]) -> AlignedValue {
    let mut atom = bytes.to_vec();
    if !atom.is_empty() {
        atom.push(1);
    }
    compressed_text(&atom)
}

struct Snapshot {
    plan: Vec<u8>,
    state: Vec<u8>,
}

impl Snapshot {
    fn new(plan: Vec<u8>, state: ChargedState<Db>) -> Self {
        let contract = ContractState::<Db> {
            data: state,
            ..Default::default()
        };
        let mut snapshot = Vec::new();
        tagged_serialize(&contract, &mut snapshot).expect("tagged Cell snapshot");
        Self {
            plan,
            state: snapshot,
        }
    }

    fn get(&self, name: &str, state_sha256: &str) -> Result<Json, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifact_tools::digest(&self.plan),
            "stateSha256": state_sha256,
            "name": name,
            "keys": [],
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_cell_get(
                request.as_ptr(),
                request.len(),
                self.plan.as_ptr(),
                self.plan.len(),
                self.state.as_ptr(),
                self.state.len(),
                &mut token,
            )
        };
        if status != OK {
            assert_eq!(token, 0, "rejected snapshot produced a result token");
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

    fn cell_get(&self, name: &str) -> Result<Json, i32> {
        self.get(name, &artifact_tools::digest(&self.state))
    }
}

fn assert_cell(state: &ChargedState<Db>, plan: &Plan, name: &str, expected: &[u8]) {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected native root state cells");
    };
    let slot = plan
        .state
        .iter()
        .position(|declaration| declaration.name == name)
        .expect("opaque cell declaration");
    let StateValue::Cell(value) = slots.get(slot).expect("opaque cell slot") else {
        panic!("expected one root Cell");
    };
    let expected = if name == "bytes" {
        compressed_bytes(expected)
    } else {
        compressed_text(expected)
    };
    assert_eq!(**value, expected);
}

fn assert_read(
    execution: &noctium_runtime::Execution,
    return_name: &str,
    expected_json: Json,
    expected_bytes: &[u8],
) {
    assert_eq!(
        execution.returns_json().get(return_name),
        Some(&expected_json)
    );
    let returns = execution.returns();
    assert_eq!(returns.len(), 1);
    assert_eq!(returns[0].0, return_name);
    assert_eq!(returns[0].1.public_json(), expected_json);

    let mut expected_projection = Vec::new();
    let expected = if return_name == "bytesValue" {
        compressed_bytes(expected_bytes)
    } else {
        compressed_text(expected_bytes)
    };
    expected.value_only_field_repr(&mut expected_projection);
    assert_eq!(expected_projection.len(), 1);
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        expected_projection
    );
}

#[test]
#[ignore = "requires fresh Lean artifacts in NOCTIUM_OPAQUE_CELLS_DIR"]
fn opaque_root_cells_round_trip_and_bind_compress_values() {
    let artifacts = artifacts();
    let (write_plan, write_circuit) = fixture(&artifacts, "store");
    let (text_plan, text_circuit) = fixture(&artifacts, "readText");
    let (bytes_plan, bytes_circuit) = fixture(&artifacts, "readBytes");
    let bytes_plan_bytes = std::fs::read(artifacts.join("OpaqueCells.readBytes.impact.json"))
        .expect("fresh source-emitted readBytes plan");
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let state = create_state(
        &write_plan,
        &BTreeMap::from([
            ("text".into(), json!({"kind":"opaqueString", "value":""})),
            ("bytes".into(), json!({"kind":"opaqueBytes", "values":[]})),
        ]),
    )
    .expect("empty opaque root cells create");
    assert_cell(&state, &write_plan, "text", b"");
    assert_cell(&state, &write_plan, "bytes", b"");
    let empty_snapshot = Snapshot::new(bytes_plan_bytes.clone(), state.clone());
    let empty_snapshot_bytes = empty_snapshot.state.clone();
    assert_eq!(
        empty_snapshot.cell_get("bytes"),
        Ok(json!({
            "abiVersion": 1, "kind": "cell",
            "value": {"kind": "opaqueBytes", "values": []}
        }))
    );
    assert_eq!(empty_snapshot.state, empty_snapshot_bytes);

    let no_inputs = BTreeMap::new();
    let empty_text = prepare(&text_plan, &no_inputs, &state, parameters, address)
        .expect("empty OpaqueString Cell reads");
    check(&empty_text, &text_circuit).expect("empty string read relation checks");
    assert_read(
        &empty_text,
        "textValue",
        json!({"kind":"opaqueString", "value":""}),
        b"",
    );
    let empty_bytes = prepare(&bytes_plan, &no_inputs, &state, parameters, address)
        .expect("empty OpaqueBytes Cell reads");
    check(&empty_bytes, &bytes_circuit).expect("empty bytes read relation checks");
    assert_read(
        &empty_bytes,
        "bytesValue",
        json!({"kind":"opaqueBytes", "values":[]}),
        b"",
    );

    let text = "é\0λ";
    let bytes = [0x00, 0x01, 0xff];
    let before = state.clone();
    let mut stored = prepare(
        &write_plan,
        &write_inputs(text, &bytes),
        &state,
        parameters,
        address,
    )
    .expect("canonical OpaqueString and OpaqueBytes Cell write prepares");
    check(&stored, &write_circuit).expect("opaque Cell write relation checks");
    assert_eq!(state, before);

    let mut expected_input_projection = Vec::new();
    compressed_text(text.as_bytes()).value_only_field_repr(&mut expected_input_projection);
    compressed_bytes(&bytes).value_only_field_repr(&mut expected_input_projection);
    assert_eq!(expected_input_projection.len(), 2);
    for value in expected_input_projection {
        let input_index = stored
            .preimage
            .public_transcript_inputs
            .iter()
            .position(|field| *field == value)
            .expect("opaque Compress input is present in the public operation transcript");
        let original_input = stored.preimage.public_transcript_inputs[input_index];
        stored.preimage.public_transcript_inputs[input_index] = original_input + Fr::from(1u64);
        refused(
            stored.preimage.check(write_circuit.as_ir()),
            "Public transcript input mismatch",
        );
        stored.preimage.public_transcript_inputs[input_index] = original_input;
    }
    let next_state = stored.after.state.clone();
    assert_cell(&next_state, &write_plan, "text", text.as_bytes());
    assert_cell(&next_state, &write_plan, "bytes", &bytes);
    let populated_snapshot = Snapshot::new(bytes_plan_bytes.clone(), next_state.clone());
    let populated_snapshot_bytes = populated_snapshot.state.clone();
    assert_eq!(
        populated_snapshot.cell_get("bytes"),
        Ok(json!({
            "abiVersion": 1, "kind": "cell",
            "value": {"kind": "opaqueBytes", "values": [0, 1, 255]}
        }))
    );
    assert_eq!(populated_snapshot.state, populated_snapshot_bytes);

    let mut encoded_bytes = bytes.to_vec();
    encoded_bytes.push(1);
    let wrong_alignment = AlignedValue::new(
        FabValue(vec![ValueAtom::from(encoded_bytes.as_slice())]),
        Alignment::singleton(AlignmentAtom::Bytes {
            length: encoded_bytes.len() as u32,
        }),
    )
    .expect("valid same-byte non-Compress FAB value");
    assert_eq!(wrong_alignment.value, compressed_bytes(&bytes).value);
    assert_ne!(
        wrong_alignment.alignment,
        compressed_bytes(&bytes).alignment
    );
    let StateValue::Array(populated_slots) = next_state.get_ref() else {
        panic!("expected native root state cells");
    };
    let marker = populated_slots
        .get(2)
        .expect("physical codec marker")
        .clone();
    let without_marker = ChargedState::new(StateValue::Array(
        vec![
            populated_slots.get(0).unwrap().clone(),
            populated_slots.get(1).unwrap().clone(),
        ]
        .into(),
    ));
    let invalid_marker = ChargedState::new(StateValue::Array(
        vec![
            populated_slots.get(0).unwrap().clone(),
            populated_slots.get(1).unwrap().clone(),
            StateValue::Null,
        ]
        .into(),
    ));
    for invalid_state in [without_marker, invalid_marker] {
        let snapshot = Snapshot::new(bytes_plan_bytes.clone(), invalid_state.clone());
        assert_eq!(snapshot.cell_get("bytes"), Err(INVALID_ARGUMENT));
        refused(
            prepare(&bytes_plan, &no_inputs, &invalid_state, parameters, address),
            "codec marker",
        );
    }
    let wrong_state = ChargedState::new(StateValue::Array(
        vec![
            StateValue::Cell(Sp::new(compressed_text(text.as_bytes()))),
            StateValue::Cell(Sp::new(wrong_alignment)),
            marker,
        ]
        .into(),
    ));
    let wrong_snapshot = Snapshot::new(bytes_plan_bytes, wrong_state);
    assert_eq!(wrong_snapshot.cell_get("bytes"), Err(INVALID_ARGUMENT));
    let wrong_digest = "0".repeat(64);
    assert_ne!(
        wrong_digest,
        artifact_tools::digest(&populated_snapshot.state)
    );
    assert_eq!(
        populated_snapshot.get("bytes", &wrong_digest),
        Err(INVALID_ARGUMENT)
    );

    let text_read = prepare(&text_plan, &no_inputs, &next_state, parameters, address)
        .expect("stored OpaqueString Cell reads");
    check(&text_read, &text_circuit).expect("string read relation checks");
    assert_read(
        &text_read,
        "textValue",
        json!({"kind":"opaqueString", "value":text}),
        text.as_bytes(),
    );
    let mut altered_text = text_read;
    let last_text = altered_text
        .preimage
        .public_transcript_outputs
        .last_mut()
        .expect("string Compress proof output");
    *last_text = *last_text + Fr::from(1u64);
    refused(
        altered_text.preimage.check(text_circuit.as_ir()),
        "Public transcript input mismatch",
    );

    let bytes_read = prepare(&bytes_plan, &no_inputs, &next_state, parameters, address)
        .expect("stored OpaqueBytes Cell reads");
    check(&bytes_read, &bytes_circuit).expect("bytes read relation checks");
    assert_eq!(bytes_read.after.state, next_state);
    assert_eq!(
        Snapshot::new(
            populated_snapshot.plan.clone(),
            bytes_read.after.state.clone()
        )
        .state,
        populated_snapshot_bytes
    );
    assert_read(
        &bytes_read,
        "bytesValue",
        json!({"kind":"opaqueBytes", "values":bytes}),
        &bytes,
    );
    let mut altered_bytes = bytes_read;
    let last_bytes = altered_bytes
        .preimage
        .public_transcript_outputs
        .last_mut()
        .expect("bytes Compress proof output");
    *last_bytes = *last_bytes + Fr::from(1u64);
    refused(
        altered_bytes.preimage.check(bytes_circuit.as_ir()),
        "Public transcript input mismatch",
    );

    let unchanged = next_state.clone();
    refused(
        prepare(
            &write_plan,
            &write_inputs("é\0", &bytes),
            &next_state,
            parameters,
            address,
        ),
        "invalid input 'nextText': opaque string has trailing zero bytes",
    );
    let trailing = prepare(
        &write_plan,
        &write_inputs(text, &[0x41, 0x00]),
        &next_state,
        parameters,
        address,
    )
    .expect("logical trailing zero is accepted through the suffix codec");
    check(&trailing, &write_circuit).expect("trailing-zero write relation checks");
    assert_cell(&trailing.after.state, &write_plan, "bytes", &[0x41, 0x00]);
    let read_trailing = prepare(
        &bytes_plan,
        &no_inputs,
        &trailing.after.state,
        parameters,
        address,
    )
    .expect("trailing-zero bytes read back");
    check(&read_trailing, &bytes_circuit).expect("trailing-zero read relation checks");
    assert_read(
        &read_trailing,
        "bytesValue",
        json!({"kind":"opaqueBytes", "values":[0x41,0]}),
        &[0x41, 0],
    );
    assert_eq!(next_state, unchanged);
}
