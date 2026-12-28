use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use noctium_runtime::{
    Db, Plan, artifacts, check,
    collection_ffi::noctium_ledger_cell_get,
    create_state, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use storage::arena::Sp;

fn compressed(bytes: &[u8]) -> AlignedValue {
    AlignedValue::new(
        FabValue(vec![ValueAtom::from(bytes)]),
        Alignment::singleton(AlignmentAtom::Compress),
    )
    .expect("opaque Compress atom")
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
        let mut bytes = Vec::new();
        tagged_serialize(&contract, &mut bytes).expect("tagged snapshot serialization");
        let decoded: ContractState<Db> =
            tagged_deserialize(bytes.as_slice()).expect("snapshot has valid tagged serialization");
        let mut encoded_again = Vec::new();
        tagged_serialize(&decoded, &mut encoded_again).unwrap();
        assert_eq!(bytes, encoded_again, "snapshot is canonical");
        Self { plan, state: bytes }
    }

    fn get(&self, state_sha256: &str) -> Result<Json, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion": 1,
            "planSha256": artifacts::digest(&self.plan),
            "stateSha256": state_sha256,
            "name": "text",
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

    fn cell_get(&self) -> Result<Json, i32> {
        self.get(&artifacts::digest(&self.state))
    }
}

#[test]
#[ignore = "requires fresh Lean artifacts in NOCTIUM_OPAQUE_CELLS_DIR"]
fn source_emitted_opaque_string_snapshot_preserves_utf8_and_rejects_invalid_bytes() {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_OPAQUE_CELLS_DIR")
            .expect("set fresh OpaqueCells outputs in NOCTIUM_OPAQUE_CELLS_DIR"),
    );
    let plan_bytes = std::fs::read(directory.join("OpaqueCells.readText.impact.json")).unwrap();
    let read_plan: Plan = serde_json::from_slice(&plan_bytes).unwrap();
    let store_plan: Plan = serde_json::from_slice(
        &std::fs::read(directory.join("OpaqueCells.store.impact.json")).unwrap(),
    )
    .unwrap();
    let store_circuit =
        load_circuit(File::open(directory.join("OpaqueCells.store.zkir")).unwrap()).unwrap();
    let read_circuit =
        load_circuit(File::open(directory.join("OpaqueCells.readText.zkir")).unwrap()).unwrap();
    let initial = create_state(
        &store_plan,
        &BTreeMap::from([
            ("text".into(), json!({"kind":"opaqueString", "value":""})),
            ("bytes".into(), json!({"kind":"opaqueBytes", "values":[]})),
        ]),
    )
    .expect("source-declared empty opaque Cells");
    let empty = Snapshot::new(plan_bytes.clone(), initial.clone());
    assert_eq!(
        empty.cell_get(),
        Ok(json!({
            "abiVersion": 1, "kind": "cell",
            "value": {"kind": "opaqueString", "value": ""}
        }))
    );
    let empty_read = prepare(
        &read_plan,
        &BTreeMap::new(),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .expect("source-emitted empty text read");
    check(&empty_read, &read_circuit).expect("empty text read relation");
    assert_eq!(
        empty_read.returns_json()["textValue"],
        json!({"kind":"opaqueString","value":""})
    );

    let text = "é\0λ";
    let expected_bytes = [0xc3, 0xa9, 0x00, 0xce, 0xbb];
    assert_eq!(text.as_bytes(), expected_bytes);
    let stored = prepare(
        &store_plan,
        &BTreeMap::from([
            (
                "nextText".into(),
                json!({"kind":"opaqueString", "value":text}),
            ),
            (
                "nextBytes".into(),
                json!({"kind":"opaqueBytes", "values":[]}),
            ),
        ]),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .expect("source-emitted OpaqueString store");
    check(&stored, &store_circuit).expect("stored text relation");
    let populated_state = stored.after.state.clone();
    let StateValue::Array(slots) = populated_state.get_ref() else {
        panic!("expected root Cell state");
    };
    let StateValue::Cell(value) = slots.get(0).expect("text Cell slot") else {
        panic!("expected text Cell");
    };
    assert_eq!(**value, compressed(&expected_bytes));
    let populated = Snapshot::new(plan_bytes.clone(), populated_state.clone());
    assert_eq!(
        populated.cell_get(),
        Ok(json!({
            "abiVersion": 1, "kind": "cell",
            "value": {"kind": "opaqueString", "value": text}
        }))
    );
    let text_read = prepare(
        &read_plan,
        &BTreeMap::new(),
        &populated_state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .expect("source-emitted populated text read");
    check(&text_read, &read_circuit).expect("populated text read relation");
    assert_eq!(
        text_read.returns_json()["textValue"],
        json!({"kind":"opaqueString","value":text})
    );

    let mut invalid_bytes = expected_bytes;
    invalid_bytes[1] = 0x28;
    assert_eq!(invalid_bytes.len(), expected_bytes.len());
    let error = std::str::from_utf8(&invalid_bytes).unwrap_err();
    assert_eq!((error.valid_up_to(), error.error_len()), (0, Some(1)));
    // Change only the text slot. The other slots include the marker of the byte codec.
    let mut changed: Vec<StateValue<Db>> = slots.iter().map(|slot| (*slot).clone()).collect();
    changed[0] = StateValue::Cell(Sp::new(compressed(&invalid_bytes)));
    let invalid_state = ChargedState::new(StateValue::Array(changed.into()));
    let invalid = Snapshot::new(plan_bytes, invalid_state);
    assert_eq!(invalid.state.len(), populated.state.len());
    assert_ne!(invalid.state, populated.state);
    assert_ne!(
        artifacts::digest(&invalid.state),
        artifacts::digest(&populated.state)
    );
    assert_eq!(invalid.cell_get(), Err(INVALID_ARGUMENT));

    let stale_digest = artifacts::digest(&empty.state);
    assert_ne!(stale_digest, artifacts::digest(&populated.state));
    assert_eq!(populated.get(&stale_digest), Err(INVALID_ARGUMENT));
}
