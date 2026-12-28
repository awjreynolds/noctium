//! Opt-in source conformance against the actually linked native release.
#[path = "common/exact.rs"]
mod exact;
use noctium_runtime::{canonical_field, load_circuit};
use serde_json::Value as Json;
use std::{borrow::Cow, fs, path::PathBuf};
use transient_crypto::proofs::{KeyLocation, ProofPreimage};
#[test]
#[ignore = "requires fresh compiler-generated scalar circuits in NOCTIUM_SCALAR_SOURCE_DIR"]
fn all_adversarial_scalar_cases_run_on_selected_native_pin() {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_SCALAR_SOURCE_DIR").expect("NOCTIUM_SCALAR_SOURCE_DIR"),
    );
    let cases: Vec<Json> =
        serde_json::from_slice(include_bytes!("../../tests/scalars/constraint-cases.json"))
            .unwrap();
    let fields = |values: &Json| -> Vec<_> {
        values
            .as_array()
            .unwrap()
            .iter()
            .map(|v| canonical_field(v.as_str().unwrap()).unwrap())
            .collect()
    };
    for case in cases {
        let circuit = load_circuit(
            fs::File::open(directory.join(format!("{}.zkir", case["circuit"].as_str().unwrap())))
                .unwrap(),
        )
        .unwrap();
        let preimage = ProofPreimage {
            inputs: vec![],
            private_transcript: fields(&case["private"]),
            public_transcript_inputs: fields(&case["publicInputs"]),
            public_transcript_outputs: fields(&case["publicReads"]),
            binding_input: 42u64.into(),
            communications_commitment: None,
            key_location: KeyLocation(Cow::Borrowed("scalar-native-conformance")),
            inner_proofs: vec![],
        };
        let result = preimage.check(circuit.as_ir());
        if !case["accepted"].as_bool().unwrap() {
            let reason = match case["id"].as_str().unwrap() {
                "UINT-ADD-BAD-INPUT-SAME-SUM"
                | "UINT-PRODUCT-BAD-INPUT-ZERO"
                | "SCALAR-CAST-NARROW-FAIL"
                | "UINT-UNUSED-NARROW-REJECT" => "Bit bound failed: 0001 is not 8-bit",
                "UINT-ADD-WRONG-EXPECTED" => "Failed direct assertion",
                "UINT-ADD-WRONG-PUBLIC-RESULT" => {
                    "Public transcript input mismatch for input 1; expected: Some(fd01), computed: Some(fe01)"
                }
                "UINT-PRODUCT-WRONG-RESULT" => {
                    "Public transcript input mismatch for input 0; expected: Some(00fe), computed: Some(01fe)"
                }
                "UINT-SUBTRACT-UNDERFLOW-FIELD-WRAP" | "UINT-UNUSED-UNDERFLOW-REJECT" => {
                    "Bit bound failed: fffffffffefffffffe5bfeff02a4bd5305d8a10908d83933487d9d2953a7ed73 is not 8-bit"
                }
                "SCALAR-CAST-BAD-BOOL" => "Expected boolean, found: 02",
                "SCALAR-DEFAULTS-WRONG-SELECT" => {
                    "Public transcript input mismatch for input 6; expected: Some(07), computed: Some(02)"
                }
                "UINT-ZERO-TYPE-REJECT" | "UINT-BOOL-ZERO-CAST-REJECT" => {
                    "Equality constraint failed: Native(01) != Native(-)"
                }
                "UINT-TOP-WIDTH-REJECT" => {
                    "Bit bound failed: 0000000000000000000000000000000000000000000000000000000000000001 is not 248-bit"
                }
                "UINT-UNUSED-BOOL-WRAPPER-REJECT"
                | "UINT-UNUSED-NATIVE-WRAPPER-REJECT"
                | "UINT-UNUSED-HASH-WRAPPER-REJECT"
                | "UINT-UNUSED-SELECT-WRAPPER-REJECT" => {
                    "Bit bound failed: 00000000fffffffffe5bfeff02a4bd5305d8a10908d83933487d9d2953a7ed73 is not 8-bit"
                }
                id => panic!("unclassified rejection {id}"),
            };
            exact::refused(result, reason);
            assert!(case.get("activityGroups").is_none());
            continue;
        }
        let activity = result.unwrap();
        if let Some(expected) = case.get("activityGroups") {
            assert_eq!(
                activity.len(),
                expected.as_u64().unwrap() as usize,
                "{}",
                case["id"]
            );
        }
    }
}
