#[path = "common/parameters.rs"]
mod parameters;
#[path = "common/refusal.rs"]
mod refusal;

use futures::executor::block_on;
use noctium_runtime::{CheckedCircuit, load_circuit};
use parameters::TestParameters;
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::{borrow::Cow, fs, path::Path};
use transient_crypto::{
    curve::Fr,
    proofs::{KeyLocation, ProofPreimage, Zkir},
};

fn circuit(instructions: Vec<Json>) -> CheckedCircuit {
    let relation = json!({
        "version": noctium_runtime::profile::zkir_version(),
        "inputs": [],
        "outputs": [],
        "do_communications_commitment": false,
        "instructions": instructions,
    });
    load_circuit(relation.to_string().as_bytes()).unwrap()
}

fn check(
    circuit: &CheckedCircuit,
    private: &[u64],
    inputs: &[u64],
    reads: &[u64],
) -> Result<(), String> {
    let fields = |values: &[u64]| values.iter().copied().map(Fr::from).collect::<Vec<_>>();
    ProofPreimage {
        inputs: vec![],
        private_transcript: fields(private),
        public_transcript_inputs: fields(inputs),
        public_transcript_outputs: fields(reads),
        binding_input: Fr::from(42),
        communications_commitment: None,
        key_location: KeyLocation(Cow::Borrowed("raw-circuit-checker")),
        inner_proofs: vec![],
    }
    .check(circuit.as_ir())
    .map(|_| ())
    .map_err(|error| format!("{error:#}"))
}

fn output() -> Json {
    json!({"op": "output", "vals": []})
}

fn private_input(guard: Option<&str>) -> Json {
    json!({"op": "private_input", "guard": guard, "type": "Scalar<BLS12-381>", "output": "%x"})
}

#[test]
fn an_assertion_of_a_value_other_than_one_makes_keys_but_no_statement() {
    let one = circuit(vec![json!({"op": "assert", "cond": "0x01"}), output()]);
    let two = circuit(vec![json!({"op": "assert", "cond": "0x02"}), output()]);
    check(&one, &[], &[], &[]).unwrap();
    refused(check(&two, &[], &[], &[]), "Expected boolean, found");
    assert!(block_on(two.keygen(&TestParameters)).is_ok());
}

#[test]
fn an_output_instruction_does_not_end_the_circuit() {
    let repeated = circuit(vec![output(), output()]);
    check(&repeated, &[], &[], &[]).unwrap();
    assert!(block_on(repeated.keygen(&TestParameters)).is_ok());
    let asserted = circuit(vec![output(), json!({"op": "assert", "cond": "0x00"})]);
    refused(check(&asserted, &[], &[], &[]), "Failed direct assertion");
}

#[test]
fn an_inactive_private_input_does_not_skip_the_next_operation() {
    let inverse = |guard| {
        circuit(vec![
            private_input(guard),
            json!({"op": "inv", "a": "%x", "output": "%inverse"}),
            output(),
        ])
    };
    refused(
        check(&inverse(Some("0x00")), &[], &[], &[]),
        "cannot invert zero",
    );
    check(&inverse(Some("0x01")), &[2], &[], &[]).unwrap();
}

#[test]
fn a_range_check_and_a_comparison_each_reject_a_private_value_above_their_width() {
    let range_check = json!({"op": "constrain_bits", "val": "%x", "bits": 8});
    let comparison =
        json!({"op": "less_than", "a": "%x", "b": "0xff", "bits": 8, "output": "%bit"});
    for instruction in [range_check, comparison] {
        let bounded = circuit(vec![private_input(None), instruction.clone(), output()]);
        check(&bounded, &[255], &[], &[]).unwrap();
        refused_in(
            instruction,
            check(&bounded, &[256], &[], &[]),
            "is not 8-bit",
        );
    }
}

#[test]
#[ignore = "requires the compiled tests/NativeProducerSource.lean"]
fn a_public_boolean_accepts_zero_and_one_only() {
    let directory = std::env::var("NOCTIUM_PUBLIC_BOOLEAN_DIR").unwrap();
    let relation = fs::read(Path::new(&directory).join("publicBoolRoundTrip.zkir")).unwrap();
    let relation = load_circuit(relation.as_slice()).unwrap();
    for value in [0, 1] {
        check(&relation, &[], &[value, value], &[value]).unwrap();
    }
    for (flag, result, reason) in [
        (2, 2, "Expected boolean, found"),
        (1, 0, "Public transcript input mismatch for input 1"),
    ] {
        refused_in(
            format!("flag {flag}, result {result}"),
            check(&relation, &[], &[flag, result], &[flag]),
            reason,
        );
    }
}
