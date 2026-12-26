//! Which circuit files the runtime reads.
use noctium_runtime::load_circuit;
use serde_json::{Value as Json, json};

fn circuit(version: [u8; 2], instructions: Json) -> Json {
    json!({
        "version": {"major": version[0], "minor": version[1]},
        "inputs": [], "outputs": [], "do_communications_commitment": true,
        "instructions": instructions,
    })
}

fn error(circuit: &Json) -> String {
    load_circuit(circuit.to_string().as_bytes())
        .unwrap_err()
        .to_string()
}

#[test]
fn only_version_4_0_is_read() {
    load_circuit(circuit([4, 0], json!([])).to_string().as_bytes()).unwrap();
    for version in [[2, 0], [3, 2], [3, 3], [4, 1], [5, 0]] {
        assert_eq!(
            error(&circuit(version, json!([]))),
            format!("Unhandled version: {}.{}", version[0], version[1])
        );
    }
}

#[test]
fn circuits_that_check_other_proofs_are_refused() {
    let refused = "this runtime does not support circuits that check other proofs";
    let mut with_key = circuit([4, 0], json!([]));
    with_key["inner_vks"] = json!([[1, 2, 3]]);
    assert_eq!(error(&with_key), refused);
    for instruction in [
        json!({"op": "inner_proof", "guard": "0x01", "output": "%proof"}),
        json!({"op": "prepare_verification", "guard": "0x01", "vk_hash": "00", "instance": [],
            "proof": "%proof", "output": "%accumulator"}),
        json!({"op": "accumulate", "inputs": ["%a", "%b"], "output": "%c"}),
        json!({"op": "verify_accumulator", "input": "%c"}),
    ] {
        assert_eq!(error(&circuit([4, 0], json!([instruction]))), refused);
    }
}
