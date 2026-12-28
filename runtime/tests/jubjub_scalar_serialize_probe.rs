#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires fresh JubjubScalarSerializeProbe artifacts"]
fn native_jubjub_scalar_typed_encode_decode_keeps_exact_wire() {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_JUBJUB_SCALAR_SERIALIZE_DIR")
            .expect("set fresh selected-profile source outputs"),
    );
    let plan: Plan = serde_json::from_slice(
        &fs::read(directory.join("JubjubScalarSerializeProbe.roundTrip.impact.json")).unwrap(),
    )
    .unwrap();
    let circuit = load_circuit(
        fs::File::open(directory.join("JubjubScalarSerializeProbe.roundTrip.zkir")).unwrap(),
    )
    .unwrap();
    let state = create_state(&plan, &BTreeMap::new()).unwrap();
    let scalar = json!({"kind":"jubjubScalar","value":"7"});
    let inputs = BTreeMap::from([("scalar".into(), scalar.clone())]);
    let mut execution = prepare(
        &plan,
        &inputs,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .unwrap();
    check(&execution, &circuit).unwrap();

    let mut wire = vec![0u8; 34];
    wire[2] = 7;
    let expected_wire = json!({"kind":"bytes","values":wire});
    let expected: BTreeMap<String, Json> = BTreeMap::from([
        ("encoded".into(), expected_wire.clone()),
        ("restored".into(), scalar),
    ]);
    assert_eq!(execution.returns_json(), expected);
    assert_eq!(execution.returns().len(), 2);
    assert_eq!(execution.returns()[0].1.public_json(), expected_wire);
    assert_eq!(execution.returns()[1].1.public_json(), expected["restored"]);

    let output = execution
        .preimage
        .public_transcript_outputs
        .last_mut()
        .expect("typed round-trip public output");
    *output = *output + Fr::from(1u64);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
}
