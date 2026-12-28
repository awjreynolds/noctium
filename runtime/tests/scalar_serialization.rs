#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{MODULUS, Plan, check, create_state, load_circuit, prepare};
use num_bigint::BigUint;
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn bytes(values: &[u8]) -> Json {
    json!({"kind": "bytes", "values": values})
}

fn serialized(encoding: &[u8]) -> Vec<u8> {
    [&[0, 0], encoding].concat()
}

fn little_endian(value: &BigUint, width: usize) -> Vec<u8> {
    let mut bytes = value.to_bytes_le();
    bytes.resize(width, 0);
    bytes
}

#[test]
#[ignore = "requires fresh ScalarSerialization Lean artifacts"]
fn scalar_serialization_matches_pinned_reference_and_native_checks() -> Result<()> {
    let output = PathBuf::from(std::env::var("NOCTIUM_SERIALIZATION_ARTIFACTS")?);
    let plan: Plan = serde_json::from_slice(&fs::read(
        output.join("ScalarSerialization.Codec.transcode.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        output.join("ScalarSerialization.Codec.transcode.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let run = |inputs: &BTreeMap<String, Json>| {
        prepare(
            &plan,
            inputs,
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };

    let field_modulus: BigUint = MODULUS.parse()?;
    let secp256k1_order: BigUint =
        "115792089237316195423570985008687907852837564279074904382605163141518161494337".parse()?;
    let expected_field = serialized(&little_endian(&(&field_modulus - 1u8), 34));
    let expected_scalar = serialized(&little_endian(&(&secp256k1_order - 1u8), 32));
    let mut field_tail = expected_field.clone();
    field_tail[35] = 1;
    let inputs = BTreeMap::from([
        ("flagFrame".into(), bytes(&[0, 0, 1, 0, 0])),
        ("countFrame".into(), bytes(&[0, 0, 44, 1, 0])),
        ("fieldFrame".into(), bytes(&expected_field)),
        ("scalarFrame".into(), bytes(&expected_scalar)),
        ("byteFrame".into(), bytes(&[0, 0, 12, 42, 0])),
    ]);
    let valid = run(&inputs)?;
    check(&valid, &circuit)?;
    assert_eq!(
        valid.returns_json(),
        BTreeMap::from([
            ("flagEncoding".into(), bytes(&[0, 0, 1, 0, 0])),
            ("countEncoding".into(), bytes(&[0, 0, 44, 1, 0, 0])),
            ("fieldEncoding".into(), bytes(&expected_field)),
            ("scalarEncoding".into(), bytes(&expected_scalar)),
            ("bytesEncoding".into(), bytes(&[0, 0, 12, 42, 0, 0, 0])),
        ])
    );
    let noncanonical = serialized(&little_endian(&field_modulus, 34));
    let other_version = [&[0, 1], &expected_scalar[2..]].concat();
    for (name, input, reason) in [
        (
            "flagFrame",
            bytes(&[0, 0, 2, 0, 0]),
            "unsigned value outside declared type",
        ),
        (
            "flagFrame",
            bytes(&[1, 0, 1, 0, 0]),
            "helper assertion failed",
        ),
        (
            "countFrame",
            bytes(&[0, 0, 45, 1, 0]),
            "unsigned value outside declared type",
        ),
        (
            "fieldFrame",
            bytes(&noncanonical),
            "helper assertion failed",
        ),
        (
            "scalarFrame",
            bytes(&other_version),
            "helper assertion failed",
        ),
        (
            "byteFrame",
            bytes(&[0, 1, 12, 42, 0]),
            "helper assertion failed",
        ),
    ] {
        let mut invalid = inputs.clone();
        invalid.insert(name.into(), input);
        exact::refused(run(&invalid), reason);
    }

    let scalar_order = serialized(&little_endian(&secp256k1_order, 32));
    for (case, name, input) in [
        ("flag tail", "flagFrame", vec![0, 0, 1, 0, 1]),
        ("count tail", "countFrame", vec![0, 0, 44, 1, 1]),
        ("field tail", "fieldFrame", field_tail),
        ("byte tail", "byteFrame", vec![0, 0, 12, 42, 1]),
        ("scalar order", "scalarFrame", scalar_order),
    ] {
        let mut invalid = inputs.clone();
        invalid.insert(name.into(), bytes(&input));
        refused_in(case, run(&invalid), "helper assertion failed");
    }

    let mut zero = inputs;
    zero.insert("fieldFrame".into(), bytes(&[0; 36]));
    zero.insert("scalarFrame".into(), bytes(&[0; 34]));
    let mut execution = run(&zero)?;
    check(&execution, &circuit)?;
    let returns = execution.returns_json();
    assert_eq!(returns["scalarEncoding"], bytes(&[0; 34]));
    assert_eq!(returns["fieldEncoding"], bytes(&[0; 36]));

    // Change only the private Native frame, keeping the same residue and public bytes.
    execution.preimage.private_transcript[10..46].copy_from_slice(
        &noncanonical
            .iter()
            .map(|byte| Fr::from(*byte as u64))
            .collect::<Vec<_>>(),
    );
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    Ok(())
}
