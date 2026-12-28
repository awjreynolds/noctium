#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignValue};
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
use num_bigint::BigUint;
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn little_endian(value: &BigUint, width: usize) -> Vec<u8> {
    let mut bytes = value.to_bytes_le();
    bytes.resize(width, 0);
    bytes
}

fn serialized(value: &[u8]) -> Vec<u8> {
    [&[0, 0], value].concat()
}

fn byte_input(bytes: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([("frame".into(), json!({"kind":"bytes","values":bytes}))])
}

fn byte_result(bytes: &[u8]) -> Json {
    json!({"kind":"bytes","values":bytes})
}

#[test]
#[ignore = "requires fresh P256WireRoles artifacts and pinned Compact output"]
fn p256_wire_roles_refuse_at_scalar_modulus_and_bind_outputs() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_P256_WIRE_ROLES_DIR")?);
    let oracle: Json = serde_json::from_slice(&fs::read(std::env::var(
        "NOCTIUM_P256_WIRE_ROLES_COMPACT",
    )?)?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    let plan_bytes = fs::read(directory.join("P256WireRoles.roundTrip.impact.json"))?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit_bytes = fs::read(directory.join("P256WireRoles.roundTrip.zkir"))?;
    let circuit = load_circuit(circuit_bytes.as_slice())?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let base_modulus = BigUint::parse_bytes(
        b"ffffffff00000001000000000000000000000000ffffffffffffffffffffffff",
        16,
    )
    .unwrap();
    let scalar_modulus = BigUint::parse_bytes(
        b"ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        16,
    )
    .unwrap();
    assert_eq!(oracle["baseModulus"], base_modulus.to_str_radix(10));
    assert_eq!(oracle["scalarModulus"], scalar_modulus.to_str_radix(10));
    let base_type = ForeignType::new(ForeignFamily::Secp256r1, ForeignRole::Base);
    let scalar_type = ForeignType::new(ForeignFamily::Secp256r1, ForeignRole::Scalar);
    let cases = [
        ("scalarModulus", scalar_modulus.clone(), true, false),
        (
            "scalarModulusPlusOne",
            &scalar_modulus + BigUint::from(1u8),
            true,
            false,
        ),
    ];
    assert_eq!(oracle["cases"].as_array().unwrap().len(), cases.len());
    for (index, (name, value, base_host_accepts, scalar_host_accepts)) in
        cases.into_iter().enumerate()
    {
        let encoding = little_endian(&value, 32);
        let input = serialized(&encoding);
        let expected_base = serialized(&little_endian(&(&value % &base_modulus), 32));
        let expected_scalar = serialized(&little_endian(&(&value % &scalar_modulus), 33));
        let reference = &oracle["cases"][index];
        assert_eq!(reference["name"], name);
        assert_eq!(reference["input"], json!(input));
        assert_eq!(reference["baseBytes"], json!(expected_base));
        assert_eq!(reference["scalarBytes"], json!(expected_scalar));
        assert_eq!(expected_scalar.len(), 35);
        assert_eq!(expected_scalar[34], 0);

        for (ty, accepts) in [
            (base_type, base_host_accepts),
            (scalar_type, scalar_host_accepts),
        ] {
            let decoded = ForeignValue::from_bytes(ty, &encoding);
            if accepts {
                decoded?;
            } else {
                exact::refused(decoded, "foreign bytes are not canonical");
            }
        }
        refused(
            prepare(
                &plan,
                &byte_input(&input),
                &state,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            ),
            "helper assertion failed",
        );
        let canonical = &scalar_modulus - BigUint::from(index + 1);
        let expected_base = serialized(&little_endian(&canonical, 32));
        let expected_scalar = serialized(&little_endian(&canonical, 33));
        let invalid = input;
        let input = expected_base.clone();
        let execution = prepare(
            &plan,
            &byte_input(&input),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json()["baseBytes"],
            byte_result(&expected_base)
        );
        assert_eq!(
            execution.returns_json()["scalarBytes"],
            byte_result(&expected_scalar)
        );
        assert_eq!(execution.after.state, state);
        let mut preimage = execution.preimage.clone();
        assert_eq!(preimage.private_transcript.len(), invalid.len());
        for (slot, byte) in preimage.private_transcript.iter_mut().zip(invalid) {
            *slot = transient_crypto::curve::Fr::from(u64::from(byte));
        }
        refused(preimage.check(circuit.as_ir()), "Failed direct assertion");
        if index == 1 {
            let mut changed = plan.clone();
            let output = &mut changed.returns[0];
            assert_eq!(output.name, "baseBytes");
            output.expression = Expr::BytesLiteral {
                length: 34,
                values: vec![0; 34],
            };
            let altered = prepare(
                &changed,
                &byte_input(&input),
                &state,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )?;
            assert_ne!(
                altered.returns_json()["baseBytes"],
                byte_result(&expected_base)
            );
            assert_ne!(
                altered.preimage.communications_commitment,
                execution.preimage.communications_commitment
            );
            refused(
                altered.preimage.check(circuit.as_ir()),
                "Communications commitment mismatch",
            );
        }
    }
    let mut other_version = serialized(&little_endian(&scalar_modulus, 32));
    other_version[1] = 1;
    assert_eq!(oracle["otherVersionRejected"], true);
    refused(
        prepare(
            &plan,
            &byte_input(&other_version),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "helper assertion failed",
    );
    let short = serialized(&little_endian(&scalar_modulus, 32));
    assert_eq!(oracle["rejectedInputWidth"], 33);
    assert_eq!(oracle["rejectedScalarSerializeWidth"], 33);
    refused(
        prepare(
            &plan,
            &byte_input(&short[1..]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "invalid input 'frame': byte input length mismatch",
    );
    println!(
        "{}",
        json!({
            "fixture":"P256WireRoles.roundTrip",
            "planSha256":hex::encode(Sha256::digest(&plan_bytes)),
            "circuitSha256":hex::encode(Sha256::digest(&circuit_bytes)),
            "baseModulus":base_modulus.to_str_radix(10),
            "scalarModulus":scalar_modulus.to_str_radix(10),
            "cases":oracle["cases"],
            "shortInputRejected":true,
            "changedResultRejected":true,
        })
    );
    Ok(())
}
