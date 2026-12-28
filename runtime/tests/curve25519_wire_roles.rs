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
use std::{collections::BTreeMap, fs, path::PathBuf};

fn little_endian(value: &BigUint) -> Vec<u8> {
    let mut bytes = value.to_bytes_le();
    bytes.resize(32, 0);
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
#[ignore = "requires fresh Curve25519WireRoles artifacts and pinned Compact output"]
fn curve25519_wire_roles_refuse_at_each_modulus_and_bind_outputs() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_CURVE25519_WIRE_ROLES_DIR")?);
    let oracle: Json = serde_json::from_slice(&fs::read(std::env::var(
        "NOCTIUM_CURVE25519_WIRE_ROLES_COMPACT",
    )?)?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    let plan: Plan = serde_json::from_slice(&fs::read(
        directory.join("Curve25519WireRoles.roundTrip.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("Curve25519WireRoles.roundTrip.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let base_modulus = (BigUint::from(1u8) << 255usize) - BigUint::from(19u8);
    let scalar_modulus = (BigUint::from(1u8) << 252usize)
        + BigUint::parse_bytes(b"27742317777372353535851937790883648493", 10).unwrap();
    assert_eq!(oracle["baseModulus"], base_modulus.to_str_radix(10));
    assert_eq!(oracle["scalarModulus"], scalar_modulus.to_str_radix(10));
    let base_type = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Base);
    let scalar_type = ForeignType::new(ForeignFamily::Curve25519, ForeignRole::Scalar);
    let cases = [
        ("scalarModulus", scalar_modulus.clone(), true, false),
        (
            "scalarModulusPlusOne",
            &scalar_modulus + BigUint::from(1u8),
            true,
            false,
        ),
        ("baseModulus", base_modulus.clone(), false, false),
    ];
    assert_eq!(oracle["cases"].as_array().unwrap().len(), cases.len());
    for (index, (name, value, base_host_accepts, scalar_host_accepts)) in
        cases.into_iter().enumerate()
    {
        let encoding = little_endian(&value);
        let input = serialized(&encoding);
        let expected_base = serialized(&little_endian(&(&value % &base_modulus)));
        let expected_scalar = serialized(&little_endian(&(&value % &scalar_modulus)));
        let reference = &oracle["cases"][index];
        assert_eq!(reference["name"], name);
        assert_eq!(reference["input"], json!(input));
        assert_eq!(reference["baseBytes"], json!(expected_base));
        assert_eq!(reference["scalarBytes"], json!(expected_scalar));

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
        let expected_base = serialized(&little_endian(&canonical));
        let expected_scalar = serialized(&little_endian(&canonical));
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
        if name == "scalarModulusPlusOne" {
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
    let mut other_version = serialized(&little_endian(&scalar_modulus));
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
    let short = serialized(&little_endian(&scalar_modulus));
    assert_eq!(oracle["rejectedLength"], 33);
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
    Ok(())
}
