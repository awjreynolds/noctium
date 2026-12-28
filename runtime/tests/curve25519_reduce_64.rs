#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use noctium_runtime::{Expr, Plan, artifacts, check, create_state, load_circuit, prepare};
use num_bigint::BigUint;
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;

const PLAN: &[u8] =
    include_bytes!("fixtures/curve25519-reduce-64/321/Curve25519Reduce64.reduce.impact.json");
const CIRCUIT: &[u8] =
    include_bytes!("fixtures/curve25519-reduce-64/321/Curve25519Reduce64.reduce.zkir");
const ORACLE: &str = include_str!("fixtures/curve25519-reduce-64/compact.json");
const LEAN_SOURCE: &[u8] = include_bytes!("../../tests/Curve25519Reduce64.lean");
const COMPACT_SOURCE: &[u8] = include_bytes!("../../tests/compact/Curve25519Reduce64.compact");

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes","values":value})
}

#[test]
fn full_bytes64_reduces_to_curve25519_scalar_and_binds_native_result() -> Result<()> {
    let oracle: Json = serde_json::from_str(ORACLE)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["sourceSha256"], artifacts::digest(COMPACT_SOURCE));
    assert_eq!(
        artifacts::digest(LEAN_SOURCE),
        "1aa8ba90f7276314fffbb1449d516767be7f17151032c115d1b03630cdca6287"
    );
    assert_eq!(
        artifacts::digest(PLAN),
        "a268b2fbc0d2b372671c99b9add769ceaa198d58e4862e9e47f9406d8a95210a"
    );
    assert_eq!(
        artifacts::digest(CIRCUIT),
        "456b21e9d32cf86bfeaa128d5003371f41bf92c3e94035973e6d015851470ce5"
    );

    let plan_json: Json = serde_json::from_slice(PLAN)?;
    assert_eq!(plan_json["target"], "midnight-ledger-10-zkir-4.0.0-rc.2");
    assert_eq!(plan_json["targetProfile"]["ledger"], "10.1.0.0-rc.2");
    assert_eq!(plan_json["targetProfile"]["zkir"], "4.0.0-rc.2");
    let plan: Plan = serde_json::from_slice(PLAN)?;
    let circuit = load_circuit(CIRCUIT)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let modulus = BigUint::parse_bytes(
        oracle["scalarModulusDecimal"].as_str().unwrap().as_bytes(),
        10,
    )
    .unwrap();

    for (name, input) in [
        ("zero", vec![0; 64]),
        ("allFf", vec![255; 64]),
        ("highByte", {
            let mut input = vec![0; 64];
            input[32] = 1;
            input
        }),
    ] {
        let row = &oracle["cases"][name];
        assert_eq!(row["inputHex"], hex::encode(&input));
        let expected = hex::decode(row["resultHex"].as_str().unwrap())?;
        assert_eq!(expected.len(), 32);
        let mut reduced = (BigUint::from_bytes_le(&input) % &modulus).to_bytes_le();
        reduced.resize(32, 0);
        assert_eq!(
            expected, reduced,
            "{name} oracle differs from scalar modulus reduction"
        );

        let arguments = BTreeMap::from([("raw".into(), bytes(&input))]);
        let execution = prepare(
            &plan,
            &arguments,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("reduced".into(), bytes(&expected)),])
        );

        let mut changed_plan = plan.clone();
        let mut changed_bytes = expected.clone();
        changed_bytes[0] ^= 1;
        changed_plan.returns[0].expression = Expr::BytesLiteral {
            length: 32,
            values: changed_bytes,
        };
        let altered = prepare(
            &changed_plan,
            &arguments,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_ne!(altered.returns_json(), execution.returns_json());
        assert_ne!(
            altered.preimage.communications_commitment,
            execution.preimage.communications_commitment
        );
        refused_in(
            format_args!("{name} altered bound result accepted"),
            altered.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }

    // Each position contributes independently, including the top byte.
    for i in 0..64 {
        let mut input = [0u8; 64];
        input[i] = 1;
        let mut expected = ((BigUint::from(1u8) << (8 * i)) % &modulus).to_bytes_le();
        expected.resize(32, 0);
        let execution = prepare(
            &plan,
            &BTreeMap::from([("raw".into(), bytes(&input))]),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        check(&execution, &circuit)?;
        assert_eq!(
            execution.returns_json()["reduced"],
            bytes(&expected),
            "byte {i}"
        );
    }

    assert_eq!(
        oracle["cases"]["allFf"]["resultHex"],
        "000f9c44e31106a447938568a71b0ed065bef517d273ecce3d9a307c1b419903"
    );
    assert_eq!(oracle["shortInputRejected"], true);
    let short = BTreeMap::from([("raw".into(), bytes(&[0; 63]))]);
    refused(
        prepare(
            &plan,
            &short,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        ),
        "invalid input 'raw': byte input length mismatch",
    );
    Ok(())
}
