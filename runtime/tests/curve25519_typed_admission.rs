#[path = "common/exact.rs"]
mod exact;
use anyhow::{Result, ensure};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Plan, Value, check, create_state, environment,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignUnaryOp, ForeignValue},
    load_circuit, prepare,
};
use num_bigint::BigUint;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const RECEIPT: &str = include_str!("fixtures/curve25519-typed-admission/receipt.json");
const COMPACT_SOURCE: &[u8] =
    include_bytes!("../../tests/compact/GenericForeignCurveModule.compact");
const LEAN_SOURCE: &[u8] = include_bytes!("../../tests/modules/ForeignCurveGenericIdentity.lean");

fn digest(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn decimal(value: &Json) -> BigUint {
    BigUint::parse_bytes(value.as_str().unwrap().as_bytes(), 10).unwrap()
}

fn le32(value: &BigUint) -> Vec<u8> {
    let mut bytes = value.to_bytes_le();
    assert!(bytes.len() <= 32);
    bytes.resize(32, 0);
    bytes
}

fn foreign(role: ForeignRole, bytes: &[u8]) -> Result<ForeignValue> {
    ForeignValue::from_bytes(ForeignType::new(ForeignFamily::Curve25519, role), bytes)
}

fn input_json(role: ForeignRole, bytes: &[u8]) -> Json {
    json!({
        "kind": "foreign",
        "type": ForeignType::new(ForeignFamily::Curve25519, role).source_name(),
        "bytes": bytes,
    })
}

fn bytes_for_case(case: &Json, role: ForeignRole, receipt: &Json) -> Vec<u8> {
    match (role, case["label"].as_str().unwrap()) {
        (ForeignRole::Point, "generator") => {
            let mut bytes = vec![0x66; 32];
            bytes[0] = 0x58;
            bytes
        }
        (ForeignRole::Point, "orderTwo") => {
            hex::decode(receipt["orderTwoCompressed"].as_str().unwrap()).unwrap()
        }
        (_, _) => le32(&decimal(&case["input"])),
    }
}

fn role_for(name: &str) -> ForeignRole {
    match name {
        "curve25519PointIdentity" => ForeignRole::Point,
        "curve25519BaseIdentity" => ForeignRole::Base,
        "curve25519ScalarIdentity" => ForeignRole::Scalar,
        _ => panic!("unexpected entrypoint {name}"),
    }
}

#[test]
#[ignore = "requires freshly compiled ForeignCurveGenericIdentity artifacts in NOCTIUM_CURVE25519_TYPED_ADMISSION_DIR"]
fn direct_curve25519_typed_admission_matches_compact_and_binds_results() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_CURVE25519_TYPED_ADMISSION_DIR")?);
    let receipt: Json = serde_json::from_str(RECEIPT)?;
    assert_eq!(receipt["fixture"], "ForeignCurveGenericIdentity");
    assert_eq!(receipt["compactCompiler"], "0.38.0");
    assert_eq!(
        receipt["compactCommit"],
        "d542da7d7b9ea109ecf73f44eca43e7bdeedcc56"
    );
    assert_eq!(receipt["compactRuntime"], "0.23.0");
    assert_eq!(receipt["target"], "midnight-ledger-10-zkir-4.0.0-rc.2");
    assert_eq!(
        receipt["sourceSha256"]["tests/compact/GenericForeignCurveModule.compact"],
        digest(COMPACT_SOURCE)
    );
    assert_eq!(
        receipt["sourceSha256"]["tests/modules/ForeignCurveGenericIdentity.lean"],
        digest(LEAN_SOURCE)
    );
    assert_eq!(
        receipt["modulus"]["base"],
        ((BigUint::from(1u8) << 255usize) - BigUint::from(19u8)).to_str_radix(10)
    );
    assert_eq!(
        receipt["modulus"]["scalar"],
        ((BigUint::from(1u8) << 252usize)
            + BigUint::parse_bytes(b"27742317777372353535851937790883648493", 10).unwrap())
        .to_str_radix(10)
    );
    assert_eq!(receipt["cases"].as_array().unwrap().len(), 6);
    assert_eq!(
        receipt["orderTwoCompressed"],
        format!("ec{}7f", "ff".repeat(30))
    );

    for (index, case) in receipt["cases"].as_array().unwrap().iter().enumerate() {
        let name = case["name"].as_str().unwrap();
        let role = role_for(name);
        let expected_label = ["generator", "orderTwo", "five", "modulus", "six", "modulus"][index];
        assert_eq!(case["label"], expected_label);
        assert_eq!(
            case["type"],
            ForeignType::new(ForeignFamily::Curve25519, role).source_name()
        );
        match index {
            0 => {
                assert_eq!(
                    case["input"]["x"],
                    "15112221349535400772501151409588531511454012693041857206046113283949847762202"
                );
                assert_eq!(
                    case["input"]["y"],
                    "46316835694926478169428394003475163141307993866256225615783033603165251855960"
                );
            }
            1 => {
                assert_eq!(case["input"]["x"], "0");
                assert_eq!(
                    decimal(&case["input"]["y"]),
                    decimal(&receipt["modulus"]["base"]) - BigUint::from(1u8)
                );
            }
            2 => assert_eq!(case["input"], "5"),
            3 => assert_eq!(case["input"], receipt["modulus"]["base"]),
            4 => assert_eq!(case["input"], "6"),
            5 => assert_eq!(case["input"], receipt["modulus"]["scalar"]),
            _ => unreachable!(),
        }
        let stem = format!("ForeignCurveGenericIdentity.{name}");
        let plan_filename = format!("{stem}.impact.json");
        let zkir_filename = format!("{stem}.zkir");
        let plan_bytes = fs::read(directory.join(&plan_filename))?;
        let zkir_bytes = fs::read(directory.join(&zkir_filename))?;
        assert_eq!(
            receipt["artifactsSha256"][&plan_filename],
            digest(&plan_bytes)
        );
        assert_eq!(
            receipt["artifactsSha256"][&zkir_filename],
            digest(&zkir_bytes)
        );
        let plan: Plan = serde_json::from_slice(&plan_bytes)?;
        let relation = load_circuit(zkir_bytes.as_slice())?;
        assert_eq!(
            plan.target.as_deref(),
            Some("midnight-ledger-10-zkir-4.0.0-rc.2")
        );
        assert_eq!(plan.entrypoint, name);
        assert_eq!(plan.circuit.inputs.len(), 1);
        assert_eq!(plan.circuit.inputs[0].name, "value");
        assert_eq!(plan.circuit.inputs[0].ty, role_type(role));
        assert_eq!(plan.circuit.outputs.len(), 1);
        assert_eq!(plan.circuit.outputs[0].name, "result");
        assert_eq!(plan.circuit.outputs[0].ty, role_type(role));
        assert_eq!(plan.state.len(), 1);
        let cell = &plan.state[0];
        assert_eq!(cell.kind["cell"], "Secp256k1Scalar");
        let initial = create_state(
            &plan,
            &BTreeMap::from([(
                cell.name.clone(),
                json!({
                    "kind":"foreign", "type":"Secp256k1Scalar", "bytes":vec![0; 32]
                }),
            )]),
        )?;
        let bytes = bytes_for_case(case, role, &receipt);
        let inputs = BTreeMap::from([("value".into(), input_json(role, &bytes))]);
        let run = || {
            prepare(
                &plan,
                &inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
        };
        if case["stage"] == "returned" {
            assert_eq!(case["result"], case["input"]);
            let value = foreign(role, &bytes)?;
            assert_eq!(value.to_bytes()?, bytes);
            if role == ForeignRole::Point {
                let x = value.unary(ForeignUnaryOp::X)?;
                let y = value.unary(ForeignUnaryOp::Y)?;
                assert_eq!(
                    BigUint::from_bytes_le(&x.to_bytes()?).to_str_radix(10),
                    case["input"]["x"].as_str().unwrap()
                );
                assert_eq!(
                    BigUint::from_bytes_le(&y.to_bytes()?).to_str_radix(10),
                    case["input"]["y"].as_str().unwrap()
                );
            } else {
                assert_eq!(case["result"], case["input"]);
            }
            let output = environment(&plan, &inputs)?;
            assert_eq!(
                output["result"].public_json(),
                Value::Foreign(value).public_json()
            );
            let mut execution = run()?;
            assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
            assert_eq!(execution.after.state, initial);
            assert!(execution.returns_json().is_empty());
            let (commitment, randomness) = execution.preimage.communications_commitment.unwrap();
            execution.preimage.communications_commitment =
                Some((commitment, randomness + Fr::from(1u64)));
            let altered_error = check(&execution, &relation).unwrap_err();
            ensure!(
                altered_error
                    .to_string()
                    .contains("call arguments or returns differ from the committed communication"),
                "altered {name} binding failed at unexpected stage: {altered_error}"
            );
            eprintln!(
                "{name}/{expected_label}: native returned exact value; relation accepted; altered binding rejected"
            );
        } else {
            assert_eq!(case["stage"], "typed argument admission");
            assert!(case["error"].as_str().unwrap().starts_with("type error:"));
            let reason = match role {
                ForeignRole::Point => "Invalid Curve25519Point encoding",
                ForeignRole::Base | ForeignRole::Scalar => "foreign bytes are not canonical",
            };
            exact::refused(foreign(role, &bytes), reason);
            let abi_error = match run() {
                Ok(_) => anyhow::bail!("native typed ABI admitted {name}/{expected_label}"),
                Err(error) => error,
            };
            ensure!(
                abi_error.to_string().contains("invalid input 'value'"),
                "native typed ABI rejected {name}/{expected_label} at unexpected stage: {abi_error}"
            );
            eprintln!("{name}/{expected_label}: native codec and prepare typed ABI rejected");
        }
    }
    Ok(())
}

fn role_type(role: ForeignRole) -> &'static str {
    match role {
        ForeignRole::Point => "Curve25519Point",
        ForeignRole::Base => "Curve25519Base",
        ForeignRole::Scalar => "Curve25519Scalar",
    }
}
