#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignUnaryOp, ForeignValue},
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn start(control: &Json, attempt: &str) -> Result<(Session, Json, Json)> {
    let binding_text = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    let binding: Json = serde_json::from_str(binding_text)?;
    let witness = &control["witnesses"][0];
    let operation = witness["operation"].as_str().unwrap().to_owned();
    let capability = witness["capability"].as_str().unwrap().to_owned();
    let name = witness["name"].as_str().unwrap().to_owned();
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::new(),
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: attempt.into(),
            operations: vec![Operation {
                operation: operation.clone(),
                argument_schema: BTreeMap::new(),
                result_schema: witness["resultType"].as_str().unwrap().into(),
            }],
            providers: vec![Provider {
                input: name,
                operation: operation.clone(),
                capability: capability.clone(),
                arguments: BTreeMap::new(),
            }],
            commit_capability: "commit".into(),
            limits: Limits::default(),
            capabilities: vec![
                Capability {
                    id: capability,
                    namespace: "noctium".into(),
                    key_prefix: "lookup/".into(),
                    operations: vec![operation],
                },
                Capability {
                    id: "commit".into(),
                    namespace: "noctium".into(),
                    key_prefix: "noctium/".into(),
                    operations: vec![host::CAS.into()],
                },
            ],
        },
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "derive".into(),
        }),
    )?;
    let pending = session.advance()?;
    anyhow::ensure!(
        pending["status"] == "need_host",
        "expected keyForAddress request"
    );
    Ok((session, pending, binding))
}

fn response(request: &Json, attempt: &str, value: Json) -> TypedResponse {
    serde_json::from_value(json!({
        "protocolVersion":2, "requestId":request["requestId"], "attemptId":attempt,
        "outcome":"value", "operation":request["operation"],
        "capability":request["capability"], "schema":request["schema"], "value":value,
    }))
    .unwrap()
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_ETHEREUM_ZERO_PREFIX_DIR"]
fn leading_zero_coordinate_keeps_full_width_on_both_routes() -> Result<()> {
    let root = PathBuf::from(std::env::var_os("NOCTIUM_ETHEREUM_ZERO_PREFIX_DIR").unwrap());
    let oracle: Json = serde_json::from_reader(fs::File::open(root.join("compact.json"))?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["identityRejected"], true);
    assert_eq!(oracle["cases"].as_array().unwrap().len(), 3);
    let case = &oracle["leadingZeroCase"];
    assert_eq!(case["id"], "leading-zero-y-122g");
    check_zero_prefix(&root, case)
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_ETHEREUM_ZERO_PREFIX_DIR"]
fn fixed_width_keccak_differs_from_truncation_and_sha3() -> Result<()> {
    use sha3::{Digest, Keccak256, Sha3_256};
    let root = PathBuf::from(std::env::var_os("NOCTIUM_ETHEREUM_ZERO_PREFIX_DIR").unwrap());
    // Affine 122G via repeated addition on y² = x³ + 7, fixed-width x || y.
    let preimage = hex::decode(concat!(
        "139ae46a1133f1f9d23f25efba0f6dd87bf7ddaf568a5fb9e0a3bfda73176237",
        "00995e555c8aabd263fd238833a12188b8a5ffbeb480ba0e3e6ec481a8991472"
    ))?;
    let address = Keccak256::digest(&preimage)[12..].to_vec();
    let mut dropped = preimage.clone();
    assert_eq!(dropped.remove(32), 0);
    assert_ne!(address, Keccak256::digest(&dropped)[12..]);
    assert_ne!(address, Sha3_256::digest(&preimage)[12..]);
    let mut compressed = vec![2 + preimage[63] % 2];
    compressed.extend_from_slice(&preimage[..32]);
    check_zero_prefix(
        &root,
        &json!({
            "point":{"kind":"foreign","type":"Secp256k1Point","bytes":compressed},
            "preimage":preimage, "expected":{"kind":"bytes","values":address}
        }),
    )?;

    let stem = root.join("ordinary");
    let plan: Plan = serde_json::from_reader(fs::File::open(
        stem.join("EthereumAddressZeroPrefix.derive.impact.json"),
    )?)?;
    let relation = load_circuit(fs::File::open(
        stem.join("EthereumAddressZeroPrefix.derive.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let run = |bytes| {
        prepare(
            &plan,
            &BTreeMap::from([(
                "point".into(),
                json!({"kind":"foreign","type":"Secp256k1Point","bytes":bytes}),
            )]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    let generator = run(hex::decode(
        "0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798",
    )?)?;
    check(&generator, &relation)?;
    assert_eq!(
        generator.returns_json()["address"],
        json!({"kind":"bytes","values":hex::decode("7e5f4552091a69125d5dfcb7b8c2659029395bdf")?})
    );
    exact::refused(run(vec![0; 33]), "helper assertion failed");
    Ok(())
}

fn check_zero_prefix(root: &std::path::Path, case: &Json) -> Result<()> {
    let preimage: Vec<u8> = serde_json::from_value(case["preimage"].clone())?;
    assert_eq!(preimage.len(), 64);
    assert_eq!(preimage[32], 0);
    let encoded: Vec<u8> = serde_json::from_value(case["point"]["bytes"].clone())?;
    assert_eq!(encoded.len(), 33);
    let point = ForeignValue::from_bytes(
        ForeignType::new(ForeignFamily::Secp256k1, ForeignRole::Point),
        &encoded,
    )?;
    let affine_bytes = |role| -> Result<Vec<u8>> {
        let mut bytes = point.unary(role)?.to_bytes()?;
        bytes.reverse();
        Ok(bytes)
    };
    assert_eq!(affine_bytes(ForeignUnaryOp::X)?, preimage[..32]);
    assert_eq!(affine_bytes(ForeignUnaryOp::Y)?, preimage[32..]);

    let ordinary = root.join("ordinary");
    let ordinary_stem = "EthereumAddressZeroPrefix.derive";
    let ordinary_plan: Plan = serde_json::from_reader(fs::File::open(
        ordinary.join(format!("{ordinary_stem}.impact.json")),
    )?)?;
    let ordinary_circuit = load_circuit(fs::File::open(
        ordinary.join(format!("{ordinary_stem}.zkir")),
    )?)?;
    assert_eq!(
        ordinary_plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    let ordinary_initial = create_state(&ordinary_plan, &BTreeMap::new())?;
    let ordinary_execution = prepare(
        &ordinary_plan,
        &BTreeMap::from([("point".into(), case["point"].clone())]),
        &ordinary_initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&ordinary_execution, &ordinary_circuit)?,
        ordinary_execution.activity_schedule
    );
    assert_eq!(
        ordinary_execution.returns_json()["address"],
        case["expected"]
    );
    // The honest call of another key has another address than the committed one.
    let generator =
        hex::decode("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")?;
    assert_ne!(encoded, generator);
    let mut other = prepare(
        &ordinary_plan,
        &BTreeMap::from([(
            "point".into(),
            json!({"kind":"foreign", "type":"Secp256k1Point", "bytes":generator}),
        )]),
        &ordinary_initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    check(&other, &ordinary_circuit)?;
    other.preimage.communications_commitment =
        ordinary_execution.preimage.communications_commitment;
    refused(
        other.preimage.check(ordinary_circuit.as_ir()),
        "Communications commitment mismatch",
    );
    // A compressed SEC1 x coordinate equal to the field modulus is not canonical.
    let noncanonical = json!({"kind":"foreign", "type":"Secp256k1Point", "bytes":
        hex::decode("02fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f")?
    });
    refused(
        prepare(
            &ordinary_plan,
            &BTreeMap::from([("point".into(), noncanonical.clone())]),
            &ordinary_initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        ),
        "invalid input 'point': Invalid Secp256k1Point encoding",
    );

    let readable = root.join("readable");
    let readable_stem = "ReadableEthereumAddress.derive";
    let control: Json = serde_json::from_reader(fs::File::open(
        readable.join(format!("{readable_stem}.witness.control.json")),
    )?)?;
    let readable_plan: Plan = serde_json::from_reader(fs::File::open(
        readable.join(format!("{readable_stem}.impact.json")),
    )?)?;
    let readable_circuit = load_circuit(fs::File::open(
        readable.join(format!("{readable_stem}.zkir")),
    )?)?;
    assert_eq!(
        readable_plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    let attempt = "e".repeat(64);
    let (mut session, pending, binding) = start(&control, &attempt)?;
    assert_eq!(pending["request"]["name"], "keyForAddress");
    assert_eq!(pending["request"]["arguments"], json!([]));

    let mut malformed = case["point"].clone();
    malformed["bytes"][0] = json!(4);
    exact::refused(
        session.resume_typed(response(&pending["request"], &attempt, malformed)),
        "Invalid Secp256k1Point encoding",
    );
    assert_eq!(session.advance()?, pending);
    exact::refused(
        session.resume_typed(response(&pending["request"], &attempt, noncanonical)),
        "Invalid Secp256k1Point encoding",
    );
    assert_eq!(session.advance()?, pending);
    session.resume_typed(response(
        &pending["request"],
        &attempt,
        case["point"].clone(),
    ))?;
    assert_eq!(session.advance()?["status"], "completed");
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let native_inputs = serde_json::from_value(completion["inputs"].clone())?;
    let readable_initial = create_state(&readable_plan, &BTreeMap::new())?;
    let mut readable_execution = prepare(
        &readable_plan,
        &native_inputs,
        &readable_initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&readable_execution, &readable_circuit)?,
        readable_execution.activity_schedule
    );
    assert_eq!(
        readable_execution.returns_json()["derivedAddress"],
        case["expected"]
    );
    readable_execution.preimage.private_transcript =
        ForeignValue::from_bytes(point.foreign_type(), &generator)?.encode()?;
    refused(
        readable_execution.preimage.check(readable_circuit.as_ir()),
        "Communications commitment mismatch",
    );

    let identity_attempt = "f".repeat(64);
    let (mut identity_session, identity_pending, identity_binding) =
        start(&control, &identity_attempt)?;
    identity_session.resume_typed(response(
        &identity_pending["request"],
        &identity_attempt,
        json!({"kind":"foreign","type":"Secp256k1Point","bytes":vec![0;33]}),
    ))?;
    assert_eq!(identity_session.advance()?["status"], "failed");
    refused(
        identity_session.private_completion(&identity_binding["nativeRelation"]),
        "native witness inputs require a completed bound execution",
    );
    Ok(())
}
