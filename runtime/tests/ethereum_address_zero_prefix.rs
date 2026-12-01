#![cfg(feature = "zkir-321")]

use anyhow::Result;
use noctium_runtime::{
    check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    foreign::{ForeignFamily, ForeignRole, ForeignType, ForeignUnaryOp, ForeignValue},
    host::{self, Capability, Context, Limits, Operation, Provider},
    prepare,
    zkir::IrSource,
    Plan,
};
use serde_json::{json, Value as Json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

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
    assert!(oracle["compiler"]
        .as_str()
        .unwrap()
        .starts_with("0.36.1 (7fa3a117c"));
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["identityRejected"], true);
    assert_eq!(oracle["cases"].as_array().unwrap().len(), 3);
    let case = &oracle["leadingZeroCase"];
    assert_eq!(case["id"], "leading-zero-y-122g");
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
    let ordinary_circuit = IrSource::load(fs::File::open(
        ordinary.join(format!("{ordinary_stem}.zkir")),
    )?)?;
    assert_eq!(
        ordinary_plan.target.as_deref(),
        Some("midnight-ledger-9-zkir-3.2.1")
    );
    let ordinary_initial = create_state(&ordinary_plan, &BTreeMap::new())?;
    let mut ordinary_execution = prepare(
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
    let original = ordinary_execution.preimage.public_transcript_outputs[0];
    ordinary_execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
    assert!(check(&ordinary_execution, &ordinary_circuit).is_err());
    // A compressed SEC1 x coordinate equal to the field modulus is not canonical.
    let noncanonical = json!({"kind":"foreign", "type":"Secp256k1Point", "bytes":
        hex::decode("02fffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f")?
    });
    assert!(prepare(
        &ordinary_plan,
        &BTreeMap::from([("point".into(), noncanonical.clone())]),
        &ordinary_initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .is_err());

    let readable = root.join("readable");
    let readable_stem = "ReadableEthereumAddress.derive";
    let control: Json = serde_json::from_reader(fs::File::open(
        readable.join(format!("{readable_stem}.witness.control.json")),
    )?)?;
    let readable_plan: Plan = serde_json::from_reader(fs::File::open(
        readable.join(format!("{readable_stem}.impact.json")),
    )?)?;
    let readable_circuit = IrSource::load(fs::File::open(
        readable.join(format!("{readable_stem}.zkir")),
    )?)?;
    assert_eq!(
        readable_plan.target.as_deref(),
        Some("midnight-ledger-9-zkir-3.2.1")
    );
    let attempt = "e".repeat(64);
    let (mut session, pending, binding) = start(&control, &attempt)?;
    assert_eq!(pending["request"]["name"], "keyForAddress");
    assert_eq!(pending["request"]["arguments"], json!([]));

    let mut malformed = case["point"].clone();
    malformed["bytes"][0] = json!(4);
    assert!(session
        .resume_typed(response(&pending["request"], &attempt, malformed))
        .is_err());
    assert_eq!(session.advance()?, pending);
    assert!(session
        .resume_typed(response(&pending["request"], &attempt, noncanonical))
        .is_err());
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
    let original = readable_execution.preimage.private_transcript[0];
    readable_execution.preimage.private_transcript[0] = original + Fr::from(1u64);
    assert!(check(&readable_execution, &readable_circuit).is_err());

    let identity_attempt = "f".repeat(64);
    let (mut identity_session, identity_pending, identity_binding) =
        start(&control, &identity_attempt)?;
    identity_session.resume_typed(response(
        &identity_pending["request"],
        &identity_attempt,
        json!({"kind":"foreign","type":"Secp256k1Point","bytes":vec![0;33]}),
    ))?;
    assert_eq!(identity_session.advance()?["status"], "failed");
    assert!(identity_session
        .private_completion(&identity_binding["nativeRelation"])
        .is_err());
    Ok(())
}
