#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes","values":value})
}

fn foreign(ty: &str, hex_value: &str) -> Json {
    json!({"kind":"foreign","type":ty,"bytes":hex::decode(hex_value).unwrap()})
}

fn signature(r: Json, s: Json) -> Json {
    json!({"kind":"struct","id":"Noctium.Crypto.Ed25519Signature","fields":[
        {"name":"r","value":r}, {"name":"s","value":s}
    ]})
}

fn start(
    control: &Json,
    inputs: BTreeMap<String, Json>,
    attempt: &str,
) -> anyhow::Result<(Session, Json, Json)> {
    let binding_text = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    let binding: Json = serde_json::from_str(binding_text)?;
    let witness = &control["witnesses"][0];
    let operation = witness["operation"].as_str().unwrap().to_owned();
    let capability = witness["capability"].as_str().unwrap().to_owned();
    let name = witness["name"].as_str().unwrap().to_owned();
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        inputs,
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
            entrypoint: "verify".into(),
        }),
    )?;
    let pending = session.advance()?;
    anyhow::ensure!(
        pending["status"] == "need_host",
        "expected provider request"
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
#[ignore = "requires fresh Ed25519OneByte artifacts in NOCTIUM_ED25519_ONE_BYTE_DIR"]
fn named_rfc8032_one_byte_matches_compact_and_rejects_invalid_bindings() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var_os("NOCTIUM_ED25519_ONE_BYTE_DIR").unwrap());
    let compact: Json =
        serde_json::from_reader(fs::File::open(directory.join("../compact.json"))?)?;
    assert_eq!(compact["valid"], true);
    assert_eq!(compact["changedValid"], false);
    assert_eq!(compact["emptyControl"], true);
    check_one_byte(
        &directory,
        compact["r"].as_str().unwrap(),
        compact["s"].as_str().unwrap(),
        compact["key"].as_str().unwrap(),
    )
}

#[test]
#[ignore = "requires fresh Ed25519OneByte artifacts in NOCTIUM_ED25519_ONE_BYTE_DIR"]
fn rfc8032_one_byte_matches_native_signature_and_challenge() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var_os("NOCTIUM_ED25519_ONE_BYTE_DIR").unwrap());
    // RFC 8032 section 7.1, test 2. The two signature halves are R and S.
    check_one_byte(
        &directory,
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da",
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00",
        "3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c",
    )
}

fn check_one_byte(directory: &std::path::Path, r: &str, s: &str, key: &str) -> anyhow::Result<()> {
    let stem = "Ed25519OneByte.verify";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let inputs = BTreeMap::from([
        ("message".into(), bytes(&[0x72])),
        ("changedMessage".into(), bytes(&[0x73])),
        ("key".into(), foreign("Curve25519Point", key)),
    ]);
    let r = foreign("Curve25519Point", r);
    let s = foreign("Curve25519Scalar", s);
    let attempt = "e".repeat(64);
    let (mut session, pending, binding) = start(&control, inputs.clone(), &attempt)?;
    assert_eq!(pending["request"]["name"], "oneByteSignature");
    assert_eq!(pending["request"]["arguments"], json!([]));
    session.resume_typed(response(
        &pending["request"],
        &attempt,
        signature(r.clone(), s),
    ))?;
    assert_eq!(session.advance()?["status"], "completed");
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let native_inputs: BTreeMap<String, Json> =
        serde_json::from_value(completion["inputs"].clone())?;
    let mut execution = prepare(
        &plan,
        &native_inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(execution.returns_json()["signatureValid"], true);
    assert_eq!(execution.returns_json()["changedSignatureValid"], false);
    let original = execution.preimage.public_transcript_outputs[0];
    execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
    refused_in(
        "altered return was accepted",
        execution.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );

    // Ed25519's subgroup order is not a canonical encoded S value.
    let noncanonical_s = foreign(
        "Curve25519Scalar",
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    );
    let (mut malformed, malformed_pending, malformed_binding) = start(&control, inputs, &attempt)?;
    exact::refused(
        malformed.resume_typed(response(
            &malformed_pending["request"],
            &attempt,
            signature(r, noncanonical_s),
        )),
        "foreign bytes are not canonical",
    );
    assert_eq!(malformed.advance()?, malformed_pending);
    refused(
        malformed.private_completion(&malformed_binding["nativeRelation"]),
        "native witness inputs require a completed bound execution",
    );
    Ok(())
}
