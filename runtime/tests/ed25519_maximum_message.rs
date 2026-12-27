#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    prepare,
    zkir::IrSource,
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
#[ignore = "requires fresh Ed25519MaximumMessage artifacts in NOCTIUM_ED25519_MAXIMUM_MESSAGE_DIR"]
fn maximum_message_matches_compact_and_rejects_invalid_bindings() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var_os("NOCTIUM_ED25519_MAXIMUM_MESSAGE_DIR").unwrap());
    let compact: Json =
        serde_json::from_reader(fs::File::open(directory.join("../compact.json"))?)?;
    let fixture: Json = serde_json::from_str(include_str!(
        "../../tests/fixtures/ed25519-maximum-message.json"
    ))?;
    assert_eq!(compact["compiler"], fixture["compiler"]);
    assert_eq!(compact["runtime"], fixture["runtime"]);
    for field in [
        "message",
        "changedMessage",
        "key",
        "r",
        "s",
        "compact961Message",
        "compact961R",
        "compact961S",
    ] {
        assert_eq!(compact[field], fixture[field]);
    }
    assert_eq!(compact["sourceSha256"], fixture["compactSourceSha256"]);
    assert_eq!(
        compact["compactArtifactSha256"],
        fixture["compactArtifactSha256"]
    );
    for (file, expected) in fixture["nativeArtifactsSha256"].as_object().unwrap() {
        let actual = hex::encode(Sha256::digest(fs::read(directory.join(file))?));
        assert_eq!(
            &actual,
            expected.as_str().unwrap(),
            "native artifact {file}"
        );
    }
    assert_eq!(compact["valid"], true);
    assert_eq!(compact["changedValid"], false);
    assert_eq!(compact["compact961Admitted"], true);
    assert_eq!(compact["compact961Valid"], true);
    let message = hex::decode(compact["message"].as_str().unwrap())?;
    let changed_message = hex::decode(compact["changedMessage"].as_str().unwrap())?;
    assert_eq!(
        hex::encode(Sha256::digest(&message)),
        fixture["messageSha256"]
    );
    assert_eq!(
        hex::encode(Sha256::digest(&changed_message)),
        fixture["changedMessageSha256"]
    );
    assert_eq!(
        hex::encode(Sha256::digest(hex::decode(
            compact["compact961Message"].as_str().unwrap()
        )?)),
        fixture["compact961MessageSha256"]
    );
    anyhow::ensure!(message.len() == 960 && changed_message.len() == 960);
    for (index, value) in message.iter().enumerate() {
        assert_eq!(*value, ((19 + 73 * index) & 255) as u8);
    }
    let mut expected_changed = message.clone();
    expected_changed[959] ^= 1;
    assert_eq!(changed_message, expected_changed);
    assert_eq!(
        compact["compact961Message"].as_str().unwrap().len(),
        961 * 2
    );
    let stem = "Ed25519MaximumMessage.verify";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let inputs = BTreeMap::from([
        ("message".into(), bytes(&message)),
        ("changedMessage".into(), bytes(&changed_message)),
        (
            "key".into(),
            foreign("Curve25519Point", compact["key"].as_str().unwrap()),
        ),
    ]);
    let r = foreign("Curve25519Point", compact["r"].as_str().unwrap());
    let s = foreign("Curve25519Scalar", compact["s"].as_str().unwrap());
    let attempt = "e".repeat(64);
    let (mut session, pending, binding) = start(&control, inputs.clone(), &attempt)?;
    assert_eq!(pending["request"]["name"], "maximumMessageSignature");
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
    assert_eq!(execution.returns_json()["signatureValid"], compact["valid"]);
    assert_eq!(
        execution.returns_json()["changedSignatureValid"],
        compact["changedValid"]
    );
    let original = execution.preimage.public_transcript_outputs[0];
    execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
    refused_in(
        "altered return was accepted",
        execution.preimage.check(&circuit),
        "Public transcript input mismatch",
    );

    // Ed25519's subgroup order is not a canonical encoded S value.
    let noncanonical_s = foreign(
        "Curve25519Scalar",
        "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    );
    let (mut malformed, malformed_pending, malformed_binding) = start(&control, inputs, &attempt)?;
    refused(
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
