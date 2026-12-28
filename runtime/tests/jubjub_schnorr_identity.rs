#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state, field_decimal,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    hash::transient_hash,
};

fn point(value: &Json) -> Json {
    json!({"kind":"jubjubPoint", "x":value["x"], "y":value["y"]})
}

fn signature(announcement: Json, response: &Json, id: &str) -> Json {
    json!({"kind":"struct", "id":id, "fields":[
        {"name":"announcement", "value":announcement},
        {"name":"response", "value":{"kind":"jubjubScalar", "value":response}},
    ]})
}

fn source_vector(nonce: u64) -> Json {
    let key = EmbeddedGroupAffine::generator() * EmbeddedFr::from(3u64);
    let announcement = EmbeddedGroupAffine::generator() * EmbeddedFr::from(nonce);
    let challenge = transient_hash(&[
        announcement.x().unwrap(),
        announcement.y().unwrap(),
        key.x().unwrap(),
        key.y().unwrap(),
        Fr::from(11u64),
        Fr::from(22u64),
    ]);
    let reduced = EmbeddedFr::from_le_bytes_wide(&challenge.as_le_bytes()).unwrap();
    let response =
        Fr::try_from(EmbeddedFr::from(nonce) + reduced * EmbeddedFr::from(3u64)).unwrap();
    json!({
        "key":{"x":field_decimal(key.x().unwrap()), "y":field_decimal(key.y().unwrap())},
        "announcement":{"x":field_decimal(announcement.x().unwrap()),
            "y":field_decimal(announcement.y().unwrap())},
        "response":field_decimal(response),
    })
}

fn start(
    control: &Json,
    inputs: BTreeMap<String, Json>,
    attempt: &str,
) -> Result<(Session, Json, Json)> {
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
        "expected named signature request"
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
#[ignore = "requires fresh JubjubSchnorrIdentity artifacts in NOCTIUM_SCHNORR_IDENTITY_DIR"]
fn named_schnorr_vectors_match_compact_and_reject_wrong_identity() -> Result<()> {
    let root = PathBuf::from(std::env::var_os("NOCTIUM_SCHNORR_IDENTITY_DIR").unwrap());
    let oracle: Json = serde_json::from_reader(fs::File::open(root.join("compact.json"))?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["identityPublicKeyRejected"], true);
    // Compact 0.38.0 types the response as Field and reduces it, so it accepts other encodings of
    // one signature. Noctium types it as JubjubScalar and refuses them, as Compact does since
    // toolchain 0.38.101.
    assert_eq!(oracle["reducedResponseAccepted"], true);
    let cases = oracle["cases"].as_array().unwrap();
    assert_eq!(cases.len(), 2);
    let native = root.join("native");
    let stem = "JubjubSchnorrIdentity.verify";
    let control: Json = serde_json::from_reader(fs::File::open(
        native.join(format!("{stem}.witness.control.json")),
    )?)?;
    let plan: Plan =
        serde_json::from_reader(fs::File::open(native.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(native.join(format!("{stem}.zkir")))?)?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    let initial = create_state(&plan, &BTreeMap::new())?;

    for (index, case) in cases.iter().enumerate() {
        let nonce = if index == 0 { 5 } else { 0 };
        assert_eq!(
            case["id"],
            if index == 0 {
                "retained-public"
            } else {
                "identity-announcement"
            }
        );
        let native_vector = source_vector(nonce);
        assert_eq!(case["key"], native_vector["key"]);
        assert_eq!(case["announcement"], native_vector["announcement"]);
        assert_eq!(case["response"], native_vector["response"]);
        assert_eq!(case["messages"], json!(["11", "22"]));
        assert_eq!(case["changed"], json!(["12", "22"]));
        let inputs = BTreeMap::from([
            ("message0".into(), case["messages"][0].clone()),
            ("changedMessage0".into(), case["changed"][0].clone()),
            ("message1".into(), case["messages"][1].clone()),
            ("key".into(), point(&case["key"])),
        ]);
        let attempt = format!("{:x}", index + 10).repeat(64);
        let (mut session, pending, binding) = start(&control, inputs.clone(), &attempt)?;
        assert_eq!(pending["request"]["name"], "namedSignature");
        assert_eq!(pending["request"]["arguments"], json!([]));
        let wrong = signature(
            point(&case["announcement"]),
            &case["response"],
            "Noctium.Crypto.Ed25519Signature",
        );
        exact::refused(
            session.resume_typed(response(&pending["request"], &attempt, wrong)),
            "aggregate nominal type mismatch",
        );
        assert_eq!(session.advance()?, pending);
        let reduced = signature(
            point(&case["announcement"]),
            &case["reducedResponse"],
            "Noctium.Crypto.JubjubSchnorrSignature",
        );
        exact::refused(
            session.resume_typed(response(&pending["request"], &attempt, reduced)),
            "Jubjub scalar out of range",
        );
        assert_eq!(session.advance()?, pending);
        let signed = signature(
            point(&case["announcement"]),
            &case["response"],
            "Noctium.Crypto.JubjubSchnorrSignature",
        );
        session.resume_typed(response(&pending["request"], &attempt, signed))?;
        assert_eq!(session.advance()?["status"], "completed");
        let completion = session.private_completion(&binding["nativeRelation"])?;
        for (name, value) in &inputs {
            assert_eq!(completion["inputs"][name], *value, "{name}");
        }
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
        assert_eq!(execution.returns_json()["signatureValid"], case["valid"]);
        assert_eq!(
            execution.returns_json()["changedSignatureValid"],
            case["changedValid"]
        );
        let original = execution.preimage.public_transcript_outputs[0];
        execution.preimage.public_transcript_outputs[0] = original + Fr::from(1u64);
        refused_in(
            "flipped public Boolean was accepted",
            execution.preimage.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );

        let mut identity_inputs = inputs;
        identity_inputs.insert(
            "key".into(),
            json!({"kind":"jubjubPoint", "x":"0", "y":"1"}),
        );
        let (mut identity_session, identity_pending, identity_binding) =
            start(&control, identity_inputs, &"f".repeat(64))?;
        identity_session.resume_typed(response(
            &identity_pending["request"],
            &"f".repeat(64),
            signature(
                point(&case["announcement"]),
                &case["response"],
                "Noctium.Crypto.JubjubSchnorrSignature",
            ),
        ))?;
        assert_eq!(identity_session.advance()?["status"], "failed");
        refused(
            identity_session.private_completion(&identity_binding["nativeRelation"]),
            "native witness inputs require a completed bound execution",
        );
    }
    Ok(())
}
