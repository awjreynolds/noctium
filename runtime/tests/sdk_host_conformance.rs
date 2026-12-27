//! Rust host and public-intent checks for the SDK host conformance reports.
//! `scripts/proofs/replay-sdk-host-conformance.py` runs both tests and owns the report format.
use futures::executor::block_on;
use ledger::structure::{ContractAction, ProofVersioned};
use noctium_runtime::{
    artifacts::{self, Role, VerifiedBundle},
    chain_parameters::{LedgerParameters, decode_chain_parameters},
    host::Context,
    proof::{self, TrustedParameters, WitnessTarget},
    witness_execution::{Error, WitnessExecution},
};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, future, path::Path};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, VerifierKey},
};

const TTL: u64 = 2_000_000_000;
const STATE: &[u8] = br#"{"state":{"total":"0"}}"#;
const CALLBACKS: [&str; 5] = ["cache", "cache", "lookup", "cache", "lookup"];

fn required_env(name: &str) -> String {
    std::env::var(name).unwrap_or_else(|_| panic!("missing {name}"))
}

fn sha256(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn fixture() -> (VerifiedBundle, Vec<u8>) {
    let bundle = artifacts::verify(
        required_env("NOCTIUM_WITNESS_PUBLIC_BUNDLE").as_ref(),
        Some(&required_env("NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256")),
    )
    .unwrap();
    let parameters = fs::read(required_env("NOCTIUM_WITNESS_PUBLIC_PARAMETERS")).unwrap();
    assert_eq!(
        sha256(&parameters),
        required_env("NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256")
    );
    (bundle, parameters)
}

fn development_chain() -> LedgerParameters {
    decode_chain_parameters(include_bytes!(
        "fixtures/ledger-parameters/development.params"
    ))
    .unwrap()
}

fn execution(
    bundle: &VerifiedBundle,
    parameters: &TrustedParameters,
    corpus: &Json,
) -> (WitnessExecution, String) {
    let inputs: BTreeMap<String, Json> = serde_json::from_value(corpus["inputs"].clone()).unwrap();
    let context: Context = serde_json::from_value(corpus["hostContext"].clone()).unwrap();
    let attempt = context.attempt_id.clone();
    let target =
        WitnessTarget::from_state_config(bundle, STATE, parameters, TTL, &mut OsRng).unwrap();
    let execution = WitnessExecution::from_target(
        bundle,
        target,
        inputs,
        context,
        parameters,
        &development_chain(),
        TTL,
    )
    .unwrap();
    (execution, attempt)
}

fn reply(request: &Json, attempt: &str) -> Json {
    let value = match request["name"].as_str().unwrap() {
        "cache" => "1",
        "lookup" => "14",
        other => panic!("unexpected provider {other}"),
    };
    json!({
        "protocolVersion": 2, "requestId": request["requestId"], "attemptId": attempt,
        "outcome": "value", "operation": request["operation"],
        "capability": request["capability"], "schema": request["schema"], "value": value,
    })
}

/// The refusal must leave the same public and private request pending.
fn refuses(execution: &mut WitnessExecution, pending: &Json, invalid: Json) -> bool {
    let private = execution.private_request().unwrap();
    let refused = matches!(
        execution.resume_typed(serde_json::from_value(invalid).unwrap()),
        Err(Error::InvalidSource)
    );
    refused
        && *execution.advance().unwrap().as_json() == *pending
        && *execution.private_request().unwrap().as_json() == *private.as_json()
}

/// Change one byte of an authenticated payload, then restore the file name set.
fn altered_bundle_refused(root: &Path, scratch: &Path, manifest: &str) -> bool {
    let index: Json =
        serde_json::from_slice(&fs::read(root.join("manifest.json")).unwrap()).unwrap();
    let mut paths = vec!["manifest.json".to_owned()];
    for entry in index["entries"].as_array().unwrap() {
        paths.push(entry["path"].as_str().unwrap().to_owned());
    }
    for path in &paths {
        let target = scratch.join(path);
        fs::create_dir_all(target.parent().unwrap()).unwrap();
        fs::copy(root.join(path), target).unwrap();
    }
    assert!(artifacts::verify(scratch, Some(manifest)).is_ok());
    let control = scratch.join("witness/entrypoint.control.json");
    let mut bytes = fs::read(&control).unwrap();
    bytes[0] ^= 1;
    fs::write(&control, bytes).unwrap();
    // Require the digest refusals. A changed byte can also break a later JSON check.
    let refusal = |path: &Path, pin: &str| artifacts::verify(path, Some(pin)).err().map(|e| e.code);
    refusal(scratch, manifest) == Some("digest_mismatch")
        && refusal(root, &"0".repeat(64)) == Some("manifest_digest_mismatch")
}

#[test]
#[ignore = "requires the pinned K9 bundle, SRS and shared host corpus"]
fn rust_host_runs_the_shared_corpus() {
    let output = required_env("NOCTIUM_HOST_OUTPUT");
    let output = Path::new(&output);
    let (bundle, parameter_bytes) = fixture();
    let parameters = TrustedParameters::from_bytes(
        &parameter_bytes,
        9,
        &required_env("NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256"),
    )
    .unwrap();
    let corpus: Json =
        serde_json::from_slice(&fs::read(required_env("NOCTIUM_HOST_CORPUS")).unwrap()).unwrap();
    let wrong_artifact = altered_bundle_refused(
        required_env("NOCTIUM_WITNESS_PUBLIC_BUNDLE").as_ref(),
        &output.join("altered"),
        &required_env("NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256"),
    );

    let (mut cancelled, attempt) = execution(&bundle, &parameters, &corpus);
    let pending = cancelled.advance().unwrap();
    let late = reply(&pending["request"], &attempt);
    assert_eq!(cancelled.cancel().unwrap()["status"], "cancelled");
    let cancellation = matches!(
        cancelled.resume_typed(serde_json::from_value(late).unwrap()),
        Err(Error::State)
    ) && matches!(cancelled.private_request(), Err(Error::State))
        && matches!(
            cancelled.prepare_proof(&bundle, TTL, &mut OsRng),
            Err(Error::State)
        );

    let (mut run, attempt) = execution(&bundle, &parameters, &corpus);
    let (mut crossed, mut stale) = (false, false);
    let mut previous = None;
    let mut callbacks = Vec::new();
    for (index, name) in CALLBACKS.iter().enumerate() {
        let status = run.advance().unwrap();
        assert_eq!(status["status"], "need_host");
        let pending = status.as_json().clone();
        assert_eq!(pending["request"]["name"], *name);
        if index == 0 {
            let other = reply(&pending["request"], &"c".repeat(64));
            crossed = refuses(&mut run, &pending, other);
        } else if index == 1 {
            // Both cache requests differ only in their request ID.
            stale = refuses(&mut run, &pending, previous.take().unwrap());
        }
        let answer = reply(&pending["request"], &attempt);
        previous = Some(answer.clone());
        run.resume_typed(serde_json::from_value(answer).unwrap())
            .unwrap();
        callbacks.push(*name);
    }
    let completed = run.advance().unwrap();
    assert_eq!(completed["status"], "completed");
    let mut prepared = run.prepare_proof(&bundle, TTL, &mut OsRng).unwrap();
    let proved = block_on(prepared.prove(
        &proof::LocalProver::new(OsRng),
        &parameters,
        1_048_576,
        future::pending(),
    ))
    .unwrap();
    fs::write(
        output.join("rust.intent"),
        proved.public_serialized().unwrap(),
    )
    .unwrap();
    println!(
        "{}",
        json!({
            "result": completed["result"], "callbacks": callbacks,
            "wrongArtifactRejected": wrong_artifact, "staleReplyRejected": stale,
            "crossedReplyRejected": crossed, "cancelledRequestRejected": cancellation,
        })
    );
}

/// Decode, re-encode and verify one host's public intent without trusting the host's verdict.
#[test]
#[ignore = "requires a host's public intent, the pinned K9 bundle and SRS"]
fn public_intent_describes_one_verified_statement() {
    let (bundle, parameters) = fixture();
    let bytes = fs::read(required_env("NOCTIUM_HOST_INTENT")).unwrap();
    let intent: proof::PublicProvedNativeIntent = tagged_deserialize(bytes.as_slice()).unwrap();
    let mut canonical = Vec::new();
    tagged_serialize(&intent, &mut canonical).unwrap();
    assert!(canonical == bytes, "noncanonical public intent");
    assert!(
        intent.guaranteed_unshielded_offer.is_none()
            && intent.fallible_unshielded_offer.is_none()
            && intent.dust_actions.is_none(),
        "expected an unfunded intent"
    );
    assert_eq!(intent.actions.len(), 1);
    let ContractAction::Call(call) = intent.actions.iter_deref().next().unwrap() else {
        panic!("expected one public CALL");
    };
    let ProofVersioned::V4(native_proof) = &call.proof else {
        panic!("expected a native V4 proof");
    };
    let params = ParamsVerifier::read(parameters.as_slice()).unwrap();
    let verifier: VerifierKey =
        tagged_deserialize(bundle.file(Role::VerifierKey).unwrap()).unwrap();
    verifier.init().unwrap();
    let statement = call.public_inputs(intent.binding_commitment).unwrap();
    let verifies = |fields: &[Fr]| {
        verifier
            .verify(&params, native_proof, fields.iter().copied())
            .is_ok()
    };
    assert!(verifies(&statement), "invalid proof");
    let mut altered_fields_rejected = 0;
    for slot in 0..statement.len() {
        let mut changed = statement.clone();
        changed[slot] = changed[slot] + Fr::from(1u64);
        assert!(!verifies(&changed), "accepted altered field {slot}");
        altered_fields_rejected += 1;
    }
    let mut guaranteed = Vec::new();
    tagged_serialize(
        call.guaranteed_transcript.as_deref().unwrap(),
        &mut guaranteed,
    )
    .unwrap();
    // The first two fields bind this attempt's randomness. The rest state the operation.
    let mut shared = Vec::new();
    for field in &statement[2..] {
        shared.push(hex::encode(field.as_le_bytes()));
    }
    println!(
        "{}",
        json!({
            "statement": {
                "fieldCount": statement.len(), "sharedFields": shared,
                "alteredFieldsRejected": altered_fields_rejected,
            },
            "encoding": {
                "canonical": true, "bytes": bytes.len(), "publicIntentSha256": sha256(&bytes),
                "ttl": intent.ttl.to_secs(),
            },
            "callData": {
                "entrypoint": String::from_utf8(call.entry_point.to_vec()).unwrap(),
                "guaranteedTranscriptSha256": sha256(&guaranteed),
                "fallibleTranscript": call.fallible_transcript.is_some(),
            },
        })
    );
}
