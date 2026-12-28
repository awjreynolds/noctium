#[path = "common/exact.rs"]
mod exact;
#[path = "common/input.rs"]
mod input;
use anyhow::{Context as _, Result};
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use input::input_path;
use noctium_runtime::{
    CheckedCircuit, Execution, Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
    proof::TrustedParameters,
};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs};
use transient_crypto::proofs::{ParamsVerifier, Zkir};

struct CheckedCall {
    circuit: CheckedCircuit,
    execution: Execution,
    changed: Execution,
}

fn compact_vectors() -> Result<Json> {
    Ok(serde_json::from_str(include_str!(
        "../../tests/compact/OpaqueMaybe.expected.json"
    ))?)
}

fn checked_call() -> Result<CheckedCall> {
    let directory = input_path(
        "NOCTIUM_OPAQUE_MAYBE_DIR",
        "the ledger and witness output of tests/OpaqueMaybe.lean",
    );
    let compact = compact_vectors()?;
    let mut plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("OpaqueMaybe.inspect.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(directory.join("OpaqueMaybe.inspect.zkir"))?)?;
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join("OpaqueMaybe.inspect.witness.control.json"),
    )?)?;
    let binding_text = control["binding"]
        .as_str()
        .context("missing witness binding")?;
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    let binding: Json = serde_json::from_str(binding_text)?;
    let address = ContractAddress::default();
    let start = |inputs| {
        Session::from_json_with_invocation_target(
            control.clone(),
            inputs,
            Context {
                protocol_version: 1,
                namespace: "noctium".into(),
                base_revision: "r0".into(),
                attempt_id: "b".repeat(64),
                capabilities: vec![Capability {
                    id: "commit".into(),
                    namespace: "noctium".into(),
                    key_prefix: "noctium/".into(),
                    operations: vec![host::CAS.into()],
                }],
                operations: vec![],
                providers: vec![],
                commit_capability: "commit".into(),
                limits: Limits::default(),
            },
            Some(&pin),
            Some(InvocationTarget {
                contract_address: hex::encode(address.0.0),
                entrypoint: "inspect".into(),
            }),
        )
    };
    let inputs = BTreeMap::from([
        (
            "textValue".into(),
            json!({"kind":"opaqueString","value":compact["stringSome"]["value"]}),
        ),
        (
            "bytesValue".into(),
            json!({"kind":"opaqueBytes","values":compact["bytesSome"]["value"]}),
        ),
    ]);
    let mut wrong_kind = inputs.clone();
    wrong_kind.insert("textValue".into(), inputs["bytesValue"].clone());
    exact::refused(start(wrong_kind), "invalid opaque string object");
    let mut session = start(inputs)?;
    let result = session.advance()?;
    assert_eq!(result["status"], "completed", "witness result: {result}");
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        address,
    )?;
    check(&execution, &circuit)?;
    let returns = execution.returns_json();
    for name in ["stringSome", "stringNone", "bytesSome", "bytesNone"] {
        let payload = if name.starts_with("string") {
            json!({"kind":"opaqueString","value":compact[name]["value"]})
        } else {
            json!({"kind":"opaqueBytes","values":compact[name]["value"]})
        };
        assert_eq!(
            returns[name]["fields"],
            json!([
                {"name":"is_some","value":{"kind":"bool","value":compact[name]["is_some"]}},
                {"name":"value","value":payload}
            ]),
            "{name}"
        );
    }
    assert_eq!(execution.returns().len(), 8);
    let payload_name = plan
        .return_views
        .iter()
        .find(|view| view.name == "stringSome")
        .and_then(|view| view.fields.get(1))
        .context("missing stringSome payload field")?;
    plan.returns
        .iter_mut()
        .find(|output| output.name == *payload_name)
        .context("missing physical stringSome return")?
        .expression = Expr::OpaqueEmpty {
        ty: "OpaqueString".into(),
    };
    let changed = prepare(
        &plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        address,
    )?;
    assert_ne!(
        execution.preimage.communications_commitment,
        changed.preimage.communications_commitment,
    );
    exact::refused(
        check(&changed, &circuit),
        "native circuit assertion or preimage check failed",
    );
    Ok(CheckedCall {
        circuit,
        execution,
        changed,
    })
}

#[test]
#[ignore = "needs fresh OpaqueMaybe ledger and witness output"]
fn opaque_maybe_preserves_payloads_and_binds_their_compressed_fields() -> Result<()> {
    checked_call()?;
    Ok(())
}

#[test]
#[ignore = "needs the output of tests/compact/opaque-maybe.mjs"]
fn opaque_maybe_vectors_match_fresh_compact_output() -> Result<()> {
    let path = input_path(
        "NOCTIUM_OPAQUE_MAYBE_COMPACT",
        "the output of tests/compact/opaque-maybe.mjs",
    );
    let live: Json = serde_json::from_reader(fs::File::open(path)?)?;
    assert_eq!(compact_vectors()?, live);
    Ok(())
}

#[test]
#[ignore = "needs fresh OpaqueMaybe output and the K9 parameters"]
fn opaque_maybe_proof_rejects_a_changed_return() -> Result<()> {
    let srs_path = input_path(
        "NOCTIUM_OPAQUE_MAYBE_PROOF_SRS",
        "the K9 parameter file bls_midnight_2p9",
    );
    let CheckedCall {
        circuit,
        execution,
        changed,
    } = checked_call()?;
    assert_eq!(circuit.k(), 9);
    let bytes = fs::read(srs_path)?;
    let parameters = TrustedParameters::from_bytes(
        &bytes,
        9,
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )?;
    let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (proof, mut statement, activity) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    let (commitment, _) = execution
        .preimage
        .communications_commitment
        .context("missing commitment")?;
    assert_eq!(statement.get(1), Some(&commitment));
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;

    let (changed_commitment, _) = changed
        .preimage
        .communications_commitment
        .context("missing changed commitment")?;
    statement[1] = changed_commitment;
    exact::refused(
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied()),
        "Invalid outer proof",
    );
    Ok(())
}
