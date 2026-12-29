//! Public Rust ownership and C++ ABI comparison for the scalar witness.
//! The ignored tests use the functional bundle and SRS from native client qualification.
use futures::executor::block_on;
use ledger::structure::{ContractAction, ProofVersioned};
use noctium_runtime::{
    artifacts::{self, Role, VerifiedBundle},
    chain_parameters::{LedgerParameters, decode_chain_parameters},
    control::TypedResponse,
    host::{self, Capability, Context, Limits, Operation, Provider},
    profile,
    proof::{self, ProofRequest, ProofService, ServiceError, TrustedParameters, WitnessTarget},
    witness_execution::{Error, WitnessExecution},
};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use serialize::{tagged_deserialize, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    future,
    io::Write,
    path::Path,
    process::{Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, VerifierKey},
};

#[allow(dead_code)]
#[expect(
    clippy::wrong_self_convention,
    reason = "The generated binding consumes its inputs to construct a target"
)]
mod generated_counter {
    include!(
        "fixtures/private-authoring/321/bindings/rust/NoctiumExamples.PrivateStateCounter.advance.rs"
    );
}

#[test]
fn generated_rust_binding_encodes_inputs_and_correlates_provider_replies() {
    let inputs = generated_counter::Inputs { arg_expected: 7 }.into_source_inputs();
    assert_eq!(inputs, BTreeMap::from([("expected".into(), json!("7"))]));
    let mut request = json!({
        "requestId": "42",
        "name": "NoctiumExamples.nextValue",
        "operation": "noctium.witness.NoctiumExamples.nextValue.v1",
        "capability": "NoctiumExamples.nextValue",
        "schema": "UIntRange<256>"
    });
    let reply =
        generated_counter::reply_NoctiumExamples_dnextValue(&request, "attempt", 7).unwrap();
    assert_eq!(reply.request_id, "42");
    assert_eq!(reply.value, Some(json!("7")));
    request["schema"] = json!("Bool");
    assert!(matches!(
        generated_counter::reply_NoctiumExamples_dnextValue(&request, "attempt", 7),
        Err(Error::InvalidSource)
    ));
}

const TTL: u64 = 2_000_000_000;

fn development_chain() -> LedgerParameters {
    decode_chain_parameters(include_bytes!(
        "fixtures/ledger-parameters/development.params"
    ))
    .unwrap()
}

fn required_env(name: &str) -> String {
    std::env::var(name).unwrap_or_else(|_| panic!("missing {name}"))
}

fn fixture() -> (VerifiedBundle, TrustedParameters) {
    let root = required_env("NOCTIUM_WITNESS_PUBLIC_BUNDLE");
    let manifest = required_env("NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256");
    let bundle = artifacts::verify(root.as_ref(), Some(&manifest)).unwrap();
    let bytes = std::fs::read(required_env("NOCTIUM_WITNESS_PUBLIC_PARAMETERS")).unwrap();
    let digest = required_env("NOCTIUM_WITNESS_PUBLIC_PARAMETERS_SHA256");
    let parameters = TrustedParameters::from_bytes(&bytes, 9, &digest).unwrap();
    (bundle, parameters)
}

fn same_degree_alternate_parameters(source: &[u8]) -> Vec<u8> {
    const POINT_BYTES: usize = 96;
    const G2_BYTES: usize = 384;
    let old_k = 10usize;
    let new_k = 9usize;
    assert_eq!(source.len(), 4 + (1 << old_k) * 2 * POINT_BYTES + G2_BYTES);
    assert_eq!(
        u32::from_le_bytes(source[..4].try_into().unwrap()),
        old_k as u32
    );
    let old_count = 1 << old_k;
    let new_count = 1 << new_k;
    let first_start = 4;
    let second_start = first_start + old_count * POINT_BYTES;
    let g2_start = second_start + old_count * POINT_BYTES;
    let mut alternate = Vec::with_capacity(4 + new_count * 2 * POINT_BYTES + G2_BYTES);
    alternate.extend_from_slice(&(new_k as u32).to_le_bytes());
    alternate.extend_from_slice(&source[first_start..first_start + new_count * POINT_BYTES]);
    alternate.extend_from_slice(&source[second_start..second_start + new_count * POINT_BYTES]);
    alternate.extend_from_slice(&source[g2_start..]);
    alternate
}

fn alternate_parameters() -> TrustedParameters {
    let source = std::fs::read(required_env("NOCTIUM_WITNESS_PUBLIC_ALT_PARAMETERS")).unwrap();
    let bytes = same_degree_alternate_parameters(&source);
    let digest = hex::encode(Sha256::digest(&bytes));
    TrustedParameters::from_bytes(&bytes, 9, &digest).unwrap()
}

fn source_context(plan: &Json, attempt_id: &str) -> Context {
    let mut operations = BTreeMap::<String, Operation>::new();
    let mut providers = Vec::new();
    let mut capability_map = BTreeMap::<String, (String, BTreeSet<String>)>::new();
    for signature in plan["witnesses"].as_array().unwrap() {
        let name = signature["name"].as_str().unwrap().to_owned();
        let operation = signature["operation"].as_str().unwrap().to_owned();
        let capability = signature["capability"].as_str().unwrap().to_owned();
        let private_key = signature["privateKey"].as_str().map(str::to_owned);
        let parameters = signature["parameters"].as_array().unwrap();
        let mut argument_schema = parameters
            .iter()
            .map(|parameter| {
                (
                    parameter["name"].as_str().unwrap().to_owned(),
                    parameter["type"].as_str().unwrap().to_owned(),
                )
            })
            .collect::<BTreeMap<_, _>>();
        if operation == host::READ {
            argument_schema.insert("key".into(), "Key".into());
        }
        operations.insert(
            operation.clone(),
            Operation {
                operation: operation.clone(),
                argument_schema,
                result_schema: signature["resultType"].as_str().unwrap().to_owned(),
            },
        );
        let prefix = private_key
            .as_deref()
            .map(|key| {
                key.rsplit_once('/')
                    .map(|(root, _)| format!("{root}/"))
                    .unwrap_or_else(|| key.to_owned())
            })
            .unwrap_or_else(|| "lookup/".into());
        let entry = capability_map
            .entry(capability.clone())
            .or_insert_with(|| (prefix.clone(), BTreeSet::new()));
        assert_eq!(entry.0, prefix);
        entry.1.insert(operation.clone());
        if private_key.is_some() {
            entry.1.insert(host::STAGE.into());
        }
        providers.push(Provider {
            input: name,
            operation,
            capability,
            arguments: private_key
                .map(|key| BTreeMap::from([("key".into(), json!(key))]))
                .unwrap_or_default(),
        });
    }
    let private = capability_map
        .entry("private".into())
        .or_insert_with(|| ("cache/".into(), BTreeSet::new()));
    private.1.insert(host::STAGE.into());
    let mut capabilities = capability_map
        .into_iter()
        .map(|(id, (key_prefix, operations))| Capability {
            id,
            namespace: "noctium".into(),
            key_prefix,
            operations: operations.into_iter().collect(),
        })
        .collect::<Vec<_>>();
    capabilities.push(Capability {
        id: "commit".into(),
        namespace: "noctium".into(),
        key_prefix: "cache/".into(),
        operations: vec![host::CAS.into()],
    });
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "preview-r0".into(),
        attempt_id: attempt_id.into(),
        capabilities,
        operations: operations.into_values().collect(),
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn inputs(expected: &str) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("expected".into(), json!(expected)),
        ("seed".into(), json!("7")),
    ])
}

fn scalar_reply(request: &Json, attempt_id: &str) -> Json {
    let value = match request["name"].as_str().unwrap() {
        "cache" => "1",
        "lookup" => "14",
        other => panic!("unexpected provider {other}"),
    };
    json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value,
    })
}

fn complete_source(
    execution: &mut WitnessExecution,
    attempt_id: &str,
) -> Option<(Json, Vec<String>)> {
    let mut callbacks = Vec::new();
    let mut previous: Option<Json> = None;
    for _ in 0..64 {
        let status = execution.advance().unwrap();
        match status["status"].as_str().unwrap() {
            "completed" => {
                assert_eq!(callbacks, ["cache", "cache", "lookup", "cache", "lookup"]);
                return Some((status["result"].clone(), callbacks));
            }
            "failed" => return None,
            "need_host" => {
                let request = &status["request"];
                let name = request["name"].as_str().unwrap();
                let response = scalar_reply(request, attempt_id);
                if callbacks.is_empty() {
                    previous = Some(response.clone());
                } else if let Some(stale) = previous.take() {
                    // The second cache operation is identical except for its request ID.
                    assert!(stale["requestId"] != response["requestId"]);
                    let mut expected = response.clone();
                    expected["requestId"] = stale["requestId"].clone();
                    assert!(stale == expected);
                    let private = execution.private_request().unwrap();
                    assert!(matches!(
                        execution.resume_typed(serde_json::from_value(stale).unwrap()),
                        Err(Error::InvalidSource)
                    ));
                    assert!(execution.advance().unwrap().as_json() == status.as_json());
                    assert!(execution.private_request().unwrap().as_json() == private.as_json());
                }
                callbacks.push(name.to_owned());
                execution
                    .resume_typed(serde_json::from_value(response).unwrap())
                    .unwrap();
            }
            other => panic!("unexpected source status {other}"),
        }
    }
    panic!("source witness exceeded the request bound")
}

fn source_inputs_and_context(
    plan: &Json,
    expected: &str,
    attempt: &str,
) -> (BTreeMap<String, Json>, Context) {
    (inputs(expected), source_context(plan, attempt))
}

fn descriptor() -> Json {
    json!({
        "abiVersion": 1,
        "policy": {
            "networkId": "noctium-test",
            "genesis": "8".repeat(64),
            "specVersion": 3000000,
            "transactionVersion": 4,
            "profile": profile::NAME,
            "maxDust": "10000000000000000000000"
        },
        "capabilities": {
            "chain": "chain",
            "funding": "wallet",
            "signing": "signer",
            "journal": "store"
        }
    })
}

fn deployment_context(attempt_id: &str) -> Context {
    Context {
        protocol_version: 1,
        namespace: "noctium-deploy".into(),
        base_revision: "deployment-r0".into(),
        attempt_id: attempt_id.into(),
        capabilities: vec![Capability {
            id: "commit".into(),
            namespace: "noctium-deploy".into(),
            key_prefix: "deploy/".into(),
            operations: vec![host::CAS.into()],
        }],
        operations: Vec::new(),
        providers: Vec::new(),
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

struct CountingLocalProver {
    calls: AtomicUsize,
}
impl ProofService for CountingLocalProver {
    async fn prove(&self, request: ProofRequest<'_>) -> std::result::Result<Vec<u8>, ServiceError> {
        self.calls.fetch_add(1, Ordering::SeqCst);
        request.prove_locally(OsRng).await
    }
}

struct PendingProofService;
impl ProofService for PendingProofService {
    async fn prove(
        &self,
        _request: ProofRequest<'_>,
    ) -> std::result::Result<Vec<u8>, ServiceError> {
        future::pending().await
    }
}

#[test]
#[ignore = "requires the authenticated functional source bundle and pinned public SRS fixtures"]
fn public_rust_api_owns_source_inputs_runtime_proof_and_client_handoff() {
    let (bundle, parameters) = fixture();
    let alternate = alternate_parameters();
    assert_eq!(alternate.k(), parameters.k());
    assert_ne!(alternate.sha256(), parameters.sha256());
    let control_plan: Json =
        serde_json::from_slice(bundle.file(Role::WitnessControl).unwrap()).unwrap();
    let state = br#"{"state":{}}"#;
    let attempt = "a".repeat(64);
    let mut rng = OsRng;

    // The same target rejects an independently identified, same-degree parameter set.
    let mismatched_target =
        WitnessTarget::from_state_config(&bundle, state, &parameters, TTL, &mut rng).unwrap();
    let (bad_inputs, bad_context) = source_inputs_and_context(&control_plan, "14", &attempt);
    assert!(matches!(
        WitnessExecution::from_target(
            &bundle,
            mismatched_target,
            bad_inputs,
            bad_context,
            &alternate,
            &ledger::structure::INITIAL_PARAMETERS,
            TTL,
        ),
        Err(Error::Proof(proof::Error::BindingMismatch))
    ));

    // A different source invocation over the same sidecar fails its source assertion.
    let wrong_target =
        WitnessTarget::from_state_config(&bundle, state, &parameters, TTL, &mut rng).unwrap();
    let (wrong_inputs, wrong_context) =
        source_inputs_and_context(&control_plan, "15", &"b".repeat(64));
    let mut wrong = WitnessExecution::from_target(
        &bundle,
        wrong_target,
        wrong_inputs,
        wrong_context,
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
        TTL,
    )
    .unwrap();
    assert!(complete_source(&mut wrong, &"b".repeat(64)).is_none());
    assert!(matches!(
        wrong.prepare_proof(&bundle, TTL, &mut rng),
        Err(Error::InvalidSource)
    ));

    let cancelled_target =
        WitnessTarget::from_state_config(&bundle, state, &parameters, TTL, &mut rng).unwrap();
    let (cancelled_inputs, cancelled_context) =
        source_inputs_and_context(&control_plan, "14", &"c".repeat(64));
    let mut cancelled = WitnessExecution::from_target(
        &bundle,
        cancelled_target,
        cancelled_inputs,
        cancelled_context,
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
        TTL,
    )
    .unwrap();
    let pending = cancelled.advance().unwrap();
    assert_eq!(pending["status"], "need_host");
    let late = scalar_reply(&pending["request"], &"c".repeat(64));
    assert!(cancelled.private_request().is_ok());
    assert_eq!(cancelled.cancel().unwrap()["status"], "cancelled");
    assert!(matches!(
        cancelled.resume_typed(serde_json::from_value(late).unwrap()),
        Err(Error::State)
    ));
    assert!(matches!(cancelled.private_request(), Err(Error::State)));
    assert!(matches!(cancelled.advance(), Err(Error::State)));
    assert!(matches!(
        cancelled.prepare_proof(&bundle, TTL, &mut rng),
        Err(Error::State)
    ));

    let target =
        WitnessTarget::from_state_config(&bundle, state, &parameters, TTL, &mut rng).unwrap();
    let address = target.contract_address().to_owned();
    let (source_inputs, context) = source_inputs_and_context(&control_plan, "14", &attempt);
    let mut execution = WitnessExecution::from_target(
        &bundle,
        target,
        source_inputs,
        context,
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
        TTL,
    )
    .unwrap();
    assert_eq!(execution.contract_address(), address);
    assert_eq!(execution.entrypoint(), "claim");
    assert!(complete_source(&mut execution, &attempt).is_some());

    // Failed preflight keeps the completed source invocation available for a corrected retry.
    assert!(matches!(
        execution.prepare_proof(&bundle, TTL + 1, &mut rng),
        Err(Error::Proof(proof::Error::BindingMismatch))
    ));
    let mut proof = execution.prepare_proof(&bundle, TTL, &mut rng).unwrap();

    // A same-k SRS mismatch rejects before the proof service sees private witness material.
    let service = CountingLocalProver {
        calls: AtomicUsize::new(0),
    };
    assert!(matches!(
        block_on(proof.prove(&service, &alternate, 1_048_576, future::pending())),
        Err(Error::Proof(proof::Error::InvalidParameters))
    ));
    assert_eq!(service.calls.load(Ordering::SeqCst), 0);

    let mut proved =
        block_on(proof.prove(&service, &parameters, 1_048_576, future::pending())).unwrap();
    assert_eq!(service.calls.load(Ordering::SeqCst), 1);
    assert!(matches!(
        block_on(proof.prove(&service, &parameters, 1_048_576, future::pending())),
        Err(Error::State)
    ));
    assert_eq!(service.calls.load(Ordering::SeqCst), 1);

    let descriptor = serde_json::to_vec(&descriptor()).unwrap();
    assert!(matches!(
        proved.start_call_client(b"{}"),
        Err(Error::InvalidClientDescriptor)
    ));
    let deploy_context = deployment_context(&"c".repeat(64));
    let setup = serde_json::to_vec(&json!({"hostContext":deploy_context,"stages":[]})).unwrap();
    let mut deploy_client = proved.start_deployment_client(&descriptor, &setup).unwrap();
    assert!(deploy_client.status().is_object());
    assert!(matches!(
        proved.start_deployment_client(&descriptor, &setup),
        Err(Error::State)
    ));
    let mut call_client = proved.start_call_client(&descriptor).unwrap();
    assert!(call_client.status().is_object());
    assert!(matches!(
        proved.start_call_client(&descriptor),
        Err(Error::Client(noctium_runtime::client::Error::State))
    ));
    assert!(call_client.detachable());
    let _ = (&mut deploy_client, &mut call_client);

    // A completed source handoff is terminal after either explicit cancellation or a dropped
    // proof future that was polled. In both cases its private Runtime is discarded.
    let cancel_target =
        WitnessTarget::from_state_config(&bundle, state, &parameters, TTL, &mut rng).unwrap();
    let (cancel_inputs, cancel_context) =
        source_inputs_and_context(&control_plan, "14", &"d".repeat(64));
    let mut cancel_execution = WitnessExecution::from_target(
        &bundle,
        cancel_target,
        cancel_inputs,
        cancel_context,
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
        TTL,
    )
    .unwrap();
    assert!(complete_source(&mut cancel_execution, &"d".repeat(64)).is_some());
    let mut cancel_proof = cancel_execution
        .prepare_proof(&bundle, TTL, &mut rng)
        .unwrap();
    assert!(matches!(
        block_on(cancel_proof.prove(
            &PendingProofService,
            &parameters,
            1_048_576,
            future::ready(proof::Abort::Cancelled),
        )),
        Err(Error::Proof(proof::Error::Cancelled))
    ));
    assert!(matches!(
        block_on(cancel_proof.prove(&service, &parameters, 1_048_576, future::pending(),)),
        Err(Error::State)
    ));

    let drop_target =
        WitnessTarget::from_state_config(&bundle, state, &parameters, TTL, &mut rng).unwrap();
    let (drop_inputs, drop_context) =
        source_inputs_and_context(&control_plan, "14", &"e".repeat(64));
    let mut drop_execution = WitnessExecution::from_target(
        &bundle,
        drop_target,
        drop_inputs,
        drop_context,
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
        TTL,
    )
    .unwrap();
    assert!(complete_source(&mut drop_execution, &"e".repeat(64)).is_some());
    let mut dropped_proof = drop_execution
        .prepare_proof(&bundle, TTL, &mut rng)
        .unwrap();
    block_on(async {
        let mut attempt = Box::pin(dropped_proof.prove(
            &PendingProofService,
            &parameters,
            1_048_576,
            future::pending(),
        ));
        assert!(futures::poll!(attempt.as_mut()).is_pending());
        drop(attempt);
    });
    assert!(matches!(
        block_on(dropped_proof.prove(&service, &parameters, 1_048_576, future::pending(),)),
        Err(Error::State)
    ));
}

// The five unguarded ScalarWitness groups for total = 14, independent of
// either host's transcript encoder. Both complete statements already verified.
fn compare_scalar_statements(host: &[Fr], rust: &[Fr], rejects: impl Fn(&[Fr]) -> bool) {
    let f = Fr::from;
    let marker = -f(2u64);
    #[rustfmt::skip]
    let expected = [
        f(16), f(1), f(1), marker, f(14),
        f(12), f(1), marker, f(14),
        f(16), f(1), f(1), f(1), f(0),
        f(17), f(1), f(1), f(1), f(14),
        f(145),
    ];
    for statement in [host, rust] {
        assert_eq!(statement.len(), 22);
        assert_eq!(statement[2..], expected);
    }
    // Replace the binding input and communication commitment independently,
    // then cross both together. Each proof is tied to its own randomization.
    for slot in 0..2 {
        assert_ne!(host[slot], rust[slot]);
        let mut changed = host.to_vec();
        changed[slot] = rust[slot];
        assert!(rejects(&changed), "accepted crossed header field {slot}");
    }
    assert!(rejects(rust), "accepted both crossed header fields");
}

// The generated TypeScript API returns a public intent and a void result.
// Never substitute a host-supplied source result for the independent Rust run.
#[test]
#[ignore = "requires fresh Node and Chrome public intents, scalar bundle and the K9 parameters"]
fn packaged_typescript_and_rust_verify_one_scalar_witness_statement() {
    use base_crypto::time::Timestamp;
    use ledger::{dust::DustActions, structure::UnshieldedOffer};
    use storage::arena::Sp;

    let (bundle, parameters) = fixture();
    let plan: Json = serde_json::from_slice(bundle.file(Role::WitnessControl).unwrap()).unwrap();
    let mut rng = OsRng;
    let target =
        WitnessTarget::from_state_config(&bundle, br#"{"state":{}}"#, &parameters, TTL, &mut rng)
            .unwrap();
    let attempt = "a".repeat(64);
    let (inputs, context) = source_inputs_and_context(&plan, "14", &attempt);
    let mut rust = WitnessExecution::from_target(
        &bundle,
        target,
        inputs,
        context,
        &parameters,
        &development_chain(),
        TTL,
    )
    .unwrap();
    assert_eq!(rust.entrypoint(), "claim");
    let (result, callbacks) = complete_source(&mut rust, &attempt).unwrap();
    assert_eq!(result, json!("14"));
    let mut prepared = rust.prepare_proof(&bundle, TTL, &mut rng).unwrap();
    let proved = block_on(prepared.prove(
        &proof::LocalProver::new(OsRng),
        &parameters,
        1_048_576,
        future::pending(),
    ))
    .unwrap();
    let rust_bytes = proved.public_serialized().unwrap();
    let parameter_bytes = std::fs::read(required_env("NOCTIUM_WITNESS_PUBLIC_PARAMETERS")).unwrap();
    let digest = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
    assert_eq!(digest(&parameter_bytes), parameters.sha256());
    let params = ParamsVerifier::read(parameter_bytes.as_slice()).unwrap();
    let verifier: VerifierKey =
        tagged_deserialize(bundle.file(Role::VerifierKey).unwrap()).unwrap();
    verifier.init().unwrap();
    // A native CALL proof does not authenticate the whole intent envelope.
    // Require the same unfunded fixture on Rust and both SDK hosts.
    let decode = |bytes: &[u8]| {
        let intent: proof::PublicProvedNativeIntent = tagged_deserialize(bytes).unwrap();
        let mut canonical = Vec::new();
        tagged_serialize(&intent, &mut canonical).unwrap();
        assert!(canonical == bytes);
        (intent.ttl == Timestamp::from_secs(TTL)
            && intent.guaranteed_unshielded_offer.is_none()
            && intent.fallible_unshielded_offer.is_none()
            && intent.dust_actions.is_none())
        .then_some(intent)
    };
    let verify = |intent: &proof::PublicProvedNativeIntent| {
        assert_eq!(intent.actions.len(), 1);
        let ContractAction::Call(call) = intent.actions.iter_deref().next().unwrap() else {
            panic!("expected one public CALL");
        };
        let ProofVersioned::V4(native_proof) = &call.proof else {
            panic!("expected a native V4 proof");
        };
        let statement = call.public_inputs(intent.binding_commitment).unwrap();
        verifier
            .verify(&params, native_proof, statement.iter().copied())
            .unwrap();
        (call.clone(), statement)
    };
    let (reference, statement) = verify(&decode(&rust_bytes).expect("unexpected Rust envelope"));
    let mut digests = BTreeSet::from([digest(&rust_bytes)]);
    let mut previous_headers = None;
    let mut reports = json!({});
    for host in ["node", "chrome"] {
        let path =
            Path::new(&required_env("NOCTIUM_TYPESCRIPT_PROOFS")).join(format!("{host}.intent"));
        let bytes = std::fs::read(path).unwrap();
        let sha256 = digest(&bytes);
        assert!(digests.insert(sha256.clone()), "reused public intent");
        let intent = decode(&bytes).expect("unexpected SDK envelope");
        let (call, fields) = verify(&intent);
        let reject = |changed: proof::PublicProvedNativeIntent| {
            let mut crossed = Vec::new();
            tagged_serialize(&changed, &mut crossed).unwrap();
            assert!(decode(&crossed).is_none(), "accepted altered SDK envelope");
        };
        let mut changed = intent.clone();
        changed.ttl = Timestamp::from_secs(TTL + 1);
        reject(changed);
        let offer = Sp::new(UnshieldedOffer {
            inputs: Default::default(),
            outputs: Default::default(),
            signatures: Default::default(),
        });
        let mut changed = intent.clone();
        changed.guaranteed_unshielded_offer = Some(offer.clone());
        reject(changed);
        let mut changed = intent.clone();
        changed.fallible_unshielded_offer = Some(offer);
        reject(changed);
        let mut changed = intent;
        changed.dust_actions = Some(Sp::new(DustActions {
            spends: Default::default(),
            registrations: Default::default(),
            ctime: changed.ttl,
        }));
        reject(changed);
        assert_eq!(call.entry_point, reference.entry_point);
        assert_eq!(call.guaranteed_transcript, reference.guaranteed_transcript);
        assert_eq!(call.fallible_transcript, reference.fallible_transcript);
        let ProofVersioned::V4(native_proof) = &call.proof else {
            unreachable!();
        };
        compare_scalar_statements(&fields, &statement, |changed| {
            verifier
                .verify(&params, native_proof, changed.iter().copied())
                .is_err()
        });
        if let Some((binding, communication)) = previous_headers {
            assert!(fields[0] != binding && fields[1] != communication);
        }
        previous_headers = Some((fields[0], fields[1]));
        reports[host] = json!({
            "publicIntentSha256": sha256,
            "intentEnvelopeChangesRejected": 4,
            "publicStatementFields": fields.len(),
            "matchingTranscriptFields": fields.len() - 2,
            "individuallyCrossedHeadersRejected": 2,
            "crossedStatementRejected": true,
        });
    }
    println!(
        "{}",
        json!({"hosts": reports, "rustIntentSha256": digest(&rust_bytes), "callbacks": callbacks})
    );
}

#[test]
#[ignore = "requires the packaged C++ smoke, scalar bundle and the K9 parameters"]
fn packaged_cpp_and_rust_verify_the_same_scalar_witness_statement() {
    let (bundle, parameters) = fixture();
    let control_plan: Json =
        serde_json::from_slice(bundle.file(Role::WitnessControl).unwrap()).unwrap();
    let bundle_root = required_env("NOCTIUM_WITNESS_PUBLIC_BUNDLE");
    let parameter_path = required_env("NOCTIUM_WITNESS_PUBLIC_PARAMETERS");
    let target_descriptor = json!({
        "abiVersion": 1,
        "bundleDirectory": bundle_root,
        "trustedManifestSha256": required_env("NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256"),
        "proofParametersSha256": parameters.sha256(),
        "k": parameters.k(),
        "ttl": TTL,
        "profile": profile::NAME,
    });
    let mut proof_descriptor = target_descriptor.clone();
    let proof_fields = proof_descriptor.as_object_mut().unwrap();
    proof_fields.remove("bundleDirectory");
    proof_fields.insert("proofServiceCapability".into(), json!("host.prover"));
    proof_fields.insert("maxResponseBytes".into(), json!(1_048_576));

    let cpp_attempt = "b".repeat(64);
    let (cpp_inputs, cpp_context) = source_inputs_and_context(&control_plan, "14", &cpp_attempt);
    let mut child = Command::new(required_env("NOCTIUM_WITNESS_PUBLIC_CPP"))
        .arg(Path::new(&bundle_root).join("witness/entrypoint.control.json"))
        .arg(&parameter_path)
        .arg(
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("tests/fixtures/ledger-parameters/development.params"),
        )
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    writeln!(input, "{target_descriptor}").unwrap();
    writeln!(input, "{proof_descriptor}").unwrap();
    writeln!(
        input,
        "{}",
        json!({"abiVersion":1,"inputs":cpp_inputs,"hostContext":cpp_context})
    )
    .unwrap();
    drop(input);
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "packaged C++ smoke failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let cpp: Json = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(cpp["crossedCallbackRejected"], true);
    assert_eq!(cpp["staleReplyRejected"], true);
    let cpp_proof = &cpp["proof"];
    assert_eq!(cpp_proof["abiVersion"], 1);
    assert_eq!(cpp_proof["status"], "proved");
    assert_eq!(cpp_proof["profile"], profile::NAME);
    assert_eq!(cpp_proof["intentEncoding"], "public-pedersen-commitment");
    assert_eq!(cpp_proof["funded"], false);
    assert_eq!(cpp_proof["submitted"], false);
    let cpp_bytes = hex::decode(cpp_proof["publicIntentHex"].as_str().unwrap()).unwrap();
    assert_eq!(
        cpp_proof["publicIntentSha256"],
        hex::encode(Sha256::digest(&cpp_bytes))
    );

    let state = br#"{"state":{}}"#;
    let mut rng = OsRng;
    let rust_target =
        WitnessTarget::from_state_config(&bundle, state, &parameters, TTL, &mut rng).unwrap();
    let attempt = "a".repeat(64);
    let (rust_inputs, rust_context) = source_inputs_and_context(&control_plan, "14", &attempt);
    let mut rust = WitnessExecution::from_target(
        &bundle,
        rust_target,
        rust_inputs,
        rust_context,
        &parameters,
        &development_chain(),
        TTL,
    )
    .unwrap();
    assert_eq!(rust.entrypoint(), "claim");
    let (result, callbacks) = complete_source(&mut rust, &attempt).unwrap();
    assert_eq!(result, json!("14"));
    assert_eq!(cpp["result"], result);
    assert_eq!(cpp["callbacks"], json!(callbacks));
    let mut prepared = rust.prepare_proof(&bundle, TTL, &mut rng).unwrap();
    let proved = block_on(prepared.prove(
        &proof::LocalProver::new(OsRng),
        &parameters,
        1_048_576,
        future::pending(),
    ))
    .unwrap();
    let rust_bytes = proved.public_serialized().unwrap();

    let parameter_bytes = std::fs::read(&parameter_path).unwrap();
    assert_eq!(
        hex::encode(Sha256::digest(&parameter_bytes)),
        parameters.sha256()
    );
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice()).unwrap();
    let vk_bytes = bundle.file(Role::VerifierKey).unwrap();
    let verifier: VerifierKey = tagged_deserialize(vk_bytes).unwrap();
    verifier.init().unwrap();

    let cpp_intent: proof::PublicProvedNativeIntent =
        tagged_deserialize(cpp_bytes.as_slice()).unwrap();
    let rust_intent: proof::PublicProvedNativeIntent =
        tagged_deserialize(rust_bytes.as_slice()).unwrap();
    let verify = |intent: &proof::PublicProvedNativeIntent, bytes: &[u8]| {
        let mut canonical = Vec::new();
        tagged_serialize(intent, &mut canonical).unwrap();
        assert_eq!(canonical, bytes);
        assert_eq!(intent.actions.len(), 1);
        let ContractAction::Call(call) = intent.actions.iter_deref().next().unwrap() else {
            panic!("expected one public CALL");
        };
        let ProofVersioned::V4(proof) = &call.proof else {
            panic!("expected a native V4 proof");
        };
        let statement = call.public_inputs(intent.binding_commitment).unwrap();
        verifier
            .verify(&verifier_parameters, proof, statement.iter().copied())
            .unwrap();
        (call.clone(), statement)
    };
    let (cpp_call, cpp_statement) = verify(&cpp_intent, &cpp_bytes);
    let (rust_call, rust_statement) = verify(&rust_intent, &rust_bytes);
    assert_eq!(cpp_call.entry_point, rust_call.entry_point);
    assert_eq!(
        cpp_call.guaranteed_transcript,
        rust_call.guaranteed_transcript
    );
    assert_eq!(cpp_call.fallible_transcript, rust_call.fallible_transcript);
    let ProofVersioned::V4(cpp_native_proof) = &cpp_call.proof else {
        unreachable!();
    };
    compare_scalar_statements(&cpp_statement, &rust_statement, |changed| {
        verifier
            .verify(
                &verifier_parameters,
                cpp_native_proof,
                changed.iter().copied(),
            )
            .is_err()
    });
    println!(
        "{}",
        json!({
            "result": result,
            "callbacks": callbacks,
            "publicStatementFields": rust_statement.len(),
            "matchingTranscriptFields": rust_statement.len() - 2,
            "rustStaleReplyRejected": true,
            "hostReportedStaleReplyRejected": true,
            "individuallyCrossedHeadersRejected": 2,
            "crossedCallbackRejected": true,
            "crossedStatementRejected": true,
        })
    );
}

#[test]
#[ignore = "requires the packaged Swift report, authenticated bundle and SRS"]
fn packaged_swift_and_rust_verify_one_scalar_witness_statement() {
    let (bundle, parameters) = fixture();
    let corpus: Json =
        serde_json::from_slice(&std::fs::read(required_env("NOCTIUM_SWIFT_RUST_CORPUS")).unwrap())
            .unwrap();
    let swift: Json =
        serde_json::from_slice(&std::fs::read(required_env("NOCTIUM_SWIFT_RUST_REPORT")).unwrap())
            .unwrap();
    assert_eq!(swift["staleReplyRejected"], true);
    assert_eq!(corpus["abiVersion"], 1);
    assert_eq!(corpus["inputs"], json!({"expected":"14","seed":"7"}));
    let inputs: BTreeMap<String, Json> = serde_json::from_value(corpus["inputs"].clone()).unwrap();
    let context: Context = serde_json::from_value(corpus["hostContext"].clone()).unwrap();
    let attempt = context.attempt_id.clone();
    let state = br#"{"state":{}}"#;
    let mut rng = OsRng;
    let target =
        WitnessTarget::from_state_config(&bundle, state, &parameters, TTL, &mut rng).unwrap();
    let mut rust = WitnessExecution::from_target(
        &bundle,
        target,
        inputs,
        context,
        &parameters,
        &development_chain(),
        TTL,
    )
    .unwrap();

    let pending = rust.advance().unwrap();
    let request = &pending["request"];
    let crossed: TypedResponse = serde_json::from_value(json!({
        "protocolVersion":2,
        "requestId":request["requestId"],
        "attemptId":"c".repeat(64),
        "outcome":"value",
        "operation":request["operation"],
        "capability":request["capability"],
        "schema":request["schema"],
        "value":"1",
    }))
    .unwrap();
    assert!(rust.resume_typed(crossed).is_err());
    assert_eq!(rust.advance().unwrap().as_json(), pending.as_json());
    assert!(
        artifacts::verify(
            required_env("NOCTIUM_WITNESS_PUBLIC_BUNDLE").as_ref(),
            Some(&"0".repeat(64)),
        )
        .is_err()
    );

    let (result, callbacks) = complete_source(&mut rust, &attempt).unwrap();
    assert_eq!(result, swift["result"]);
    assert_eq!(json!(callbacks), swift["callbacks"]);
    let mut prepared = rust.prepare_proof(&bundle, TTL, &mut rng).unwrap();
    let proved = block_on(prepared.prove(
        &proof::LocalProver::new(OsRng),
        &parameters,
        1_048_576,
        future::pending(),
    ))
    .unwrap();
    let rust_bytes = proved.public_serialized().unwrap();
    let swift_intent = &swift["intent"];
    assert_eq!(swift_intent["status"], "proved");
    assert_eq!(swift_intent["profile"], profile::NAME);
    assert_eq!(swift_intent["funded"], false);
    assert_eq!(swift_intent["submitted"], false);
    let swift_bytes = hex::decode(swift_intent["publicIntentHex"].as_str().unwrap()).unwrap();
    assert_eq!(
        swift_intent["publicIntentSha256"],
        hex::encode(Sha256::digest(&swift_bytes)),
    );
    assert_ne!(rust_bytes, swift_bytes);

    let parameter_bytes = std::fs::read(required_env("NOCTIUM_WITNESS_PUBLIC_PARAMETERS")).unwrap();
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice()).unwrap();
    let verifier: VerifierKey =
        tagged_deserialize(bundle.file(Role::VerifierKey).unwrap()).unwrap();
    verifier.init().unwrap();
    let verify = |bytes: &[u8]| {
        let intent: proof::PublicProvedNativeIntent = tagged_deserialize(bytes).unwrap();
        let mut canonical = Vec::new();
        tagged_serialize(&intent, &mut canonical).unwrap();
        assert_eq!(canonical, bytes);
        assert_eq!(intent.actions.len(), 1);
        let ContractAction::Call(call) = intent.actions.iter_deref().next().unwrap() else {
            panic!("expected one public CALL");
        };
        let ProofVersioned::V4(native_proof) = &call.proof else {
            panic!("expected a native V4 proof");
        };
        let statement = call.public_inputs(intent.binding_commitment).unwrap();
        verifier
            .verify(
                &verifier_parameters,
                native_proof,
                statement.iter().copied(),
            )
            .unwrap();
        (call.clone(), statement)
    };
    let (swift_call, swift_statement) = verify(&swift_bytes);
    let (rust_call, rust_statement) = verify(&rust_bytes);
    assert_eq!(swift_call.entry_point, rust_call.entry_point);
    assert_eq!(
        swift_call.guaranteed_transcript,
        rust_call.guaranteed_transcript
    );
    assert_eq!(
        swift_call.fallible_transcript,
        rust_call.fallible_transcript
    );
    let ProofVersioned::V4(swift_proof) = &swift_call.proof else {
        unreachable!();
    };
    compare_scalar_statements(&swift_statement, &rust_statement, |changed| {
        verifier
            .verify(&verifier_parameters, swift_proof, changed.iter().copied())
            .is_err()
    });
    println!(
        "{}",
        json!({
            "result":result,
            "callbacks":callbacks,
            "bundleManifestSha256":required_env("NOCTIUM_WITNESS_PUBLIC_MANIFEST_SHA256"),
            "proofParametersSha256":parameters.sha256(),
            "swiftIntentSha256":hex::encode(Sha256::digest(&swift_bytes)),
            "rustIntentSha256":hex::encode(Sha256::digest(&rust_bytes)),
            "publicStatementFields":rust_statement.len(),
            "matchingTranscriptFields":rust_statement.len() - 2,
            "rustStaleReplyRejected": true,
            "hostReportedStaleReplyRejected": true,
            "individuallyCrossedHeadersRejected":2,
            "crossedReplyRejected":true,
            "mismatchedBundleRejected":true,
            "crossedStatementRejected":true,
        })
    );
}
