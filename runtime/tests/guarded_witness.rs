#[path = "common/refusal.rs"]
mod refusal;
use refusal::refused;
#[path = "guarded_witness/impact.rs"]
mod impact;

use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state, field_decimal,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
    witness::{Parameter, WitnessSignature},
};
use onchain_runtime::state::StateValue;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

const SOURCE: &str =
    include_str!("fixtures/guarded-witness/321/GuardedWitness.claim.witness.control.json");
const NATIVE_PLAN: &str =
    include_str!("fixtures/guarded-witness/321/GuardedWitness.claim.impact.json");
const CIRCUIT: &[u8] = include_bytes!("fixtures/guarded-witness/321/GuardedWitness.claim.zkir");

fn signatures(plan: &Json) -> Vec<WitnessSignature> {
    plan["witnesses"]
        .as_array()
        .unwrap()
        .iter()
        .map(|value| WitnessSignature {
            name: value["name"].as_str().unwrap().to_owned(),
            operation: value["operation"].as_str().unwrap().to_owned(),
            capability: value["capability"].as_str().unwrap().to_owned(),
            parameters: value["parameters"]
                .as_array()
                .unwrap()
                .iter()
                .map(|parameter| Parameter {
                    name: parameter["name"].as_str().unwrap().to_owned(),
                    type_token: parameter["type"].as_str().unwrap().to_owned(),
                })
                .collect(),
            result_type: value["resultType"].as_str().unwrap().to_owned(),
            private_key: value["privateKey"].as_str().map(str::to_owned),
        })
        .collect()
}

fn source_context(signatures: &[WitnessSignature], attempt_id: &str) -> Context {
    let mut operations = BTreeMap::<String, Operation>::new();
    let mut providers = Vec::new();
    let mut capability_map = BTreeMap::<String, (String, BTreeSet<String>)>::new();
    for signature in signatures {
        let mut arguments: BTreeMap<_, _> = signature
            .parameters
            .iter()
            .map(|parameter| (parameter.name.clone(), parameter.type_token.clone()))
            .collect();
        if signature.operation == host::READ {
            arguments.insert("key".into(), "Key".into());
        }
        operations.insert(
            signature.operation.clone(),
            Operation {
                operation: signature.operation.clone(),
                argument_schema: arguments,
                result_schema: signature.result_type.clone(),
            },
        );
        let prefix = signature
            .private_key
            .as_deref()
            .map(|key| match key.rsplit_once('/') {
                Some((root, _)) => format!("{root}/"),
                None => key.to_owned(),
            })
            .unwrap_or_else(|| "lookup/".into());
        let entry = capability_map
            .entry(signature.capability.clone())
            .or_insert_with(|| (prefix.clone(), BTreeSet::new()));
        assert_eq!(entry.0, prefix);
        entry.1.insert(signature.operation.clone());
        if signature.private_key.is_some() {
            entry.1.insert(host::STAGE.into());
        }
        providers.push(Provider {
            input: signature.name.clone(),
            operation: signature.operation.clone(),
            capability: signature.capability.clone(),
            arguments: signature
                .private_key
                .as_ref()
                .map(|key| BTreeMap::from([("key".into(), json!(key))]))
                .unwrap_or_default(),
        });
    }
    let private = capability_map
        .entry("private".into())
        .or_insert_with(|| ("guarded/".into(), BTreeSet::new()));
    assert_eq!(private.0, "guarded/");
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
        key_prefix: "guarded/".into(),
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

fn binding(plan: &Json) -> Json {
    serde_json::from_str(plan["binding"].as_str().unwrap()).unwrap()
}

fn reply(request: &Json, attempt_id: &str, value: Json) -> TypedResponse {
    serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value,
    }))
    .unwrap()
}

fn bound_session(plan_text: &str, expected: &str, attempt_id: &str) -> (Session, Json) {
    let plan: Json = serde_json::from_str(plan_text).unwrap();
    (session_for_plan(plan.clone(), expected, attempt_id), plan)
}

fn session_for_plan(plan: Json, expected: &str, attempt_id: &str) -> Session {
    let digest = hex::encode(Sha256::digest(plan["binding"].as_str().unwrap().as_bytes()));
    let context = source_context(&signatures(&plan), attempt_id);
    let entrypoint = binding(&plan)["target"]["entrypoint"]
        .as_str()
        .unwrap_or("claim")
        .to_owned();
    Session::from_json_with_invocation_target(
        plan.clone(),
        BTreeMap::from([("expected".into(), json!(expected))]),
        context,
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint,
        }),
    )
    .unwrap()
}

fn state_native(state: &onchain_runtime::state::ChargedState<noctium_runtime::Db>) -> String {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected contract state array")
    };
    let StateValue::Cell(total) = slots.get(0).expect("total slot exists") else {
        panic!("expected Native total cell")
    };
    let mut fields = Vec::new();
    total.value_only_field_repr(&mut fields);
    assert_eq!(fields.len(), 1);
    field_decimal(fields[0])
}

#[test]
fn guarded_branch_binding_checks_selected_providers_and_native_constraints() {
    check_selected_providers(SOURCE, NATIVE_PLAN, CIRCUIT, |_, _, _| {});
}

fn finish_yes_branch(required: Option<usize>) -> Json {
    let mut plan: Json = serde_json::from_str(SOURCE).unwrap();
    let mut control = binding(&plan);
    if let Some(index) = required {
        control["calls"][index]["guard"] = json!({"tag":"bool","value":true});
        plan["binding"] = json!(control.to_string());
    }
    let attempt = "d".repeat(64);
    let mut session = session_for_plan(plan, "7", &attempt);
    for (name, value) in provider_replies(true, "7", "7", "7") {
        let status = session.advance().unwrap();
        assert_eq!(status["status"], "need_host");
        let request = &status["request"];
        assert_eq!(request["name"], name);
        session
            .resume_typed(reply(request, &attempt, value))
            .unwrap();
    }
    let status = session.advance().unwrap();
    if required.is_some() {
        refused(
            session.private_completion(&control["nativeRelation"]),
            "native witness inputs require a completed bound execution",
        );
    } else {
        session
            .private_completion(&control["nativeRelation"])
            .unwrap();
    }
    status
}

#[test]
fn finish_consumes_trailing_inactive_calls_without_requesting_a_provider() {
    let status = finish_yes_branch(None);
    assert_eq!(status["status"], "completed");
    assert_eq!(status["result"], "7");
}

#[test]
fn finish_refuses_each_skipped_required_call_after_the_selected_branch() {
    for index in 4..=6 {
        assert_eq!(
            finish_yes_branch(Some(index)),
            json!({"abiVersion":1,"status":"failed","error":{"code":"execution_rejected"}}),
            "required call {index}"
        );
    }
}

fn staged_write(expected: &str) -> Json {
    json!({"guarded/last":{"type":"Native","value":expected}})
}

fn provider_replies(
    choose: bool,
    expected: &str,
    amount: &str,
    tail: &str,
) -> Vec<(&'static str, Json)> {
    let mut replies = vec![("flag", json!(choose))];
    if choose {
        replies.push(("yesAmount", json!(amount)));
        if amount == expected {
            replies.push(("unit", json!({"kind":"unit"})));
        }
    } else {
        replies.push((
            "empty",
            json!({"kind":"struct","id":"GuardedWitness.Empty","fields":[]}),
        ));
        replies.push(("noAmount", json!(amount)));
    }
    if amount == expected {
        replies.push(("tail", json!(tail)));
    }
    replies
}

fn check_provider_view(
    session: &mut Session,
    request: &Json,
    name: &str,
    expected: &str,
    events: &mut Vec<String>,
) -> Json {
    assert_eq!(request["name"], name);
    let private = session.private_request().unwrap();
    for key in ["requestId", "attemptId", "name", "operation", "capability"] {
        assert_eq!(private[key], request[key]);
    }
    assert!(request.get("invocationWrites").is_none());
    if name == "tail" {
        events.push("stage".into());
        assert_eq!(
            request["arguments"],
            json!([{"name":"expected","type":"Native"}])
        );
        assert_eq!(private["arguments"], json!({"expected":expected}));
        assert_eq!(private["invocationWrites"], staged_write(expected));
    } else {
        assert_eq!(request["arguments"], json!([]));
        assert_eq!(private["arguments"], json!({}));
        assert_eq!(private["invocationWrites"], json!({}));
    }
    events.push(format!("witness:{name}"));
    assert_eq!(session.private_trace()["events"], json!(events));
    private
}

fn check_selected_providers(
    source: &str,
    plan: &str,
    relation: &[u8],
    mut on_checked: impl FnMut(Fr, bool, &noctium_runtime::Execution),
) {
    let native_plan: Plan = serde_json::from_str(plan).unwrap();
    let circuit = load_circuit(relation).unwrap();
    let plan_json: Json = serde_json::from_str(source).unwrap();
    let control = binding(&plan_json);
    // The request exposes the provider name. The binding distinguishes the
    // two static continuations of the same source site.
    let sites = [
        ("flag", "choice"),
        ("yesAmount", "yes-amount"),
        ("unit", "yes-unit"),
        ("tail", "after"),
        ("empty", "no-empty"),
        ("noAmount", "no-amount"),
        ("tail", "after"),
    ];
    let calls = control["calls"].as_array().unwrap();
    assert_eq!(calls.len(), sites.len());
    for (ordinal, (name, site)) in sites.into_iter().enumerate() {
        let call = &calls[ordinal];
        assert_eq!(call["ordinal"], ordinal.to_string());
        assert_eq!(call["name"], name);
        assert_eq!(call["site"], site);
        assert_eq!(call["path"], json!(["s0d0"]));
    }
    assert_eq!(
        native_plan
            .circuit
            .inputs
            .iter()
            .filter(|input| input.visibility == "private")
            .count(),
        5
    );

    let zero = Fr::from(0u64);
    let seven = Fr::from(7u64);
    let max = Fr(-Fr::from(1u64).0);
    for (prior, x) in [(zero, seven), (seven, zero), (max, max), (seven, seven)] {
        let expected = field_decimal(x);
        let initial = create_state(
            &native_plan,
            &BTreeMap::from([("total".into(), json!(field_decimal(prior)))]),
        )
        .unwrap();
        for (choose, attempt) in [(true, "a".repeat(64)), (false, "b".repeat(64))] {
            let (mut session, plan) = bound_session(source, &expected, &attempt);
            let mut events = Vec::new();
            for (name, value) in provider_replies(choose, &expected, &expected, &expected) {
                let status = session.advance().unwrap();
                assert_eq!(status["status"], "need_host");
                let request = &status["request"];
                check_provider_view(&mut session, request, name, &expected, &mut events);
                session
                    .resume_typed(reply(request, &attempt, value))
                    .unwrap();
            }
            let status = session.advance().unwrap();
            assert_eq!(status["status"], "completed", "{status}");
            assert_eq!(status["result"], expected);
            assert_eq!(session.private_trace()["events"], json!(events));

            let relation = binding(&plan)["nativeRelation"].clone();
            let completion = session.private_completion(&relation).unwrap();
            assert_eq!(completion["hostWrites"], staged_write(&expected));
            let native_inputs: BTreeMap<String, Json> =
                serde_json::from_value(completion["inputs"].clone()).unwrap();
            assert_eq!(native_inputs.len(), native_plan.circuit.inputs.len());
            for input in &native_plan.circuit.inputs {
                assert!(
                    native_inputs.contains_key(&input.name),
                    "missing {}",
                    input.name
                );
            }

            let inactive_name = if choose { "noAmount" } else { "yesAmount" };
            let inactive = control["calls"]
                .as_array()
                .unwrap()
                .iter()
                .find(|call| call["name"] == inactive_name)
                .unwrap()["inputs"][0]
                .as_str()
                .unwrap();
            assert_eq!(native_inputs[inactive], "0", "inactive field {inactive}");

            let mut execution = prepare(
                &native_plan,
                &native_inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            )
            .unwrap();
            check(&execution, &circuit).unwrap();
            assert_eq!(state_native(&execution.after.state), expected);
            assert_eq!(execution.returns_json()["observed"], expected);
            on_checked(x, choose, &execution);

            let private_names: Vec<_> = native_plan
                .circuit
                .inputs
                .iter()
                .filter(|input| input.visibility == "private")
                .map(|input| input.name.as_str())
                .collect();
            let position = private_names
                .iter()
                .position(|name| name == &inactive)
                .unwrap();
            execution.preimage.private_transcript[position] = Fr::from(9u64);
            refused(
                execution.preimage.check(circuit.as_ir()),
                "Failed direct assertion",
            );
        }
    }
}

#[test]
fn guarded_call_rejects_malformed_guard_before_requesting_a_provider() {
    check_malformed_guards(SOURCE);
}

fn check_malformed_guards(source: &str) {
    let attempt = "c".repeat(64);
    let start = |guard: Option<Json>| {
        let mut plan: Json = serde_json::from_str(source).unwrap();
        let mut control = binding(&plan);
        if let Some(guard) = guard {
            control["calls"][0]["guard"] = guard;
        }
        plan["binding"] = json!(serde_json::to_string(&control).unwrap());
        Session::from_json_with_invocation_target(
            plan.clone(),
            BTreeMap::from([("expected".into(), json!("7"))]),
            source_context(&signatures(&plan), &attempt),
            Some(&hex::encode(Sha256::digest(
                plan["binding"].as_str().unwrap().as_bytes(),
            ))),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "claim".into(),
            }),
        )
    };
    let status = start(None).unwrap().advance().unwrap();
    assert_eq!(status["status"], "need_host");
    for (guard, reason) in [
        (
            json!({"tag":"constant","value":"1"}),
            "native witness guard must be Bool",
        ),
        (
            json!({"tag":"reference","name":"unavailable"}),
            "native witness guard references an unavailable input",
        ),
    ] {
        refused(start(Some(guard)), reason);
    }
}

#[derive(Debug, PartialEq)]
struct CallbackObservation {
    names: Vec<String>,
    terminal: String,
    staged: Option<String>,
}

// Collect observations from the session itself. Keep the complete public
// messages for the separate comparison of different rejected replies.
fn observe_branch(
    source: &str,
    choose: bool,
    expected: &str,
    amount: &str,
    tail: &str,
) -> (CallbackObservation, Vec<Json>) {
    let attempt = "a".repeat(64);
    let (mut session, plan) = bound_session(source, expected, &attempt);
    let mut events = Vec::new();
    let mut public = Vec::new();
    let mut names = Vec::new();
    let mut staged = None;
    let mut previous_id = 0;
    for (name, value) in provider_replies(choose, expected, amount, tail) {
        let mut status = session.advance().unwrap();
        assert_eq!(status["status"], "need_host");
        let request = &status["request"];
        let private = check_provider_view(&mut session, request, name, expected, &mut events);
        names.push(request["name"].as_str().unwrap().to_owned());
        if request["name"] == "tail" {
            let seen = private["invocationWrites"]["guarded/last"]["value"]
                .as_str()
                .unwrap();
            assert!(staged.replace(seen.to_owned()).is_none());
        }
        let resumed = session
            .resume_typed(reply(request, &attempt, value))
            .unwrap();
        // The process-wide counter advances across sessions. Use the real ID
        // for correlation, then compare all other fields in callback order.
        let id = request["requestId"]
            .as_str()
            .unwrap()
            .parse::<u64>()
            .unwrap();
        assert!(id > previous_id);
        previous_id = id;
        status["request"]
            .as_object_mut()
            .unwrap()
            .remove("requestId");
        public.extend([status, resumed]);
    }
    let status = session.advance().unwrap();
    assert_eq!(session.private_trace()["events"], json!(events));
    if amount == expected && tail == expected {
        assert_eq!(status["status"], "completed");
        assert_eq!(status["result"], expected);
    } else {
        assert_eq!(
            status,
            json!({"abiVersion":1,"status":"failed","error":{"code":"execution_rejected"}})
        );
        refused(session.private_request(), "invalid control lifecycle state");
        refused(
            session.private_completion(&binding(&plan)["nativeRelation"]),
            "native witness inputs require a completed bound execution",
        );
        assert_eq!(session.advance().unwrap(), status);
    }
    let terminal = status["status"].as_str().unwrap().to_owned();
    public.push(status);
    (
        CallbackObservation {
            names,
            terminal,
            staged,
        },
        public,
    )
}

fn check_guarded_observations(source: &str) {
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Phase {
        Success,
        Early,
        Late,
    }

    let mut cases = Vec::new();
    for choose in [true, false] {
        for expected in ["0", "7"] {
            let success = observe_branch(source, choose, expected, expected, expected);
            let early = observe_branch(source, choose, expected, "6", expected);
            let late = observe_branch(source, choose, expected, expected, "6");
            assert_eq!(
                early,
                observe_branch(source, choose, expected, "8", expected)
            );
            assert_eq!(
                late,
                observe_branch(source, choose, expected, expected, "8")
            );
            assert_ne!(early.1, late.1);
            cases.push((choose, expected, Phase::Success, success.0));
            cases.push((choose, expected, Phase::Early, early.0));
            cases.push((choose, expected, Phase::Late, late.0));
        }
    }
    // This projection excludes the public success result, request IDs and timing.
    for (branch, x, phase, a) in &cases {
        for (other_branch, y, other_phase, b) in &cases {
            let same_path = branch == other_branch && phase == other_phase;
            assert_eq!(a.names == b.names && a.terminal == b.terminal, same_path);
            assert_eq!(a == b, same_path && (*phase == Phase::Early || x == y));
        }
    }
}

#[test]
#[ignore = "requires fresh identical guarded builds and the pinned K9 parameters"]
fn guarded_witness_proves_both_branches() -> anyhow::Result<()> {
    use base_crypto::fab::AlignedValue;
    use futures::executor::block_on;
    use noctium_runtime::{artifacts::digest, field_value, proof::TrustedParameters};
    use rand::rngs::OsRng;
    use std::{env, fs, path::PathBuf};
    use transient_crypto::proofs::{ParamsVerifier, Zkir};

    const PIN: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
    let root = PathBuf::from(env::var("NOCTIUM_GUARDED_DIR")?);
    let read = |suffix: &str| -> std::io::Result<String> {
        let name = format!("GuardedWitness.claim.{suffix}");
        fs::read_to_string(root.join("baseline").join(name))
    };
    let source = read("witness.control.json")?;
    let plan = read("impact.json")?;
    let relation = read("zkir")?;
    let control: Json = serde_json::from_str(&source)?;
    assert_eq!(control["binding"], read("witness.json")?);
    assert_eq!(
        binding(&control)["nativeRelation"],
        serde_json::from_str::<Json>(&relation)?
    );
    let circuit = load_circuit(relation.as_bytes())?;
    assert_eq!(circuit.k(), 9);
    let bytes = fs::read(env::var("NOCTIUM_GUARDED_SRS")?)?;
    let params = TrustedParameters::from_bytes(&bytes, 9, PIN)?;
    let verifier_params = ParamsVerifier::read(bytes.as_slice())?;
    let (pk, vk) = block_on(circuit.keygen(&params))?;
    let mut vk_bytes = Vec::new();
    serialize::tagged_serialize(&vk, &mut vk_bytes)?;
    let mut statements = Vec::new();
    let mut proofs = Vec::new();
    check_selected_providers(
        &source,
        &plan,
        relation.as_bytes(),
        |x, choose, execution| {
            let preimage = &execution.preimage;
            // flag, yes amount, yes tail, no amount, no tail
            let zero = Fr::from(0u64);
            let private = if choose {
                [Fr::from(1u64), x, x, zero, zero]
            } else {
                [zero, zero, zero, x, x]
            };
            assert_eq!(preimage.private_transcript, private);
            assert_eq!(execution.activity_schedule, vec![None; 5]);
            let commitment = onchain_runtime::communication_commitment(
                AlignedValue::concat(&[]),
                field_value(x),
                zero,
            );
            assert_eq!(preimage.communications_commitment, Some((commitment, zero)));
            let impact = impact::expected(x, -2);
            assert_eq!(preimage.binding_input, zero);
            assert_eq!(preimage.public_transcript_inputs, impact);
            assert_eq!(preimage.public_transcript_outputs, [x]);
            let statement: Vec<_> = [zero, commitment].into_iter().chain(impact).collect();
            let (proof, proved, activity) =
                block_on(circuit.prove(OsRng, &params, pk.clone(), preimage)).unwrap();
            assert_eq!(activity, execution.activity_schedule);
            assert_eq!(proved, statement);
            vk.verify(&verifier_params, &proof, statement.iter().copied())
                .unwrap();
            for index in 0..statement.len() {
                let mut changed = statement.clone();
                changed[index] = if statement[index] == zero {
                    Fr::from(1u64)
                } else {
                    zero
                };
                refused(
                    vk.verify(&verifier_params, &proof, changed.into_iter()),
                    "Invalid outer proof",
                );
            }
            statements.push(statement);
            proofs.push(proof);
        },
    );
    assert_eq!(statements.len(), 8);
    for pair in statements.as_chunks::<2>().0 {
        assert_eq!(pair[0], pair[1]);
    }
    // Replacing a different prior total leaves the same public statement.
    assert_eq!(statements[0], statements[6]);
    assert_ne!(statements[0], statements[2]);
    assert_ne!(statements[0], statements[4]);
    assert_ne!(statements[2], statements[4]);
    let mut rejected = 0;
    for (proof, own) in proofs.iter().zip(&statements) {
        for other in &statements {
            if other != own {
                refused(
                    vk.verify(&verifier_params, proof, other.iter().copied()),
                    "Invalid outer proof",
                );
                rejected += 1;
            }
        }
    }
    assert_eq!(rejected, 40);
    println!(
        "GUARDED_PROOFS={}",
        json!({
            "verified": statements.len(), "fields": statements[0].len(),
            "rejectedCrossCaseStatements": rejected,
            "rejectedFieldChanges": statements.iter().map(Vec::len).sum::<usize>(),
            "verifierSha256": digest(&vk_bytes), "srsSha256": PIN,
            "zkirSha256": digest(relation.as_bytes()), "sameStatementPerPair": true
        })
    );
    Ok(())
}

#[test]
#[ignore = "requires freshly compiled GuardedWitness default artifacts"]
fn guarded_witness_replays_default_artifacts() -> anyhow::Result<()> {
    let root = std::path::PathBuf::from(std::env::var("NOCTIUM_GUARDED_DIR")?);
    {
        let mode = "baseline";
        let dir = root.join(mode);
        let read = |suffix: &str| {
            std::fs::read_to_string(dir.join(format!("GuardedWitness.claim.{suffix}")))
        };
        let source = read("witness.control.json")?;
        let plan = read("impact.json")?;
        let relation = read("zkir")?;
        let control: Json = serde_json::from_str(&source)?;
        let witness = read("witness.json")?;
        assert_eq!(control["binding"].as_str(), Some(witness.as_str()));
        let declared: Json = serde_json::from_str(&witness)?;
        assert_eq!(
            declared["nativeRelation"],
            serde_json::from_str::<Json>(&relation)?
        );
        check_selected_providers(&source, &plan, relation.as_bytes(), |_, _, _| {});
        check_guarded_observations(&source);
        check_malformed_guards(&source);
    }
    Ok(())
}
