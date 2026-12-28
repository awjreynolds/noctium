#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn context(control: &Json, attempt_id: &str) -> Context {
    let mut capabilities = Vec::new();
    let mut operations = Vec::new();
    let mut providers = Vec::new();
    for witness in control["witnesses"].as_array().unwrap() {
        let name = witness["name"].as_str().unwrap().to_owned();
        let operation = witness["operation"].as_str().unwrap().to_owned();
        let capability = witness["capability"].as_str().unwrap().to_owned();
        capabilities.push(Capability {
            id: capability.clone(),
            namespace: "noctium".into(),
            key_prefix: "lookup/".into(),
            operations: vec![operation.clone()],
        });
        operations.push(Operation {
            operation: operation.clone(),
            argument_schema: witness["parameters"]
                .as_array()
                .unwrap()
                .iter()
                .map(|parameter| {
                    (
                        parameter["name"].as_str().unwrap().to_owned(),
                        parameter["type"].as_str().unwrap().to_owned(),
                    )
                })
                .collect(),
            result_schema: witness["resultType"].as_str().unwrap().to_owned(),
        });
        providers.push(Provider {
            input: name,
            operation,
            capability,
            arguments: BTreeMap::new(),
        });
    }
    capabilities.push(Capability {
        id: "commit".into(),
        namespace: "noctium".into(),
        key_prefix: "claims/".into(),
        operations: vec![host::CAS.into()],
    });
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt_id.into(),
        capabilities,
        operations,
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn reply(request: &Json, attempt_id: &str, value: Json) -> Result<TypedResponse> {
    Ok(serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value,
    }))?)
}

fn session(control: &Json, attempt_id: &str) -> Result<Session> {
    let digest = hex::encode(Sha256::digest(
        control["binding"].as_str().unwrap().as_bytes(),
    ));
    Ok(Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("seed".into(), json!("7"))]),
        context(control, attempt_id),
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "evaluate".into(),
        }),
    )?)
}

fn pending(session: &mut Session, response: &Json, provider: &str) -> Result<()> {
    assert_eq!(response["status"], "need_host");
    assert_eq!(response["request"]["name"], provider);
    assert_eq!(response["request"]["schema"], "Bool");
    assert_eq!(session.private_request()?["arguments"], json!({"seed":"7"}));
    Ok(())
}

fn checked_result(
    session: &mut Session,
    binding: &Json,
    plan: &Plan,
    circuit: &CheckedCircuit,
) -> Result<bool> {
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let state = create_state(plan, &BTreeMap::new())?;
    let execution = prepare(
        plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, circuit)?;
    Ok(execution.returns_json()["acceptedResult"]
        .as_bool()
        .unwrap())
}

#[test]
#[ignore = "requires fresh WitnessGateShortCircuit artifacts in NOCTIUM_WITNESS_GATE_SHORT_CIRCUIT_DIR"]
fn provider_bool_selects_only_the_reachable_right_callback() -> Result<()> {
    let oracle: Json = serde_json::from_reader(fs::File::open(std::env::var(
        "NOCTIUM_WITNESS_GATE_SHORT_CIRCUIT_COMPACT",
    )?)?)?;
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["seed"], "7");
    assert_eq!(
        oracle["falseGate"],
        json!({
            "result": false, "providers": ["chooseGate"]
        })
    );
    assert_eq!(
        oracle["falseRight"],
        json!({
            "result": false, "providers": ["chooseGate", "readGate"]
        })
    );
    assert_eq!(
        oracle["trueRight"],
        json!({
            "result": true, "providers": ["chooseGate", "readGate"]
        })
    );
    assert_eq!(
        oracle["nonBoolFirst"],
        json!({
            "rejected": true, "providers": ["chooseGate"]
        })
    );
    assert_eq!(oracle["publicTranscriptLength"], 0);

    let directory = PathBuf::from(std::env::var("NOCTIUM_WITNESS_GATE_SHORT_CIRCUIT_DIR")?);
    let stem = "WitnessGateShortCircuit.evaluate";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(
        control["inputs"],
        json!([{
            "name":"seed", "type":"UIntRange<256>", "visibility":"public"
        }])
    );
    assert_eq!(control["witnesses"].as_array().unwrap().len(), 2);
    for (index, name) in ["chooseGate", "readGate"].iter().enumerate() {
        let witness = &control["witnesses"][index];
        assert_eq!(witness["name"], format!("WitnessGateShortCircuit.{name}"));
        assert_eq!(
            witness["operation"],
            format!("noctium.witness.WitnessGateShortCircuit.{name}.v1")
        );
        assert_eq!(
            witness["capability"],
            format!("WitnessGateShortCircuit.{name}")
        );
        assert_eq!(
            witness["parameters"],
            json!([{
                "name":"seed", "type":"UIntRange<256>"
            }])
        );
        assert_eq!(witness["resultType"], "Bool");
    }
    assert_eq!(binding["calls"].as_array().unwrap().len(), 2);
    assert_eq!(
        binding["calls"][0]["name"],
        "WitnessGateShortCircuit.chooseGate"
    );
    assert_eq!(
        binding["calls"][1]["name"],
        "WitnessGateShortCircuit.readGate"
    );
    assert_eq!(binding["calls"][1]["guard"]["value"]["name"], "$helper2");
    assert_eq!(
        binding["circuitOutputs"],
        json!([{
            "name":"accepted", "type":"Bool"
        }])
    );

    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let relation = serde_json::to_value(&circuit)?;
    let instructions = relation["instructions"].as_array().unwrap();
    for (op, count) in [("public_input", 1), ("private_input", 2), ("output", 1)] {
        assert_eq!(
            instructions.iter().filter(|row| row["op"] == op).count(),
            count
        );
    }

    let false_attempt = "1".repeat(64);
    let mut false_session = session(&control, &false_attempt)?;
    let first = false_session.advance()?;
    pending(
        &mut false_session,
        &first,
        "WitnessGateShortCircuit.chooseGate",
    )?;
    false_session.resume_typed(reply(&first["request"], &false_attempt, json!(false))?)?;
    let completion = false_session.advance()?;
    assert_eq!(completion["status"], "completed");
    assert_eq!(completion["result"], oracle["falseGate"]["result"]);
    assert!(!checked_result(
        &mut false_session,
        &binding,
        &plan,
        &circuit
    )?);

    let false_right_attempt = "2".repeat(64);
    let mut false_right_session = session(&control, &false_right_attempt)?;
    let first = false_right_session.advance()?;
    pending(
        &mut false_right_session,
        &first,
        "WitnessGateShortCircuit.chooseGate",
    )?;
    false_right_session.resume_typed(reply(
        &first["request"],
        &false_right_attempt,
        json!(true),
    )?)?;
    let second = false_right_session.advance()?;
    pending(
        &mut false_right_session,
        &second,
        "WitnessGateShortCircuit.readGate",
    )?;
    false_right_session.resume_typed(reply(
        &second["request"],
        &false_right_attempt,
        json!(false),
    )?)?;
    let completion = false_right_session.advance()?;
    assert_eq!(completion["status"], "completed");
    assert_eq!(completion["result"], oracle["falseRight"]["result"]);
    assert!(!checked_result(
        &mut false_right_session,
        &binding,
        &plan,
        &circuit
    )?);

    let true_attempt = "3".repeat(64);
    let mut true_session = session(&control, &true_attempt)?;
    let first = true_session.advance()?;
    pending(
        &mut true_session,
        &first,
        "WitnessGateShortCircuit.chooseGate",
    )?;
    let private_first = true_session.private_request()?;
    assert!(
        true_session
            .resume_typed(reply(
                &first["request"],
                &true_attempt,
                json!({"kind":"bool","value":7})
            )?)
            .is_err()
    );
    assert_eq!(true_session.advance()?, first);
    assert_eq!(true_session.private_request()?, private_first);
    true_session.resume_typed(reply(&first["request"], &true_attempt, json!(true))?)?;
    let second = true_session.advance()?;
    pending(
        &mut true_session,
        &second,
        "WitnessGateShortCircuit.readGate",
    )?;
    true_session.resume_typed(reply(&second["request"], &true_attempt, json!(true))?)?;
    let completion = true_session.advance()?;
    assert_eq!(completion["status"], "completed");
    assert_eq!(completion["result"], oracle["trueRight"]["result"]);
    assert!(checked_result(
        &mut true_session,
        &binding,
        &plan,
        &circuit
    )?);

    let completion = true_session.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let mut execution = prepare(
        &plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(execution.returns_json()["acceptedResult"], true);
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        vec![Fr::from(7u64)]
    );
    assert_eq!(
        execution.preimage.private_transcript,
        [Fr::from(1u64), Fr::from(1u64)]
    );
    check(&execution, &circuit)?;
    execution.preimage.private_transcript[1] = Fr::from(0u64);
    assert_eq!(execution.returns_json()["acceptedResult"], true);
    refused(
        execution.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
