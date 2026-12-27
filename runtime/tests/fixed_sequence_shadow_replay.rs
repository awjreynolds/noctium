#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    prepare,
    zkir::IrSource,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const STEM: &str = "FixedSequenceShadowReplayFixture.FixedSequenceShadowReplay.run";
const ITEMS: &str = "FixedSequenceShadowReplayFixture.shadowItems";
const VISIT: &str = "FixedSequenceShadowReplayFixture.shadowVisit";

fn context(control: &Json, attempt: &str) -> Context {
    let mut operations = Vec::new();
    let mut providers = Vec::new();
    let mut capabilities = Vec::new();
    for witness in control["witnesses"].as_array().expect("witnesses") {
        let name = witness["name"].as_str().expect("name").to_owned();
        let operation = witness["operation"].as_str().expect("operation").to_owned();
        let capability = witness["capability"]
            .as_str()
            .expect("capability")
            .to_owned();
        operations.push(Operation {
            operation: operation.clone(),
            argument_schema: witness["parameters"]
                .as_array()
                .expect("parameters")
                .iter()
                .map(|parameter| {
                    (
                        parameter["name"].as_str().expect("name").to_owned(),
                        parameter["type"].as_str().expect("type").to_owned(),
                    )
                })
                .collect(),
            result_schema: witness["resultType"]
                .as_str()
                .expect("result type")
                .to_owned(),
        });
        providers.push(Provider {
            input: name,
            operation: operation.clone(),
            capability: capability.clone(),
            arguments: BTreeMap::new(),
        });
        capabilities.push(Capability {
            id: capability,
            namespace: "noctium".into(),
            key_prefix: "lookup/".into(),
            operations: vec![operation],
        });
    }
    capabilities.push(Capability {
        id: "commit".into(),
        namespace: "noctium".into(),
        key_prefix: "noctium/".into(),
        operations: vec![host::CAS.into()],
    });
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt.into(),
        capabilities,
        operations,
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn session(control: &Json, attempt: &str) -> Result<Session> {
    let binding = control["binding"].as_str().expect("binding");
    let digest = hex::encode(Sha256::digest(binding.as_bytes()));
    Ok(Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::new(),
        context(control, attempt),
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "run".into(),
        }),
    )?)
}

fn reply(request: &Json, attempt: &str, value: Json) -> Result<TypedResponse> {
    Ok(serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value,
    }))?)
}

fn items() -> Json {
    json!({"kind":"vector","items":[
        {"kind":"native","value":"4"},
        {"kind":"native","value":"5"}
    ]})
}

fn next_call(source: &mut Session, name: &str, arguments: Json) -> Result<Json> {
    let status = source.advance()?;
    assert_eq!(status["status"], "need_host");
    assert_eq!(status["request"]["name"], name);
    assert_eq!(source.private_request()?["arguments"], arguments);
    Ok(status["request"].clone())
}

#[test]
#[ignore = "requires fresh Lean output and pinned Compact oracle in NOCTIUM_FIXED_SEQUENCE_SHADOW_DIR"]
fn fixed_sequence_restores_outer_binding_and_checks_native_relation() -> Result<()> {
    let oracle: Json = serde_json::from_reader(fs::File::open(std::env::var(
        "NOCTIUM_FIXED_SEQUENCE_SHADOW_COMPACT",
    )?)?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(
        oracle["accepted"],
        json!({
            "calls":[["shadowItems","7"],["shadowVisit","4","7"],["shadowVisit","5","7"]],
            "replies":[["shadowItems",["4","5"]],["shadowVisit","11"],["shadowVisit","12"]],
            "result":"7"
        })
    );
    assert_eq!(oracle["rejected"]["calls"], oracle["accepted"]["calls"]);
    assert_eq!(
        oracle["rejected"]["replies"],
        json!([
            ["shadowItems", ["4", "5"]],
            ["shadowVisit", "11"],
            ["shadowVisit", "0"]
        ])
    );
    assert_eq!(oracle["rejected"]["privateCompletion"], false);
    assert!(
        oracle["rejected"]["diagnostic"]
            .as_str()
            .unwrap()
            .contains("sequence shadow value")
    );

    let directory = PathBuf::from(std::env::var("NOCTIUM_FIXED_SEQUENCE_SHADOW_DIR")?);
    let path = |suffix: &str| directory.join(format!("{STEM}.{suffix}"));
    let control: Json = serde_json::from_reader(fs::File::open(path("witness.control.json"))?)?;
    let binding: Json = serde_json::from_reader(fs::File::open(path("witness.json"))?)?;
    assert_eq!(
        serde_json::from_str::<Json>(control["binding"].as_str().unwrap())?,
        binding
    );
    assert_eq!(control["inputs"], json!([]));
    assert_eq!(control["witnesses"].as_array().unwrap().len(), 2);
    assert_eq!(control["witnesses"][0]["name"], ITEMS);
    assert_eq!(control["witnesses"][1]["name"], VISIT);
    assert_eq!(binding["target"]["entrypoint"], "run");
    let call_names: Vec<_> = binding["calls"]
        .as_array()
        .unwrap()
        .iter()
        .map(|call| call["name"].as_str().unwrap())
        .collect();
    assert_eq!(call_names, [ITEMS, VISIT, VISIT]);

    let plan: Plan = serde_json::from_reader(fs::File::open(path("impact.json"))?)?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    assert_eq!(plan.returns.len(), 1);
    assert_eq!(plan.returns[0].name, "restoredOuter");
    let relation = IrSource::load(fs::File::open(path("zkir"))?)?;
    let ir = serde_json::to_value(&relation)?;
    assert_eq!(
        ir["instructions"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|row| row["op"] == "private_input")
            .count(),
        4
    );

    let accepted_attempt = "1".repeat(64);
    let mut accepted = session(&control, &accepted_attempt)?;
    let first = next_call(&mut accepted, ITEMS, json!({"seed":"7"}))?;
    accepted.resume_typed(reply(&first, &accepted_attempt, items())?)?;
    for (item, value) in [("4", "11"), ("5", "12")] {
        let request = next_call(&mut accepted, VISIT, json!({"item":item,"outer":"7"}))?;
        accepted.resume_typed(reply(&request, &accepted_attempt, json!(value))?)?;
    }
    let completed = accepted.advance()?;
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], "7");
    let completion = accepted.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let mut execution = prepare(
        &plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(execution.returns_json()["restoredOuter"], "7");
    assert_eq!(
        execution.preimage.private_transcript,
        [
            Fr::from(4u64),
            Fr::from(5u64),
            Fr::from(11u64),
            Fr::from(12u64)
        ]
    );
    check(&execution, &relation)?;
    execution.preimage.private_transcript[3] = Fr::from(0u64);
    assert_eq!(execution.returns_json()["restoredOuter"], "7");
    refused(
        execution.preimage.check(&relation),
        "Failed direct assertion",
    );

    let rejected_attempt = "2".repeat(64);
    let mut rejected = session(&control, &rejected_attempt)?;
    let first = next_call(&mut rejected, ITEMS, json!({"seed":"7"}))?;
    rejected.resume_typed(reply(&first, &rejected_attempt, items())?)?;
    let first_visit = next_call(&mut rejected, VISIT, json!({"item":"4","outer":"7"}))?;
    rejected.resume_typed(reply(&first_visit, &rejected_attempt, json!("11"))?)?;
    let second_visit = next_call(&mut rejected, VISIT, json!({"item":"5","outer":"7"}))?;
    rejected.resume_typed(reply(&second_visit, &rejected_attempt, json!("0"))?)?;
    let failed = rejected.advance()?;
    assert_eq!(failed["status"], "failed");
    assert_eq!(failed["error"]["code"], "execution_rejected");
    refused(
        rejected.private_completion(&binding["nativeRelation"]),
        "native witness inputs require a completed bound execution",
    );
    Ok(())
}
