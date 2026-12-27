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

const STEM: &str = "FiniteRangeShadowReplayFixture.FiniteRangeShadowReplay.run";
const VISIT: &str = "FiniteRangeShadowReplayFixture.visit";

fn context(control: &Json, attempt: &str) -> Context {
    let witness = &control["witnesses"][0];
    let operation = witness["operation"].as_str().unwrap().to_owned();
    let capability = witness["capability"].as_str().unwrap().to_owned();
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt.into(),
        capabilities: vec![
            Capability {
                id: capability.clone(),
                namespace: "noctium".into(),
                key_prefix: "lookup/".into(),
                operations: vec![operation.clone()],
            },
            Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            },
        ],
        operations: vec![Operation {
            operation: operation.clone(),
            argument_schema: BTreeMap::from([
                ("index".into(), "Native".into()),
                ("offset".into(), "Native".into()),
            ]),
            result_schema: "Native".into(),
        }],
        providers: vec![Provider {
            input: VISIT.into(),
            operation,
            capability,
            arguments: BTreeMap::new(),
        }],
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn session(control: &Json, attempt: &str) -> Result<Session> {
    let binding = control["binding"].as_str().unwrap();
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

fn reply(request: &Json, attempt: &str, value: &str) -> Result<TypedResponse> {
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

fn next_call(source: &mut Session, index: &str) -> Result<Json> {
    let status = source.advance()?;
    assert_eq!(status["status"], "need_host");
    assert_eq!(status["request"]["name"], VISIT);
    assert_eq!(status["request"]["schema"], "Native");
    assert_eq!(
        source.private_request()?["arguments"],
        json!({"index":index,"offset":"11"})
    );
    Ok(status["request"].clone())
}

#[test]
#[ignore = "requires fresh Lean output and pinned Compact oracle in NOCTIUM_FINITE_RANGE_SHADOW_DIR"]
fn finite_range_restores_outer_binding_after_typed_callbacks() -> Result<()> {
    let oracle: Json = serde_json::from_reader(fs::File::open(std::env::var(
        "NOCTIUM_FINITE_RANGE_SHADOW_COMPACT",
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
            "calls":[["1","11"],["2","11"],["7","11"]],
            "replies":["12","13","18"], "result":"7"
        })
    );
    assert_eq!(
        oracle["rejected"]["calls"],
        json!([["1", "11"], ["2", "11"]])
    );
    assert_eq!(oracle["rejected"]["replies"], json!(["12", "14"]));
    assert!(
        oracle["rejected"]["diagnostic"]
            .as_str()
            .unwrap()
            .contains("shadow value")
    );

    let directory = PathBuf::from(std::env::var("NOCTIUM_FINITE_RANGE_SHADOW_DIR")?);
    let path = |suffix: &str| directory.join(format!("{STEM}.{suffix}"));
    let control: Json = serde_json::from_reader(fs::File::open(path("witness.control.json"))?)?;
    let binding: Json = serde_json::from_reader(fs::File::open(path("witness.json"))?)?;
    assert_eq!(
        serde_json::from_str::<Json>(control["binding"].as_str().unwrap())?,
        binding
    );
    assert_eq!(control["inputs"], json!([]));
    assert_eq!(control["witnesses"].as_array().unwrap().len(), 1);
    assert_eq!(control["witnesses"][0]["name"], VISIT);
    assert_eq!(
        control["witnesses"][0]["parameters"],
        json!([
            {"name":"index","type":"Native"},{"name":"offset","type":"Native"}
        ])
    );
    assert_eq!(binding["target"]["entrypoint"], "run");
    assert_eq!(binding["calls"].as_array().unwrap().len(), 3);
    assert!(
        binding["calls"]
            .as_array()
            .unwrap()
            .iter()
            .all(|call| call["name"] == VISIT)
    );

    let plan: Plan = serde_json::from_reader(fs::File::open(path("impact.json"))?)?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    assert_eq!(plan.circuit.inputs.len(), 3);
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
        3
    );

    let accepted_attempt = "1".repeat(64);
    let mut accepted = session(&control, &accepted_attempt)?;
    for (index, value) in [("1", "12"), ("2", "13"), ("7", "18")] {
        let request = next_call(&mut accepted, index)?;
        accepted.resume_typed(reply(&request, &accepted_attempt, value)?)?;
    }
    let completed = accepted.advance()?;
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], "7");
    let completion = accepted.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    assert_eq!(inputs.len(), 3);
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
        [Fr::from(12u64), Fr::from(13u64), Fr::from(18u64)]
    );
    check(&execution, &relation)?;
    execution.preimage.private_transcript[1] = Fr::from(14u64);
    assert_eq!(execution.returns_json()["restoredOuter"], "7");
    refused(
        execution.preimage.check(&relation),
        "Failed direct assertion",
    );

    let rejected_attempt = "2".repeat(64);
    let mut rejected = session(&control, &rejected_attempt)?;
    for (index, value) in [("1", "12"), ("2", "14")] {
        let request = next_call(&mut rejected, index)?;
        rejected.resume_typed(reply(&request, &rejected_attempt, value)?)?;
    }
    let failed = rejected.advance()?;
    assert_eq!(failed["status"], "failed");
    assert_eq!(failed["error"]["code"], "execution_rejected");
    refused(
        rejected.private_completion(&binding["nativeRelation"]),
        "native witness inputs require a completed bound execution",
    );
    Ok(())
}
