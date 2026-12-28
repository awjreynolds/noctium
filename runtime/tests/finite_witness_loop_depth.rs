#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context as _, Result};
use coin_structure::contract::ContractAddress;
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
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};
use transient_crypto::curve::Fr;

const MAX_TYPED_REQUESTS: usize = 1201;

fn artifact_root() -> PathBuf {
    PathBuf::from(
        std::env::var_os("NOCTIUM_FINITE_WITNESS_LOOP_DEPTH_DIR").expect(
            "set NOCTIUM_FINITE_WITNESS_LOOP_DEPTH_DIR to fresh finite witness loop artifacts",
        ),
    )
}

fn binding(control: &Json) -> Json {
    serde_json::from_str(control["binding"].as_str().expect("binding string")).unwrap()
}

fn context(control: &Json, attempt_id: &str, requests: usize) -> Context {
    let witness = &control["witnesses"][0];
    let input = witness["name"].as_str().expect("witness name").to_owned();
    let operation = witness["operation"]
        .as_str()
        .expect("witness operation")
        .to_owned();
    let capability = witness["capability"]
        .as_str()
        .expect("witness capability")
        .to_owned();
    let argument_schema = witness["parameters"]
        .as_array()
        .expect("witness parameters")
        .iter()
        .map(|parameter| {
            (
                parameter["name"].as_str().unwrap().to_owned(),
                parameter["type"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    let result_schema = witness["resultType"]
        .as_str()
        .expect("witness result type")
        .to_owned();

    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt_id.into(),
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
                key_prefix: "claims/".into(),
                operations: vec![host::CAS.into()],
            },
        ],
        operations: vec![Operation {
            operation: operation.clone(),
            argument_schema,
            result_schema,
        }],
        providers: vec![Provider {
            input,
            operation,
            capability,
            arguments: BTreeMap::new(),
        }],
        commit_capability: "commit".into(),
        limits: Limits {
            requests,
            ..Limits::default()
        },
    }
}

fn session_with_budget(
    control: &Json,
    entrypoint: &str,
    attempt_id: &str,
    requests: usize,
) -> Result<Session> {
    let pin = hex::encode(Sha256::digest(
        control["binding"]
            .as_str()
            .expect("binding string")
            .as_bytes(),
    ));
    Ok(Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::new(),
        context(control, attempt_id, requests),
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: entrypoint.to_owned(),
        }),
    )?)
}

fn reply(request: &Json, attempt_id: &str, value: &str) -> TypedResponse {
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

fn check_metadata(control: &Json, plan: &Plan, count: usize, index_type: &str, provider: &str) {
    assert_eq!(control["mode"], "native");
    assert_eq!(control["kind"], "host-control");
    assert_eq!(control["witnesses"].as_array().unwrap().len(), 1);
    assert_eq!(control["witnesses"][0]["name"], provider);
    assert_eq!(control["witnesses"][0]["resultType"], "Native");
    assert_eq!(
        control["witnesses"][0]["parameters"],
        json!([{"name":"index","type":index_type}])
    );
    assert!(control["inputs"].as_array().unwrap().is_empty());

    let binding = binding(control);
    let calls = binding["calls"].as_array().expect("binding calls");
    assert_eq!(calls.len(), count);
    for (ordinal, call) in calls.iter().enumerate() {
        assert_eq!(call["name"], provider);
        assert_eq!(call["ordinal"], ordinal.to_string());
        assert_eq!(call["site"], format!("noctium.loop.call.{ordinal}"));
        assert_eq!(call["inputs"], json!([plan.circuit.inputs[ordinal].name]));
        assert_eq!(call["resultType"], "Native");
    }

    let inputs = &plan.circuit.inputs;
    assert_eq!(inputs.len(), count, "each call needs its own circuit input");
    let names: BTreeSet<_> = inputs.iter().map(|input| input.name.as_str()).collect();
    assert_eq!(
        names.len(),
        count,
        "witness result bindings must stay distinct"
    );
    assert!(
        inputs
            .iter()
            .all(|input| input.ty == "Native" && input.visibility == "private")
    );
}

fn replay(
    control: &Json,
    entrypoint: &str,
    attempt_id: &str,
    count: usize,
    changed_at: Option<usize>,
) -> Result<(Session, Vec<u32>)> {
    let mut session = session_with_budget(control, entrypoint, attempt_id, count + 1)?;
    let mut seen = Vec::with_capacity(count);
    let index_type = control["witnesses"][0]["parameters"][0]["type"]
        .as_str()
        .expect("witness index type");
    loop {
        let status = session.advance()?;
        if status["status"] == "completed" {
            assert_eq!(status["result"], "0");
            break;
        }
        assert_eq!(status["status"], "need_host", "{status}");
        let request = status["request"].clone();
        assert_eq!(request["name"], control["witnesses"][0]["name"]);
        assert_eq!(request["schema"], "Native");
        assert_eq!(
            request["arguments"],
            json!([{"name":"index","type":index_type}])
        );
        let expected = seen.len() as u32;
        let private = session.private_request()?;
        assert_eq!(private["arguments"]["index"], expected.to_string());
        seen.push(expected);
        let changed = changed_at == Some(expected as usize);
        let value = if count == 16 { 0 } else { expected } + u32::from(changed);
        session.resume_typed(reply(&request, attempt_id, &value.to_string()))?;
        if changed {
            assert_eq!(session.advance()?["status"], "failed");
            break;
        }
    }
    let expected_count = changed_at.map_or(count, |ordinal| ordinal + 1);
    assert_eq!(seen, (0..expected_count as u32).collect::<Vec<_>>());
    Ok((session, seen))
}

#[test]
#[ignore = "requires fresh FiniteWitnessLoopDepth artifacts in NOCTIUM_FINITE_WITNESS_LOOP_DEPTH_DIR"]
fn finite_witness_loop_depth_preserves_ordered_calls_and_native_constraints() -> Result<()> {
    let root = artifact_root();
    for (entrypoint, count, index_type, provider) in [
        ("witnessLoop16", 16, "UIntRange<256>", "visitValue"),
        ("witnessLoop32", 32, "UIntRange<256>", "visitValue"),
        ("witnessLoop1025", 1025, "UIntRange<65536>", "visitValue16"),
    ] {
        let stem = format!("FiniteWitnessLoopDepth.{entrypoint}");
        let control: Json = serde_json::from_slice(&fs::read(
            root.join(format!("{stem}.witness.control.json")),
        )?)
        .with_context(|| format!("parse {stem} control plan"))?;
        let plan: Plan =
            serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json")))?)
                .with_context(|| format!("parse {stem} Impact plan"))?;
        let circuit = load_circuit(fs::File::open(root.join(format!("{stem}.zkir")))?)
            .with_context(|| format!("parse {stem} ZKIR"))?;
        check_metadata(&control, &plan, count, index_type, provider);

        let attempt = format!("{:064x}", count);
        if count == 1025 {
            assert_eq!(count + 1, 1026, "the typed session needs one spare request");
            let _maximum_budget =
                session_with_budget(&control, entrypoint, &attempt, MAX_TYPED_REQUESTS)?;
            refused(
                session_with_budget(&control, entrypoint, &attempt, MAX_TYPED_REQUESTS + 1),
                "host limit exceeded",
            );
        }
        let (mut accepted, seen) = replay(&control, entrypoint, &attempt, count, None)?;
        assert_eq!(seen, (0..count as u32).collect::<Vec<_>>());
        let completion = accepted
            .private_completion(&binding(&control)["nativeRelation"])
            .context("prepare accepted native completion")?;
        let inputs = serde_json::from_value(completion["inputs"].clone())?;
        let state = create_state(&plan, &BTreeMap::new())?;
        let mut execution = prepare(
            &plan,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["result"], "0");
        if count == 32 || count == 1025 {
            let values = &mut execution.preimage.private_transcript;
            assert_eq!(values.len(), count);
            for (ordinal, value) in values.iter().enumerate() {
                assert_eq!(*value, Fr::from(ordinal as u64), "reply {ordinal}");
            }
            execution.preimage.private_transcript.swap(0, count - 1);
            refused_in(
                format_args!("swapped replies at {count}"),
                execution.preimage.check(circuit.as_ir()),
                "Failed direct assertion",
            );
            execution.preimage.private_transcript.swap(0, count - 1);
        }
        if count == 32 {
            execution.preimage.private_transcript[19] = Fr::from(1u64);
            refused(
                execution.preimage.check(circuit.as_ir()),
                "Failed direct assertion",
            );

            let attempt = "f".repeat(64);
            let (mut changed, _) = replay(&control, entrypoint, &attempt, count, Some(19))?;
            refused(
                changed.private_completion(&binding(&control)["nativeRelation"]),
                "native witness inputs require a completed bound execution",
            );

            let limited_attempt = "e".repeat(64);
            let mut limited = session_with_budget(&control, entrypoint, &limited_attempt, 2)?;
            for expected in 0..2 {
                let status = limited.advance()?;
                assert_eq!(status["status"], "need_host");
                let request = status["request"].clone();
                assert_eq!(
                    limited.private_request()?["arguments"]["index"],
                    expected.to_string()
                );
                limited.resume_typed(reply(&request, &limited_attempt, &expected.to_string()))?;
            }
            assert_eq!(limited.advance()?["status"], "failed");
        } else if count == 1025 {
            execution.preimage.private_transcript[1024] = Fr::from(1025u64);
            refused(
                execution.preimage.check(circuit.as_ir()),
                "Failed direct assertion",
            );

            let attempt = "d".repeat(64);
            let (mut changed, changed_seen) =
                replay(&control, entrypoint, &attempt, count, Some(512))?;
            assert_eq!(changed_seen, (0..513).collect::<Vec<_>>());
            refused(
                changed.private_completion(&binding(&control)["nativeRelation"]),
                "native witness inputs require a completed bound execution",
            );
        }
    }
    Ok(())
}
