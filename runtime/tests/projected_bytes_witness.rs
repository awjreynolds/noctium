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

fn context(control: &Json, attempt_id: &str) -> Context {
    let witness = &control["witnesses"][0];
    let input = witness["name"].as_str().unwrap().to_owned();
    let operation = witness["operation"].as_str().unwrap().to_owned();
    let capability = witness["capability"].as_str().unwrap().to_owned();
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
        }],
        providers: vec![Provider {
            input,
            operation,
            capability,
            arguments: BTreeMap::new(),
        }],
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

#[test]
#[ignore = "requires fresh ProjectedBytesWitness artifacts in NOCTIUM_PROJECTED_BYTES_WITNESS_DIR"]
fn one_bytes_witness_binds_both_released_projections() -> Result<()> {
    let oracle: Json = serde_json::from_reader(fs::File::open(std::env::var(
        "NOCTIUM_PROJECTED_BYTES_WITNESS_COMPACT",
    )?)?)?;
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["publicAmount"], "9");
    assert_eq!(oracle["privateSecret"], json!([11, 22, 33, 44]));
    assert_eq!(oracle["providerResult"], json!([55, 66, 77, 88]));
    assert_eq!(oracle["released"], json!([55, 88]));
    assert_eq!(oracle["providerCalls"], 1);
    assert_eq!(oracle["invalidProviderCalls"], 1);
    assert_eq!(oracle["publicTranscriptLength"], 0);
    assert_eq!(oracle["privateTranscriptOutputs"], 1);
    let directory = PathBuf::from(std::env::var("NOCTIUM_PROJECTED_BYTES_WITNESS_DIR")?);
    let stem = "ProjectedBytesWitness.releaseEdges";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(
        control["inputs"],
        json!([
            {"name":"amount","type":"UIntRange<256>","visibility":"public"},
            {"name":"secret","type":"Bytes<4>","visibility":"private"}
        ])
    );
    assert_eq!(
        control["witnesses"],
        json!([{
            "name":"ProjectedBytesWitness.fetchPacket",
            "operation":"noctium.witness.ProjectedBytesWitness.fetchPacket.v1",
            "capability":"ProjectedBytesWitness.fetchPacket",
            "privateKey":null,
            "parameters":[
                {"name":"amount","type":"UIntRange<256>"},
                {"name":"secret","type":"Bytes<4>"}
            ],
            "resultType":"Bytes<4>"
        }])
    );
    assert_eq!(binding["calls"].as_array().unwrap().len(), 1);
    assert_eq!(
        binding["calls"][0]["name"],
        "ProjectedBytesWitness.fetchPacket"
    );
    assert_eq!(binding["calls"][0]["resultType"], "Bytes<4>");
    assert_eq!(
        binding["circuitOutputs"],
        json!([{
            "name":"released", "type":"Bytes<2>"
        }])
    );
    let attempt_id = "d".repeat(64);
    let digest = hex::encode(Sha256::digest(
        control["binding"].as_str().unwrap().as_bytes(),
    ));
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([
            ("amount".into(), json!("9")),
            (
                "secret".into(),
                json!({"kind":"bytes","values":[11,22,33,44]}),
            ),
        ]),
        context(&control, &attempt_id),
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "releaseEdges".into(),
        }),
    )?;
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    assert_eq!(pending["request"]["schema"], "Bytes<4>");
    assert_eq!(
        pending["request"]["operation"],
        "noctium.witness.ProjectedBytesWitness.fetchPacket.v1"
    );
    assert_eq!(
        pending["request"]["capability"],
        "ProjectedBytesWitness.fetchPacket"
    );
    let private_pending = session.private_request()?;
    assert_eq!(
        private_pending["arguments"],
        json!({
            "amount":"9", "secret":{"kind":"bytes","values":[11,22,33,44]}
        })
    );
    refused(
        session.resume_typed(reply(
            &pending["request"],
            &attempt_id,
            json!({"kind":"bytes","values":[55,66,77]}),
        )?),
        "byte input length mismatch",
    );
    assert_eq!(session.advance()?, pending);
    assert_eq!(session.private_request()?, private_pending);
    session.resume_typed(reply(
        &pending["request"],
        &attempt_id,
        json!({"kind":"bytes","values":[55,66,77,88]}),
    )?)?;
    assert_eq!(session.advance()?["status"], "completed");

    let completion = session.private_completion(&binding["nativeRelation"])?;
    let native_inputs: BTreeMap<String, Json> =
        serde_json::from_value(completion["inputs"].clone())?;
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let relation = serde_json::to_value(&circuit)?;
    let instructions = relation["instructions"].as_array().unwrap();
    assert_eq!(
        instructions
            .iter()
            .filter(|row| row["op"] == "public_input")
            .count(),
        1
    );
    assert_eq!(
        instructions
            .iter()
            .filter(|row| row["op"] == "private_input")
            .count(),
        8
    );
    assert_eq!(
        instructions
            .iter()
            .filter(|row| row["op"] == "output")
            .count(),
        1
    );
    let output_cone = &instructions[instructions.len() - 3..];
    assert_eq!(output_cone[0]["op"], "mul");
    assert_eq!(output_cone[0]["b"], "%input_$helper4_byte_3");
    assert_eq!(output_cone[1]["op"], "add");
    assert_eq!(output_cone[1]["a"], "%input_$helper4_byte_0");
    assert_eq!(output_cone[1]["b"], output_cone[0]["output"]);
    assert_eq!(output_cone[2]["op"], "output");
    assert_eq!(output_cone[2]["vals"].as_array().unwrap().len(), 1);
    assert_eq!(output_cone[2]["vals"][0], output_cone[1]["output"]);
    let state = create_state(&plan, &BTreeMap::new())?;
    let mut execution = prepare(
        &plan,
        &native_inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    assert_eq!(
        execution.returns_json()["releasedResult"],
        json!({"kind":"bytes","values":[55,88]})
    );
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        vec![Fr::from(9u64)]
    );
    assert_eq!(
        execution.preimage.private_transcript,
        [11u64, 22, 33, 44, 55, 66, 77, 88].map(Fr::from)
    );
    execution.preimage.private_transcript[7] = Fr::from(89u64);
    refused(
        execution.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}
