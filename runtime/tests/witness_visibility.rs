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
#[ignore = "requires fresh WitnessVisibility artifacts in NOCTIUM_WITNESS_VISIBILITY_DIR"]
fn public_scalar_private_bytes_and_selected_release_match_native_relation() -> Result<()> {
    check_release("selectedByte", true)
}

#[test]
#[ignore = "requires fresh WitnessVisibility artifacts in NOCTIUM_WITNESS_VISIBILITY_DIR"]
fn private_arguments_and_provider_release_only_selected_byte() -> Result<()> {
    check_release("privateSelectedByte", false)
}

fn check_release(entrypoint: &str, public_amount: bool) -> Result<()> {
    // The private route has no public argument transcript.
    let directory = PathBuf::from(std::env::var("NOCTIUM_WITNESS_VISIBILITY_DIR")?);
    let stem = format!("WitnessVisibility.{entrypoint}");
    let visibility = if public_amount { "public" } else { "private" };
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(
        control["inputs"],
        json!([
            {"name":"amount","type":"UIntRange<256>","visibility":visibility},
            {"name":"secret","type":"Bytes<4>","visibility":"private"}
        ])
    );
    assert_eq!(
        control["witnesses"][0]["parameters"],
        json!([
            {"name":"amount","type":"UIntRange<256>"},
            {"name":"secret","type":"Bytes<4>"}
        ])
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
            entrypoint: entrypoint.into(),
        }),
    )?;
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    assert_eq!(pending["request"]["schema"], "Bytes<4>");
    assert_eq!(
        session.private_request()?["arguments"],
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
    session.resume_typed(reply(
        &pending["request"],
        &attempt_id,
        json!({"kind":"bytes","values":[55,66,77,88]}),
    )?)?;
    assert_eq!(session.advance()?["status"], "completed");

    let relation: Json =
        serde_json::from_reader(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert_eq!(binding["nativeRelation"], relation);
    let mut altered = relation.clone();
    altered["instructions"][0]["op"] = json!(if public_amount {
        "private_input"
    } else {
        "public_input"
    });
    refused(
        session.private_completion(&altered),
        "native witness relation mismatch",
    );
    let completion = session.private_completion(&relation)?;
    let native_inputs: BTreeMap<String, Json> =
        serde_json::from_value(completion["inputs"].clone())?;
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let instructions = relation["instructions"].as_array().unwrap();
    assert_eq!(
        instructions
            .iter()
            .filter(|row| row["op"] == "public_input")
            .count(),
        usize::from(public_amount)
    );
    assert_eq!(
        instructions
            .iter()
            .filter(|row| row["op"] == "private_input")
            .count(),
        9 - usize::from(public_amount)
    );
    assert_eq!(
        instructions
            .iter()
            .filter(|row| row["op"] == "output")
            .count(),
        1
    );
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
        execution.returns_json(),
        BTreeMap::from([("releasedResult".into(), json!("77"))])
    );
    let mut private = vec![11u64, 22, 33, 44, 55, 66, 77, 88];
    if public_amount {
        assert_eq!(
            execution.preimage.public_transcript_outputs,
            vec![Fr::from(9u64)]
        );
    } else {
        assert!(execution.preimage.public_transcript_inputs.is_empty());
        assert!(execution.preimage.public_transcript_outputs.is_empty());
        private.insert(0, 9);
    }
    assert_eq!(
        execution.preimage.private_transcript,
        private.iter().copied().map(Fr::from).collect::<Vec<_>>()
    );
    // Keep the original return commitment while altering byte 2 of the provider reply.
    execution.preimage.private_transcript[private.len() - 2] = Fr::from(78u64);
    refused(
        execution.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}
