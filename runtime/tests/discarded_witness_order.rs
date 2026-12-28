#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Context as _;
use noctium_runtime::{
    Plan, Value,
    control::{InvocationTarget, Session, TypedResponse},
    host::{self, Capability, Context, Limits, Operation, Provider},
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn source_context(control: &Json, attempt_id: &str) -> Context {
    let capability = |id: &str, operation: String| Capability {
        id: id.into(),
        namespace: "noctium".into(),
        key_prefix: "noctium/".into(),
        operations: vec![operation],
    };
    let witness = &control["witnesses"][0];
    let operation = witness["operation"].as_str().expect("witness operation");
    let capability_id = witness["capability"].as_str().expect("witness capability");
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt_id.into(),
        capabilities: vec![
            capability("commit", host::CAS.into()),
            capability(capability_id, operation.into()),
        ],
        operations: vec![Operation {
            operation: operation.into(),
            argument_schema: BTreeMap::from([("value".into(), "Native".into())]),
            result_schema: "Native".into(),
        }],
        providers: vec![Provider {
            input: "observe".into(),
            operation: operation.into(),
            capability: capability_id.into(),
            arguments: BTreeMap::new(),
        }],
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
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
    .expect("typed host response")
}

#[test]
#[ignore = "requires fresh DiscardedWitnessOrder outputs in NOCTIUM_DISCARDED_WITNESS_DIR"]
fn discarded_nonunit_witnesses_keep_order_and_bind_result() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_DISCARDED_WITNESS_DIR").expect("NOCTIUM_DISCARDED_WITNESS_DIR"),
    );
    let stem = "DiscardedWitnessOrder.ordered";
    let binding: Json =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.witness.json")))?)?;
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    assert_eq!(
        serde_json::from_str::<Json>(control["binding"].as_str().unwrap())?,
        binding
    );

    let attempt = "6".repeat(64);
    let digest = hex::encode(Sha256::digest(
        control["binding"].as_str().unwrap().as_bytes(),
    ));
    let context = source_context(&control, &attempt);
    let mut session = Session::from_json_with_invocation_target(
        control,
        BTreeMap::from([("seed".into(), json!("7"))]),
        context,
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "ordered".into(),
        }),
    )
    .context("start discarded witness session")?;
    let first = session.advance()?;
    assert_eq!(first["status"], "need_host");
    assert_eq!(first["request"]["name"], "observe");
    assert_eq!(session.private_request()?["arguments"]["value"], "7");
    refused(
        session.resume_typed(reply(&first["request"], &attempt, json!({"kind": "unit"}))),
        "expected canonical Native decimal",
    );
    assert_eq!(
        session.advance()?,
        first,
        "invalid first reply keeps the first request pending"
    );

    session
        .resume_typed(reply(&first["request"], &attempt, json!("27")))
        .context("resume first observe")?;
    let second = session.advance().context("advance to second observe")?;
    assert_eq!(second["status"], "need_host");
    assert_eq!(second["request"]["name"], "observe");
    assert_eq!(session.private_request()?["arguments"]["value"], "8");
    session
        .resume_typed(reply(&second["request"], &attempt, json!("28")))
        .context("resume second observe")?;
    assert_eq!(
        session.advance().context("complete two observes")?["status"],
        "completed"
    );
    let completion = session
        .private_completion(&binding["nativeRelation"])
        .context("bind host calls to native relation")?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;

    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let circuit =
        noctium_runtime::load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let initial = noctium_runtime::create_state(&plan, &BTreeMap::new())?;
    let prepare = |plan: &Plan| {
        noctium_runtime::prepare(
            plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    let execution = prepare(&plan).context("prepare original native plan")?;
    noctium_runtime::check(&execution, &circuit).context("check original native plan")?;
    assert_eq!(
        execution.returns(),
        &[(
            "value".into(),
            Value::UInt {
                number: 7u32.into(),
                maximum: 255u32.into(),
            }
        )]
    );
    assert_eq!(execution.returns_json()["value"], "7");

    let mut changed = execution.preimage.clone();
    let positions = changed
        .public_transcript_outputs
        .iter()
        .enumerate()
        .filter_map(|(index, value)| (*value == Fr::from(7u64)).then_some(index))
        .collect::<Vec<_>>();
    let [position] = positions.as_slice() else {
        panic!("expected one bound public result of 7");
    };
    changed.public_transcript_outputs[*position] = Fr::from(6u64);
    refused(
        changed.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    Ok(())
}
