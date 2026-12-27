#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, check,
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

fn source_context(control: &Json, attempt_id: &str) -> Context {
    let mut operations = Vec::new();
    let mut providers = Vec::new();
    let mut capabilities = vec![Capability {
        id: "commit".into(),
        namespace: "noctium".into(),
        key_prefix: "noctium/".into(),
        operations: vec![host::CAS.into()],
    }];
    for witness in control["witnesses"].as_array().expect("witnesses") {
        let name = witness["name"].as_str().unwrap().to_owned();
        let operation = witness["operation"].as_str().unwrap().to_owned();
        let capability = witness["capability"].as_str().unwrap().to_owned();
        operations.push(Operation {
            operation: operation.clone(),
            argument_schema: BTreeMap::from([("marker".into(), "Native".into())]),
            result_schema: witness["resultType"].as_str().unwrap().into(),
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
            key_prefix: "noctium/".into(),
            operations: vec![operation],
        });
    }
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
    .expect("typed response")
}

#[test]
#[ignore = "requires fresh PartiallyPositionalRecord artifacts in NOCTIUM_POSITIONAL_RECORD_DIR"]
fn partially_positional_record_binds_declared_fields_and_rejects_changed_result()
-> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_POSITIONAL_RECORD_DIR").expect("NOCTIUM_POSITIONAL_RECORD_DIR"),
    );
    let stem = "PartiallyPositionalRecord.inspect";
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.witness.json")))?)?;
    assert_eq!(
        serde_json::from_str::<Json>(control["binding"].as_str().unwrap())?,
        binding
    );
    assert_eq!(
        binding["calls"]
            .as_array()
            .unwrap()
            .iter()
            .map(|call| call["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        [
            "PartiallyPositionalRecord.observeA",
            "PartiallyPositionalRecord.observeC",
            "PartiallyPositionalRecord.observeB",
        ]
    );
    let digest = hex::encode(Sha256::digest(
        control["binding"].as_str().unwrap().as_bytes(),
    ));
    let attempt = "5".repeat(64);
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("seed".into(), json!("7"))]),
        source_context(&control, &attempt),
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "inspect".into(),
        }),
    )?;
    for (name, marker, value) in [
        ("observeA", "8", json!("13")),
        ("observeC", "10", json!("17")),
        ("observeB", "9", json!(true)),
    ] {
        let pending = session.advance()?;
        assert_eq!(pending["status"], "need_host");
        assert_eq!(
            pending["request"]["name"],
            format!("PartiallyPositionalRecord.{name}")
        );
        assert_eq!(session.private_request()?["arguments"]["marker"], marker);
        session.resume_typed(reply(&pending["request"], &attempt, value))?;
    }
    let completed = session.advance()?;
    let expected = json!({
        "kind":"struct", "id":"PartiallyPositionalRecord.Reading", "fields":[
            {"name":"a","value":{"kind":"uint","maximum":"255","value":"13"}},
            {"name":"b","value":{"kind":"bool","value":true}},
            {"name":"c","value":{"kind":"native","value":"17"}}
        ]
    });
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], expected);
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;

    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(execution.returns_json()["result"], expected);
    assert_eq!(execution.after.state, initial);

    let mut altered_plan = plan.clone();
    let c = altered_plan.return_views[0].fields[2].clone();
    altered_plan
        .returns
        .iter_mut()
        .find(|item| item.name == c)
        .unwrap()
        .expression = Expr::Constant { value: "18".into() };
    let altered = prepare(
        &altered_plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    refused(
        altered.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}
