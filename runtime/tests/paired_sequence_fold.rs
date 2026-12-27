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

const SOURCE: &str = "PairedSequenceFold.run";
const PROFILE: &str = "midnight-ledger-10-zkir-4.0.0-rc.2";

fn context(control: &Json, attempt_id: &str) -> Context {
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
            argument_schema: BTreeMap::new(),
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
        attempt_id: attempt_id.into(),
        capabilities,
        operations,
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn reply(request: &Json, attempt_id: &str, value: Json) -> anyhow::Result<TypedResponse> {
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

fn pair(first: &str, second: &str) -> Json {
    json!({"kind":"vector","items":[
        {"kind":"uint","maximum":"255","value":first},
        {"kind":"uint","maximum":"255","value":second}
    ]})
}

#[test]
#[ignore = "requires fresh PairedSequenceFold ledger and witness artifacts"]
fn paired_fold_observes_provider_order_and_binds_return() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_PAIRED_FOLD_DIR").expect("NOCTIUM_PAIRED_FOLD_DIR"),
    );
    let binding: Json =
        serde_json::from_slice(&fs::read(directory.join(format!("{SOURCE}.witness.json")))?)?;
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{SOURCE}.witness.control.json")),
    )?)?;
    assert_eq!(
        serde_json::from_str::<Json>(control["binding"].as_str().expect("binding"))?,
        binding
    );
    assert_eq!(
        binding["sourceExport"],
        "noctium.witness-circuit.pairedSequenceFold.v1"
    );
    assert_eq!(binding["target"]["entrypoint"], "run");
    let call_names: Vec<&str> = binding["calls"]
        .as_array()
        .expect("calls")
        .iter()
        .map(|call| call["name"].as_str().expect("name"))
        .collect();
    assert_eq!(call_names, ["foldSeed", "foldLeft", "foldRight"]);

    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{SOURCE}.impact.json")))?)?;
    assert_eq!(plan.target.as_deref(), Some(PROFILE));
    let relation = IrSource::load(fs::File::open(directory.join(format!("{SOURCE}.zkir")))?)?;
    let binding_text = control["binding"].as_str().expect("binding");
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    let attempt_id = format!("{:064x}", 1840);
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::new(),
        context(&control, &attempt_id),
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "run".into(),
        }),
    )?;
    let callbacks = [
        ("foldSeed", json!("7")),
        ("foldLeft", pair("1", "2")),
        ("foldRight", pair("3", "4")),
    ];
    for (name, value) in callbacks {
        let pending = session.advance()?;
        assert_eq!(pending["status"], "need_host");
        assert_eq!(pending["request"]["name"], name);
        assert_eq!(session.private_request()?["arguments"], json!({}));
        session.resume_typed(reply(&pending["request"], &attempt_id, value)?)?;
    }
    let completed = session.advance()?;
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], json!("758"));

    let completion = session.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(execution.returns_json()["folded"], "758");
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);

    let mut altered = plan.clone();
    altered.returns[0].expression = Expr::Constant {
        value: "759".into(),
    };
    let changed = prepare(
        &altered,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(changed.returns_json()["folded"], "759");
    refused(
        changed.preimage.check(&relation),
        "Communications commitment mismatch",
    );
    Ok(())
}
