#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Context as _;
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

const SOURCE: &str = "Uint8SubtractionFoldTail.run";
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
            argument_schema: witness["parameters"]
                .as_array()
                .expect("parameters")
                .iter()
                .map(|argument| {
                    (
                        argument["name"]
                            .as_str()
                            .expect("parameter name")
                            .to_owned(),
                        argument["type"]
                            .as_str()
                            .expect("parameter type")
                            .to_owned(),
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

fn items(first: &str, second: &str) -> Json {
    json!({"kind":"vector","items":[
        {"kind":"uint","maximum":"255","value":first},
        {"kind":"uint","maximum":"255","value":second}
    ]})
}

#[test]
#[ignore = "requires fresh Uint8SubtractionFoldTail ledger and witness artifacts"]
fn uint8_fold_stops_before_tail_on_either_underflow() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_UINT8_SUBTRACTION_FOLD_DIR")
            .expect("NOCTIUM_UINT8_SUBTRACTION_FOLD_DIR"),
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
        "noctium.witness-circuit.subtractionFoldTail.v1"
    );
    assert_eq!(binding["target"]["entrypoint"], "run");
    assert_eq!(binding["circuitOutputs"][0]["type"], "UIntRange<256>");
    let call_names: Vec<&str> = binding["calls"]
        .as_array()
        .expect("calls")
        .iter()
        .map(|call| call["name"].as_str().expect("name"))
        .collect();
    assert_eq!(call_names, ["foldItems", "afterFold"]);

    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{SOURCE}.impact.json")))?)?;
    assert_eq!(plan.target.as_deref(), Some(PROFILE));
    assert_eq!(plan.returns[0].name, "folded");
    assert_eq!(plan.returns[0].ty, "UIntRange<256>");
    let relation = IrSource::load(fs::File::open(directory.join(format!("{SOURCE}.zkir")))?)?;
    let pin = hex::encode(Sha256::digest(
        control["binding"].as_str().expect("binding").as_bytes(),
    ));

    for (index, first, second, result) in [
        (1, "3", "4", Some("0")),
        (2, "0", "0", Some("7")),
        (3, "3", "5", None),
        (4, "8", "0", None),
    ] {
        let attempt_id = format!("{index:064x}");
        let mut session = Session::from_json_with_invocation_target(
            control.clone(),
            BTreeMap::new(),
            context(&control, &attempt_id),
            Some(&pin),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "run".into(),
            }),
        )
        .with_context(|| format!("create session for {first}, {second}"))?;
        let pending = session
            .advance()
            .with_context(|| format!("first advance for {first}, {second}"))?;
        assert_eq!(pending["status"], "need_host");
        assert_eq!(pending["request"]["name"], "foldItems");
        assert_eq!(session.private_request()?["arguments"], json!({}));
        session
            .resume_typed(reply(
                &pending["request"],
                &attempt_id,
                items(first, second),
            )?)
            .with_context(|| format!("foldItems reply for {first}, {second}"))?;

        let status = session
            .advance()
            .with_context(|| format!("second advance for {first}, {second}"))?;
        if let Some(expected) = result {
            assert_eq!(status["status"], "need_host");
            assert_eq!(status["request"]["name"], "afterFold");
            assert_eq!(
                status["request"]["arguments"],
                json!([{"name":"expected","type":"UIntRange<256>"}])
            );
            assert_eq!(
                session.private_request()?["arguments"],
                json!({"expected":expected})
            );
            session
                .resume_typed(reply(
                    &status["request"],
                    &attempt_id,
                    json!({"kind":"unit"}),
                )?)
                .with_context(|| format!("afterFold reply for {first}, {second}"))?;
            let completed = session
                .advance()
                .with_context(|| format!("third advance for {first}, {second}"))?;
            assert_eq!(completed["status"], "completed");
            assert_eq!(completed["result"], expected);
            assert!(completed.get("request").is_none());

            let completion = session.private_completion(&binding["nativeRelation"])?;
            let inputs: BTreeMap<String, Json> =
                serde_json::from_value(completion["inputs"].clone())?;
            let initial = create_state(&plan, &BTreeMap::new())?;
            let execution = prepare(
                &plan,
                &inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )?;
            assert_eq!(execution.returns_json()["folded"], expected);
            assert_eq!(check(&execution, &relation)?, execution.activity_schedule);

            let mut altered = plan.clone();
            altered.returns[0].expression = Expr::Uint {
                maximum: "255".into(),
                value: if expected == "0" { "1" } else { "8" }.into(),
            };
            let changed = prepare(
                &altered,
                &inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )?;
            refused(
                changed.preimage.check(&relation),
                "Communications commitment mismatch",
            );
        } else {
            assert_eq!(status["status"], "failed");
            assert_eq!(status["error"]["code"], "execution_rejected");
            assert!(status.get("request").is_none());
            assert!(status.get("result").is_none());
            refused(session.private_request(), "invalid control lifecycle state");
            refused(
                session.private_completion(&binding["nativeRelation"]),
                "native witness inputs require a completed bound execution",
            );
        }
    }
    Ok(())
}
