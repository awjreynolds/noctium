#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{
    control::{InvocationTarget, Session, TypedResponse},
    host::{self, Capability, Context, Limits, Operation, Provider},
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;

const PLAN: &str = include_str!(
    "fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.witness.control.json"
);
const KEY: &str = "noctium/NoctiumExamples.Wallet/saved";
const ATTEMPT: &str = "7777777777777777777777777777777777777777777777777777777777777777";
const BYTE: &str = "UIntRange<256>";

fn context(plan: &Json, commit_key: &str) -> Context {
    let mut capabilities = vec![Capability {
        id: "commit".into(),
        namespace: "noctium".into(),
        key_prefix: commit_key.into(),
        operations: vec![host::CAS.into()],
    }];
    let mut operations = Vec::new();
    let mut providers = Vec::new();
    for witness in plan["witnesses"].as_array().unwrap() {
        let text = |field: &str| witness[field].as_str().unwrap().to_owned();
        let read = witness["privateKey"] == KEY;
        let mut allowed = vec![text("operation")];
        if read {
            allowed.push(host::STAGE.into());
        }
        capabilities.push(Capability {
            id: text("capability"),
            namespace: "noctium".into(),
            key_prefix: if read { KEY } else { "lookup" }.into(),
            operations: allowed,
        });
        let argument = if read {
            ("key", "Key")
        } else {
            ("previous", BYTE)
        };
        operations.push(Operation {
            operation: text("operation"),
            argument_schema: BTreeMap::from([(argument.0.into(), argument.1.into())]),
            result_schema: BYTE.into(),
        });
        providers.push(Provider {
            input: text("name"),
            operation: text("operation"),
            capability: text("capability"),
            arguments: if read {
                BTreeMap::from([("key".into(), json!(KEY))])
            } else {
                BTreeMap::new()
            },
        });
    }
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: ATTEMPT.into(),
        capabilities,
        operations,
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn reply(request: &Json, value: &str) -> TypedResponse {
    serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": ATTEMPT,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value,
    }))
    .unwrap()
}

fn run_to_end(plan: &Json, commit_key: &str) -> (Session, Json, Json) {
    let binding = plan["binding"].as_str().unwrap();
    let mut session = Session::from_json_with_invocation_target(
        plan.clone(),
        BTreeMap::from([("expected".into(), json!("2"))]),
        context(plan, commit_key),
        Some(&hex::encode(Sha256::digest(binding.as_bytes()))),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "advance".into(),
        }),
    )
    .unwrap();
    let mut request = Json::Null;
    for value in ["1", "2"] {
        let status = session.advance().unwrap();
        assert_eq!(status["status"], "need_host", "{status}");
        request = status["request"].clone();
        session.resume_typed(reply(&request, value)).unwrap();
    }
    let end = session.advance().unwrap();
    (session, request, end)
}

#[test]
fn final_stage_completes_only_with_write_permission() {
    let plan: Json = serde_json::from_str(PLAN).unwrap();
    let body = plan["functions"][0]["body"].as_array().unwrap();
    let last: Vec<_> = body[body.len() - 2..]
        .iter()
        .map(|item| item["tag"].as_str().unwrap())
        .collect();
    assert_eq!(last, ["stage", "return"]);
    let binding: Json = serde_json::from_str(plan["binding"].as_str().unwrap()).unwrap();
    let relation = &binding["nativeRelation"];

    let (mut permitted, _, end) = run_to_end(&plan, KEY);
    assert_eq!(end["status"], "completed", "{end}");
    let completion = permitted.private_completion(relation).unwrap();
    assert_eq!(completion["hostWrites"][KEY]["value"], "2");

    let (mut denied, request, end) = run_to_end(&plan, "noctium/other");
    assert_eq!(
        end,
        json!({"abiVersion": 1, "status": "failed", "error": {"code": "execution_rejected"}})
    );
    refused(
        denied.private_completion(relation),
        "native witness inputs require a completed bound execution",
    );
    refused(
        denied.resume_typed(reply(&request, "2")),
        "invalid control lifecycle state",
    );
    assert_eq!(denied.advance().unwrap(), end);
}
