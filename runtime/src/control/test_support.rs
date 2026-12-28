use super::plan::Plan;
use super::response::TypedResponse;
use super::session::Session;
use super::target::AuthenticatedNativeTarget;
use crate::host;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};

const SOURCE_PLAN: &str = include_str!(
    "../../tests/fixtures/witness/321/TypedWitness.ScalarWitness.claim.witness.control.json"
);
pub(super) const PAIR_PLAN: &str = include_str!(
    "../../tests/fixtures/witness/321/TypedWitness.PairWitness.claim.witness.control.json"
);

pub(super) fn source_context(plan: &Plan, attempt_id: &str) -> host::Context {
    let mut operations = BTreeMap::<String, host::Operation>::new();
    let mut providers = Vec::new();
    let mut capability_map = BTreeMap::<String, (String, BTreeSet<String>)>::new();
    for signature in plan.signatures.values() {
        let mut argument_schema = signature
            .parameters
            .iter()
            .map(|parameter| (parameter.name.clone(), parameter.type_token.clone()))
            .collect::<BTreeMap<_, _>>();
        if signature.operation == host::READ {
            argument_schema.insert("key".into(), "Key".into());
        }
        operations.insert(
            signature.operation.clone(),
            host::Operation {
                operation: signature.operation.clone(),
                argument_schema,
                result_schema: signature.result_type.clone(),
            },
        );
        let prefix = signature
            .private_key
            .as_deref()
            .map(|key| {
                format!(
                    "{}/",
                    key.rsplit_once('/').map(|(root, _)| root).unwrap_or(key)
                )
            })
            .unwrap_or_else(|| "lookup/".into());
        let entry = capability_map
            .entry(signature.capability.clone())
            .or_insert_with(|| (prefix.clone(), BTreeSet::new()));
        assert_eq!(entry.0, prefix);
        entry.1.insert(signature.operation.clone());
        if signature.private_key.is_some() {
            entry.1.insert(host::STAGE.into());
        }
        providers.push(host::Provider {
            input: signature.name.clone(),
            operation: signature.operation.clone(),
            capability: signature.capability.clone(),
            arguments: signature
                .private_key
                .as_ref()
                .map(|key| BTreeMap::from([("key".into(), json!(key))]))
                .unwrap_or_default(),
        });
    }
    capability_map
        .entry("commit".into())
        .or_insert_with(|| ("cache/".into(), BTreeSet::new()))
        .1
        .insert(host::CAS.into());
    capability_map
        .entry("private".into())
        .or_insert_with(|| ("cache/".into(), BTreeSet::new()))
        .1
        .insert(host::STAGE.into());
    let capabilities = capability_map
        .into_iter()
        .map(|(id, (key_prefix, operations))| host::Capability {
            id,
            namespace: "noctium".into(),
            key_prefix,
            operations: operations.into_iter().collect(),
        })
        .collect();
    host::Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "fixture-r0".into(),
        attempt_id: attempt_id.into(),
        capabilities,
        operations: operations.into_values().collect(),
        providers,
        commit_capability: "commit".into(),
        limits: host::Limits::default(),
    }
}

pub(super) fn complete_source(session: &mut Session, attempt_id: &str) {
    for _ in 0..64 {
        let status = session.advance().unwrap();
        if status["status"] == "completed" {
            return;
        }
        assert_eq!(status["status"], "need_host");
        let request = &status["request"];
        let value = match request["name"].as_str().unwrap() {
            "cache" => {
                session.private_request().unwrap()["invocationWrites"]["cache/last"]["value"]
                    .clone()
            }
            "lookup" => json!("14"),
            other => panic!("unexpected provider {other}"),
        };
        session
            .resume_typed(scalar_response(request, attempt_id, Some(value)))
            .unwrap();
    }
    panic!("control source call sequence exceeded test bound");
}

pub(super) fn scalar_response(request: &Json, attempt: &str, value: Option<Json>) -> TypedResponse {
    let mut response = json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt,
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
    });
    if let Some(value) = value {
        response["outcome"] = json!("value");
        response["value"] = value;
    } else {
        response["outcome"] = json!("error");
        response["error"] = json!({"code": "provider_failed"});
    }
    serde_json::from_value(response).unwrap()
}

pub(super) fn host_plan(result_type: &str, value: Json) -> Json {
    json!({
        "schemaVersion": 2,
        "kind": "host-control",
        "name": "genericSourceControlTest",
        "types": [],
        "mode": "host",
        "binding": null,
        "inputs": [],
        "witnesses": [],
        "functions": [{
            "id": "main",
            "name": "main",
            "parameters": [],
            "resultType": result_type,
            "body": [{"tag": "return", "value": value}]
        }],
        "entry": "main",
        "limits": {"maxSteps": 256}
    })
}

pub(super) fn run_host_plan(plan: Json) -> Json {
    let parsed = Plan::parse(&plan, None).unwrap();
    let context = source_context(&parsed, &"d".repeat(64));
    let mut session = Session::from_json(plan, BTreeMap::new(), context).unwrap();
    session.advance().unwrap()
}

pub(super) fn authenticated_scalar_session(
    context_id: u64,
    address: &str,
    attempt: &str,
) -> (Session, Vec<u8>, Json) {
    let control_plan: Json = serde_json::from_str(SOURCE_PLAN).unwrap();
    let plan_bytes = serde_json::to_vec(&control_plan).unwrap();
    let binding_text = control_plan["binding"].as_str().unwrap();
    let binding_bytes = binding_text.as_bytes().to_vec();
    let binding: Json = serde_json::from_str(binding_text).unwrap();
    let relation = binding["nativeRelation"].clone();
    let digest = hex::encode(Sha256::digest(binding_bytes.as_slice()));
    let parsed = Plan::parse(&control_plan, Some(&digest)).unwrap();
    let target = AuthenticatedNativeTarget {
        context_id,
        contract_address: address.to_owned(),
        entrypoint: "claim".into(),
        control_plan,
        control_plan_bytes: plan_bytes.clone(),
        binding_bytes: binding_bytes.clone(),
        relation: relation.clone(),
    };
    let session = Session::from_authenticated_native_target(
        &plan_bytes,
        BTreeMap::from([
            ("expected".into(), json!("14")),
            ("seed".into(), json!("7")),
        ]),
        source_context(&parsed, attempt),
        target,
    )
    .unwrap();
    (session, binding_bytes, relation)
}
