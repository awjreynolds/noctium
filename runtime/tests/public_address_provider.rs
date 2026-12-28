#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const STEM: &str = "PublicAddressProvider.PublicAddressProvider.fetch";

fn attempt() -> String {
    "b".repeat(64)
}

fn address(id: &str, bytes: &[u8]) -> Json {
    json!({"kind":"struct", "id":id, "fields":[
        {"name":"bytes", "value":{"kind":"bytes", "values":bytes}}
    ]})
}

fn public_address(is_left: bool, left: &[u8], right: &[u8]) -> Json {
    json!({"kind":"struct", "id":"Noctium.Midnight.PublicAddress", "fields":[
        {"name":"is_left", "value":{"kind":"bool", "value":is_left}},
        {"name":"left", "value":address("Noctium.Midnight.ContractAddress", left)},
        {"name":"right", "value":address("Noctium.Midnight.UserAddress", right)}
    ]})
}

fn context(control: &Json) -> Context {
    let witness = &control["witnesses"][0];
    let name = witness["name"].as_str().unwrap().to_owned();
    let operation = witness["operation"].as_str().unwrap().to_owned();
    let capability = witness["capability"].as_str().unwrap().to_owned();
    Context {
        protocol_version: host::PROTOCOL_VERSION,
        namespace: "noctium".into(),
        base_revision: "0".repeat(64),
        attempt_id: attempt(),
        capabilities: vec![
            Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "lookup/".into(),
                operations: vec![host::CAS.into()],
            },
            Capability {
                id: capability.clone(),
                namespace: "noctium".into(),
                key_prefix: "lookup/".into(),
                operations: vec![operation.clone()],
            },
        ],
        operations: vec![Operation {
            operation: operation.clone(),
            argument_schema: BTreeMap::new(),
            result_schema: witness["resultType"].as_str().unwrap().to_owned(),
        }],
        providers: vec![Provider {
            input: name,
            operation,
            capability,
            arguments: BTreeMap::new(),
        }],
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn response(request: &Json, value: Json) -> TypedResponse {
    TypedResponse {
        protocol_version: 2,
        request_id: request["requestId"].as_str().unwrap().to_owned(),
        attempt_id: attempt(),
        outcome: "value".into(),
        operation: request["operation"].as_str().unwrap().to_owned(),
        capability: request["capability"].as_str().unwrap().to_owned(),
        schema: request["schema"].as_str().unwrap().to_owned(),
        value: Some(value),
        error: None,
    }
}

fn session(control: &Json) -> Result<Session> {
    let binding = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::new(),
        context(control),
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "fetch".into(),
        }),
    )
}

#[test]
#[ignore = "requires fresh PublicAddressProvider artifacts and pinned Compact output in NOCTIUM_PUBLIC_ADDRESS_PROVIDER_DIR"]
fn public_address_callback_preserves_tag_and_both_arms() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_PUBLIC_ADDRESS_PROVIDER_DIR")?);
    let oracle: Json = serde_json::from_reader(fs::File::open(directory.join("compact.json"))?)?;
    assert_eq!(oracle["echoTags"], json!([true, false]));
    assert_eq!(
        oracle["echoArms"],
        json!(["01".repeat(32), "02".repeat(32)])
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );

    let artifact = |suffix: &str| directory.join("lean").join(format!("{STEM}.{suffix}"));
    let control: Json = serde_json::from_reader(fs::File::open(artifact("witness.control.json"))?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(control["witnesses"].as_array().unwrap().len(), 1);
    assert_eq!(control["witnesses"][0]["resultType"], "Aggregate:t0");
    assert_eq!(binding["target"]["entrypoint"], "fetch");
    let plan: Plan = serde_json::from_reader(fs::File::open(artifact("impact.json"))?)?;
    let relation = load_circuit(fs::File::open(artifact("zkir"))?)?;
    assert_eq!(plan.return_views.len(), 1);
    assert_eq!(plan.return_views[0].name, "returned");
    assert_eq!(
        plan.return_views[0].schema["layout"]["id"],
        "Noctium.Midnight.PublicAddress"
    );
    let initial = create_state(&plan, &BTreeMap::new())?;
    let left = vec![1u8; 32];
    // Equal bytes remove the payload as a way to distinguish the two identities.
    for (is_left, right_byte) in [(true, 2), (false, 2), (true, 1), (false, 1)] {
        let right = vec![right_byte; 32];
        let expected = public_address(is_left, &left, &right);
        let mut session = session(&control)?;
        let pending = session.advance()?;
        assert_eq!(pending["status"], "need_host");
        assert_eq!(
            pending["request"]["name"],
            "PublicAddressProvider.loadAddress"
        );
        for (arm, other_id) in [
            (1, "Noctium.Midnight.UserAddress"),
            (2, "Noctium.Midnight.ContractAddress"),
        ] {
            let mut wrong_nominal = expected.clone();
            wrong_nominal["fields"][arm]["value"]["id"] = json!(other_id);
            let mut short = expected.clone();
            short["fields"][arm]["value"]["fields"][0]["value"]["values"]
                .as_array_mut()
                .unwrap()
                .pop();
            for (invalid, reason) in [
                (wrong_nominal, "aggregate nominal type mismatch"),
                (short, "aggregate byte length mismatch"),
            ] {
                exact::refused(
                    session.resume_typed(response(&pending["request"], invalid)),
                    reason,
                );
                assert_eq!(session.advance()?, pending);
            }
        }
        session.resume_typed(response(&pending["request"], expected.clone()))?;
        assert_eq!(session.advance()?["status"], "completed");

        let completion = session.private_completion(&binding["nativeRelation"])?;
        let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
        let mut execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &relation)?;
        assert_eq!(execution.returns_json()["returned"], expected);
        assert_eq!(
            execution.preimage.private_transcript[0],
            Fr::from(u64::from(is_left))
        );
        execution.preimage.private_transcript[0] = Fr::from(u64::from(!is_left));
        refused(
            execution.preimage.check(relation.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}
