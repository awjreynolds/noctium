#[path = "common/exact.rs"]
mod exact;
use noctium_runtime::{
    artifacts::digest,
    control::{InvocationTarget, Session, TypedProviderError, TypedResponse},
    host,
};
use serde_json::{Value as Json, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    env, fs,
    path::PathBuf,
};

struct Fixture {
    control: Json,
    binding_digest: String,
    relation: Json,
}

impl Fixture {
    fn load(contract: &str) -> anyhow::Result<Self> {
        let root = PathBuf::from(env::var("NOCTIUM_AGGREGATE_ARGUMENT_ARTIFACTS")?);
        let control: Json = serde_json::from_slice(&fs::read(root.join(format!(
            "TypedWitness.{contract}.claim.witness.control.json"
        )))?)?;
        let binding = fs::read(root.join(format!("TypedWitness.{contract}.claim.witness.json")))?;
        let binding_digest = digest(&binding);
        assert_eq!(control["binding"], std::str::from_utf8(&binding)?);
        let binding_json: Json = serde_json::from_slice(&binding)?;
        let relation = &binding_json["nativeRelation"];

        assert!(relation.is_object());
        Ok(Self {
            control,
            binding_digest,
            relation: relation.clone(),
        })
    }

    fn start(&self, wire: Json) -> anyhow::Result<Session> {
        let context = json!({
            "protocolVersion":1, "namespace":"noctium", "baseRevision":"preview-r0",
            "attemptId":"b".repeat(64), "commitCapability":"commit",
            "capabilities":[
                {"id":"pair","namespace":"noctium","keyPrefix":"lookup/","operations":["noctium.pair.v1"]},
                {"id":"private","namespace":"noctium","keyPrefix":"cache/","operations":[host::STAGE]},
                {"id":"commit","namespace":"noctium","keyPrefix":"cache/","operations":[host::CAS]}
            ],
            "operations":[{"operation":"noctium.pair.v1","argumentSchema":{"request":"Aggregate:t0"},
                "resultSchema":"Aggregate:t0"}],
            "providers":[{"input":"pair","operation":"noctium.pair.v1","capability":"pair","arguments":{}}]
        });
        Session::from_json_with_invocation_target(
            self.control.clone(),
            BTreeMap::from([("expected".into(), json!("14")), ("request".into(), wire)]),
            serde_json::from_value(context)?,
            Some(&self.binding_digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "claim".into(),
            }),
        )
    }
}

fn pair(amount: &str, okay: bool) -> Json {
    json!({
        "kind":"struct", "id":"TypedWitness.Pair",
        "fields":[
            {"name":"amount", "value":{"kind":"uint", "maximum":"255", "value":amount}},
            {"name":"okay", "value":{"kind":"bool", "value":okay}}
        ]
    })
}
fn reply(request: &Json, value: &Json) -> serde_json::Result<TypedResponse> {
    serde_json::from_value(json!({
        "protocolVersion":2, "requestId":request["requestId"], "attemptId":request["attemptId"],
        "operation":request["operation"], "capability":request["capability"], "schema":request["schema"],
        "outcome":"value", "value":value
    }))
}

#[test]
#[ignore = "requires fresh WitnessSource witness binding and control artifacts"]
fn emitted_pair_control_rejects_crossed_request_ids() -> anyhow::Result<()> {
    let fixture = Fixture::load("PairWitness")?;
    let relation = &fixture.relation;
    let mut first = fixture.start(pair("7", true))?;
    let mut second = fixture.start(pair("8", true))?;
    let first_pending = first.advance()?;
    let second_pending = second.advance()?;
    assert_ne!(
        first_pending["request"]["requestId"],
        second_pending["request"]["requestId"]
    );
    let mut normalized = second_pending.clone();
    normalized["request"]["requestId"] = first_pending["request"]["requestId"].clone();
    assert_eq!(first_pending, normalized);

    for (session, pending, crossed, amount) in [
        (&mut first, &first_pending, &second_pending, "7"),
        (&mut second, &second_pending, &first_pending, "8"),
    ] {
        assert_eq!(pending["status"], "need_host");
        assert_eq!(pending["request"]["name"], "pair");
        let private = session.private_request()?;
        assert!(private["arguments"]["request"] == pair(amount, true));
        assert!(private["invocationWrites"] == json!({}));
        let error = session
            .resume_typed(reply(&crossed["request"], &pair("14", true))?)
            .unwrap_err();
        assert_eq!(error.to_string(), "invalid typed control host response");
        assert_eq!(session.advance()?, *pending);
        assert!(session.private_request()? == private);
        exact::refused(
            session.private_completion(relation),
            "native witness inputs require a completed bound execution",
        );

        session.resume_typed(reply(&pending["request"], &pair("14", true))?)?;
        assert_eq!(session.advance()?["status"], "completed");
        let completion = session.private_completion(relation)?;
        assert!(completion["hostWrites"]["cache/last"]["value"] == "14");
        assert!(completion["inputs"]["request.amount"] == amount);
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh pair control artifacts and Lean ABI and provider vectors"]
fn emitted_pair_controls_forward_lean_requests() -> anyhow::Result<()> {
    let abi_vectors = fs::read_to_string(env::var("NOCTIUM_PAIR_ABI_VECTORS")?)?;
    let provider_vectors = fs::read_to_string(env::var("NOCTIUM_PAIR_PROVIDER_VECTORS")?)?;
    assert_eq!(abi_vectors.lines().count(), 512);
    assert_eq!(provider_vectors.lines().count(), 512);
    for contract in ["PairWitness", "PairCallArguments"] {
        let fixture = Fixture::load(contract)?;
        for (i, (abi, provider)) in abi_vectors
            .lines()
            .zip(provider_vectors.lines())
            .enumerate()
        {
            let row: Json = serde_json::from_str(abi)?;
            let observations: [Json; 3] = serde_json::from_str(provider)?;
            let amount = (i / 2).to_string();
            assert!(
                row["wire"] == pair(&amount, i % 2 == 1),
                "wrong Lean ABI request"
            );
            for (observation, (reply_amount, reply_okay, success)) in observations.iter().zip([
                ("14", true, true),
                ("13", true, false),
                ("14", false, false),
            ]) {
                assert!(
                    observation["request"] == row["wire"],
                    "wrong Lean provider request"
                );
                assert!(
                    observation["reply"] == pair(reply_amount, reply_okay),
                    "wrong Lean provider reply"
                );
                assert_eq!(observation["success"].as_bool(), Some(success));
                let writes = if success {
                    json!({"cache/last":"14"})
                } else {
                    json!({})
                };
                assert!(
                    observation["writes"] == writes,
                    "wrong Lean provider writes"
                );

                let mut session = fixture.start(row["wire"].clone())?;
                let pending = session.advance()?;
                let request = &pending["request"];
                assert_eq!(pending["status"], "need_host");
                assert_eq!(request["name"], "pair");
                assert_eq!(request["operation"], "noctium.pair.v1");
                assert_eq!(request["capability"], "pair");
                let private = session.private_request()?;
                assert!(
                    private["arguments"] == json!({"request":observation["request"]}),
                    "wrong Rust provider arguments"
                );
                assert!(
                    private["invocationWrites"] == json!({}),
                    "Rust staged before the reply"
                );
                assert_eq!(
                    session.resume_typed(reply(request, &observation["reply"])?)?["status"],
                    "ready"
                );
                let result = session.advance()?;
                if success {
                    assert_eq!(result["status"], "completed");
                    assert!(
                        result["result"] == observation["reply"],
                        "wrong Rust disclosed value"
                    );
                    let completion = session.private_completion(&fixture.relation)?;
                    assert!(
                        completion["inputs"]
                            == json!({
                                "expected":"14", "request.amount":amount, "request.okay":(i % 2).to_string(),
                                "$helper7":"14", "$helper8":"1"
                            }),
                        "wrong Rust witness inputs"
                    );
                    assert!(
                        completion["hostWrites"]
                            == json!({
                                "cache/last":{"type":"UIntRange<256>","value":observation["writes"]["cache/last"]}
                            }),
                        "wrong Rust staged writes"
                    );
                } else {
                    assert_eq!(result["status"], "failed");
                    assert_eq!(result["error"]["code"], "execution_rejected");
                    assert!(result["hostWrites"].is_null());
                    assert_eq!(session.private_trace()["events"], json!(["witness:pair"]));
                    exact::refused(session.private_request(), "invalid control lifecycle state");
                    exact::refused(
                        session.private_completion(&fixture.relation),
                        "native witness inputs require a completed bound execution",
                    );
                }
            }
        }
    }
    Ok(())
}

fn failure_reply(request: &Json) -> serde_json::Result<TypedResponse> {
    let mut response = reply(request, &Json::Null)?;
    response.outcome = "error".into();
    response.value = None;
    response.error = Some(TypedProviderError {
        code: "provider_failed".into(),
    });
    Ok(response)
}

fn prefix_reply(label: &str, request: &Json, crossed: &Json) -> anyhow::Result<TypedResponse> {
    let mut response = reply(request, &pair("14", true))?;
    match label {
        "version" => response.protocol_version = 1,
        "request" => response = reply(crossed, &pair("14", true))?,
        "noncanonical" => response.request_id.insert(0, '0'),
        "attempt" => response.attempt_id = "c".repeat(64),
        "operation" => response.operation = "noctium.pair.v2".into(),
        "capability" => response.capability = "private".into(),
        "schema" => response.schema = "Aggregate:t1".into(),
        "outcome" => response.outcome = "unknown".into(),
        "missingValue" => response.value = None,
        "wrongShape" => response.value = Some(json!(true)),
        "extraObject" | "extraField" | "extraScalar" => {
            let mut raw = pair("14", true);
            let target = match label {
                "extraObject" => &mut raw,
                "extraField" => &mut raw["fields"][0],
                _ => &mut raw["fields"][0]["value"],
            };
            target["extra"] = json!(true);
            response.value = Some(raw);
        }
        "missingError" => {
            response = failure_reply(request)?;
            response.error = None;
        }
        "wrongError" => {
            response = failure_reply(request)?;
            response.error = Some(TypedProviderError {
                code: "unexpected".into(),
            });
        }
        "mixedError" => {
            response = failure_reply(request)?;
            response.value = Some(pair("14", true));
        }
        "mixedValue" => response.error = failure_reply(request)?.error.take(),
        "crossedError" => response = failure_reply(crossed)?,
        _ => anyhow::bail!("unknown pending response prefix"),
    }
    Ok(response)
}

fn final_reply(label: &str, request: &Json) -> anyhow::Result<TypedResponse> {
    Ok(match label {
        "valid" => reply(request, &pair("14", true))?,
        "invalidAmount" => reply(request, &pair("13", true))?,
        "invalidFlag" => reply(request, &pair("14", false))?,
        "failure" => failure_reply(request)?,
        _ => anyhow::bail!("unknown final pending response"),
    })
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct PendingResponseVector {
    prefix: Vec<String>,
    #[serde(rename = "final")]
    final_reply: String,
    resume: String,
    terminal: String,
    write: bool,
}

#[test]
#[ignore = "requires fresh pair control artifacts and Lean pending response vectors"]
fn emitted_pair_pending_responses() -> anyhow::Result<()> {
    const PREFIX: [&str; 18] = [
        "version",
        "request",
        "noncanonical",
        "attempt",
        "operation",
        "capability",
        "schema",
        "outcome",
        "missingValue",
        "wrongShape",
        "extraObject",
        "extraField",
        "extraScalar",
        "missingError",
        "wrongError",
        "mixedError",
        "mixedValue",
        "crossedError",
    ];
    let raw = fs::read_to_string(env::var("NOCTIUM_PAIR_PENDING_VECTORS")?)?;
    let vectors: Vec<PendingResponseVector> = raw
        .lines()
        .map(serde_json::from_str)
        .collect::<serde_json::Result<_>>()?;
    assert_eq!(vectors.len(), 4 * (PREFIX.len() + 3));
    let mut missing = BTreeSet::new();
    for final_label in ["valid", "invalidAmount", "invalidFlag", "failure"] {
        missing.extend(PREFIX.map(|label| (final_label, vec![label])));
        missing.insert((final_label, vec![]));
        missing.insert((final_label, PREFIX.to_vec()));
        missing.insert((final_label, PREFIX.into_iter().rev().collect()));
    }
    for row in &vectors {
        let prefix = row.prefix.iter().map(String::as_str).collect();
        assert!(
            missing.remove(&(row.final_reply.as_str(), prefix)),
            "unexpected or repeated pending response vector"
        );
    }
    assert!(missing.is_empty());

    for contract in ["PairWitness", "PairCallArguments"] {
        let fixture = Fixture::load(contract)?;
        for row in &vectors {
            let mut session = fixture.start(pair("7", true))?;
            let mut other = fixture.start(pair("8", false))?;
            let pending = session.advance()?;
            let other_pending = other.advance()?;
            let request = &pending["request"];
            let crossed = &other_pending["request"];
            assert_eq!(pending["status"], "need_host");
            assert_eq!(other_pending["status"], "need_host");
            assert_ne!(request["requestId"], crossed["requestId"]);
            let private = session.private_request()?;
            assert!(private["arguments"]["request"] == pair("7", true));
            assert!(private["invocationWrites"] == json!({}));
            let trace = session.private_trace();
            for label in &row.prefix {
                let expected = match label.as_str() {
                    "version" | "request" | "attempt" | "operation" | "capability" | "schema"
                    | "crossedError" => "invalid typed control host response",
                    "noncanonical" => "noncanonical control request id",
                    "outcome" => "invalid typed control host outcome",
                    "missingValue" => "missing typed provider value",
                    "wrongShape" => "expected aggregate object",
                    "extraObject" | "extraField" | "extraScalar" => {
                        "unknown or missing aggregate field"
                    }
                    "missingError" => "missing typed provider error",
                    "wrongError" => "invalid typed provider error",
                    "mixedError" => "invalid typed provider failure",
                    "mixedValue" => "invalid typed provider result",
                    _ => anyhow::bail!("unknown pending response prefix {label}"),
                };
                exact::refused(
                    session.resume_typed(prefix_reply(label, request, crossed)?),
                    expected,
                );
                assert_eq!(session.advance()?, pending);
                assert!(session.private_request()? == private);
                assert_eq!(session.private_trace(), trace);
                exact::refused(
                    session.private_completion(&fixture.relation),
                    "native witness inputs require a completed bound execution",
                );
            }
            assert_eq!(other.advance()?, other_pending);

            let resumed = session.resume_typed(final_reply(&row.final_reply, request)?)?;
            assert_eq!(resumed["status"], row.resume.as_str(), "{contract}");
            exact::refused(
                session.resume_typed(final_reply(&row.final_reply, request)?),
                "invalid control lifecycle state",
            );
            exact::refused(session.private_request(), "invalid control lifecycle state");
            exact::refused(
                session.private_completion(&fixture.relation),
                "native witness inputs require a completed bound execution",
            );
            assert_eq!(session.private_trace(), trace);

            let terminal = session.advance()?;
            assert_eq!(terminal["status"], row.terminal.as_str(), "{contract}");
            let completion = session.private_completion(&fixture.relation).ok();
            assert_eq!(completion.is_some(), row.write);
            let trace = session.private_trace();
            if let Some(completion) = &completion {
                assert!(terminal["result"] == pair("14", true));
                assert!(
                    completion["hostWrites"]
                        == json!({
                            "cache/last":{"type":"UIntRange<256>","value":"14"}
                        })
                );
                assert_eq!(trace["events"], json!(["witness:pair", "stage"]));
            } else {
                assert_eq!(terminal["error"]["code"], "execution_rejected");
                assert!(terminal["hostWrites"].is_null());
                assert_eq!(trace["events"], json!(["witness:pair"]));
            }
            for label in [row.final_reply.as_str(), "valid", "failure"] {
                exact::refused(
                    session.resume_typed(final_reply(label, request)?),
                    "invalid control lifecycle state",
                );
                assert!(session.advance()? == terminal);
                assert_eq!(session.private_trace(), trace);
                exact::refused(session.private_request(), "invalid control lifecycle state");
                assert!(session.private_completion(&fixture.relation).ok() == completion);
            }
        }
    }
    Ok(())
}
