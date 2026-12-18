#![cfg(feature = "zkir-321")]

use noctium_runtime::{
    artifacts::digest,
    control::{InvocationTarget, Session, TypedResponse},
    host,
};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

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

fn pair(amount: &str) -> Json {
    json!({
        "kind":"struct", "id":"TypedWitness.Pair",
        "fields":[
            {"name":"amount", "value":{"kind":"uint", "maximum":"255", "value":amount}},
            {"name":"okay", "value":{"kind":"bool", "value":true}}
        ]
    })
}
fn reply(request: &Json) -> serde_json::Result<TypedResponse> {
    serde_json::from_value(json!({
        "protocolVersion":2, "requestId":request["requestId"], "attemptId":request["attemptId"],
        "operation":request["operation"], "capability":request["capability"], "schema":request["schema"],
        "outcome":"value", "value":pair("14")
    }))
}

#[test]
#[ignore = "requires fresh WitnessSource 3.2.1 witness binding and control artifacts"]
fn emitted_pair_control_rejects_crossed_request_ids() -> anyhow::Result<()> {
    let fixture = Fixture::load("PairWitness")?;
    let relation = &fixture.relation;
    let mut first = fixture.start(pair("7"))?;
    let mut second = fixture.start(pair("8"))?;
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
        assert_eq!(private["arguments"]["request"], pair(amount));
        assert_eq!(private["invocationWrites"], json!({}));
        let error = session
            .resume_typed(reply(&crossed["request"])?)
            .unwrap_err();
        assert_eq!(error.to_string(), "invalid typed control host response");
        assert_eq!(session.advance()?, *pending);
        assert_eq!(session.private_request()?, private);
        assert!(session.private_completion(relation).is_err());

        session.resume_typed(reply(&pending["request"])?)?;
        assert_eq!(session.advance()?["status"], "completed");
        let completion = session.private_completion(relation)?;
        assert_eq!(completion["hostWrites"]["cache/last"]["value"], "14");
        assert_eq!(completion["inputs"]["request.amount"], amount);
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh pair control artifacts and Lean ABI vectors"]
fn emitted_pair_controls_forward_lean_requests() -> anyhow::Result<()> {
    let vectors = fs::read_to_string(env::var("NOCTIUM_PAIR_ABI_VECTORS")?)?;
    assert_eq!(vectors.lines().count(), 512);
    for contract in ["PairWitness", "PairCallArguments"] {
        let fixture = Fixture::load(contract)?;
        for (i, line) in vectors.lines().enumerate() {
            let row: Json = serde_json::from_str(line)?;
            let amount = (i / 2).to_string();
            let mut wire = pair(&amount);
            wire["fields"][1]["value"]["value"] = json!(i % 2 == 1);
            assert_eq!(row["wire"], wire);
            let mut session = fixture.start(row["wire"].clone())?;
            let pending = session.advance()?;
            let request = &pending["request"];
            assert_eq!(request["name"], "pair");
            assert_eq!(request["operation"], "noctium.pair.v1");
            assert_eq!(request["capability"], "pair");
            let private = session.private_request()?;
            assert_eq!(private["arguments"], json!({"request":wire}));
            assert_eq!(private["invocationWrites"], json!({}));
            session.resume_typed(reply(request)?)?;
            assert_eq!(session.advance()?["status"], "completed");
            let completion = session.private_completion(&fixture.relation)?;
            let inputs = &completion["inputs"];
            assert_eq!(inputs["request.amount"], amount);
            assert_eq!(inputs["request.okay"], (i % 2).to_string());
            assert_eq!(inputs["$helper7"], "14");
            assert_eq!(inputs["$helper8"], "1");
            assert_eq!(completion["hostWrites"]["cache/last"]["value"], "14");
        }
    }
    Ok(())
}
