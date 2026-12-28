#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
};
use refusal::refused_in;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn maybe(id: &str, is_some: bool, value: Json) -> Json {
    json!({
        "kind":"struct", "id":id,
        "fields":[
            {"name":"is_some","value":{"kind":"bool","value":is_some}},
            {"name":"value","value":value}
        ]
    })
}

fn nested(outer: bool, inner: bool, value: u16) -> Json {
    maybe(
        "NestedMaybeInput.MaybeMaybeUInt8",
        outer,
        maybe(
            "NestedMaybeInput.MaybeUInt8",
            inner,
            json!({"kind":"uint","maximum":"255","value":value.to_string()}),
        ),
    )
}

fn wire_session(control: &Json, value: Json) -> Result<Session> {
    let binding_text = control["binding"].as_str().expect("witness binding");
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("value".into(), value)]),
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: "b".repeat(64),
            capabilities: vec![Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            }],
            operations: vec![],
            providers: vec![],
            commit_capability: "commit".into(),
            limits: Limits::default(),
        },
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "echo".into(),
        }),
    )
}

#[test]
#[ignore = "requires fresh NestedMaybeInput artifacts and pinned Compact output"]
fn nested_maybe_input_preserves_exact_supplied_payloads() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_NESTED_MAYBE_INPUT_DIR")?);
    let oracle: Json = serde_json::from_slice(&fs::read(std::env::var(
        "NOCTIUM_NESTED_MAYBE_INPUT_COMPACT",
    )?)?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    let name = "NestedMaybeInput.echo";
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{name}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().expect("binding"))?;
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{name}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{name}.zkir")))?)?;
    assert_eq!(binding["target"]["entrypoint"], "echo");
    assert_eq!(control["inputs"][0]["name"], "value");
    assert_eq!(control["inputs"][0]["visibility"], "public");
    assert_eq!(plan.return_views[0].name, "echoed");
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| input.name.as_str())
            .collect::<Vec<_>>(),
        ["value.is_some", "value.value.is_some", "value.value.value"]
    );
    let initial = create_state(&plan, &BTreeMap::new())?;
    let cases = [
        ("outerAbsentInnerAbsent", false, false, 255u16),
        ("outerAbsentInnerPresent", false, true, 255),
        ("innerAbsent", true, false, 255),
        ("presentZero", true, true, 0),
        ("presentMax", true, true, 255),
    ];
    assert_eq!(oracle["cases"].as_array().unwrap().len(), cases.len());
    for (index, (name, outer, inner, payload)) in cases.into_iter().enumerate() {
        let normalized = json!({
            "is_some":outer,
            "value":{"is_some":inner,"value":payload}
        });
        assert_eq!(oracle["cases"][index]["name"], name);
        assert_eq!(oracle["cases"][index]["supplied"], normalized);
        assert_eq!(oracle["cases"][index]["result"], normalized);

        let source = nested(outer, inner, payload);
        let mut session = wire_session(&control, source.clone())?;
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
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.preimage.public_transcript_outputs,
            [outer as u64, inner as u64, payload as u64].map(Fr::from)
        );
        assert_eq!(execution.returns_json()["echoed"], source);
        assert_eq!(execution.after.state, initial);
        if name == "presentMax" {
            let result = execution
                .preimage
                .public_transcript_outputs
                .last_mut()
                .expect("public payload binding");
            *result = Fr::from(254u64);
            refused_in(
                "altered public echo must fail the native relation",
                execution.preimage.check(circuit.as_ir()),
                "Public transcript input mismatch",
            );
        }
    }

    let mut bad_outer = nested(false, false, 0);
    bad_outer["fields"][0]["value"]["value"] = json!("false");
    exact::refused(
        wire_session(&control, bad_outer),
        "aggregate Boolean is not a JSON boolean",
    );
    let mut bad_inner = nested(true, false, 0);
    bad_inner["fields"][1]["value"]["fields"][0]["value"]["value"] = json!("false");
    exact::refused(
        wire_session(&control, bad_inner),
        "aggregate Boolean is not a JSON boolean",
    );
    exact::refused(
        wire_session(&control, nested(true, true, 256)),
        "aggregate scalar outside declared range",
    );
    exact::refused(
        wire_session(&control, nested(false, false, 256)),
        "aggregate scalar outside declared range",
    );
    assert_eq!(
        oracle["rejected"],
        json!([
            "outer tag",
            "inner tag",
            "present UInt8 256",
            "inactive UInt8 256"
        ])
    );
    Ok(())
}
