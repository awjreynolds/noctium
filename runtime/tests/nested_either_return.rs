#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn wire_session(control: &Json, inputs: BTreeMap<String, Json>) -> Result<Session> {
    let binding_text = control["binding"].as_str().expect("witness binding");
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        inputs,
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
            entrypoint: "choose".into(),
        }),
    )
}

fn inputs(is_left: bool, is_some: bool, value: &str, memo: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("isLeft".into(), json!(is_left)),
        ("isSome".into(), json!(is_some)),
        ("value".into(), json!(value)),
        ("memo".into(), json!({"kind":"bytes","values":memo})),
    ])
}

fn expected(either_id: &str, is_left: bool, is_some: bool, value: &str, memo: &[u8]) -> Json {
    json!({"kind":"struct","id":either_id,"fields":[
        {"name":"is_left","value":{"kind":"bool","value":is_left}},
        {"name":"left","value":{"kind":"struct","id":"NestedEitherReturn.MaybeUInt8","fields":[
            {"name":"is_some","value":{"kind":"bool","value":is_left && is_some}},
            {"name":"value","value":{"kind":"uint","maximum":"255","value":
                if is_left && is_some {value} else {"0"}}}
        ]}},
        {"name":"right","value":{"kind":"bytes","values":
            if is_left {vec![0; 4]} else {memo.to_vec()}}}
    ]})
}

#[test]
#[ignore = "requires fresh NestedEitherReturn Lean artifacts"]
fn nested_either_returns_match_compact_and_bind_both_tags() -> Result<()> {
    let root: PathBuf = std::env::var("NOCTIUM_NESTED_EITHER_RETURN_DIR")?.into();
    let name = "NestedEitherReturn.Codec.choose";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{name}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().expect("binding"))?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let either_id = plan.return_views[0].schema["layout"]["id"]
        .as_str()
        .expect("Either id");
    assert_eq!(either_id, "NestedEitherReturn.MaybeOrBytes");
    assert_eq!(plan.return_views[0].fields.len(), 7);

    for (is_left, is_some, value, memo) in [
        (true, false, "255", &[1, 2, 3, 4][..]),
        (true, true, "255", &[1, 2, 3, 4][..]),
        (false, true, "255", &[1, 2, 3, 4][..]),
    ] {
        let mut session = wire_session(&control, inputs(is_left, is_some, value, memo))?;
        assert_eq!(session.advance()?["status"], "completed");
        let completion = session.private_completion(&binding["nativeRelation"])?;
        let native_inputs: BTreeMap<String, Json> =
            serde_json::from_value(completion["inputs"].clone())?;
        let execution = prepare(
            &plan,
            &native_inputs,
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &circuit)?;
        assert_eq!(
            execution.returns_json()["selected"],
            expected(either_id, is_left, is_some, value, memo)
        );
        assert_eq!(execution.preimage.public_transcript_outputs.len(), 4);

        // Flip only the returned field. A changed public transcript would test
        // different inputs and leave the binding of the inactive arm untested.
        let changes = [
            (0, u64::from(!is_left)),
            (1, u64::from(!(is_left && is_some))),
            (2, 17),
            (3, 9),
        ];
        for (index, replacement) in changes {
            let mut changed = plan.clone();
            let field = &plan.return_views[0].fields[index];
            changed
                .returns
                .iter_mut()
                .find(|output| output.name == *field)
                .expect("selected return leaf")
                .expression = Expr::Constant {
                value: replacement.to_string(),
            };
            let altered = prepare(
                &changed,
                &native_inputs,
                &state,
                &INITIAL_PARAMETERS,
                ContractAddress::default(),
            )?;
            assert_eq!(
                altered.preimage.public_transcript_outputs,
                execution.preimage.public_transcript_outputs
            );
            assert_ne!(altered.returns_json(), execution.returns_json());
            assert_ne!(
                altered.preimage.communications_commitment.unwrap().0,
                execution.preimage.communications_commitment.unwrap().0
            );
            refused_in(
                format_args!("accepted changed {field} when isLeft={is_left}, isSome={is_some}"),
                altered.preimage.check(circuit.as_ir()),
                "Communications commitment mismatch",
            );
        }
    }

    for memo in [
        json!({"kind":"bytes","values":[1,2,3]}),
        json!({"kind":"bytes","values":[1,2,3,4,5]}),
        json!({"kind":"opaqueBytes","values":[1,2,3,4]}),
    ] {
        let mut source = inputs(false, true, "255", &[1, 2, 3, 4]);
        source.insert("memo".into(), memo.clone());
        exact::refused(
            wire_session(&control, source),
            if memo["kind"] == "bytes" {
                "byte input length mismatch"
            } else {
                "invalid bytes object"
            },
        );
    }
    let malformed = wire_session(&control, inputs(true, true, "256", &[1, 2, 3, 4]));
    refused(malformed, "unsigned value outside declared type");
    Ok(())
}
