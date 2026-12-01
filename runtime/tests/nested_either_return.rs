#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare,
    zkir::IrSource,
    Plan,
};
use serde_json::{json, Value as Json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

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
    let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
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
    }

    let native_inputs = |is_left, is_some| -> Result<BTreeMap<String, Json>> {
        let mut session = wire_session(&control, inputs(is_left, is_some, "255", &[1, 2, 3, 4]))?;
        assert_eq!(session.advance()?["status"], "completed");
        let completion = session.private_completion(&binding["nativeRelation"])?;
        Ok(serde_json::from_value(completion["inputs"].clone())?)
    };
    let left_none = native_inputs(true, false)?;
    let mut changed_outer = prepare(
        &plan,
        &left_none,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    changed_outer.preimage.public_transcript_outputs[0] = Fr::from(0u64);
    assert!(check(&changed_outer, &circuit).is_err());
    let mut changed_inner = prepare(
        &plan,
        &left_none,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    changed_inner.preimage.public_transcript_outputs[1] = Fr::from(1u64);
    assert!(check(&changed_inner, &circuit).is_err());
    let mut changed_payload = prepare(
        &plan,
        &native_inputs(false, true)?,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    changed_payload.preimage.public_transcript_outputs[3] = Fr::from(9u64);
    assert!(check(&changed_payload, &circuit).is_err());

    let malformed = wire_session(&control, inputs(true, true, "256", &[1, 2, 3, 4]));
    match malformed {
        Err(_) => {}
        Ok(mut session) => assert_eq!(session.advance()?["status"], "failed"),
    }
    Ok(())
}
