#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare,
    zkir::IrSource,
};
use refusal::refused_in;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

fn uint(maximum: &str, value: u16) -> Json {
    json!({"kind":"uint", "maximum":maximum, "value":value.to_string()})
}

fn vector(values: [u16; 2]) -> Json {
    json!({"kind":"vector", "items":values.map(|value| uint("255", value))})
}

fn tuple(second: u16) -> Json {
    json!({"kind":"tuple", "items":[uint("255", 7), uint("65535", second)]})
}

fn session(
    control: &Json,
    entrypoint: &str,
    attempt: usize,
    left: Json,
    right: Json,
) -> Result<Session> {
    let binding = control["binding"].as_str().expect("witness binding");
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    Ok(Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("left".into(), left), ("right".into(), right)]),
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: format!("{attempt:064x}"),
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
            entrypoint: entrypoint.into(),
        }),
    )?)
}

fn compare(directory: &Path, entrypoint: &str, second: u16, attempt: usize) -> Result<()> {
    let stem = format!("VectorTupleEquality.{entrypoint}");
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().expect("binding"))?;
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let (left, right) = if entrypoint != "tupleFirst" {
        (vector([7, 255]), tuple(second))
    } else {
        (tuple(second), vector([7, 255]))
    };
    let expected = second == 255;
    let mut invocation = session(&control, entrypoint, attempt, left, right)?;
    let completed = invocation.advance()?;
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], expected);
    let completion = invocation.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    if entrypoint == "assigned" {
        use transient_crypto::curve::Fr;
        assert_eq!(
            execution.preimage.private_transcript,
            [7u64, 255, 7, u64::from(second)].map(Fr::from)
        );
    }
    assert_eq!(execution.returns_json()["same"], json!(expected));

    let mut flipped_plan = plan.clone();
    let bound = flipped_plan
        .returns
        .iter_mut()
        .find(|value| value.name == "same")
        .expect("bound Boolean return");
    bound.expression = Expr::Bool { value: !expected };
    let flipped = prepare(
        &flipped_plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(flipped.returns_json()["same"], json!(!expected));
    refused_in(
        "flipped bound Boolean must fail",
        flipped.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_VECTOR_TUPLE_EQUALITY_DIR"]
fn fixed_vector_and_tuple_equality_matches_native_relation() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_VECTOR_TUPLE_EQUALITY_DIR")
            .expect("NOCTIUM_VECTOR_TUPLE_EQUALITY_DIR"),
    );
    for (attempt, (entrypoint, second)) in [
        ("vectorFirst", 255),
        ("vectorFirst", 256),
        ("tupleFirst", 255),
        ("tupleFirst", 256),
        ("assigned", 255),
        ("assigned", 256),
    ]
    .into_iter()
    .enumerate()
    {
        compare(&directory, entrypoint, second, attempt + 1)?;
    }
    Ok(())
}
