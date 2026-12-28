#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
};
use refusal::refused_in;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn tuple(second_maximum: &str, second: u16) -> Json {
    json!({"kind":"tuple", "items":[
        {"kind":"uint", "maximum":"255", "value":"7"},
        {"kind":"uint", "maximum":second_maximum, "value":second.to_string()}
    ]})
}

fn compare(
    directory: &std::path::Path,
    entrypoint: &str,
    second: u16,
    attempt: usize,
) -> Result<()> {
    let stem = format!("CrossedTupleUIntEquality.{entrypoint}");
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().expect("binding"))?;
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let narrow = tuple("255", 255);
    let wide = tuple("65535", second);
    let (left, right) = if entrypoint == "narrowFirst" {
        (narrow, wide)
    } else {
        (wide, narrow)
    };
    let expected = second == 255;
    let pin = hex::encode(Sha256::digest(
        control["binding"].as_str().unwrap().as_bytes(),
    ));
    let mut session = Session::from_json_with_invocation_target(
        control,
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
    )?;
    let completed = session.advance()?;
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], expected);
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let execution = prepare(
        &plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    assert_eq!(execution.returns_json()["result"], json!(expected));

    let mut altered_plan = plan.clone();
    let result = altered_plan
        .returns
        .iter_mut()
        .find(|value| value.name == "result")
        .expect("bound Boolean return");
    result.expression = Expr::Bool { value: !expected };
    let altered = prepare(
        &altered_plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(altered.returns_json()["result"], json!(!expected));
    refused_in(
        "altered Boolean must fail",
        altered.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_CROSSED_TUPLE_UINT_DIR"]
fn compatible_tuple_orders_match_native_relation() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_CROSSED_TUPLE_UINT_DIR").expect("NOCTIUM_CROSSED_TUPLE_UINT_DIR"),
    );
    for (attempt, (entrypoint, second)) in [
        ("narrowFirst", 255),
        ("narrowFirst", 256),
        ("wideFirst", 255),
        ("wideFirst", 256),
    ]
    .into_iter()
    .enumerate()
    {
        compare(&directory, entrypoint, second, attempt + 1)?;
    }
    Ok(())
}
