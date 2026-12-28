#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

const ECHO: &str = "ShieldedCoinInfoEcho.echo";
const AMOUNT_MAX: &str = "340282366920938463463374607431768211455";

fn coin(nonce: &[u8], color: &[u8], value: &str) -> Json {
    json!({"kind":"struct", "id":"Noctium.Midnight.ShieldedCoinInfo", "fields":[
        {"name":"nonce", "value":{"kind":"bytes", "values":nonce}},
        {"name":"color", "value":{"kind":"bytes", "values":color}},
        {"name":"value", "value":{"kind":"uint", "maximum":AMOUNT_MAX, "value":value}}
    ]})
}

fn session(control: &Json, value: Json) -> Result<Session> {
    let binding = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("coin".into(), value)]),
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

struct Fixture {
    control: Json,
    binding: Json,
    plan: Plan,
    relation: CheckedCircuit,
}

fn fixture(directory: &std::path::Path, stem: &str) -> Result<Fixture> {
    let read = |suffix: &str| directory.join(format!("{stem}.{suffix}"));
    let control: Json = serde_json::from_reader(fs::File::open(read("witness.control.json"))?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let plan: Plan = serde_json::from_reader(fs::File::open(read("impact.json"))?)?;
    let relation = load_circuit(fs::File::open(read("zkir"))?)?;
    assert_eq!(binding["target"]["entrypoint"], "echo");
    assert_eq!(control["inputs"][0]["name"], "coin");
    assert_eq!(control["inputs"][0]["visibility"], "public");
    Ok(Fixture {
        control,
        binding,
        plan,
        relation,
    })
}

fn check_case(fixture: &Fixture, value: Json) -> Result<()> {
    let mut source = session(&fixture.control, value.clone())?;
    assert_eq!(source.advance()?["status"], "completed");
    let completion = source.private_completion(&fixture.binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let initial = create_state(&fixture.plan, &BTreeMap::new())?;
    let execution = prepare(
        &fixture.plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &fixture.relation)?;
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("echoed".into(), value)])
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh ShieldedCoinInfo output in NOCTIUM_COIN_ABI_DIR"]
fn a_coin_record_keeps_its_shape_and_bounds() -> Result<()> {
    let echo = fixture(
        &PathBuf::from(std::env::var("NOCTIUM_COIN_ABI_DIR")?),
        ECHO,
    )?;
    assert_eq!(echo.plan.return_views.len(), 1);
    assert_eq!(echo.plan.return_views[0].name, "echoed");
    assert_eq!(echo.plan.circuit.inputs.len(), 65);

    let nonce: Vec<u8> = (1..=32).collect();
    let color: Vec<u8> = (224..=255).rev().collect();
    for value in ["0", AMOUNT_MAX] {
        check_case(&echo, coin(&nonce, &color, value))?;
    }
    let mut wrong_id = coin(&nonce, &color, "0");
    wrong_id["id"] = json!("Other.ShieldedCoinInfo");
    let mut reordered = coin(&nonce, &color, "0");
    reordered["fields"].as_array_mut().unwrap().swap(0, 1);
    let mut extra = coin(&nonce, &color, "0");
    let index = json!({"name":"mt_index", "value":{"kind":"uint", "maximum":"1", "value":"0"}});
    extra["fields"].as_array_mut().unwrap().push(index);
    for (malformed, reason) in [
        (wrong_id, "aggregate nominal type mismatch"),
        (reordered, "aggregate field name/order mismatch"),
        (extra, "aggregate field arity mismatch"),
        (
            coin(&nonce, &color[..31], "0"),
            "aggregate byte length mismatch",
        ),
        (
            coin(&nonce[..31], &color, "0"),
            "aggregate byte length mismatch",
        ),
        (
            coin(&nonce, &color, "340282366920938463463374607431768211456"),
            "aggregate scalar outside declared range",
        ),
    ] {
        refused(session(&echo.control, malformed), reason);
    }
    Ok(())
}
