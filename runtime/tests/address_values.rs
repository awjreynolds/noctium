use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare,
    zkir::IrSource,
};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::PathBuf};

fn nominal(id: &str, bytes: &[u8]) -> Json {
    json!({"kind":"struct","id":format!("Noctium.Midnight.{id}"),"fields":[
        {"name":"bytes","value":{"kind":"bytes","values":bytes}}
    ]})
}

fn run_transport(
    directory: &str,
    stem: &str,
    input: &str,
    value: Json,
    wrong_id: Json,
) -> Result<Json> {
    let dir = PathBuf::from(env::var("NOCTIUM_ADDRESS_VALUES_DIR")?).join(directory);
    let read = |suffix: &str| fs::read(dir.join(format!("{stem}.{suffix}")));
    let control: Json = serde_json::from_slice(&read("witness.control.json")?)?;
    let raw = control["binding"].as_str().unwrap();
    let binding: Json = serde_json::from_str(raw)?;
    let pin = hex::encode(Sha256::digest(raw.as_bytes()));
    let start = |argument| {
        Session::from_json_with_invocation_target(
            control.clone(),
            BTreeMap::from([(input.into(), argument)]),
            Context {
                protocol_version: host::PROTOCOL_VERSION,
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
                entrypoint: stem.rsplit('.').next().unwrap().into(),
            }),
        )
    };
    let mut short = value.clone();
    short["fields"][0]["value"]["values"]
        .as_array_mut()
        .unwrap()
        .pop();
    for (bad, expected) in [
        (wrong_id, "aggregate nominal type mismatch"),
        (short, "aggregate byte length mismatch"),
    ] {
        assert_eq!(
            start(bad)
                .err()
                .expect("invalid address admitted")
                .to_string(),
            expected
        );
    }
    let mut session = start(value)?;
    assert_eq!(session.advance()?["status"], "completed");
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let plan: Plan = serde_json::from_slice(&read("impact.json")?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &serde_json::from_value(completion["inputs"].clone())?,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    let relation = IrSource::load(read("zkir")?.as_slice())?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    Ok(json!(execution.returns_json()))
}

#[test]
#[ignore = "requires PublicAddressValue ledger/witness artifacts and output from Compact 0.38.0"]
fn constructed_public_addresses_zero_the_inactive_arm() -> Result<()> {
    let dir = PathBuf::from(env::var("NOCTIUM_ADDRESS_VALUES_DIR")?);
    let oracle: Json = serde_json::from_slice(&fs::read(dir.join("compact.json"))?)?;
    let compiler = oracle["compact"].as_str().unwrap();
    assert!(compiler.starts_with("0.38.0 (d542da7d7"), "{compiler}");
    assert_eq!(oracle["runtime"], "0.23.0");
    for (entry, is_left, id, other) in [
        ("asContract", true, "ContractAddress", "UserAddress"),
        ("asUser", false, "UserAddress", "ContractAddress"),
    ] {
        let reference = &oracle[entry];
        assert_eq!(reference["is_left"], is_left);
        assert_eq!(reference["inactive"], "00".repeat(32));
        let active = hex::decode(reference["active"].as_str().unwrap())?;
        let actual = run_transport(
            "constructors",
            &format!("PublicAddressValue.Transport.{entry}"),
            "address",
            nominal(id, &active),
            nominal(other, &active),
        )?;
        assert_eq!(
            actual["returned"],
            json!({
                "kind":"struct", "id":"Noctium.Midnight.PublicAddress", "fields":[
                    {"name":"is_left","value":{"kind":"bool","value":is_left}},
                    {"name":"left","value":nominal("ContractAddress",if is_left {&active} else {&[0;32]})},
                    {"name":"right","value":nominal("UserAddress",if is_left {&[0;32]} else {&active})}
                ]
            })
        );
    }
    Ok(())
}
