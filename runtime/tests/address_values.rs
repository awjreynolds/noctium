#![cfg(feature = "zkir-321")]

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
#[ignore = "requires PublicAddressValue ledger/witness artifacts and the retained compact.json"]
fn constructed_public_addresses_zero_the_inactive_arm() -> Result<()> {
    let dir = PathBuf::from(env::var("NOCTIUM_ADDRESS_VALUES_DIR")?);
    let raw = fs::read(dir.join("compact.json"))?;
    assert_eq!(
        hex::encode(Sha256::digest(&raw)),
        "f5edfbf0fbee423a4c3421df3187ecf19675289c1b78f3e8d490ae605ff0afa5"
    );
    let oracle: Json = serde_json::from_slice(&raw)?;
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

#[test]
#[ignore = "requires fresh ZswapCoinPublicKeyEcho ledger and witness artifacts"]
fn nominal_wallet_echo_matches_the_retained_artifacts_and_keys() -> Result<()> {
    let receipt: Json = serde_json::from_str(include_str!(
        "../../docs/development/zswap-coin-public-key-echo-receipt.json"
    ))?;
    let dir = PathBuf::from(env::var("NOCTIUM_ADDRESS_VALUES_DIR")?).join("echo");
    let stem = "ZswapCoinPublicKeyEchoFixture.ZswapCoinPublicKeyEcho.echoKey";
    for file in [
        "noctium.json".to_owned(),
        format!("{stem}.impact.json"),
        format!("{stem}.zkir"),
        format!("{stem}.witness.control.json"),
        format!("{stem}.witness.json"),
    ] {
        assert_eq!(
            hex::encode(Sha256::digest(fs::read(dir.join(&file))?)),
            receipt["artifactSha256"][&file]
        );
    }
    let keys = receipt["observedKeys"].as_array().unwrap();
    assert_eq!(keys.len(), 2);
    assert_ne!(keys[0], keys[1]);
    for key in keys {
        let bytes = hex::decode(key.as_str().unwrap())?;
        assert_eq!(bytes.len(), 32);
        let expected = nominal("ZswapCoinPublicKey", &bytes);
        let actual = run_transport(
            "echo",
            stem,
            "key",
            expected.clone(),
            nominal("ContractAddress", &bytes),
        )?;
        assert_eq!(actual["echoed"], expected);
    }
    Ok(())
}
