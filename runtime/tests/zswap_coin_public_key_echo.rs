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
use std::{collections::BTreeMap, fs, path::PathBuf};

const STEM: &str = "ZswapCoinPublicKeyEchoFixture.ZswapCoinPublicKeyEcho.echoKey";
const KEY_ID: &str = "Noctium.Midnight.ZswapCoinPublicKey";

fn key(id: &str, bytes: &[u8]) -> Json {
    json!({
        "kind":"struct", "id":id,
        "fields":[{"name":"bytes", "value":{"kind":"bytes", "values":bytes}}]
    })
}

fn session(control: &Json, value: Json) -> Result<Session> {
    let binding = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    Ok(Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("key".into(), value)]),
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
            entrypoint: "echoKey".into(),
        }),
    )?)
}

#[test]
#[ignore = "requires fresh Lean output and pinned Compact oracle in NOCTIUM_ZSWAP_KEY_ECHO_DIR"]
fn zswap_coin_public_key_echo_preserves_nominal_bytes() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_ZSWAP_KEY_ECHO_DIR")?);
    let path = |suffix: &str| directory.join(format!("{STEM}.{suffix}"));
    let oracle: Json = serde_json::from_reader(fs::File::open(directory.join("compact.json"))?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["argument"]["type"], oracle["resultType"]);
    assert_eq!(oracle["argument"]["type"]["name"], "ZswapCoinPublicKey");
    assert_eq!(oracle["argument"]["type"]["elements"][0]["name"], "bytes");
    assert_eq!(
        oracle["argument"]["type"]["elements"][0]["type"]["length"],
        32
    );
    assert!(
        oracle["shortDiagnostic"]
            .as_str()
            .unwrap()
            .contains("echoKey argument 1")
    );

    let control: Json = serde_json::from_reader(fs::File::open(path("witness.control.json"))?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let plan: Plan = serde_json::from_reader(fs::File::open(path("impact.json"))?)?;
    let relation = IrSource::load(fs::File::open(path("zkir"))?)?;
    assert_eq!(binding["target"]["entrypoint"], "echoKey");
    assert_eq!(
        control["inputs"],
        json!([{"visibility":"public", "type":"Aggregate:t0", "name":"key"}])
    );
    assert_eq!(binding["types"][0]["schema"]["layout"]["id"], KEY_ID);
    assert_eq!(
        binding["types"][0]["schema"]["layout"]["fields"][0]["name"],
        "bytes"
    );
    assert_eq!(
        binding["types"][0]["schema"]["layout"]["fields"][0]["layout"]["length"],
        32
    );
    assert_eq!(plan.return_views.len(), 1);
    assert_eq!(plan.return_views[0].name, "echoed");
    assert_eq!(plan.return_views[0].schema["layout"]["id"], KEY_ID);
    assert_eq!(
        plan.return_views[0].schema["layout"]["fields"][0]["name"],
        "bytes"
    );
    assert_eq!(plan.circuit.inputs.len(), 32);
    assert_eq!(plan.circuit.inputs[0].name, "key.bytes.0");
    assert_eq!(plan.circuit.inputs[31].name, "key.bytes.31");

    let first: Vec<u8> = (1..=32).collect();
    let second: Vec<u8> = (224..=255).rev().collect();
    for (index, bytes) in [first.as_slice(), second.as_slice()]
        .into_iter()
        .enumerate()
    {
        let expected = key(KEY_ID, bytes);
        let case = &oracle["accepted"][index];
        assert_eq!(case["input"], hex::encode(bytes));
        assert_eq!(case["result"], hex::encode(bytes));
        assert_eq!(case["fields"], json!(["bytes"]));
        let mut source = session(&control, expected.clone())?;
        assert_eq!(source.advance()?["status"], "completed");
        let completion = source.private_completion(&binding["nativeRelation"])?;
        let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
        assert_eq!(inputs.len(), 32);
        for (offset, byte) in bytes.iter().enumerate() {
            assert_eq!(
                inputs[&format!("key.bytes.{offset}")],
                json!(byte.to_string())
            );
        }
        let state = create_state(&plan, &BTreeMap::new())?;
        let execution = prepare(
            &plan,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &relation)?;
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("echoed".into(), expected)])
        );
    }

    let short = session(&control, key(KEY_ID, &first[..31]))
        .err()
        .expect("31-byte key must reject during admission")
        .to_string();
    let wrong_id = session(&control, key("Noctium.Midnight.ContractAddress", &first))
        .err()
        .expect("wrong nominal ID must reject during admission")
        .to_string();
    println!("native 31-byte rejection: {short}");
    println!("native wrong nominal ID rejection: {wrong_id}");
    assert_eq!(short, "aggregate byte length mismatch");
    assert_eq!(wrong_id, "aggregate nominal type mismatch");
    Ok(())
}
