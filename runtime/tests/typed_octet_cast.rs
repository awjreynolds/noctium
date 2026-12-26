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
use refusal::refused;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[derive(Deserialize)]
struct CompactOracle {
    compiler: String,
    runtime: String,
    input: [u8; 3],
    vector: [String; 3],
    tuple: [String; 3],
    #[serde(rename = "roundTrip")]
    round_trip: [u8; 3],
}

#[test]
#[ignore = "requires fresh TypedOctetCast artifacts and compact.json in NOCTIUM_TYPED_OCTET_DIR"]
fn typed_octet_projection_and_packing_match_compact() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_TYPED_OCTET_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    assert_eq!(oracle.input, [0, 128, 255]);
    assert_eq!(oracle.vector, ["0", "128", "255"]);
    assert_eq!(oracle.tuple, ["0", "128", "255"]);
    assert_eq!(oracle.round_trip, oracle.input);

    let stem = "TypedOctetCast.inspect";
    let control: Json = serde_json::from_reader(File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let encoded = control["binding"].as_str().expect("embedded typed binding");
    let binding: Json = serde_json::from_str(encoded)?;
    let schema = &binding["types"][0]["schema"]["layout"]["fields"];
    assert_eq!(schema[0]["layout"]["element"]["leaf"]["maximum"], "255");
    assert_eq!(schema[0]["layout"]["length"], 3);
    assert_eq!(schema[1]["layout"]["items"][0]["leaf"]["kind"], "native");
    assert_eq!(schema[1]["layout"]["items"][1]["leaf"]["maximum"], "65535");
    assert_eq!(schema[1]["layout"]["items"][2]["leaf"]["maximum"], "255");
    assert_eq!(schema[2]["layout"]["length"], 3);

    let attempt = "5".repeat(64);
    let context = Context {
        protocol_version: host::PROTOCOL_VERSION,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt,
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
    };
    let digest = hex::encode(Sha256::digest(encoded.as_bytes()));
    let mut session = Session::from_json_with_invocation_target(
        control,
        BTreeMap::from([(
            "value".into(),
            json!({"kind":"bytes","values":oracle.input}),
        )]),
        context,
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "inspect".into(),
        }),
    )?;
    let completed = session.advance()?;
    assert_eq!(completed["status"], "completed");
    let uint = |maximum: &str, value: &str| json!({"kind":"uint","maximum":maximum,"value":value});
    let expected = json!({
        "kind":"struct",
        "id":"typedOctetCast.Output",
        "fields":[
            {"name":"octets","value":{"kind":"vector","items":oracle.vector.iter().map(|v| uint("255",v)).collect::<Vec<_>>() }},
            {"name":"numeric","value":{"kind":"tuple","items":[
                json!({"kind":"native","value":"0"}),
                uint("65535","128"), uint("255","255")]}},
            {"name":"roundTrip","value":{"kind":"bytes","values":oracle.input}}
        ]
    });
    assert_eq!(completed["result"], expected);

    let completion = session.private_completion(&binding["nativeRelation"])?;
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execute = |plan: &Plan| {
        prepare(
            plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let execution = execute(&plan)?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json()["bytes"],
        json!({"kind":"bytes","values":oracle.round_trip})
    );

    let mut altered = plan.clone();
    altered.returns[1].expression = Expr::Constant {
        value: "127".into(),
    };
    refused(
        execute(&altered)?.preimage.check(&relation),
        "Communications commitment mismatch",
    );
    Ok(())
}
