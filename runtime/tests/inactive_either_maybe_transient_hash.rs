#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context as _, Result};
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
use std::{collections::BTreeMap, fs, path::PathBuf};

const EXPECTED: [&str; 3] = [
    "19584868895050131298296772012854336096394368780182814542264274115202489259739",
    "31340569602648673116460048105597893991040094570635035070439033090037165333142",
    "43144654258392424463911494820057113209035019984891679995849406473162262758164",
];

fn value(inactive: &str) -> Json {
    json!({
        "kind":"struct",
        "id":"InactiveEitherMaybeTransientHash.BoolOrMaybeUInt8",
        "fields":[
            {"name":"is_left","value":{"kind":"bool","value":true}},
            {"name":"left","value":{"kind":"bool","value":false}},
            {"name":"right","value":{
                "kind":"struct",
                "id":"InactiveEitherMaybeTransientHash.MaybeUInt8",
                "fields":[
                    {"name":"is_some","value":{"kind":"bool","value":false}},
                    {"name":"value","value":{"kind":"uint","maximum":"255","value":inactive}}
                ]
            }}
        ]
    })
}

fn session(control: &Json, inactive: &str) -> Result<Session> {
    let binding = control["binding"].as_str().context("witness binding")?;
    let digest = hex::encode(Sha256::digest(binding.as_bytes()));
    Ok(Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("value".into(), value(inactive))]),
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: "8".repeat(64),
            capabilities: vec![Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            }],
            operations: Vec::new(),
            providers: Vec::new(),
            commit_capability: "commit".into(),
            limits: Limits::default(),
        },
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "digest".into(),
        }),
    )?)
}

#[test]
#[ignore = "requires fresh InactiveEitherMaybeTransientHash artifacts in NOCTIUM_INACTIVE_EITHER_MAYBE_HASH_DIR"]
fn inactive_either_maybe_fields_bind_transient_hash() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_INACTIVE_EITHER_MAYBE_HASH_DIR")
            .context("NOCTIUM_INACTIVE_EITHER_MAYBE_HASH_DIR")?,
    );
    let stem = "InactiveEitherMaybeTransientHash.digest";
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().context("binding")?)?;
    assert_eq!(
        binding["sourceExport"],
        "noctium.witness-circuit.InactiveEitherMaybeTransientHash.hashInactiveValue.v1"
    );
    assert_eq!(control["inputs"].as_array().unwrap().len(), 1);
    assert_eq!(control["inputs"][0]["name"], "value");
    assert_eq!(control["inputs"][0]["visibility"], "private");
    let relation = &binding["nativeRelation"];

    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| input.name.as_str())
            .collect::<Vec<_>>(),
        [
            "value.is_left",
            "value.left",
            "value.right.is_some",
            "value.right.value"
        ]
    );
    let initial = create_state(&plan, &BTreeMap::new())?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let mut first_inputs = None;

    for (inactive, expected) in ["0", "17", "255"].into_iter().zip(EXPECTED) {
        let mut source = session(&control, inactive)?;
        assert_eq!(source.advance()?["status"], "completed");
        let completion = source.private_completion(relation)?;
        let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
        assert_eq!(inputs.get("value.is_left"), Some(&json!("1")));
        assert_eq!(inputs.get("value.left"), Some(&json!("0")));
        assert_eq!(inputs.get("value.right.is_some"), Some(&json!("0")));
        assert_eq!(inputs.get("value.right.value"), Some(&json!(inactive)));
        let execution = prepare(&plan, &inputs, &initial, params, address)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("digest".into(), json!(expected))])
        );
        if first_inputs.is_none() {
            first_inputs = Some(inputs);
        }
    }

    refused_in(
        "accepted inactive UInt8 value 256",
        session(&control, "256"),
        "aggregate scalar outside declared range",
    );

    // Commit the altered public result with its own plan, then test the original relation.
    let mut altered_plan = plan.clone();
    altered_plan.returns[0].expression = Expr::Constant { value: "0".into() };
    let altered = prepare(
        &altered_plan,
        &first_inputs.context("first input")?,
        &initial,
        params,
        address,
    )?;
    assert_eq!(altered.returns_json().get("digest"), Some(&json!("0")));
    refused_in(
        "accepted altered disclosed hash",
        altered.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}
