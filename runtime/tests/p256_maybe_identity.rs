#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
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

fn point(type_name: &str, bytes: &[u8]) -> Json {
    json!({"kind":"foreign", "type":type_name, "bytes":bytes})
}

fn context() -> Context {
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
    }
}

fn session(control: Json, digest: &str, input: Json) -> anyhow::Result<Session> {
    Ok(Session::from_json_with_invocation_target(
        control,
        BTreeMap::from([("point".into(), input)]),
        context(),
        Some(digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "inspect".into(),
        }),
    )?)
}

#[test]
#[ignore = "requires fresh P256MaybeIdentity artifacts and Compact oracle"]
fn some_identity_and_none_keep_distinct_bound_tags() -> anyhow::Result<()> {
    let directory =
        PathBuf::from(std::env::var_os("NOCTIUM_P256_MAYBE_DIR").expect("NOCTIUM_P256_MAYBE_DIR"));
    let oracle: Json = serde_json::from_slice(&fs::read(
        std::env::var_os("NOCTIUM_P256_MAYBE_ORACLE").expect("NOCTIUM_P256_MAYBE_ORACLE"),
    )?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["presentIdentity"]["is_some"], true);
    assert_eq!(oracle["absentIdentity"]["is_some"], false);
    assert_eq!(
        oracle["presentIdentity"]["value"],
        oracle["absentIdentity"]["value"]
    );
    assert_eq!(oracle["identityPoint"], oracle["presentIdentity"]["value"]);
    let compressed = oracle["generator"]["compressed"]
        .as_str()
        .expect("oracle generator encoding");
    let generator = point("Secp256r1Point", &hex::decode(compressed)?);
    let identity = point("Secp256r1Point", &[0; 33]);
    let stem = "P256MaybeIdentity.inspect";
    let plan_bytes = fs::read(directory.join(format!("{stem}.impact.json")))?;
    let mut plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let circuit_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
    let circuit = load_circuit(circuit_bytes.as_slice())?;
    let control_bytes = fs::read(directory.join(format!("{stem}.witness.control.json")))?;
    let control: Json = serde_json::from_slice(&control_bytes)?;
    let binding = control["binding"].as_str().expect("witness binding");
    let native_relation: Json = serde_json::from_str(binding)?;
    let digest = hex::encode(Sha256::digest(binding.as_bytes()));

    let mut invocation = session(control.clone(), &digest, generator.clone())?;
    assert_eq!(invocation.advance()?["status"], "completed");
    let completion = invocation.private_completion(&native_relation["nativeRelation"])?;
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let execution = prepare(&plan, &inputs, &state, params, address)?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    let returns = execution.returns_json();
    let expected = [
        ("presentGenerator", true, generator),
        ("presentIdentity", true, identity.clone()),
        ("absentIdentity", false, identity.clone()),
    ];
    for (name, tag, payload) in expected {
        assert_eq!(
            returns[name]["fields"],
            json!([
                {"name":"is_some", "value":{"kind":"bool", "value":tag}},
                {"name":"value", "value":payload},
            ]),
            "{name}"
        );
    }
    assert_eq!(
        returns["presentIdentity"]["id"],
        returns["absentIdentity"]["id"]
    );
    assert_eq!(returns["canonicalIdentity"], identity);

    for (bad, reason) in [
        (
            point(
                "Secp256k1Point",
                &hex::decode("0279be667ef9dcbbac55a06295ce870b07029bfcdb2dce28d959f2815b16f81798")?,
            ),
            "invalid foreign value object",
        ),
        (
            point("Secp256r1Point", &[0xff; 33]),
            "Invalid Secp256r1Point encoding",
        ),
    ] {
        refused(session(control.clone(), &digest, bad), reason);
    }

    let tag = plan
        .return_views
        .iter()
        .find(|view| view.name == "presentIdentity")
        .and_then(|view| view.fields.first())
        .expect("presentIdentity tag")
        .clone();
    plan.returns
        .iter_mut()
        .find(|output| output.name == tag)
        .expect("presentIdentity tag output")
        .expression = Expr::Constant { value: "0".into() };
    let altered_tag = prepare(&plan, &inputs, &state, params, address)?;
    refused_in(
        "altered tag passed native relation",
        altered_tag.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );

    let original_plan: Plan = serde_json::from_slice(&plan_bytes)?;
    assert_eq!(original_plan.return_views[0].name, "presentGenerator");
    assert_eq!(
        original_plan.returns[1].name, original_plan.return_views[0].fields[1],
        "second public return lane must be the generator payload"
    );
    // The honest call of another point returns that point, which the claim did not commit to.
    let double = hex::decode("037cf27b188d034f7e8a52380304b51ac3c08969e277f21b35a60b48fc47669978")?;
    let mut other_inputs = inputs.clone();
    other_inputs.insert("point".into(), point("Secp256r1Point", &double));
    let mut other_result = prepare(&original_plan, &other_inputs, &state, params, address)?;
    check(&other_result, &circuit)?;
    other_result.preimage.communications_commitment = execution.preimage.communications_commitment;
    refused(
        other_result.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    println!(
        "{}",
        json!({
            "fixture":"P256MaybeIdentity.inspect",
            "generator":oracle["generator"],
            "identity":oracle["identityPoint"],
            "planSha256":hex::encode(Sha256::digest(&plan_bytes)),
            "circuitSha256":hex::encode(Sha256::digest(&circuit_bytes)),
            "controlSha256":hex::encode(Sha256::digest(&control_bytes)),
            "someIdentityTag":true,
            "noneIdentityTag":false,
            "otherCurveRejected":true,
            "invalidPointRejected":true,
            "alteredTagRejected":true,
            "alteredResultRejected":true,
        })
    );
    Ok(())
}
