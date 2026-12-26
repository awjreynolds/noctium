use super::*;
use crate::artifacts::{self, ContractBundleSet};
use crate::proof::LocalProver;
use futures::{executor::block_on, future::pending};
use rand::{
    SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::json;
use std::{collections::BTreeMap, path::PathBuf};

const TTL: u64 = 2_000_000_000;
const PROVIDER: (&str, &str, &str, &str) = ("pair", "noctium.pair.v1", "pair", "Aggregate:t0");

fn pair(amount: u8) -> Json {
    json!({"kind":"struct", "id":"TypedWitness.Pair", "fields":[
        {"name":"amount", "value":{"kind":"uint", "maximum":"255", "value":amount.to_string()}},
        {"name":"okay", "value":{"kind":"bool", "value":true}}
    ]})
}

fn context(attempt: &str) -> host::Context {
    serde_json::from_value(json!({
        "protocolVersion":1, "namespace":"noctium", "baseRevision":"preview-r0",
        "attemptId":attempt, "commitCapability":"commit",
        "capabilities":[
            {"id":"private","namespace":"noctium","keyPrefix":"cache/","operations":[host::STAGE]},
            {"id":"pair","namespace":"noctium","keyPrefix":"lookup/","operations":[PROVIDER.1]},
            {"id":"commit","namespace":"noctium","keyPrefix":"cache/","operations":[host::CAS]}
        ],
        "operations":[{"operation":PROVIDER.1,"argumentSchema":{"request":PROVIDER.3},"resultSchema":PROVIDER.3}],
        "providers":[{"input":PROVIDER.0,"operation":PROVIDER.1,"capability":PROVIDER.2,"arguments":{}}]
    })).unwrap()
}

fn prove_result(bundle_name: &str, expected: Json) {
    let root =
        PathBuf::from(std::env::var("NOCTIUM_RESULT_BUNDLES").expect("set NOCTIUM_RESULT_BUNDLES"));
    assert!(root.is_absolute(), "bundle root must be absolute");
    let bundle_path = root.join(bundle_name);
    let manifest: Json =
        serde_json::from_slice(&std::fs::read(root.join("deployments.json")).unwrap()).unwrap();
    let identity = format!(
        "TypedWitness.{}.claim",
        if bundle_name == "pair-arguments" {
            "PairCallArguments"
        } else {
            "PairWitness"
        }
    );
    let pin = manifest[&identity]["manifestSha256"].as_str().unwrap();
    assert_eq!(
        pin,
        match bundle_name {
            "pair-arguments" => "8b325c5d29ff2c8f02f9f8b96ee77fabd0bda0e0723f6920452482a082108274",
            "pair-witness" => "2562b14c40644decd62da0c2a306ca616703755cd092dc898cae50ad449e3743",
            _ => unreachable!(),
        }
    );
    let bundle = artifacts::verify(&bundle_path, Some(pin)).unwrap();
    let srs_path =
        PathBuf::from(std::env::var("NOCTIUM_RESULT_SRS").expect("set NOCTIUM_RESULT_SRS"));
    assert_eq!(srs_path.file_name().unwrap(), "bls_midnight_2p9");
    let srs = std::fs::read(srs_path).unwrap();
    let digest = artifacts::digest(&srs);
    assert_eq!(
        digest,
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd"
    );
    let parameters = TrustedParameters::from_bytes(&srs, 9, &digest).unwrap();
    let target = WitnessContractTarget::from_state_config(
        ContractBundleSet::new(vec![bundle]).unwrap(),
        br#"{"state":{"total":"0"}}"#,
        TTL,
        &mut OsRng,
    )
    .unwrap();
    let operation = target.operation("claim", &parameters, TTL).unwrap();
    let binding = target.deployment_binding("claim").unwrap();
    let initial = binding
        .admit_committed_state(
            binding.expected_state(),
            binding.expected_state(),
            &"f".repeat(64),
            true,
        )
        .unwrap();
    let mut current = Some(initial);
    let attempt = "a".repeat(64);
    let mut execution = WitnessExecution::begin_contract_operation(
        &operation,
        &mut current,
        BTreeMap::from([
            ("expected".into(), json!("14")),
            ("request".into(), pair(7)),
        ]),
        context(&attempt),
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
    )
    .unwrap();
    let pending_host = execution.advance().unwrap();
    assert_eq!(pending_host["status"], "need_host");
    let request = &pending_host["request"];
    assert_eq!(
        request["arguments"],
        json!([{"name":"request","type":PROVIDER.3}])
    );
    assert_eq!(
        execution.private_request().unwrap()["arguments"],
        json!({"request":pair(7)})
    );
    let reply = GeneratedBinding::reply(request, &attempt, PROVIDER, pair(14)).unwrap();
    assert_eq!(execution.resume_typed(reply).unwrap()["status"], "ready");
    assert_eq!(execution.advance().unwrap()["status"], "completed");
    let mut proof = execution.prepare_contract_proof(&mut OsRng).unwrap();
    let mut proved = block_on(proof.prove(
        &LocalProver::new(StdRng::from_entropy()),
        &parameters,
        1_048_576,
        pending(),
    ))
    .unwrap();
    assert_eq!(proved.contract_address(), target.contract_address());
    let before = proved.public_serialized().unwrap();
    let result = proved.private_call_result().unwrap();
    assert_eq!(serde_json::from_slice::<Json>(&result).unwrap(), expected);
    assert_eq!(proved.public_serialized().unwrap(), before);
    assert!(matches!(
        proved.start_call_client(b"{}"),
        Err(Error::InvalidClientDescriptor)
    ));
    assert_eq!(
        proved.private_call_result().unwrap().as_slice(),
        result.as_slice()
    );
    proved.start_call_client(br#"{"abiVersion": 1, "policy": {"networkId": "undeployed", "genesis": "1a98988ebd844e322d50552ea465acf51868267e53b0fc6b3a77b16be2ff50cf", "specVersion": 3000000, "transactionVersion": 4, "profile": "midnight-ledger-10-zkir-4.0.0-rc.2", "maxDust": "10000000000000000000000"}, "capabilities": {"chain": "localnet", "funding": "development", "signing": "approval", "journal": "browser"}}"#).unwrap();
    assert!(matches!(proved.private_call_result(), Err(Error::State)));
}

#[test]
#[ignore = "requires real K9 pair bundles and trusted SRS"]
fn named_pair_result_survives_proof() {
    prove_result("pair-arguments", json!({"amount":"14"}));
}

#[test]
#[ignore = "requires real K9 pair bundles and trusted SRS"]
fn unit_pair_result_survives_proof() {
    prove_result("pair-witness", Json::Null);
}
