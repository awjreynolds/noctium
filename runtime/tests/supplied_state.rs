#[path = "common/refusal.rs"]
mod refusal;
use refusal::refused;
mod common;
use noctium_runtime::{Db, Plan, create_state, prepare};
use noctium_runtime::{Expr, Value, check, evaluate, field_decimal, load_circuit};
use onchain_runtime::state::ContractState;
use rand::{Rng, rngs::OsRng};
use serde_json::{Value as Json, json};
use serialize::{Serializable, Tagged, tagged_serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

struct Fixture(PathBuf);
impl Drop for Fixture {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn encoded<T: Serializable + Tagged>(value: &T) -> Vec<u8> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes).unwrap();
    bytes
}
fn write(root: &Path, name: &str, bytes: &[u8]) {
    fs::write(root.join(name), bytes).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(root.join(name), fs::Permissions::from_mode(0o600)).unwrap();
    }
}
fn run(root: &Path, state: &str) -> Output {
    Command::new(env!("CARGO_BIN_EXE_noctium-runtime"))
        .arg(root)
        .args(["--check-state"])
        .arg(root.join(state))
        .arg("--expect-rejection")
        .env_clear()
        .env("PATH", "/usr/bin:/bin")
        .output()
        .unwrap()
}

fn fixture() -> Fixture {
    let root =
        Fixture(std::env::temp_dir().join(format!("noctium-state-test-{}", OsRng.r#gen::<u64>())));
    fs::create_dir(&root.0).unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&root.0, fs::Permissions::from_mode(0o700)).unwrap();
    }
    fs::create_dir(root.0.join("zkir")).unwrap();
    root
}

#[test]
fn supplied_state_checks_distinguish_rejection_from_loading_failures() {
    let root = fixture();
    let plan_bytes = serde_json::to_vec(&common::unsigned_json()).unwrap();
    let plan: Plan = serde_json::from_slice(&plan_bytes).unwrap();
    let inputs: BTreeMap<String, Json> =
        serde_json::from_value(json!({"left":"255","right":"255","expected":"510"})).unwrap();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let state = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))])).unwrap();
    let initial = ContractState::<Db> {
        data: state,
        ..Default::default()
    };
    let execution = prepare(
        &plan,
        &inputs,
        &initial.data,
        parameters,
        Default::default(),
    )
    .unwrap();
    let mut predicted = initial.clone();
    predicted.data = execution.after.state;
    write(&root.0, "source-plan.json", &plan_bytes);
    let circuit = common::unsigned_circuit();
    let metadata = common::metadata_json(&common::unsigned_json(), &circuit).to_string();
    write(&root.0, "noctium.json", metadata.as_bytes());
    write(&root.0, "zkir/apply.zkir", circuit.to_string().as_bytes());
    write(&root.0, "ledger.params", &encoded(parameters));
    write(
        &root.0,
        "native-contract.json",
        serde_json::to_vec(&json!({"address":"00".repeat(32)}))
            .unwrap()
            .as_slice(),
    );
    // An unusable configuration state and absent golden files must be irrelevant.
    write(
        &root.0,
        "runtime-config.json",
        serde_json::to_vec(&json!({"inputs":inputs,"state":{"unused":"invalid"}}))
            .unwrap()
            .as_slice(),
    );
    write(&root.0, "supplied-initial.bin", &encoded(&initial));
    write(&root.0, "supplied-after.bin", &encoded(&predicted));
    let rejected = run(&root.0, "supplied-after.bin");
    assert!(rejected.status.success());
    let result: Json = serde_json::from_slice(&rejected.stdout).unwrap();
    assert_eq!(result["rejected"], json!(true));
    assert_eq!(
        result["reason"],
        "native circuit assertion or preimage check failed"
    );
    assert_eq!(result["stateUnchangedOnRejection"], json!(true));
    for state in ["supplied-initial.bin", "missing.bin"] {
        let output = run(&root.0, state);
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
    let good_config = fs::read(root.0.join("runtime-config.json")).unwrap();
    write(
        &root.0,
        "runtime-config.json",
        &serde_json::to_vec(&json!({
            "inputs":inputs, "state":{}, "replayReason":"state_transcript"
        }))
        .unwrap(),
    );
    let wrong = run(&root.0, "supplied-after.bin");
    assert!(!wrong.status.success() && wrong.stdout.is_empty());
    assert!(
        String::from_utf8(wrong.stderr)
            .unwrap()
            .contains("unexpected refusal")
    );
    write(&root.0, "initial-state.bin", &encoded(&initial));
    write(&root.0, "predicted-state.bin", &encoded(&predicted));
    let check_cases =
        |negative: &str, replay: &str| {
            write(&root.0, "runtime-config.json", &serde_json::to_vec(&json!({
            "inputs":inputs, "state":{}, "replayReason":replay,
            "negativeCases":[{"name":"wrong sum","inputs":{"expected":"509"},"reason":negative}]
        })).unwrap());
            Command::new(env!("CARGO_BIN_EXE_noctium-runtime"))
                .arg(&root.0)
                .output()
                .unwrap()
        };
    let checked = check_cases("circuit", "circuit");
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let checked: Json = serde_json::from_slice(&checked.stdout).unwrap();
    assert_eq!(checked["negativeChecks"][0]["reason"], result["reason"]);
    assert_eq!(checked["replayReason"], result["reason"]);
    for wrong in [
        check_cases("state_transcript", "circuit"),
        check_cases("circuit", "state_transcript"),
    ] {
        assert!(!wrong.status.success() && wrong.stdout.is_empty());
        assert!(
            String::from_utf8(wrong.stderr)
                .unwrap()
                .contains("unexpected refusal")
        );
    }
    write(&root.0, "runtime-config.json", &good_config);
    let mut weaker = circuit.clone();
    let steps = weaker["instructions"].as_array_mut().unwrap();
    let last = steps
        .iter()
        .rposition(|step| step["op"] == "assert")
        .unwrap();
    steps.remove(last);
    let recorded = circuit.to_string();
    for (circuit, metadata, reason) in [
        (
            weaker.to_string().as_bytes(),
            Some(metadata.as_bytes()),
            "circuit differs",
        ),
        (recorded.as_bytes(), None, "missing noctium.json"),
    ] {
        write(&root.0, "zkir/apply.zkir", circuit);
        match metadata {
            Some(bytes) => write(&root.0, "noctium.json", bytes),
            None => fs::remove_file(root.0.join("noctium.json")).unwrap(),
        }
        let output = run(&root.0, "supplied-after.bin");
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
        assert!(String::from_utf8(output.stderr).unwrap().contains(reason));
    }
    write(&root.0, "noctium.json", metadata.as_bytes());
    write(&root.0, "malformed.bin", b"invalid");
    let mut trailing = encoded(&predicted);
    trailing.extend_from_slice(b"trailing");
    write(&root.0, "trailing.bin", &trailing);
    for state in ["malformed.bin", "trailing.bin"] {
        let output = run(&root.0, state);
        assert!(!output.status.success());
        assert!(output.stdout.is_empty());
    }
    write(
        &root.0,
        "runtime-config.json",
        serde_json::to_vec(
            &json!({"inputs":{"left":"bad","right":"255","expected":"510"},"state":{}}),
        )
        .unwrap()
        .as_slice(),
    );
    let output = run(&root.0, "supplied-after.bin");
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    write(
        &root.0,
        "runtime-config.json",
        br#"{"inputs":"SENTINEL_SECRET_PRIVATE_CONFIG","state":{}}"#,
    );
    let output = run(&root.0, "supplied-after.bin");
    assert!(!output.status.success());
    assert!(output.stdout.is_empty());
    let stderr = String::from_utf8(output.stderr).unwrap();
    assert!(stderr.contains("invalid private configuration"));
    assert!(!stderr.contains("SENTINEL_SECRET_PRIVATE_CONFIG"));
}

#[test]
fn private_claim_spent_retries_have_the_same_public_refusal() {
    let root = fixture();
    let plan_json: Json = serde_json::from_str(include_str!(
        "fixtures/issue65/PrivateClaim.claim-321.impact.json"
    ))
    .unwrap();
    let plan: Plan = serde_json::from_value(plan_json.clone()).unwrap();
    let circuit_json: Json =
        serde_json::from_str(include_str!("fixtures/issue65/PrivateClaim.claim.zkir")).unwrap();
    let circuit_text = circuit_json.to_string();
    let circuit = load_circuit(circuit_text.as_bytes()).unwrap();
    let poseidon2 = |domain: &str, left: &str, right: &str| {
        let expression: Expr = serde_json::from_value(json!({
            "tag":"poseidon2", "domain":domain,
            "left":{"tag":"constant", "value":left},
            "right":{"tag":"constant", "value":right}
        }))
        .unwrap();
        let Value::Native(value) =
            evaluate(&expression, &noctium_runtime::Environment::new()).unwrap()
        else {
            panic!("expected a Native hash");
        };
        field_decimal(value)
    };
    let campaign = "5";
    let leaf = poseidon2("1", "3", campaign);
    let node = poseidon2("2", &leaf, "7");
    let accepted_root = poseidon2("2", &node, "11");
    let nullifier = poseidon2("3", "3", campaign);
    let inputs = BTreeMap::from([
        ("root".into(), json!(accepted_root)),
        ("campaign".into(), json!(campaign)),
        ("suppliedNullifier".into(), json!(nullifier)),
        ("secret".into(), json!("3")),
        ("sibling0".into(), json!("7")),
        ("sibling1".into(), json!("11")),
        ("direction0".into(), json!(false)),
        ("direction1".into(), json!(false)),
    ]);
    let mut changed = inputs.clone();
    changed.insert("secret".into(), json!("0"));
    let state = BTreeMap::from([
        ("acceptedRoot".into(), json!(accepted_root)),
        ("campaignId".into(), json!(campaign)),
        ("spent".into(), json!([])),
    ]);
    let initial = create_state(&plan, &state).unwrap();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let execute = |inputs, state| prepare(&plan, inputs, state, parameters, Default::default());
    let accepted = execute(&inputs, &initial).unwrap();
    assert!(check(&accepted, &circuit).is_ok());
    let fresh_bad = execute(&changed, &initial).unwrap();
    refused(
        fresh_bad.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );

    let spent = ContractState::<Db> {
        data: accepted.after.state,
        ..Default::default()
    };
    let spent_bytes = encoded(&spent);
    refused(
        execute(&inputs, &spent.data),
        "native state transcript rejected (spent nullifier or state mismatch)",
    );
    refused(
        execute(&changed, &spent.data),
        "native state transcript rejected (spent nullifier or state mismatch)",
    );
    assert!(encoded(&spent) == spent_bytes);
    write(&root.0, "spent.bin", &spent_bytes);
    write(&root.0, "zkir/claim.zkir", circuit_text.as_bytes());
    let metadata = common::metadata_json(&plan_json, &circuit_json).to_string();
    write(&root.0, "noctium.json", metadata.as_bytes());
    write(&root.0, "ledger.params", &encoded(parameters));
    write(
        &root.0,
        "source-plan.json",
        &serde_json::to_vec(&plan_json).unwrap(),
    );
    write(
        &root.0,
        "native-contract.json",
        &serde_json::to_vec(&json!({"address":"00".repeat(32)})).unwrap(),
    );
    let initial_contract = ContractState::<Db> {
        data: initial,
        ..Default::default()
    };
    write(&root.0, "initial-state.bin", &encoded(&initial_contract));
    write(&root.0, "predicted-state.bin", &spent_bytes);
    let config = json!({
        "inputs":inputs, "state":{"root":accepted_root,"campaign":campaign},
        "replayReason":"state_transcript",
        "negativeCases":[
            {"name":"secret","inputs":{"secret":"0"}},
            {"name":"path","inputs":{"sibling0":"8"}},
            {"name":"direction","inputs":{"direction0":true}},
            {"name":"root","inputs":{"root":"0"}},
            {"name":"nullifier","inputs":{"suppliedNullifier":"0"}}
        ]
    });
    write(
        &root.0,
        "runtime-config.json",
        &serde_json::to_vec(&config).unwrap(),
    );
    let checked = Command::new(env!("CARGO_BIN_EXE_noctium-runtime"))
        .arg(&root.0)
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    let report: Json = serde_json::from_slice(&checked.stdout).unwrap();
    let cases = report["negativeChecks"].as_array().unwrap();
    assert_eq!(cases.len(), 5);
    for case in cases {
        assert_eq!(
            case["reason"],
            "native circuit assertion or preimage check failed"
        );
    }
    assert_eq!(
        report["replayReason"],
        "native state transcript rejected (spent nullifier or state mismatch)"
    );
    let replay = |inputs| {
        write(
            &root.0,
            "runtime-config.json",
            &serde_json::to_vec(
                &json!({"inputs":inputs, "state":{}, "replayReason":"state_transcript"}),
            )
            .unwrap(),
        );
        let output = run(&root.0, "spent.bin");
        assert!(
            output.status.success(),
            "spent retry did not return a refusal result"
        );
        assert!(output.stderr.is_empty(), "spent retry exposed a diagnostic");
        output.stdout
    };
    let first = replay(inputs);
    let second = replay(changed);
    assert!(
        first == second,
        "spent retries exposed different public results"
    );
    let result: Json = serde_json::from_slice(&first).unwrap();
    assert!(
        result
            == json!({
                "runtime":"native Rust",
                "nodeInvoked":false,
                "rejected":true,
                "reason":"native state transcript rejected (spent nullifier or state mismatch)",
                "scope":"execution and official circuit checking against supplied state",
                "stateSha256":hex::encode(Sha256::digest(&spent_bytes)),
                "stateUnchangedOnRejection":true,
            }),
        "unexpected spent retry result"
    );
    assert!(fs::read(root.0.join("spent.bin")).unwrap() == spent_bytes);
}

#[test]
fn fixture_entrypoint_is_checked_before_circuit_or_config() {
    let root = fixture();
    for (entry, expected) in [
        ("bad/path", "unsafe entrypoint name"),
        ("", "unsafe entrypoint name"),
        ("valid_1", "missing zkir/valid_1.zkir"),
    ] {
        write(
            &root.0,
            "source-plan.json",
            &serde_json::to_vec(&json!({"entrypoint":entry})).unwrap(),
        );
        let output = run(&root.0, "missing.bin");
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
        let message = String::from_utf8(output.stderr).unwrap();
        assert_eq!(message.trim().split(": ").nth(1), Some(expected));
    }
}
