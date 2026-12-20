// The Node worker receives the public deployment pins and the synthetic host
// context over stdin. It has no wallet seed, funding cache or owner signing key.
fn node_recovery_config(
    journal: &Path,
    ttl: u64,
    bootstrap: base_crypto::schnorr::VerifyingKey,
    deployment: &FinalizedReceipt,
    policy: &NetworkPolicy,
) -> anyhow::Result<Json> {
    let root = PathBuf::from(env::var("NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES")?);
    let pins: BTreeMap<String, String> =
        serde_json::from_str(&env::var("NOCTIUM_VERIFIER_MAINTENANCE_PINS")?)?;
    let bundle = |name: &str| {
        json!({
            "bundleDirectory": root.join(name), "trustedManifestSha256": pins[name]
        })
    };
    let mut key = Vec::new();
    serialize::tagged_serialize(&bootstrap, &mut key)?;
    let deployment_id =
        artifacts::digest(format!("staged-deployment:{}", deployment.contract_address).as_bytes());
    let client = maintenance_descriptor(policy);
    let checkpoint = json!({
        "target": {
            "abiVersion": 1, "profile": policy.profile, "ttl": ttl,
            "journalDirectory": journal, "operations": [bundle("replacement"), bundle("sibling")]
        },
        "client": client, "transactionId": deployment.transaction_id,
        "contractAddress": deployment.contract_address,
        "stagedVerifier": {"prior": bundle("prior"), "bootstrapKeyHex": hex::encode(key)}
    });
    let mut localnet = client;
    localnet["endpoint"] = json!(env::var("NOCTIUM_STAGED_UPGRADE_NODE")?);
    localnet["journalDirectory"] = json!(journal);
    localnet["publicDevelopmentGenesis"] = json!(true);
    localnet["timeoutMillis"] = json!(30000);
    localnet["maxResponseBytes"] = json!(64 * 1024 * 1024);
    localnet["maxReplayBlocks"] = json!("100000");
    Ok(json!({
        "checkpoint": checkpoint, "deploymentAttemptId": deployment_id,
        "stateConfiguration": {"state":{"saved":"0"}}, "localnetConfiguration": localnet
    }))
}

fn node_maintenance_config(base: &Json, attempt_id: &str, transaction_id: &str) -> Json {
    let mut config = base.clone();
    config["attemptId"] = json!(attempt_id);
    config["transactionId"] = json!(transaction_id);
    config["recoveryContext"] = json!(maintenance_context(attempt_id));
    config
}

fn run_node_maintenance(config: &Json, args: &[&str]) -> anyhow::Result<process::Output> {
    use std::io::Write;
    let script = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/node/tests/staged-maintenance-recovery.mjs");
    let mut command = process::Command::new("node");
    command.arg(script).args(args).env_clear();
    for name in [
        "PATH",
        "NOCTIUM_REPLAY_ADDON",
        "NOCTIUM_REPLAY_RUNTIME",
        "NOCTIUM_STAGED_NODE_PACKAGE",
    ] {
        if let Some(value) = env::var_os(name) {
            command.env(name, value);
        }
    }
    let mut child = command
        .stdin(process::Stdio::piped())
        .stdout(process::Stdio::piped())
        .spawn()?;
    let sent = child
        .stdin
        .take()
        .context("Node stdin")?
        .write_all(&serde_json::to_vec(config)?);
    let output = child.wait_with_output()?;
    sent?;
    Ok(output)
}

fn submit_maintenance_in_node(
    base: &Json,
    attempt_id: &str,
    transaction_id: &str,
) -> anyhow::Result<()> {
    let config = node_maintenance_config(base, attempt_id, transaction_id);
    let output = run_node_maintenance(&config, &["--submit-prepared"])?;
    ensure!(
        output.status.code() == Some(LOST_MAINTENANCE_ACK) && output.stdout.len() <= 4096,
        "Node maintenance child did not exit at the acknowledgement boundary ({})",
        output.status
    );
    let report: Json = serde_json::from_slice(&output.stdout)?;
    ensure!(
        report
            == json!({
                "attemptId": attempt_id,
                "transactionId": transaction_id,
                "submissionStatus": "ReplyDropped",
            }),
        "Node maintenance submission evidence differs from prepared attempt"
    );
    Ok(())
}

fn recover_in_node(base: &Json, receipt: &FinalizedReceipt, phase: Phase) -> anyhow::Result<Json> {
    let id = artifacts::digest(format!("staged-maintenance:{}", receipt.transaction_id).as_bytes());
    let mut config = node_maintenance_config(base, &id, &receipt.transaction_id);
    config["resumePhase"] = json!(format!("{phase:?}"));
    let output = run_node_maintenance(&config, &[])?;
    ensure!(
        output.status.success() && output.stdout.len() <= 4096,
        "Node maintenance recovery failed"
    );
    let mut report: Json = serde_json::from_slice(&output.stdout)?;
    ensure!(
        report["attemptId"] == id
            && report["resumePhase"] == config["resumePhase"]
            && report["casRequests"] == usize::from(phase != Phase::Committed)
            && report["intentId"] == receipt.intent_id
            && report["event"] == "Maintain"
            && report["transactionId"] == receipt.transaction_id
            && report["contractAddress"] == receipt.contract_address
            && report["height"] == receipt.height.to_string()
            && report["blockHash"] == receipt.block_hash
            && report["extrinsicIndex"] == receipt.extrinsic_index
            && report["extrinsicHash"] == receipt.extrinsic_hash
            && report["contractStateBytes"] == receipt.contract_state.len()
            && report["contractStateSha256"] == artifacts::digest(&receipt.contract_state),
        "Node maintenance inclusion differs from Rust"
    );
    let fields = report.as_object_mut().context("Node receipt")?;
    fields.remove("attemptId");
    fields.remove("intentId");
    Ok(report)
}
