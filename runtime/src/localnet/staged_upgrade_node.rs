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

fn recover_in_node(base: &Json, receipt: &FinalizedReceipt, phase: Phase) -> anyhow::Result<Json> {
    use std::io::Write;
    let script = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/node/tests/staged-maintenance-recovery.mjs");
    let id = artifacts::digest(format!("staged-maintenance:{}", receipt.transaction_id).as_bytes());
    let mut config = base.clone();
    config["attemptId"] = json!(id);
    config["transactionId"] = json!(receipt.transaction_id);
    config["recoveryContext"] = json!(maintenance_context(&id));
    config["resumePhase"] = json!(format!("{phase:?}"));
    let mut child = process::Command::new("node")
        .arg(&script)
        .stdin(process::Stdio::piped())
        .stdout(process::Stdio::piped())
        .spawn()?;
    let sent = child
        .stdin
        .take()
        .context("Node stdin")?
        .write_all(&serde_json::to_vec(&config)?);
    let output = child.wait_with_output()?;
    sent?;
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
