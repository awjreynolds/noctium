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
        "stateConfiguration": {"state":{}}, "localnetConfiguration": localnet
    }))
}

fn node_maintenance_config(base: &Json, attempt_id: &str, transaction_id: &str) -> Json {
    let mut config = base.clone();
    config["attemptId"] = json!(attempt_id);
    config["transactionId"] = json!(transaction_id);
    config["recoveryContext"] = json!(maintenance_context(attempt_id));
    config
}

fn node_command(script: &Path) -> process::Command {
    let mut command = process::Command::new("node");
    command.arg(script).env_clear();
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
    command
}

fn run_node_maintenance(config: &Json, args: &[&str]) -> anyhow::Result<process::Output> {
    use std::io::Write;
    let script = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/node/tests/staged-maintenance-recovery.mjs");
    let mut child = node_command(&script)
        .args(args)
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

fn recover_in_node(
    base: &Json,
    id: &str,
    receipt: &FinalizedReceipt,
    phase: Phase,
) -> anyhow::Result<Json> {
    let mut config = node_maintenance_config(base, id, &receipt.transaction_id);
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
            && report["height"].as_str() == Some(receipt.height.to_string().as_str())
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

/// One maintenance change for a JavaScript host to propose from a finalized call's state.
struct HostProposal<'a> {
    call: Json,
    action: Json,
    draft: &'a crate::assembly::NativeIntent,
    expected_state: &'a [u8],
    /// The previous change, already consumed on chain.
    spent: Option<Json>,
}

fn node_call(attempt_id: &str, transaction_id: &str) -> Json {
    json!({
        "attemptId": attempt_id,
        "transactionId": transaction_id,
        "recoveryContext": maintenance_context(attempt_id),
    })
}

fn maintenance_signing_bytes<S, P, B>(
    intent: &ledger::structure::Intent<S, P, B, Db>,
) -> anyhow::Result<Vec<u8>>
where
    S: ledger::structure::SignatureKind<Db>,
    P: ledger::structure::ProofKind<Db>,
    B: storage::Storable<Db>,
{
    match (intent.actions.len(), intent.actions.iter_deref().next()) {
        (1, Some(ledger::structure::ContractAction::Maintain(update))) => Ok(update.data_to_sign()),
        _ => anyhow::bail!("expected a single maintenance update"),
    }
}

/// Drive a proposal in another host. This process holds the owner key and signs only
/// when the host's bytes equal the update it derived independently.
fn exchange_proposal(
    mut command: process::Command,
    config: &Json,
    expected: &[u8],
    owner: &base_crypto::schnorr::SigningKey,
) -> anyhow::Result<(Json, String, process::ExitStatus)> {
    use std::io::{BufRead, BufReader, Write};
    let mut secret = Vec::new();
    serialize::Serializable::serialize(owner, &mut secret)?;
    let secret = hex::encode(secret);
    let config = serde_json::to_string(config)?;
    ensure!(!config.contains(&secret), "owner key in host config");
    let mut child = command
        .stdin(process::Stdio::piped())
        .stdout(process::Stdio::piped())
        .spawn()?;
    let mut input = child.stdin.take().context("host stdin")?;
    let mut output = BufReader::new(child.stdout.take().context("host stdout")?);
    let mut exchange = || -> anyhow::Result<(Json, String)> {
        writeln!(input, "{config}")?;
        let mut rng = StdRng::from_entropy();
        let foreign = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let mut altered = expected.to_vec();
        *altered.last_mut().context("signing bytes")? ^= 1;
        let mut accepted = String::new();
        // The host must refuse the first two signatures and ask again with the state intact.
        for (signer, message) in [(&foreign, expected), (owner, &altered), (owner, expected)] {
            let mut line = String::new();
            output.read_line(&mut line)?;
            let request: Json = serde_json::from_str(&line).context("host signing request")?;
            ensure!(
                request == json!({"signingBytesHex": hex::encode(expected)}),
                "host proposed a different maintenance update"
            );
            let mut signature = Vec::new();
            serialize::tagged_serialize(&signer.sign(&mut rng, message), &mut signature)?;
            accepted = hex::encode(signature);
            writeln!(input, "{accepted}")?;
        }
        let mut line = String::new();
        output.read_line(&mut line)?;
        ensure!(!line.contains(&secret), "owner key in host report");
        Ok((
            serde_json::from_str(&line).context("host proposal report")?,
            accepted,
        ))
    };
    let exchanged = exchange();
    // Closing stdin releases a host that still waits for a signature.
    drop(input);
    let status = child.wait()?;
    let (report, signature) = exchanged?;
    Ok((report, signature, status))
}

/// Node proposes, funds, approves, checkpoints and broadcasts one change.
/// Returns the lost attempt, public proposal evidence and the spent proposal.
async fn propose_maintenance_in_node(
    base: &Json,
    proposal: HostProposal<'_>,
    owner: &base_crypto::schnorr::SigningKey,
    journal_root: &Path,
    ttl: u64,
) -> anyhow::Result<(LostMaintenance, Json, Json)> {
    let expected = maintenance_signing_bytes(proposal.draft)?;
    let attempt_id =
        artifacts::digest(format!("staged-proposal:{}", artifacts::digest(&expected)).as_bytes());
    let context = json!(maintenance_context(&attempt_id));
    let checkpoint_path = journal_root.with_file_name(format!("checkpoint-{attempt_id}.json"));
    let mut config = base.clone();
    config["attemptId"] = json!(attempt_id);
    config["action"] = proposal.action.clone();
    config["setup"] = json!({"stages": [], "hostContext": context});
    config["call"] = proposal.call.clone();
    config["spent"] = json!(proposal.spent);
    config["checkpointPath"] = json!(checkpoint_path);
    let network = &mut config["localnetConfiguration"];
    network["parameterCache"] = json!(env::var("NOCTIUM_STAGED_UPGRADE_CACHE")?);
    network["parameterSource"] = json!("https://srs.midnight.network/");
    network["dustSrsSha256"] =
        json!("ef08eb3fcf62df8f72c515cffa027e681808b530cb016eea104115545ef6d5c8");
    let script = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../sdk/node/tests/staged-maintenance-proposal.mjs");
    let (report, signature, status) =
        exchange_proposal(node_command(&script), &config, &expected, owner)?;
    ensure!(
        status.code() == Some(LOST_MAINTENANCE_ACK),
        "Node proposal did not exit at the acknowledgement boundary ({status})"
    );

    let store = open_maintenance_journal(journal_root)?;
    let attempt = SubmissionAttempt::recover(&store, &attempt_id).await?;
    let bound = attempt.transaction();
    let sealed: crate::funding::SealedTransaction = native_decode(bound.bytes())?;
    let ledger::structure::Transaction::Standard(sealed) = sealed else {
        anyhow::bail!("unexpected Node transaction kind");
    };
    let intent = sealed
        .intents
        .get(&crate::funding::CONTRACT_SEGMENT)
        .context("Node maintenance intent")?;
    // The owner's signature leaves the TTL out, so check it separately.
    ensure!(
        attempt.phase()? == Phase::Submitted
            && bound.event() == ContractEvent::Maintain
            && maintenance_signing_bytes(&intent)? == expected
            && intent.ttl == base_crypto::time::Timestamp::from_secs(ttl)
            && bound.expected_state() == proposal.expected_state,
        "Node submitted a different maintenance transaction"
    );
    let checkpoint: Json = serde_json::from_slice(&std::fs::read(&checkpoint_path)?)?;
    ensure!(
        checkpoint
            == json!({
                "attemptId": attempt_id, "transactionId": bound.transaction_id(),
                "contractAddress": bound.contract_address(), "event": "Maintain", "context": context,
            })
            && report["attemptId"] == attempt_id
            && report["transactionId"] == bound.transaction_id()
            && report["proposal"]["signingBytesSha256"] == artifacts::digest(&expected),
        "Node checkpoint or report differs from the journal"
    );
    let spent = json!({
        "call": proposal.call, "action": proposal.action, "signatureHex": signature,
    });
    let lost = LostMaintenance {
        identity: attempt.record().identity().clone(),
        immutable_digest: attempt.record().immutable_digest()?,
        bound,
        attempt_id,
        submission_host: "node",
    };
    Ok((lost, report["proposal"].clone(), spent))
}
