// The browser host receives public pins and synthetic journal records over stdin.
// It has no owner signing key. Its provider funds with the public development seed.
#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct BrowserPaths {
    site: PathBuf,
    provider: PathBuf,
    parameters: PathBuf,
    chrome: PathBuf,
}

struct BrowserHost {
    paths: BrowserPaths,
    journal: PathBuf,
    config: Json,
    ttl: u64,
}

impl BrowserHost {
    fn new(
        paths: &str,
        journal: &Path,
        ttl: u64,
        bootstrap: base_crypto::schnorr::VerifyingKey,
        deployment: &FinalizedReceipt,
        policy: &NetworkPolicy,
    ) -> anyhow::Result<Self> {
        let node = node_recovery_config(journal, ttl, bootstrap, deployment, policy)?;
        let checkpoint = &node["checkpoint"];
        let (target, staged) = (&checkpoint["target"], &checkpoint["stagedVerifier"]);
        let pin = |bundle: &Json| json!({"trustedManifestSha256": bundle["trustedManifestSha256"]});
        let operations: Vec<_> = target["operations"]
            .as_array()
            .context("operations")?
            .iter()
            .map(pin)
            .collect();
        let config = json!({
            "target": {
                "abiVersion": 1, "profile": target["profile"], "ttl": ttl, "operations": operations,
                "stagedVerifier": {
                    "prior": pin(&staged["prior"]), "bootstrapKeyHex": staged["bootstrapKeyHex"]
                }
            },
            // The prior verifier's bundle follows the operations.
            "bundles": ["replacement", "sibling", "prior"],
            "stateConfiguration": node["stateConfiguration"], "client": checkpoint["client"],
            "deployment": {
                "attemptId": node["deploymentAttemptId"],
                "transactionId": deployment.transaction_id,
                "contractAddress": deployment.contract_address,
            },
        });
        Ok(Self {
            paths: serde_json::from_str(paths)?,
            journal: journal.into(),
            config,
            ttl,
        })
    }

    fn command(&self) -> process::Command {
        let script =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../sdk/web/tests/run-maintenance.py");
        let mut command = process::Command::new("python3");
        command
            .args(["-B".as_ref(), script.as_os_str()])
            .args(["--site".as_ref(), self.paths.site.as_os_str()])
            .args(["--provider".as_ref(), self.paths.provider.as_os_str()])
            .args(["--parameters".as_ref(), self.paths.parameters.as_os_str()])
            .args(["--chrome".as_ref(), self.paths.chrome.as_os_str()])
            .args(["--endpoint", "http://127.0.0.1:39944"])
            .env_clear();
        for name in ["PATH", "HOME", "TMPDIR"] {
            if let Some(value) = env::var_os(name) {
                command.env(name, value);
            }
        }
        command
    }

    /// Copy the finalized attempts that the browser reloads into its own journal.
    async fn records(&self, proposal: &HostProposal<'_>) -> anyhow::Result<Vec<Json>> {
        let store = open_maintenance_journal(&self.journal)?;
        let mut ids = vec![
            &self.config["deployment"]["attemptId"],
            &proposal.call["attemptId"],
        ];
        ids.extend(
            proposal
                .spent
                .iter()
                .map(|spent| &spent["call"]["attemptId"]),
        );
        let mut records = Vec::new();
        for id in ids {
            let id = id.as_str().context("attempt ID")?;
            let stored = store
                .load(id)
                .await
                .map_err(|_| anyhow::anyhow!("could not load a finalized attempt"))?;
            let attempt = SubmissionAttempt::recover(&store, id).await?;
            records.push(json!({
                "attemptId": id, "revision": stored.revision.to_string(),
                "immutableDigest": attempt.record().immutable_digest()?,
                "recordHex": hex::encode(&*stored.private_bytes),
            }));
        }
        Ok(records)
    }
}

/// The attempt record exported from the browser's journal, for reading only.
#[derive(serde::Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct BrowserRecord {
    revision: String,
    record_hex: String,
}

impl JournalStore for BrowserRecord {
    async fn load(&self, _: &str) -> std::result::Result<crate::client::StoredRecord, HostFailure> {
        Ok(crate::client::StoredRecord {
            private_bytes: hex::decode(&self.record_hex)
                .map_err(|_| HostFailure)?
                .into(),
            revision: self.revision.parse().map_err(|_| HostFailure)?,
        })
    }

    async fn persist(
        &self,
        _: &crate::client::RecoveryRecord,
        _: Option<u64>,
    ) -> std::result::Result<crate::client::StoreAcknowledgement, HostFailure> {
        Err(HostFailure)
    }

    async fn compare_exchange(
        &self,
        _: &crate::client::RecoveryRecord,
    ) -> std::result::Result<crate::client::CasReceipt, HostFailure> {
        Err(HostFailure)
    }
}

/// Compare one browser observation with the inclusion this process read from the chain.
fn browser_observation(
    observed: &Json,
    attempt_id: &str,
    receipt: &FinalizedReceipt,
    phase: Phase,
) -> anyhow::Result<Json> {
    ensure!(
        observed["attemptId"] == attempt_id
            && observed["resumePhase"] == format!("{phase:?}")
            && observed["casRequests"] == usize::from(phase != Phase::Committed)
            && observed["intentId"] == receipt.intent_id
            && observed["event"] == "Maintain"
            && observed["transactionId"] == receipt.transaction_id
            && observed["contractAddress"] == receipt.contract_address
            && observed["height"].as_str() == Some(receipt.height.to_string().as_str())
            && observed["blockHash"] == receipt.block_hash
            && observed["extrinsicIndex"] == receipt.extrinsic_index
            && observed["extrinsicHash"] == receipt.extrinsic_hash
            && observed["contractStateBytes"] == receipt.contract_state.len()
            && observed["contractStateSha256"] == artifacts::digest(&receipt.contract_state),
        "browser maintenance inclusion differs from Rust"
    );
    let mut observed = observed.clone();
    let fields = observed.as_object_mut().context("browser receipt")?;
    fields.remove("attemptId");
    fields.remove("intentId");
    Ok(observed)
}

/// One browser worker proposes, funds, approves, checkpoints and broadcasts the change.
/// Its page ends that worker before the acknowledgement, and two fresh workers recover.
/// Returns the finalized receipt, public evidence and the spent proposal.
async fn maintain_in_browser(
    host: &BrowserHost,
    funded: &FundedLedgerTest,
    proposal: HostProposal<'_>,
    owner: &base_crypto::schnorr::SigningKey,
) -> anyhow::Result<(FinalizedReceipt, Json, Json)> {
    let expected = maintenance_signing_bytes(proposal.draft)?;
    let attempt_id =
        artifacts::digest(format!("browser-proposal:{}", artifacts::digest(&expected)).as_bytes());
    let context = json!(maintenance_context(&attempt_id));
    let mut config = host.config.clone();
    config["records"] = json!(host.records(&proposal).await?);
    config["attemptId"] = json!(attempt_id);
    config["action"] = proposal.action.clone();
    config["setup"] = json!({"stages": [], "hostContext": context});
    config["call"] = proposal.call.clone();
    config["spent"] = json!(proposal.spent);
    let (report, signature, status) = exchange_proposal(host.command(), &config, &expected, owner)?;
    ensure!(status.success(), "browser maintenance failed ({status})");

    let exported: BrowserRecord = serde_json::from_value(report["record"].clone())?;
    let attempt = SubmissionAttempt::recover(&exported, &attempt_id).await?;
    let bound = attempt.transaction();
    let sealed: crate::funding::SealedTransaction = native_decode(bound.bytes())?;
    let ledger::structure::Transaction::Standard(sealed) = sealed else {
        anyhow::bail!("unexpected browser transaction kind");
    };
    let intent = sealed
        .intents
        .get(&crate::funding::CONTRACT_SEGMENT)
        .context("browser maintenance intent")?;
    let cas = attempt.record().cas_receipt().context("browser CAS")?;
    // The owner's signature leaves the TTL out, so check it separately.
    ensure!(
        attempt.phase()? == Phase::Committed
            && cas.committed
            && cas.revision == "r1"
            && cas.identity == *attempt.record().identity()
            && bound.event() == ContractEvent::Maintain
            && bound.contract_address() == host.config["deployment"]["contractAddress"]
            && maintenance_signing_bytes(&intent)? == expected
            && intent.ttl == base_crypto::time::Timestamp::from_secs(host.ttl)
            && bound.expected_state() == proposal.expected_state,
        "browser finalized a different maintenance transaction"
    );
    ensure!(
        report["checkpoint"]
            == json!({
                "attemptId": attempt_id, "transactionId": bound.transaction_id(),
                "contractAddress": bound.contract_address(), "event": "Maintain", "context": context,
            })
            && report["proposal"]["signingBytesSha256"] == artifacts::digest(&expected),
        "browser checkpoint or proposal differs from its journal"
    );
    let receipt = funded
        .node
        .finalized_receipt(&bound)?
        .context("browser reported finality before the chain did")?;
    let observe =
        |name: &str, phase| browser_observation(&report[name], &attempt_id, &receipt, phase);
    let evidence = json!({
        "transactionId": bound.transaction_id(),
        "deploymentTransactionId": host.config["deployment"]["transactionId"],
        "submissionHost": "browser",
        "submissions": report["submissions"],
        "chrome": report["chrome"],
        "proposal": report["proposal"],
        "accepted": observe("accepted", Phase::Submitted)?,
        "terminal": observe("terminal", Phase::Committed)?,
    });
    let spent = json!({
        "call": proposal.call, "action": proposal.action, "signatureHex": signature,
    });
    Ok((receipt, evidence, spent))
}
