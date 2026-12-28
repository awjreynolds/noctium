use crate::{
    client::{
        ChainAdapter, Error as ClientError, HostFailure, JournalStore, ObservedReceipt, Submission,
        SubmissionAttempt,
    },
    funding::{FeePolicy, UnsealedTransaction},
    host,
    lifecycle::Phase,
    native_client::{RecoveryScope, restore_test_runtime},
    proof::{CurrentStateContext, ProvedNativeIntent},
};
use std::{cell::Cell, path::Path, process, time::Instant};

const LOST_MAINTENANCE_ACK: i32 = 42;
const MAINTENANCE_ENTRYPOINT: &str = "__noctium_maintenance";
const MAINTENANCE_CHILD_JOURNAL: &str = "NOCTIUM_STAGED_MAINTENANCE_CHILD_JOURNAL";
const MAINTENANCE_CHILD_ATTEMPT: &str = "NOCTIUM_STAGED_MAINTENANCE_CHILD_ATTEMPT";
const MAINTENANCE_CHILD_DIGEST: &str = "NOCTIUM_STAGED_MAINTENANCE_CHILD_DIGEST";
const MAINTENANCE_CHILD_RUNTIME: &str = "NOCTIUM_STAGED_MAINTENANCE_CHILD_RUNTIME";

fn maintenance_context(attempt_id: &str) -> host::Context {
    let namespace = format!("maintenance-{attempt_id}");
    host::Context {
        protocol_version: host::PROTOCOL_VERSION,
        namespace: namespace.clone(),
        base_revision: "r0".into(),
        attempt_id: attempt_id.into(),
        capabilities: vec![host::Capability {
            id: "store".into(),
            namespace,
            key_prefix: "maintenance/".into(),
            operations: vec![host::CAS.into()],
        }],
        operations: vec![],
        providers: vec![],
        commit_capability: "store".into(),
        limits: host::Limits::default(),
    }
}

fn open_maintenance_journal(root: &Path) -> anyhow::Result<journal::DirectoryJournal> {
    journal::DirectoryJournal::new(root, Duration::from_secs(2))
        .map_err(|_| anyhow::anyhow!("could not open private maintenance journal"))
}

struct LoseMaintenanceAcknowledgement<'a>(&'a Node);

impl ChainAdapter for LoseMaintenanceAcknowledgement<'_> {
    async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
        self.0.snapshot().await
    }

    async fn submit(
        &self,
        transaction: &BoundTransaction,
    ) -> std::result::Result<Submission, HostFailure> {
        if self.0.submit(transaction).await? != Submission::Broadcast {
            return Err(HostFailure);
        }
        // The node accepted the exact bytes. Exit before the SDK receives the outcome.
        process::exit(LOST_MAINTENANCE_ACK);
    }

    async fn observe(
        &self,
        transaction: &BoundTransaction,
    ) -> std::result::Result<Observation, HostFailure> {
        self.0.observe(transaction).await
    }
}

#[test]
#[ignore = "child process for the funded staged maintenance restart test"]
fn submit_maintenance_before_acknowledgement() -> anyhow::Result<()> {
    block_on(async {
        let root = PathBuf::from(env::var_os(MAINTENANCE_CHILD_JOURNAL).context("child journal")?);
        let attempt_id = env::var(MAINTENANCE_CHILD_ATTEMPT)?;
        let immutable_digest = env::var(MAINTENANCE_CHILD_DIGEST)?;
        let expected_runtime: (String, String) =
            serde_json::from_str(&env::var(MAINTENANCE_CHILD_RUNTIME)?)?;
        let endpoint = env::var("NOCTIUM_STAGED_UPGRADE_NODE")?;
        ensure!(
            endpoint == "http://127.0.0.1:39944",
            "unexpected development node"
        );
        let store = open_maintenance_journal(&root)?;
        let mut attempt = SubmissionAttempt::recover(&store, &attempt_id).await?;
        let transaction = attempt.transaction();
        ensure!(
            attempt.phase()? == Phase::Prepared
                && attempt.record().immutable_digest()? == immutable_digest
                && transaction.event() == ContractEvent::Maintain
                && transaction.policy().genesis == DEVELOPMENT_GENESIS,
            "unexpected child submission subject"
        );
        let context = serde_json::to_vec(&maintenance_context(&attempt_id))?;
        let mut runtime = restore_test_runtime(&context, &attempt)?;
        let node = Node::connect(
            &endpoint,
            transaction.policy().clone(),
            Duration::from_secs(15),
            64 << 20,
            100_000,
        )?;
        ensure!(
            node.runtime_fingerprint() == expected_runtime,
            "unexpected child runtime fingerprint"
        );
        attempt
            .submit_once(&mut runtime, &LoseMaintenanceAcknowledgement(&node), &store)
            .await?;
        anyhow::bail!("child failed to broadcast maintenance")
    })
}

struct MaintenanceRecoveryObserver<'a> {
    node: &'a Node,
    submits: Cell<usize>,
}

impl ChainAdapter for MaintenanceRecoveryObserver<'_> {
    async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
        self.node.snapshot().await
    }

    async fn submit(&self, _: &BoundTransaction) -> std::result::Result<Submission, HostFailure> {
        self.submits.set(self.submits.get() + 1);
        Err(HostFailure)
    }

    async fn observe(
        &self,
        transaction: &BoundTransaction,
    ) -> std::result::Result<Observation, HostFailure> {
        self.node.observe(transaction).await
    }
}

fn same_maintenance_inclusion(first: &FinalizedReceipt, replay: &FinalizedReceipt) -> bool {
    replay.chain == first.chain
        && replay.height == first.height
        && replay.block_hash == first.block_hash
        && replay.extrinsic_hash == first.extrinsic_hash
        && replay.extrinsic_index == first.extrinsic_index
        && replay.transaction_id == first.transaction_id
        && replay.intent_id == first.intent_id
        && replay.contract_address == first.contract_address
        && replay.event == first.event
        && replay.contract_state == first.contract_state
        && replay.secondary_states == first.secondary_states
        && replay.finalized_height >= first.finalized_height
        && (replay.finalized_height != first.finalized_height
            || replay.finalized_hash == first.finalized_hash)
}

async fn prepare_staged_transaction<'a>(
    funded: &FundedLedgerTest,
    intent: impl Into<crate::client::TransactionSource<'a>>,
) -> anyhow::Result<BoundTransaction> {
    let policy = &funded.node.policy;
    let funding = DevelopmentFunding::new(
        &funded.node,
        &funded.dust,
        &funded.dust_parameters,
        FeePolicy {
            max_dust: policy.max_dust,
            margin_blocks: 3,
            max_spends: 8,
        },
        StdRng::from_entropy(),
    );
    let signer = ExplicitSeal::new(
        |_: &UnsealedTransaction, candidate: &NetworkPolicy| candidate == policy,
        StdRng::from_entropy(),
    );
    let bound = intent
        .into()
        .bind(policy.clone(), &funded.node, &funding, &signer)
        .await?;
    Ok(bound)
}

async fn deploy_with_journal(
    funded: &FundedLedgerTest,
    target: &WitnessContractTarget,
    operation: &str,
    root: &Path,
) -> anyhow::Result<(CurrentStateContext, FinalizedReceipt)> {
    target.check_keys(&crate::circuit_keys::local_parameters()?)?;
    let intent = crate::native_client::proofless_deployment(target.deployment_intent()?)?;
    let bound = prepare_staged_transaction(funded, &intent).await?;
    let id =
        artifacts::digest(format!("staged-deployment:{}", bound.contract_address()).as_bytes());
    let receipt = finalize_with_journal(funded, &bound, &id, operation, root).await?;
    let state = target
        .deployment_binding(operation)?
        .admit_committed_state(
            &receipt.contract_state,
            bound.expected_state(),
            &receipt.finalized_hash,
            true,
        )?;
    Ok((state, receipt))
}

/// Leave a committed attempt that a separate host can recover from the same journal.
async fn finalize_with_journal(
    funded: &FundedLedgerTest,
    bound: &BoundTransaction,
    id: &str,
    operation: &str,
    root: &Path,
) -> anyhow::Result<FinalizedReceipt> {
    let mut runtime = host::Runtime::new(
        maintenance_context(id),
        &BTreeMap::new(),
        bound.contract_address().into(),
        operation.into(),
    )?;
    runtime.execution_finished(true)?;
    let store = open_maintenance_journal(root)?;
    let mut attempt = SubmissionAttempt::new(bound.clone(), id, &mut runtime)?;
    ensure!(
        attempt
            .submit_once(&mut runtime, &funded.node, &store)
            .await?
            == Submission::Broadcast,
        "journaled transaction was not broadcast"
    );
    let deadline = Instant::now() + Duration::from_secs(90);
    let receipt = loop {
        match attempt
            .observe_once(&mut runtime, &funded.node, &store)
            .await?
        {
            Some(ObservedReceipt::Full(receipt)) => break receipt,
            Some(ObservedReceipt::Partial(_)) => anyhow::bail!("partial journaled transaction"),
            None => {
                ensure!(Instant::now() < deadline, "journaled receipt timeout");
                std::thread::sleep(Duration::from_millis(500));
            }
        }
    };
    ensure!(
        attempt
            .commit_private(&mut runtime, &store, 2)
            .await?
            .committed
            && attempt.phase()? == Phase::Committed,
        "journal commit"
    );
    Ok(receipt)
}

/// A broadcast maintenance attempt whose acknowledgement was lost.
struct LostMaintenance {
    bound: BoundTransaction,
    attempt_id: String,
    identity: crate::client::JournalIdentity,
    immutable_digest: String,
    submission_host: &'static str,
}

async fn submit_and_lose_acknowledgement(
    funded: &FundedLedgerTest,
    maintenance: &ProvedNativeIntent,
    address: &str,
    journal_root: &Path,
    node: Option<&Json>,
) -> anyhow::Result<LostMaintenance> {
    let bound = prepare_staged_transaction(funded, maintenance).await?;
    ensure!(
        bound.event() == ContractEvent::Maintain && bound.contract_address() == address,
        "prepared maintenance subject differs from target"
    );
    let attempt_id =
        artifacts::digest(format!("staged-maintenance:{}", bound.transaction_id()).as_bytes());
    let host_context = maintenance_context(&attempt_id);
    let (identity, immutable_digest) = {
        let store = open_maintenance_journal(journal_root)?;
        let mut runtime = host::Runtime::new(
            host_context,
            &BTreeMap::new(),
            address.into(),
            MAINTENANCE_ENTRYPOINT.into(),
        )?;
        runtime.execution_finished(true)?;
        let attempt = SubmissionAttempt::new(bound.clone(), &attempt_id, &mut runtime)?;
        let record = attempt.record();
        let acknowledgement = store
            .persist(record, None)
            .await
            .map_err(|_| anyhow::anyhow!("could not persist prepared maintenance"))?;
        ensure!(
            acknowledgement.identity == *record.identity()
                && acknowledgement.record_sha256 == artifacts::digest(&record.private_bytes()?)
                && acknowledgement.revision == 1,
            "prepared maintenance acknowledgement differs from journal"
        );
        (record.identity().clone(), record.immutable_digest()?)
    };

    let submission_host = if let Some(config) = node {
        // Validate the finalized snapshot against the runtime pinned by the funded test.
        funded.node.sync()?;
        submit_maintenance_in_node(config, &attempt_id, bound.transaction_id())?;
        "node"
    } else {
        let (_, module) = module_path!().split_once("::").context("test module")?;
        let child = process::Command::new(env::current_exe()?)
            .args([
                "--exact",
                &format!("{module}::submit_maintenance_before_acknowledgement"),
                "--ignored",
            ])
            .env(MAINTENANCE_CHILD_JOURNAL, journal_root)
            .env(MAINTENANCE_CHILD_ATTEMPT, &attempt_id)
            .env(MAINTENANCE_CHILD_DIGEST, &immutable_digest)
            .env(
                MAINTENANCE_CHILD_RUNTIME,
                serde_json::to_string(&funded.node.runtime_fingerprint())?,
            )
            .stdout(process::Stdio::null())
            .status()?;
        ensure!(
            child.code() == Some(LOST_MAINTENANCE_ACK),
            "maintenance child did not exit at the acknowledgement boundary ({child})"
        );
        "rust"
    };
    Ok(LostMaintenance {
        bound,
        attempt_id,
        identity,
        immutable_digest,
        submission_host,
    })
}

async fn finalize_maintenance_with_restart(
    funded: &FundedLedgerTest,
    lost: LostMaintenance,
    address: &str,
    journal_root: &Path,
    ttl: u64,
    rebuild: impl FnOnce() -> anyhow::Result<WitnessContractTarget>,
    node: Option<&Json>,
) -> anyhow::Result<(
    CurrentStateContext,
    FinalizedReceipt,
    Json,
    WitnessContractTarget,
)> {
    let LostMaintenance {
        bound,
        attempt_id,
        identity,
        immutable_digest,
        submission_host,
    } = lost;
    let host_context = maintenance_context(&attempt_id);
    let namespace = host_context.namespace.clone();
    let context = serde_json::to_vec(&host_context)?;
    let store = open_maintenance_journal(journal_root)?;
    let deployment_id = artifacts::digest(format!("staged-deployment:{address}").as_bytes());
    let deployment = SubmissionAttempt::recover(&store, &deployment_id).await?;
    ensure!(
        deployment.phase()? == Phase::Committed
            && deployment.transaction().event() == ContractEvent::Deploy
            && deployment.transaction().contract_address() == address,
        "deployment journal is not committed for this target"
    );
    let fresh = rebuild()?;
    ensure!(
        fresh.contract_address() != address,
        "reused original target"
    );
    let target = fresh
        .restore_deployment_from_journal(&store, &deployment_id, ttl, &mut StdRng::from_entropy())
        .await?;
    ensure!(
        target.contract_address() == address,
        "restored wrong deployment"
    );
    let mut restored = SubmissionAttempt::recover(&store, &attempt_id).await?;
    let phase_after_loss = restored.phase()?;
    let recovered_transaction = restored.transaction();
    ensure!(
        phase_after_loss == Phase::Submitted
            && restored.record().identity() == &identity
            && restored.record().immutable_digest()? == immutable_digest
            && recovered_transaction.bytes() == bound.bytes(),
        "reloaded maintenance differs from the submitted attempt"
    );
    RecoveryScope::maintenance(bound.transaction_id())?
        .validate_transaction(&recovered_transaction)?;
    let wrong_id = artifacts::digest(b"different staged maintenance transaction");
    ensure!(
        RecoveryScope::maintenance(&wrong_id)?.validate_transaction(&recovered_transaction)
            == Err(ClientError::Identity)
            && RecoveryScope::call(bound.transaction_id())?
                .validate_transaction(&recovered_transaction)
                == Err(ClientError::Identity),
        "maintenance recovery accepted a different transaction or event"
    );
    target.recovery_binding(&restored)?;
    let mut runtime = restore_test_runtime(&context, &restored)?;
    let observer = MaintenanceRecoveryObserver {
        node: &funded.node,
        submits: Cell::new(0),
    };
    let deadline = Instant::now() + Duration::from_secs(90);
    // For the replacement, let Node see the submitted journal directly. A
    // read-only observer waits for the inclusion without advancing the journal.
    let state: ContractState<Db> = native_decode(bound.expected_state())?;
    let submitted = node.is_some() && !state.maintenance_authority.committee.is_empty();
    let receipt = loop {
        let observed = if submitted {
            funded
                .node
                .finalized_receipt(&bound)?
                .map(ObservedReceipt::Full)
        } else {
            restored
                .observe_once(&mut runtime, &observer, &store)
                .await?
        };
        match observed {
            Some(ObservedReceipt::Full(receipt)) => break receipt,
            Some(ObservedReceipt::Partial(_)) => anyhow::bail!("partial maintenance receipt"),
            None => {
                ensure!(Instant::now() < deadline, "maintenance receipt timeout");
                std::thread::sleep(Duration::from_millis(500));
            }
        }
    };
    let resume_phase = restored.phase()?;
    ensure!(
        resume_phase
            == if submitted {
                Phase::Submitted
            } else {
                Phase::AwaitingCas
            },
        "maintenance recovery phase"
    );
    // Lose the process-local observation before CAS. The public client must observe again.
    drop((restored, runtime, store));
    let node_commit = node
        .map(|config| recover_in_node(config, &attempt_id, &receipt, resume_phase))
        .transpose()?;
    let store = open_maintenance_journal(journal_root)?;
    let committed_state = if node_commit.is_none() {
        Some(
            resume_accepted_maintenance(
                &target,
                &store,
                &attempt_id,
                &context,
                &bound,
                &observer,
                &receipt,
            )
            .await?,
        )
    } else {
        None
    };
    let accepted = SubmissionAttempt::recover(&store, &attempt_id).await?;
    let cas = accepted
        .record()
        .cas_receipt()
        .context("committed maintenance CAS")?;
    ensure!(
        cas.committed && cas.identity == identity && cas.revision == "r1",
        "maintenance CAS acknowledgement differs from journal"
    );
    let committed_record = store
        .load(&attempt_id)
        .await
        .map_err(|_| anyhow::anyhow!("could not load committed maintenance"))?;
    drop(store);

    let store = open_maintenance_journal(journal_root)?;
    let mut terminal = SubmissionAttempt::recover(&store, &attempt_id).await?;
    let terminal_phase = terminal.phase()?;
    ensure!(
        terminal_phase == Phase::Committed
            && terminal.record().identity() == &identity
            && terminal.record().immutable_digest()? == immutable_digest
            && terminal.transaction().bytes() == bound.bytes(),
        "terminal maintenance differs from the committed attempt"
    );
    let mut terminal_runtime = restore_test_runtime(&context, &terminal)?;
    ensure!(
        matches!(
            terminal
                .commit_private(&mut terminal_runtime, &store, 2)
                .await,
            Err(ClientError::Receipt)
        ),
        "terminal maintenance committed before reobservation"
    );
    let Some(ObservedReceipt::Full(replay)) = terminal
        .observe_once(&mut terminal_runtime, &observer, &store)
        .await?
    else {
        anyhow::bail!("terminal maintenance receipt missing");
    };
    ensure!(
        same_maintenance_inclusion(&receipt, &replay),
        "terminal receipt differs"
    );
    let terminal_cas = terminal
        .commit_private(&mut terminal_runtime, &store, 2)
        .await?;
    ensure!(
        terminal_cas.committed
            && terminal_cas.identity == cas.identity
            && terminal_cas.revision == cas.revision,
        "terminal maintenance CAS differs"
    );
    ensure!(
        terminal
            .submit_once(&mut terminal_runtime, &observer, &store)
            .await
            == Err(ClientError::State)
            && observer.submits.get() == 0,
        "maintenance recovery attempted a duplicate submission"
    );
    let replayed_record = store
        .load(&attempt_id)
        .await
        .map_err(|_| anyhow::anyhow!("could not load replayed maintenance"))?;
    let private_revision = store
        .revision(&namespace)
        .map_err(|_| anyhow::anyhow!("maintenance journal revision unavailable"))?;
    ensure!(
        replayed_record.revision == committed_record.revision
            && replayed_record.private_bytes == committed_record.private_bytes
            && private_revision == cas.revision,
        "terminal replay changed durable maintenance state"
    );

    let committed_state = match committed_state {
        Some(state) => state,
        None => target.recovery_binding(&terminal)?.admit_committed_state(
            &replay.contract_state,
            bound.expected_state(),
            &replay.finalized_hash,
            false,
        )?,
    };
    let mut evidence = json!({
        "transactionId": receipt.transaction_id,
        "deploymentTransactionId": deployment.transaction().transaction_id(),
        "submissions": 1 + observer.submits.get(),
        "phaseAfterLostAcknowledgement": format!("{phase_after_loss:?}"),
        "terminalPhase": format!("{terminal_phase:?}"),
        "terminalReplayMatched": true,
        "publicClientResumePhase": format!("{resume_phase:?}"),
        "childExitCode": LOST_MAINTENANCE_ACK,
        "submissionHost": submission_host,
        "recoverySubmissions": observer.submits.get(),
    });
    if let Some(commit) = node_commit {
        evidence["nodeCommit"] = commit;
    }
    Ok((committed_state, receipt, evidence, target))
}

async fn resume_accepted_maintenance(
    target: &WitnessContractTarget,
    store: &journal::DirectoryJournal,
    attempt_id: &str,
    context: &[u8],
    bound: &BoundTransaction,
    observer: &MaintenanceRecoveryObserver<'_>,
    first: &FinalizedReceipt,
) -> anyhow::Result<CurrentStateContext> {
    use crate::witness_execution::{
        Error, WitnessClientCommand as Command, WitnessClientReply as Reply,
    };
    let descriptor = serde_json::to_vec(&maintenance_descriptor(bound.policy()))?;
    let wrong = artifacts::digest(b"unrelated maintenance transaction");
    ensure!(
        matches!(
            target
                .recover_maintenance_client(store, attempt_id, &wrong, &descriptor, context)
                .await,
            Err(Error::Client(ClientError::Identity))
        ),
        "crossed maintenance recovery"
    );
    let mut client = target
        .recover_maintenance_client(
            store,
            attempt_id,
            bound.transaction_id(),
            &descriptor,
            context,
        )
        .await?;
    let mut revision = None;
    let mut observed = None;
    let mut rejected_early_commit = false;
    let mut committed = false;
    for _ in 0..24 {
        let status = client.poll()?;
        if let Some(request) = client.request()? {
            let payload = || {
                request
                    .private_payload()
                    .context("missing private journal payload")
            };
            let reply = match request.metadata["operation"].as_str() {
                Some("journal.load.v1") => {
                    ensure!(
                        revision.is_none() && payload()? == attempt_id.as_bytes(),
                        "wrong maintenance reload"
                    );
                    let record = store
                        .load(attempt_id)
                        .await
                        .map_err(|_| anyhow::anyhow!("load failed"))?;
                    revision = Some(record.revision);
                    Reply::Loaded(record)
                }
                Some("chain.observe.v1") => {
                    let tx = request
                        .transaction()
                        .context("missing maintenance transaction")?;
                    ensure!(
                        tx.bytes() == bound.bytes(),
                        "observation changed transaction"
                    );
                    let result = observer
                        .observe(tx)
                        .await
                        .map_err(|_| anyhow::anyhow!("observe failed"))?;
                    let Observation::Finalized(receipt) = &result else {
                        anyhow::bail!("public client did not reobserve finality");
                    };
                    ensure!(
                        same_maintenance_inclusion(first, receipt),
                        "changed maintenance inclusion"
                    );
                    observed = Some(receipt.clone());
                    Reply::Observed(result)
                }
                Some("journal.persist.v1") => {
                    let record = serde_json::from_slice(payload()?)?;
                    let ack = store
                        .persist(&record, revision)
                        .await
                        .map_err(|_| anyhow::anyhow!("persist failed"))?;
                    revision = Some(ack.revision);
                    Reply::Persisted(ack)
                }
                Some("private_state.compare_exchange.v1") => {
                    ensure!(
                        observed.is_some() && !committed,
                        "unobserved or repeated maintenance commit"
                    );
                    let record = serde_json::from_slice(payload()?)?;
                    let cas = store
                        .compare_exchange(&record)
                        .await
                        .map_err(|_| anyhow::anyhow!("CAS failed"))?;
                    committed = true;
                    Reply::Cas(cas)
                }
                _ => anyhow::bail!("unexpected service during maintenance recovery"),
            };
            client.complete(request.id, reply)?;
            continue;
        }
        if let Some(receipt) = &observed {
            let reported = &status["receipt"];
            ensure!(
                reported["blockHash"] == receipt.block_hash
                    && reported["height"].as_str() == Some(receipt.height.to_string().as_str())
                    && reported["extrinsicHash"] == receipt.extrinsic_hash
                    && reported["extrinsicIndex"] == receipt.extrinsic_index
                    && reported["transactionId"] == receipt.transaction_id
                    && reported["intentId"] == receipt.intent_id
                    && reported["contractAddress"] == receipt.contract_address
                    && reported["event"] == "Maintain"
                    && reported["contractStateBytes"] == receipt.contract_state.len()
                    && reported["contractStateSha256"]
                        == artifacts::digest(&receipt.contract_state)
                    && reported["finalizedHash"] == receipt.finalized_hash
                    && reported["finalizedHeight"].as_str()
                        == Some(receipt.finalized_height.to_string().as_str())
                    && client.receipt_state()? == receipt.contract_state,
                "public maintenance receipt differs from observation"
            );
        }
        ensure!(
            status["status"] != "step_error"
                && status["event"] == "Maintain"
                && status["transactionId"] == bound.transaction_id(),
            "maintenance recovery identity"
        );
        if status["phase"] == "Committed" {
            ensure!(
                observed.is_some()
                    && committed
                    && status["privateAcknowledged"] == true
                    && status["privateCommitted"] == true
                    && status["privateRevision"] == "r1"
                    && client.receipt_state()? == bound.expected_state(),
                "incomplete maintenance commit"
            );
            let successor = client.current_state_context()?;
            crate::refusal::refused_in(
                "a second state context",
                client.current_state_context(),
                &ClientError::State.to_string(),
            );
            return Ok(successor);
        }
        ensure!(
            status["phase"] == "AwaitingCas",
            "premature maintenance state"
        );
        let missing = if status["receipt"].is_null() {
            ClientError::Receipt
        } else {
            ClientError::State
        };
        crate::refusal::refused_in(
            "a state context before the commit",
            client.current_state_context(),
            &missing.to_string(),
        );
        if !rejected_early_commit {
            ensure!(
                status["receipt"].is_null() && observed.is_none(),
                "stale recovered receipt"
            );
            client.command(Command::Commit)?;
            let rejected = client.poll()?;
            ensure!(
                client.request()?.is_none()
                    && rejected["status"] == "step_error"
                    && rejected["error"] == ClientError::Receipt.to_string(),
                "early maintenance commit did not fail locally"
            );
            rejected_early_commit = true;
        }
        if status["receipt"].is_null() {
            client.command(Command::Observe)?;
        } else {
            client.command(Command::Commit)?;
        }
    }
    anyhow::bail!("maintenance recovery request limit")
}

fn maintenance_descriptor(policy: &NetworkPolicy) -> Json {
    json!({
        "abiVersion": 1,
        "policy": {
            "networkId": policy.network_id, "genesis": policy.genesis, "specVersion": policy.spec_version,
            "transactionVersion": policy.transaction_version, "profile": policy.profile,
            "maxDust": policy.max_dust.to_string()
        },
        "capabilities": {"chain": "chain", "funding": "wallet", "signing": "signer", "journal": "store"}
    })
}
