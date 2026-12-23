// A disposable development deployment whose stored cells move to a new layout.
use crate::{
    client::Snapshot,
    proof::{
        AttemptOutcome, ContractOperationTarget, Error as ProofError, LayoutMigration, LayoutStage,
        PreparedProof, ProvedIntent, TrustedParameters,
    },
};
use base_crypto::schnorr::{SigningKey, VerifyingKey};

const LAYOUT_CHILD_INPUT: &str = "NOCTIUM_LAYOUT_MIGRATION_CHILD_INPUT";
const LAYOUT_CHILD_REPORT: &str = "NOCTIUM_LAYOUT_MIGRATION_CHILD_REPORT";

/// Everything the second process receives. It holds the owner's public key only.
#[derive(serde::Serialize, serde::Deserialize)]
struct InterruptedMigration {
    journal: PathBuf,
    deployment_attempt: String,
    upgrade_attempt: String,
    owner: String,
    ttl: u64,
}

struct LayoutHost {
    funded: FundedLedgerTest,
    k7: TrustedParameters,
    k9: TrustedParameters,
    journal: PathBuf,
    ttl: u64,
}

fn layout_versions(owner: VerifyingKey, ttl: u64) -> anyhow::Result<LayoutMigration> {
    let root = PathBuf::from(env::var_os("NOCTIUM_LAYOUT_MIGRATION_BUNDLES").context("bundles")?);
    let pins: BTreeMap<String, String> =
        serde_json::from_str(&env::var("NOCTIUM_LAYOUT_MIGRATION_PINS")?)?;
    let load = |names: &[&str]| -> anyhow::Result<ContractBundleSet> {
        let mut bundles = Vec::new();
        for name in names {
            bundles.push(artifacts::verify(&root.join(name), Some(&pins[*name]))?);
        }
        Ok(ContractBundleSet::new(bundles)?)
    };
    Ok(LayoutMigration::new(
        load(&["prior-store", "prior-total"])?,
        load(&["migration-migrate"])?,
        load(&["next-increase", "next-total"])?,
        br#"{"state":{"low":"0","high":"0"}}"#,
        owner,
        ttl,
        &mut StdRng::from_entropy(),
    )?)
}

fn layout_inputs(values: &[(&str, &str)]) -> BTreeMap<String, Json> {
    values
        .iter()
        .map(|(name, value)| ((*name).to_owned(), json!(value)))
        .collect()
}

/// Name the ledger's own reason for refusing a real proof against its finalized state.
fn ledger_refusal(snapshot: &Snapshot, proved: &ProvedIntent) -> anyhow::Result<&'static str> {
    use ledger::{
        error::{MalformedTransaction, TransactionInvalid},
        semantics::{TransactionContext, TransactionResult},
        verify::WellFormedStrictness,
    };
    let mut strictness = WellFormedStrictness::default();
    strictness.enforce_balancing = false;
    let transaction = crate::funding::one_intent(
        &snapshot.chain.network_id,
        crate::funding::CONTRACT_SEGMENT,
        proved.native().clone(),
    );
    let verified =
        match transaction.well_formed(&snapshot.state, strictness, snapshot.block.tblock) {
            Ok(verified) => verified,
            Err(MalformedTransaction::InvalidProof(_)) => return Ok("InvalidProof"),
            Err(MalformedTransaction::VerifierKeyNotPresent { .. }) => {
                return Ok("VerifierKeyNotPresent");
            }
            Err(error) => anyhow::bail!("unexpected admission failure: {error:?}"),
        };
    let context = TransactionContext {
        ref_state: snapshot.state.clone(),
        block_context: snapshot.block.clone(),
        whitelist: None,
    };
    match snapshot.state.apply(&verified, &context).1 {
        TransactionResult::Failure(TransactionInvalid::Transcript(_)) => Ok("Transcript"),
        other => anyhow::bail!("unexpected ledger result: {other:?}"),
    }
}

impl LayoutHost {
    async fn connect(journal: PathBuf, ttl: Option<u64>) -> anyhow::Result<Self> {
        let endpoint = env::var("NOCTIUM_STAGED_UPGRADE_NODE")?;
        ensure!(endpoint == "http://127.0.0.1:39944", "unexpected development node");
        let cache = ProofCache::new(
            env::var("NOCTIUM_STAGED_UPGRADE_CACHE")?.into(),
            "https://srs.midnight.network/".parse()?,
        )?;
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let ttl = match ttl {
            Some(ttl) => ttl,
            None => funded.node.sync()?.block.tblock.to_secs() + 1800,
        };
        Ok(Self {
            k7: cache.parameters(7).await?,
            k9: cache.parameters(9).await?,
            funded,
            journal,
            ttl,
        })
    }

    fn target(
        &self,
        version: &WitnessContractTarget,
        name: &str,
    ) -> anyhow::Result<ContractOperationTarget> {
        // Only the wide arithmetic of the migration and version 1's total needs K9.
        Ok(version
            .operation(name, &self.k7, self.ttl)
            .or_else(|_| version.operation(name, &self.k9, self.ttl))?)
    }

    fn parameters(&self, target: &ContractOperationTarget) -> &TrustedParameters {
        if target.k() == 9 { &self.k9 } else { &self.k7 }
    }

    fn refused(
        &self,
        migration: &LayoutMigration,
        target: &ContractOperationTarget,
        current: &mut Option<CurrentStateContext>,
    ) -> anyhow::Result<()> {
        let result = migration.prepare_call(
            target,
            current,
            self.parameters(target),
            BTreeMap::new(),
            &mut StdRng::from_entropy(),
        );
        ensure!(
            matches!(result, Err(ProofError::LayoutMismatch)) && current.is_some(),
            "{} was not refused for its layout",
            target.operation()
        );
        Ok(())
    }

    async fn prove(
        &self,
        target: &ContractOperationTarget,
        prepared: &PreparedProof,
    ) -> anyhow::Result<ProvedIntent> {
        let prover = LocalProver::new(StdRng::from_entropy());
        let parameters = self.parameters(target);
        Ok(prepared.prove(&prover, parameters, 1_048_576, pending()).await?)
    }

    /// Prepare through the layout check and prove, without submitting.
    async fn proved(
        &self,
        migration: &LayoutMigration,
        target: &ContractOperationTarget,
        current: &mut Option<CurrentStateContext>,
        inputs: &[(&str, &str)],
    ) -> anyhow::Result<(ProvedIntent, Json)> {
        let mut prepared = migration.prepare_call(
            target,
            current,
            self.parameters(target),
            layout_inputs(inputs),
            &mut StdRng::from_entropy(),
        )?;
        let result = prepared.take_call_result().context("missing call result")?.encode()?;
        Ok((self.prove(target, &prepared).await?, serde_json::from_slice(&result)?))
    }

    /// Submit once through the private journal, then admit the state from that journal.
    async fn settle(
        &self,
        migration: &LayoutMigration,
        operation: &str,
        intent: &ProvedNativeIntent,
    ) -> anyhow::Result<(CurrentStateContext, FinalizedReceipt)> {
        let bound = prepare_staged_transaction(&self.funded, intent).await?;
        let id = artifacts::digest(format!("layout:{}", bound.transaction_id()).as_bytes());
        finalize_with_journal(&self.funded, &bound, &id, operation, &self.journal).await?;
        let (current, receipt, phase) = self.readmit(migration, &id).await?;
        ensure!(phase == Phase::Committed, "uncommitted settlement");
        Ok((current, receipt))
    }

    async fn call(
        &self,
        migration: &LayoutMigration,
        version: &WitnessContractTarget,
        (name, inputs): (&str, &[(&str, &str)]),
        current: CurrentStateContext,
    ) -> anyhow::Result<(CurrentStateContext, FinalizedReceipt, Json)> {
        let target = self.target(version, name)?;
        let (proved, result) =
            self.proved(migration, &target, &mut Some(current), inputs).await?;
        let (next, receipt) = self.settle(migration, name, proved.native()).await?;
        Ok((next, receipt, result))
    }

    /// Read the finalized contract itself after one settled attempt.
    async fn observe(
        &self,
        migration: &LayoutMigration,
        latest: &str,
    ) -> anyhow::Result<(CurrentStateContext, AttemptOutcome)> {
        let store = open_maintenance_journal(&self.journal)?;
        let latest = SubmissionAttempt::recover(&store, latest).await?;
        Ok(migration.observe(&self.funded.node, &latest).await?)
    }

    /// Reload one attempt, observe its finalized inclusion again and never resubmit it.
    async fn readmit(
        &self,
        migration: &LayoutMigration,
        id: &str,
    ) -> anyhow::Result<(CurrentStateContext, FinalizedReceipt, Phase)> {
        let store = open_maintenance_journal(&self.journal)?;
        let mut attempt = SubmissionAttempt::recover(&store, id).await?;
        let phase = attempt.phase()?;
        let context = serde_json::to_vec(&maintenance_context(id))?;
        let mut runtime = restore_test_runtime(&context, &attempt)?;
        let observer = MaintenanceRecoveryObserver {
            node: &self.funded.node,
            submits: Cell::new(0),
        };
        let deadline = Instant::now() + Duration::from_secs(90);
        let receipt = loop {
            match attempt.observe_once(&mut runtime, &observer, &store).await? {
                Some(ObservedReceipt::Full(receipt)) => break receipt,
                Some(ObservedReceipt::Partial(_)) => anyhow::bail!("partial layout transaction"),
                None => {
                    ensure!(Instant::now() < deadline, "layout receipt timeout");
                    std::thread::sleep(Duration::from_millis(500));
                }
            }
        };
        if phase != Phase::Committed {
            ensure!(migration.admit(&attempt, &receipt).is_err(), "admitted before the commit");
        }
        ensure!(
            attempt.commit_private(&mut runtime, &store, 2).await?.committed
                && observer.submits.get() == 0,
            "layout recovery"
        );
        Ok((migration.admit(&attempt, &receipt)?, receipt, phase))
    }

}

/// Require one stage and the exact cells that its version declares.
fn at(
    migration: &LayoutMigration,
    current: &CurrentStateContext,
    stage: LayoutStage,
    [first, second]: [&str; 2],
) -> anyhow::Result<()> {
    let names = match stage {
        LayoutStage::Prior | LayoutStage::Upgraded => ["low", "high"],
        LayoutStage::Migrated | LayoutStage::Retired => ["sum", "layout"],
    };
    let cells = layout_inputs(&[(names[0], first), (names[1], second)]);
    ensure!(
        migration.stage(current)? == stage && migration.cells(current)? == cells,
        "unexpected {stage:?} contract"
    );
    Ok(())
}

fn owner_signed(
    migration: &LayoutMigration,
    proposal: &crate::proof::MaintenanceProposal,
    owner: &SigningKey,
) -> anyhow::Result<ProvedNativeIntent> {
    let mut rng = StdRng::from_entropy();
    let mut signature = Vec::new();
    serialize::tagged_serialize(&owner.sign(&mut rng, &proposal.signing_bytes()), &mut signature)?;
    Ok(migration.authorize(proposal, &signature, &mut rng)?)
}

/// The second process. It finds the finalized upgrade and performs the missing migration.
#[test]
#[ignore = "child process for the funded layout migration test"]
fn finish_interrupted_layout_migration() -> anyhow::Result<()> {
    block_on(async {
        let input: InterruptedMigration =
            serde_json::from_slice(&std::fs::read(env::var(LAYOUT_CHILD_INPUT)?)?)?;
        let host = LayoutHost::connect(input.journal, Some(input.ttl)).await?;
        let owner: VerifyingKey = native_decode(&hex::decode(&input.owner)?)?;
        let store = open_maintenance_journal(&host.journal)?;
        let deployment = SubmissionAttempt::recover(&store, &input.deployment_attempt).await?;
        let migration = layout_versions(owner, host.ttl)?.restore_deployment(
            &deployment,
            host.ttl,
            &mut StdRng::from_entropy(),
        )?;
        drop(store);
        // The chain already holds the owner's upgrade, but the private commit is still missing.
        let refused = host.observe(&migration, &input.upgrade_attempt).await.err();
        ensure!(
            refused.is_some_and(|error| {
                matches!(error.downcast_ref(), Some(ProofError::UnresolvedAttempt))
            }),
            "observed before the private commit"
        );
        let (upgraded, upgrade, phase) = host.readmit(&migration, &input.upgrade_attempt).await?;
        ensure!(phase == Phase::Submitted, "the acknowledgement was not lost");
        at(&migration, &upgraded, LayoutStage::Upgraded, ["44", "1"])?;

        let mut current = Some(upgraded);
        let mut refusals = BTreeMap::from([("observationBeforeCommit", "UnresolvedAttempt")]);
        for (label, version) in [
            ("priorCallBeforeMigration", migration.prior()),
            ("nextCallBeforeMigration", migration.next()),
        ] {
            host.refused(&migration, &host.target(version, "total")?, &mut current)?;
            refusals.insert(label, "LayoutMismatch");
        }
        let (again, _, _) = host.readmit(&migration, &input.upgrade_attempt).await?;
        let step = host.target(migration.migration(), "migrate")?;
        let (racing, _) = host.proved(&migration, &step, &mut Some(again), &[]).await?;
        let current = current.context("the refusals consumed the state")?;
        let (migrated, receipt, _) =
            host.call(&migration, migration.migration(), ("migrate", &[]), current).await?;
        at(&migration, &migrated, LayoutStage::Migrated, ["300", "512"])?;
        let snapshot = host.funded.node.sync()?;
        refusals.insert("racingMigrationProof", ledger_refusal(&snapshot, &racing)?);
        let report = json!({
            "phaseAfterLostAcknowledgement": format!("{phase:?}"),
            "refusals": refusals,
            "receipts": [upgrade, receipt],
        });
        let file = std::fs::File::create_new(env::var(LAYOUT_CHILD_REPORT)?)?;
        serde_json::to_writer(file, &report)?;
        Ok(())
    })
}

/// Broadcast the owner's update from one process that dies, then migrate from another.
async fn interrupt_and_finish(
    host: &LayoutHost,
    migration: &LayoutMigration,
    upgrade: &ProvedNativeIntent,
    owner: &VerifyingKey,
) -> anyhow::Result<Json> {
    let address = migration.contract_address();
    let lost =
        submit_and_lose_acknowledgement(&host.funded, upgrade, address, &host.journal, None)
            .await?;
    let mut key = Vec::new();
    serialize::tagged_serialize(owner, &mut key)?;
    let input = host.journal.with_file_name("layout-child-input.json");
    let output = host.journal.with_file_name("layout-child-report.json");
    std::fs::write(
        &input,
        serde_json::to_vec(&InterruptedMigration {
            journal: host.journal.clone(),
            deployment_attempt: artifacts::digest(
                format!("staged-deployment:{address}").as_bytes(),
            ),
            upgrade_attempt: lost.attempt_id,
            owner: hex::encode(key),
            ttl: host.ttl,
        })?,
    )?;
    let (_, module) = module_path!().split_once("::").context("test module")?;
    let child = process::Command::new(env::current_exe()?)
        .args([
            "--exact",
            &format!("{module}::finish_interrupted_layout_migration"),
            "--ignored",
        ])
        .env(LAYOUT_CHILD_INPUT, &input)
        .env(LAYOUT_CHILD_REPORT, &output)
        .stdout(process::Stdio::null())
        .status()?;
    ensure!(child.success(), "the second process did not finish the migration ({child})");
    let mut report: Json = serde_json::from_slice(&std::fs::read(&output)?)?;
    report["childExitCode"] = json!(LOST_MAINTENANCE_ACK);
    Ok(report)
}

/// Version 1's finalized history and two of its proofs that never reached the chain.
struct PriorVersion {
    receipts: Vec<FinalizedReceipt>,
    current: CurrentStateContext,
    late_total: ProvedIntent,
    late_store: ProvedIntent,
    upgrade: ProvedNativeIntent,
}

async fn use_prior_version(
    host: &LayoutHost,
    migration: &LayoutMigration,
    owner: &SigningKey,
) -> anyhow::Result<PriorVersion> {
    let values: &[(&str, &str)] = &[("newLow", "44"), ("newHigh", "1")];
    let (initial, deploy) =
        deploy_with_journal(&host.funded, migration.prior(), "store", &host.journal).await?;
    at(migration, &initial, LayoutStage::Prior, ["0", "0"])?;
    let (stored, store, _) =
        host.call(migration, migration.prior(), ("store", values), initial).await?;
    let (counted, count, result) =
        host.call(migration, migration.prior(), ("total", &[]), stored).await?;
    ensure!(result == json!({"value": "300"}), "version 1 total");

    let id = artifacts::digest(format!("layout:{}", count.transaction_id).as_bytes());
    let total = host.target(migration.prior(), "total")?;
    let (late_total, _) = host.proved(migration, &total, &mut Some(counted), &[]).await?;
    let (again, _, _) = host.readmit(migration, &id).await?;
    let target = host.target(migration.prior(), "store")?;
    let (late_store, _) = host.proved(migration, &target, &mut Some(again), values).await?;
    let (current, _, _) = host.readmit(migration, &id).await?;
    let proposal = migration.propose_upgrade(&current, host.ttl)?;
    Ok(PriorVersion {
        receipts: vec![deploy, store, count],
        current,
        late_total,
        late_store,
        upgrade: owner_signed(migration, &proposal, owner)?,
    })
}

/// Use version 2, retire the migration entrypoint and call the locked contract.
async fn use_next_version(
    host: &LayoutHost,
    migration: &LayoutMigration,
    owner: &SigningKey,
    current: CurrentStateContext,
) -> anyhow::Result<Vec<FinalizedReceipt>> {
    let (current, count, result) =
        host.call(migration, migration.next(), ("total", &[]), current).await?;
    ensure!(result == json!({"value": "300"}), "the total changed during the migration");
    let (current, raise, _) =
        host.call(migration, migration.next(), ("increase", &[("amount", "50")]), current).await?;
    at(migration, &current, LayoutStage::Migrated, ["350", "512"])?;

    let proposal = migration.propose_retirement(&current, host.ttl)?;
    let retirement = owner_signed(migration, &proposal, owner)?;
    let (retired, lock) = host.settle(migration, MAINTENANCE_ENTRYPOINT, &retirement).await?;
    at(migration, &retired, LayoutStage::Retired, ["350", "512"])?;
    // Version 2 is now an ordinary locked contract on the ordinary call path.
    let target = host.target(migration.next(), "increase")?;
    let mut rng = StdRng::from_entropy();
    let inputs = layout_inputs(&[("amount", "5")]);
    let prepared = target.prepare_call(&mut Some(retired), &host.k7, inputs, &mut rng)?;
    let proved = host.prove(&target, &prepared).await?;
    let (last, ordinary) = host.settle(migration, "increase", proved.native()).await?;
    at(migration, &last, LayoutStage::Retired, ["355", "512"])?;
    Ok(vec![count, raise, lock, ordinary])
}

fn write_layout_report(
    start: u64,
    receipts: &[FinalizedReceipt],
    refusals: &BTreeMap<&str, &str>,
    interruption: &Json,
) -> anyhow::Result<()> {
    use ContractEvent::{Call, Deploy, Maintain};
    let public: Vec<_> = receipts.iter().map(public_receipt).collect();
    staged_upgrade_audit::audit_staged_upgrade(
        &env::var("NOCTIUM_STAGED_UPGRADE_NODE")?,
        start,
        &public,
        &[Deploy, Call, Call, Maintain, Call, Call, Call, Maintain, Call],
    )?;
    let report = json!({
        "receipts": public,
        "refusals": refusals,
        "interruption": {
            "childExitCode": interruption["childExitCode"],
            "phaseAfterLostAcknowledgement": interruption["phaseAfterLostAcknowledgement"],
            "refusals": interruption["refusals"],
            "firstHostResumedFrom": interruption["firstHostResumedFrom"],
        },
    });
    let file = std::fs::File::create_new(env::var("NOCTIUM_STAGED_UPGRADE_REPORT")?)?;
    Ok(serde_json::to_writer(file, &report)?)
}

#[test]
#[ignore = "requires pinned K7 and K9 bundles and a fresh disposable development node"]
fn stored_layout_migrates_after_an_interrupted_upgrade() -> anyhow::Result<()> {
    block_on(async {
        let journal = PathBuf::from(env::var("NOCTIUM_STAGED_UPGRADE_JOURNAL")?);
        let start = env::var("NOCTIUM_STAGED_UPGRADE_START")?.parse()?;
        let host = LayoutHost::connect(journal, None).await?;
        let owner = SigningKey::sample(&mut StdRng::from_entropy());
        let migration = layout_versions(owner.verifying_key(), host.ttl)?;
        let prior = use_prior_version(&host, &migration, &owner).await?;
        let mut receipts = prior.receipts;

        let mut refusals = BTreeMap::new();
        let step = host.target(migration.migration(), "migrate")?;
        host.refused(&migration, &step, &mut Some(prior.current))?;
        refusals.insert("migrationBeforeUpgrade", "LayoutMismatch");
        let mut interrupted =
            interrupt_and_finish(&host, &migration, &prior.upgrade, &owner.verifying_key())
                .await?;
        let [upgraded, migrated]: [FinalizedReceipt; 2] =
            serde_json::from_value(interrupted["receipts"].take())?;
        let id = artifacts::digest(format!("layout:{}", migrated.transaction_id).as_bytes());
        let (_, replayed, _) = host.readmit(&migration, &id).await?;
        ensure!(same_maintenance_inclusion(&migrated, &replayed), "changed migration receipt");
        // Continue as if the other process were a stranger. This host's last attempt is the
        // upgrade, and the finalized contract itself shows the migration.
        let upgrade = artifacts::digest(
            format!("staged-maintenance:{}", upgraded.transaction_id).as_bytes(),
        );
        let (current, outcome) = host.observe(&migration, &upgrade).await?;
        ensure!(outcome == AttemptOutcome::Accepted, "the upgrade has no private commit");
        receipts.extend([upgraded, migrated]);
        at(&migration, &current, LayoutStage::Migrated, ["300", "512"])?;
        interrupted["firstHostResumedFrom"] = json!("finalizedState");

        let mut current = Some(current);
        host.refused(&migration, &step, &mut current)?;
        refusals.insert("secondMigration", "LayoutMismatch");
        host.refused(&migration, &host.target(migration.prior(), "total")?, &mut current)?;
        refusals.insert("priorCallAfterMigration", "LayoutMismatch");
        let snapshot = host.funded.node.sync()?;
        refusals.insert("latePriorTotalProof", ledger_refusal(&snapshot, &prior.late_total)?);
        refusals.insert("latePriorStoreProof", ledger_refusal(&snapshot, &prior.late_store)?);

        let current = current.context("the refusals consumed the state")?;
        receipts.extend(use_next_version(&host, &migration, &owner, current).await?);
        write_layout_report(start, &receipts, &refusals, &interrupted)
    })
}
