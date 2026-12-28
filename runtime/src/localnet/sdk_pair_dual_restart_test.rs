mod dual_pair_restart {
    use super::*;
    use crate::{
        client::{
            CasReceipt, ChainAdapter, ComposedPair, Error as ClientError, HostFailure,
            JournalStore, RecoveryRecord, StoreAcknowledgement, StoredRecord, Submission,
        },
        funding::{FeePolicy, UnsealedTransaction},
        host::{self, Runtime},
        localnet::journal::DirectoryJournal,
    };
    use std::cell::Cell;
    use zeroize::Zeroizing;

    const RECOVERY_FILE: &str = "dual-resume.json";
    const WRITE_TYPE: &str = "UIntRange<256>";
    const WRITES: [(&str, &str, &str); 2] = [
        (
            "caller-private",
            "noctium/TypedWitness.CallerWallet/lastRequest",
            "7",
        ),
        ("noctium", "cache/last", "14"),
    ];

    #[derive(serde::Serialize, Deserialize)]
    #[serde(deny_unknown_fields)]
    struct Resume {
        attempts: [String; 2],
        immutable: String,
        contexts: [Json; 2],
    }

    impl Resume {
        fn save(&self, root: &Path) -> anyhow::Result<()> {
            let mut options = fs::OpenOptions::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                options.mode(0o600);
            }
            let mut file = options
                .create_new(true)
                .write(true)
                .open(root.join(RECOVERY_FILE))?;
            serde_json::to_writer(&mut file, self)?;
            file.sync_all()?;
            fs::File::open(root)?.sync_all()?;
            Ok(())
        }

        fn load(root: &Path) -> anyhow::Result<Self> {
            let path = root.join(RECOVERY_FILE);
            let metadata = fs::symlink_metadata(&path)?;
            ensure!(metadata.is_file(), "invalid dual resume file");
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                ensure!(
                    metadata.permissions().mode() & 0o077 == 0,
                    "dual resume file is not private"
                );
            }
            let bytes = Zeroizing::new(fs::read(path)?);
            serde_json::from_slice(&bytes).context("decode private dual resume file")
        }
    }

    fn open_journal(root: &Path) -> anyhow::Result<DirectoryJournal> {
        DirectoryJournal::new(root, Duration::from_secs(1))
            .map_err(|_| anyhow::anyhow!("could not open dual journal"))
    }

    fn check_private(store: &DirectoryJournal, committed: [bool; 2]) -> anyhow::Result<()> {
        for ((namespace, key, expected), committed) in WRITES.into_iter().zip(committed) {
            let revision = store
                .revision(namespace)
                .map_err(|_| anyhow::anyhow!("could not read dual private revision"))?;
            let value = store
                .private_value(namespace, key)
                .map_err(|_| anyhow::anyhow!("could not read dual private entry"))?;
            let expected_revision = if committed { "r1" } else { "r0" };
            let expected_value = committed.then(|| json!({"type": WRITE_TYPE, "value": expected}));
            ensure!(
                revision == expected_revision && value == expected_value,
                "incorrect dual private entry or revision"
            );
        }
        Ok(())
    }

    pub(super) async fn finalize_dual_pair(
        funded: &FundedLedgerTest,
        intent: &crate::proof::ProvedIntent,
        caller: Runtime,
        caller_id: &str,
        callee: Runtime,
        callee_id: &str,
    ) -> anyhow::Result<(BoundTransaction, FinalizedReceipt)> {
        let root = journal_root()?;
        let store = open_journal(&root)?;
        check_private(&store, [false, false])?;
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
        let bound = crate::client::TransactionSource::Call(intent)
            .bind(policy.clone(), &funded.node, &funding, &signer)
            .await?;
        let contexts = [caller.recovery_context()?, callee.recovery_context()?];
        let mut pair = ComposedPair::new(bound.clone(), caller_id, caller, callee_id, callee)?;
        let resume = Resume {
            attempts: [caller_id.to_owned(), callee_id.to_owned()],
            immutable: pair.immutable_digest()?,
            contexts,
        };
        resume.save(&root)?;
        ensure!(
            pair.submit_once(&funded.node, &store).await? == Submission::Broadcast,
            "dual submission was not acknowledged"
        );

        let deadline = std::time::Instant::now() + Duration::from_secs(90);
        loop {
            match funded.node.finalized_observation(&bound)? {
                Observation::Finalized(receipt) => {
                    bound.check_receipt(&receipt)?;
                    check_private(&store, [false, false])?;
                    return Ok((bound, receipt));
                }
                Observation::Pending => {
                    ensure!(std::time::Instant::now() < deadline, "dual receipt timeout");
                    std::thread::sleep(Duration::from_millis(500));
                }
                Observation::Rejected
                | Observation::ReportedExpired
                | Observation::Partial(_)
                | Observation::Superseded
                | Observation::FailedInPart
                | Observation::Merged => {
                    anyhow::bail!("dual call did not finalize in full")
                }
            }
        }
    }

    #[derive(Clone, Copy, Eq, PartialEq)]
    enum Stage {
        Lost,
        Kill,
        Commit,
        Terminal,
    }

    impl Stage {
        fn parse() -> anyhow::Result<Self> {
            match env::var("NOCTIUM_SDK_PAIR_DUAL_STAGE")?.as_str() {
                "kill" => Ok(Self::Kill),
                "lost" => Ok(Self::Lost),
                "commit" => Ok(Self::Commit),
                "terminal" => Ok(Self::Terminal),
                _ => anyhow::bail!("unknown dual restart stage"),
            }
        }
    }

    struct ExchangeStore {
        directory: DirectoryJournal,
        stage: Stage,
        replies: RefCell<Vec<CasReceipt>>,
    }

    fn interrupt_after_caller(
        directory: &DirectoryJournal,
        replies: &[CasReceipt],
        output: impl std::io::Write,
        timeout: Duration,
    ) -> anyhow::Result<()> {
        ensure!(
            matches!(replies, [receipt] if receipt.committed && receipt.revision == "r1"),
            "expected one successful caller exchange"
        );
        check_private(directory, [true, false])?;
        pair_cas::wait_after_sync(output, timeout)
    }

    impl JournalStore for ExchangeStore {
        async fn load(&self, id: &str) -> std::result::Result<StoredRecord, HostFailure> {
            self.directory.load(id).await
        }

        async fn persist(
            &self,
            record: &RecoveryRecord,
            expected_revision: Option<u64>,
        ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
            self.directory.persist(record, expected_revision).await
        }

        async fn compare_exchange(
            &self,
            record: &RecoveryRecord,
        ) -> std::result::Result<CasReceipt, HostFailure> {
            let receipt = self.directory.compare_exchange(record).await?;
            self.replies.borrow_mut().push(receipt.clone());
            // The real store has synced the private writes and the replayable receipt.
            if self.stage == Stage::Kill {
                interrupt_after_caller(
                    &self.directory,
                    &self.replies.borrow(),
                    std::io::stdout().lock(),
                    Duration::from_secs(60),
                )
                .expect("dual CAS interruption checkpoint failed");
                unreachable!();
            }
            if self.stage == Stage::Lost {
                return Err(HostFailure);
            }
            Ok(receipt)
        }
    }

    struct AuditedNode<'a> {
        node: &'a Node,
        report: &'a Json,
        observations: Cell<usize>,
    }

    impl ChainAdapter for AuditedNode<'_> {
        async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
            panic!("dual recovery requested a submission snapshot");
        }

        async fn submit(
            &self,
            _: &BoundTransaction,
        ) -> std::result::Result<Submission, HostFailure> {
            panic!("dual recovery attempted to submit again");
        }

        async fn observe(
            &self,
            bound: &BoundTransaction,
        ) -> std::result::Result<Observation, HostFailure> {
            let observed = self
                .node
                .finalized_observation(bound)
                .map_err(|_| HostFailure)?;
            let Observation::Finalized(receipt) = &observed else {
                return Err(HostFailure);
            };
            check_public_inclusion(&self.report["call"], receipt).map_err(|_| HostFailure)?;
            let callee = &self.report["callee"];
            let address = callee["contractAddress"].as_str().ok_or(HostFailure)?;
            let state = receipt.secondary_states.get(address).ok_or(HostFailure)?;
            if receipt.secondary_states.len() != 1
                || callee["contractStateBytes"] != state.len()
                || callee["contractStateSha256"] != artifacts::digest(state)
                || self.report["call"]["contractStateBytes"] != receipt.contract_state.len()
                || self.report["call"]["contractStateSha256"]
                    != artifacts::digest(&receipt.contract_state)
            {
                return Err(HostFailure);
            }
            self.observations.set(self.observations.get() + 1);
            Ok(observed)
        }
    }

    fn restore_runtime(
        context: Json,
        (_, key, value): (&str, &str, &str),
    ) -> anyhow::Result<Runtime> {
        // Replay the fixture's known write under the original grants, using no staged
        // values supplied by the journal being authenticated.
        let mut runtime = Runtime::from_recovery_context(context)?;
        let registry = runtime.typed_registry().cloned();
        let stage = host::Stage {
            abi_version: if registry.is_some() { 2 } else { 1 },
            operation: host::STAGE.into(),
            capability: runtime
                .stage_capability_for(key)
                .context("missing dual stage capability")?
                .into(),
            key: key.into(),
            ty: WRITE_TYPE.into(),
            value: json!(value),
        };
        if let Some(registry) = registry {
            runtime.stage_typed(stage, &registry)?;
        } else {
            runtime.stage(stage)?;
        }
        runtime.execution_finished(true)?;
        Ok(runtime)
    }

    fn same_receipt(a: &CasReceipt, b: &CasReceipt) -> bool {
        a.identity == b.identity && a.revision == b.revision && a.committed == b.committed
    }

    fn check_receipt_replay(
        before: &[Option<CasReceipt>; 2],
        after: &[Option<CasReceipt>; 2],
        replies: &[CasReceipt],
        exchanges: usize,
    ) -> anyhow::Result<()> {
        for (old, new) in before.iter().zip(after) {
            if let Some(old) = old {
                ensure!(
                    new.as_ref().is_some_and(|new| same_receipt(old, new)),
                    "changed retained dual receipt"
                );
            }
        }
        ensure!(
            replies.len() == exchanges
                && replies.iter().zip(after).all(|(reply, cached)| cached
                    .as_ref()
                    .is_some_and(|cached| same_receipt(reply, cached))),
            "wrong dual exchange count or order"
        );
        Ok(())
    }

    async fn check_records(
        root: &Path,
        store: &DirectoryJournal,
        ids: &[String; 2],
        transaction: &str,
        phases: [Phase; 2],
        committed: [bool; 2],
    ) -> anyhow::Result<[Option<CasReceipt>; 2]> {
        // Read retained receipts directly, before a retry could recreate an entry.
        #[derive(Deserialize)]
        struct Cache {
            receipts: BTreeMap<String, CasReceipt>,
        }
        let bytes = Zeroizing::new(fs::read(root.join("state.json"))?);
        let Cache { mut receipts } = serde_json::from_slice(&bytes)?;
        let mut results = [None, None];
        for ((result, id), (phase, committed)) in results
            .iter_mut()
            .zip(ids)
            .zip(phases.into_iter().zip(committed))
        {
            let stored = store
                .load(id)
                .await
                .map_err(|_| anyhow::anyhow!("could not load dual record"))?;
            let record: RecoveryRecord = serde_json::from_slice(&stored.private_bytes)?;
            ensure!(
                record.phase() == phase
                    && record.identity().attempt_id == *id
                    && record.identity().transaction_id == transaction
                    && record.identity().base_revision == "r0",
                "wrong dual record identity or phase"
            );
            let cached = receipts.remove(id);
            ensure!(
                cached.is_some() == committed,
                "wrong dual receipt cache membership"
            );
            if let Some(receipt) = &cached {
                ensure!(
                    receipt.identity == *record.identity()
                        && receipt.committed
                        && receipt.revision == "r1",
                    "wrong cached dual receipt"
                );
            }
            if phase == Phase::Committed {
                ensure!(
                    record
                        .cas_receipt()
                        .zip(cached.as_ref())
                        .is_some_and(|(a, b)| same_receipt(a, b)),
                    "wrong terminal dual receipt"
                );
            } else {
                ensure!(
                    record.cas_receipt().is_none(),
                    "early durable dual acknowledgement"
                );
            }
            *result = cached;
        }
        ensure!(receipts.is_empty(), "unexpected unrelated dual receipt");
        Ok(results)
    }

    pub(super) async fn resume() -> anyhow::Result<()> {
        let stage = Stage::parse()?;
        let root = journal_root()?;
        let Resume {
            attempts,
            immutable,
            contexts: [caller, callee],
        } = Resume::load(&root)?;
        let store = ExchangeStore {
            directory: open_journal(&root)?,
            stage,
            replies: RefCell::new(Vec::new()),
        };
        let report: Json =
            serde_json::from_slice(&fs::read(env::var("NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE")?)?)?;
        let transaction = report["call"]["transactionId"]
            .as_str()
            .context("missing dual transaction")?;
        let (before_phases, before_commits) = match stage {
            Stage::Lost | Stage::Kill => ([Phase::Submitted; 2], [false, false]),
            Stage::Commit => ([Phase::AwaitingCas; 2], [true, false]),
            Stage::Terminal => ([Phase::Committed; 2], [true, true]),
        };
        check_private(&store.directory, before_commits)?;
        let before = check_records(
            &root,
            &store.directory,
            &attempts,
            transaction,
            before_phases,
            before_commits,
        )
        .await?;
        let [caller_id, callee_id] = &attempts;
        let mut pair = ComposedPair::recover(
            &store,
            caller_id,
            restore_runtime(caller, WRITES[0])?,
            callee_id,
            restore_runtime(callee, WRITES[1])?,
            &immutable,
        )
        .await?;

        let endpoint = env::var("NOCTIUM_SDK_PAIR_DEPLOY_NODE")?;
        require_loopback(&endpoint)?;
        let node = Node::connect(
            &endpoint,
            NetworkPolicy {
                max_dust: 10u128.pow(22),
                ..fixture_policy()
            },
            Duration::from_secs(30),
            64 << 20,
            100_000,
        )?;
        node.check_development_runtime()?;
        let chain = AuditedNode {
            node: &node,
            report: &report,
            observations: Cell::new(0),
        };
        let outcome = pair.observe_and_commit(&chain, &store).await;
        ensure!(
            chain.observations.get() == 1,
            "dual recovery missed the audited final observation"
        );

        let (after_phases, after_commits, exchanges, marker) = match stage {
            Stage::Kill => anyhow::bail!("dual writer survived interruption"),
            Stage::Lost => (
                [Phase::AwaitingCas; 2],
                [true, false],
                1,
                "NOCTIUM_SDK_PAIR_DUAL_LOST",
            ),
            Stage::Commit => (
                [Phase::Committed; 2],
                [true, true],
                2,
                "NOCTIUM_SDK_PAIR_DUAL_COMMIT",
            ),
            Stage::Terminal => (
                [Phase::Committed; 2],
                [true, true],
                0,
                "NOCTIUM_SDK_PAIR_DUAL_TERMINAL",
            ),
        };
        check_private(&store.directory, after_commits)?;
        let after = check_records(
            &root,
            &store.directory,
            &attempts,
            transaction,
            after_phases,
            after_commits,
        )
        .await?;
        check_receipt_replay(&before, &after, &store.replies.borrow(), exchanges)?;
        if stage == Stage::Lost {
            ensure!(
                matches!(outcome, Err(ClientError::Persistence)),
                "expected a lost caller acknowledgement"
            );
        } else {
            let receipts = outcome?.context("missing terminal dual outcomes")?;
            ensure!(
                receipts.iter().zip(&after).all(|(reply, cached)| cached
                    .as_ref()
                    .is_some_and(|cached| same_receipt(reply, cached))),
                "wrong terminal dual outcomes"
            );
        }
        println!("\n{marker}");
        Ok(())
    }

    #[cfg(unix)]
    mod tests {
        use super::*;
        use crate::client::{JournalIdentity, tests::prepared_driver_fixture};
        use crate::refusal::{refused, refused_in};
        use std::os::unix::fs::OpenOptionsExt;

        struct TestJournal {
            root: PathBuf,
            store: DirectoryJournal,
        }

        impl TestJournal {
            fn new() -> anyhow::Result<Self> {
                let root =
                    env::temp_dir().join(format!("noctium-dual-replay-{}", rand::random::<u64>()));
                Ok(Self {
                    store: open_journal(&root)?,
                    root,
                })
            }

            fn write(&self, state: &Json) -> anyhow::Result<()> {
                let file = fs::OpenOptions::new()
                    .write(true)
                    .create(true)
                    .truncate(true)
                    .mode(0o600)
                    .open(self.root.join("state.json"))?;
                serde_json::to_writer(file, state)?;
                Ok(())
            }
        }

        impl Drop for TestJournal {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.root);
            }
        }

        fn sample_receipts() -> [CasReceipt; 2] {
            ['a', 'b'].map(|role| CasReceipt {
                identity: JournalIdentity {
                    attempt_id: role.to_string().repeat(64),
                    transaction_id: "c".repeat(64),
                    journal_digest: role.to_string().repeat(64),
                    base_revision: "r0".into(),
                },
                revision: "r1".into(),
                committed: true,
            })
        }

        #[test]
        fn dual_recovery_signals_only_after_first_commit() -> anyhow::Result<()> {
            let journal = TestJournal::new()?;
            let mut output = Vec::new();
            let receipts = sample_receipts();
            let mut probe = |replies: &[CasReceipt]| {
                output.clear();
                let error =
                    interrupt_after_caller(&journal.store, replies, &mut output, Duration::ZERO)
                        .unwrap_err();
                (output.clone(), error.to_string())
            };
            assert!(probe(&receipts[..1]).0.is_empty());
            let mut state = json!({"version": 1, "attempts": {}, "receipts": {}, "namespaces": {
                "caller-private": {"revision": 1, "values": {
                    "noctium/TypedWitness.CallerWallet/lastRequest": {"type":"UIntRange<256>", "value":"7"}
                }}
            }});
            journal.write(&state)?;
            assert!(probe(&[]).0.is_empty());
            assert!(probe(&receipts).0.is_empty());
            let mut conflict = receipts[0].clone();
            conflict.committed = false;
            assert!(probe(&[conflict]).0.is_empty());
            let (signal, error) = probe(&receipts[..1]);
            assert_eq!(error, "pair process survived the CAS kill checkpoint");
            assert_eq!(
                signal,
                format!("\nNOCTIUM_PAIR_CAS_SYNCED {}\n", std::process::id()).as_bytes()
            );
            state["namespaces"]["noctium"] = json!({"revision": 1, "values": {
                "cache/last":{"type":"UIntRange<256>", "value":"14"}
            }});
            journal.write(&state)?;
            assert!(probe(&receipts[..1]).0.is_empty());
            Ok(())
        }

        #[test]
        fn dual_recovery_checks_private_namespace_value_type_and_revision() -> anyhow::Result<()> {
            let journal = TestJournal::new()?;
            let caller = json!({"revision": 1, "values": {
                "noctium/TypedWitness.CallerWallet/lastRequest": {"type":"UIntRange<256>", "value":"7"}
            }});
            let state = json!({"version": 1, "attempts": {}, "receipts": {}, "namespaces": {
                "caller-private": caller,
                "noctium": {"revision": 1, "values": {"cache/last":{"type":"UIntRange<256>", "value":"14"}}}
            }});
            journal.write(&state)?;
            check_private(&journal.store, [true, true])?;

            let mut wrong_namespace = state.clone();
            wrong_namespace["namespaces"]
                .as_object_mut()
                .unwrap()
                .remove("caller-private");
            wrong_namespace["namespaces"]["other"] = caller;
            journal.write(&wrong_namespace)?;
            refused(
                check_private(&journal.store, [true, true]),
                "incorrect dual private entry or revision",
            );

            for (field, wrong) in [("value", "8"), ("type", "UIntRange<128>")] {
                let mut changed = state.clone();
                changed["namespaces"]["caller-private"]["values"]["noctium/TypedWitness.CallerWallet/lastRequest"]
                    [field] = json!(wrong);
                journal.write(&changed)?;
                refused_in(
                    format_args!("wrong {field}"),
                    check_private(&journal.store, [true, true]),
                    "incorrect dual private entry or revision",
                );
            }
            let mut stale = state;
            stale["namespaces"]["caller-private"]["revision"] = json!(2);
            journal.write(&stale)?;
            refused(
                check_private(&journal.store, [true, true]),
                "incorrect dual private entry or revision",
            );
            Ok(())
        }

        #[test]
        fn dual_recovery_refuses_wrong_durable_phase_and_cached_identity() -> anyhow::Result<()> {
            block_on(async {
                let journal = TestJournal::new()?;
                let [caller, callee] = sample_receipts();
                let ids = [
                    caller.identity.attempt_id.clone(),
                    callee.identity.attempt_id.clone(),
                ];
                let transaction = &caller.identity.transaction_id;
                let (attempt, _) = prepared_driver_fixture();
                let template: Json = serde_json::from_slice(&attempt.record().private_bytes()?)?;
                let entry = |receipt: &CasReceipt, phase: &str| -> anyhow::Result<Json> {
                    let mut data = template.clone();
                    data["phase"] = json!(phase);
                    data["identity"] = serde_json::to_value(&receipt.identity)?;
                    data["cas"] = serde_json::to_value(receipt)?;
                    let bytes = serde_json::to_vec(&data)?;
                    Ok(
                        json!({"revision": 4, "phase": phase, "digest": artifacts::digest(&bytes), "bytes": bytes,
                        "body": attempt.record().immutable_digest()? }),
                    )
                };
                let state = json!({"version": 1, "namespaces": {}, "attempts": {
                    (&ids[0]): entry(&caller, "Committed")?, (&ids[1]): entry(&callee, "Committed")?
                }, "receipts": { (&ids[0]): &caller, (&ids[1]): &callee }});
                let check = || {
                    check_records(
                        &journal.root,
                        &journal.store,
                        &ids,
                        transaction,
                        [Phase::Committed; 2],
                        [true; 2],
                    )
                };
                journal.write(&state)?;
                let retained = check().await?;
                assert!(
                    retained[0]
                        .as_ref()
                        .is_some_and(|receipt| same_receipt(receipt, &caller))
                );
                assert!(
                    retained[1]
                        .as_ref()
                        .is_some_and(|receipt| same_receipt(receipt, &callee))
                );

                let mut wrong_phase = state.clone();
                wrong_phase["attempts"][&ids[1]] = entry(&callee, "Submitted")?;
                journal.write(&wrong_phase)?;
                assert_eq!(
                    check().await.err().unwrap().to_string(),
                    "wrong dual record identity or phase"
                );

                let mut wrong_cache = state;
                wrong_cache["receipts"][&ids[0]] = serde_json::to_value(&callee)?;
                journal.write(&wrong_cache)?;
                assert_eq!(
                    check().await.err().unwrap().to_string(),
                    "wrong cached dual receipt"
                );
                Ok(())
            })
        }

        #[test]
        fn dual_recovery_keeps_retained_receipt_and_requires_ordered_exchanges()
        -> anyhow::Result<()> {
            let [caller, callee] = sample_receipts();
            let before = [Some(caller.clone()), None];
            let after = [Some(caller.clone()), Some(callee.clone())];
            check_receipt_replay(&before, &after, &[caller.clone(), callee.clone()], 2)?;
            check_receipt_replay(&after, &after, &[], 0)?;
            assert_eq!(
                check_receipt_replay(&before, &after, &[callee.clone(), caller.clone()], 2)
                    .unwrap_err()
                    .to_string(),
                "wrong dual exchange count or order"
            );
            refused(
                check_receipt_replay(&before, &after, std::slice::from_ref(&caller), 2),
                "wrong dual exchange count or order",
            );

            let mut changed = caller;
            changed.identity.journal_digest = "d".repeat(64);
            let changed_cache = [Some(changed.clone()), Some(callee.clone())];
            assert_eq!(
                check_receipt_replay(&before, &changed_cache, &[changed, callee], 2)
                    .unwrap_err()
                    .to_string(),
                "changed retained dual receipt"
            );
            Ok(())
        }
    }
}

use dual_pair_restart::finalize_dual_pair;

#[test]
#[ignore = "requires the funded dual private pair and a private restart directory"]
fn sdk_pair_resume_dual() -> anyhow::Result<()> {
    block_on(dual_pair_restart::resume())
}
