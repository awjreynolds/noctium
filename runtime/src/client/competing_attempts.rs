mod competing_attempts {
    use super::*;
    use crate::localnet::journal::DirectoryJournal;
    use std::{fs, sync::Barrier, thread, time::Duration};

    const WRITERS: [(char, &str); 2] = [('a', "42"), ('b', "43")];

    // Acceptance is a controlled host observation. Only the disk store and
    // recovery protocol run for real. No transaction leaves this test.
    async fn accepted(
        writer: usize,
        tx: BoundTransaction,
        chain: &FakeChain,
        store: &DirectoryJournal,
    ) -> SubmissionAttempt {
        let (name, value) = WRITERS[writer];
        let mut host = runtime(name, tx.contract_address(), value);
        let id = name.to_string().repeat(64);
        let mut attempt = SubmissionAttempt::new(tx, &id, &mut host).unwrap();
        attempt.submit_once(&mut host, chain, store).await.unwrap();
        attempt.observe_once(&mut host, chain, store).await.unwrap();
        assert_eq!(attempt.phase().unwrap(), Phase::AwaitingCas);
        assert_eq!(attempt.record().identity().base_revision, "r0");
        attempt
    }

    // A cached reply could mask a changed batch if the client skipped preflight.
    struct NoJournalAccess;

    impl JournalStore for NoJournalAccess {
        async fn load(&self, _: &str) -> std::result::Result<StoredRecord, HostFailure> {
            panic!("changed batch reached journal load")
        }

        async fn persist(
            &self,
            _: &RecoveryRecord,
            _: Option<u64>,
        ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
            panic!("changed batch reached journal persistence")
        }

        async fn compare_exchange(
            &self,
            _: &RecoveryRecord,
        ) -> std::result::Result<CasReceipt, HostFailure> {
            panic!("changed batch reached the private receipt cache")
        }
    }

    #[derive(Deserialize)]
    struct Cache {
        receipts: BTreeMap<String, CasReceipt>,
    }

    #[test]
    fn concurrent_distinct_attempts_recover_after_lost_cas_replies() {
        let root = std::env::temp_dir().join(format!(
            "noctium-competing-attempts-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        ));
        let open = || DirectoryJournal::new(&root, Duration::from_secs(5)).unwrap();
        let chain = FakeChain::new();
        let (ids, snapshots) = {
            let left = open();
            let right = open();
            let a = block_on(accepted(0, bound(), &chain, &left));
            let b = block_on(accepted(
                1,
                synthetic_public_call_reference().bound_view(),
                &chain,
                &right,
            ));
            let ids = [a.record().identity().clone(), b.record().identity().clone()];
            assert!(ids[0].transaction_id != ids[1].transaction_id);
            assert!(ids[0].journal_digest != ids[1].journal_digest);
            assert_eq!(left.revision("test").unwrap(), "r0");
            let snapshots = [
                block_on(left.load(&ids[0].attempt_id)).unwrap(),
                block_on(right.load(&ids[1].attempt_id)).unwrap(),
            ];
            // Neither client receives the store's reply or persists a terminal
            // record. Let either connection win the shared namespace.
            let gate = Barrier::new(2);
            let lose = |store: &DirectoryJournal, record: &RecoveryRecord| {
                gate.wait();
                drop(block_on(store.compare_exchange(record)).unwrap());
            };
            thread::scope(|s| {
                s.spawn(|| lose(&left, a.record()));
                s.spawn(|| lose(&right, b.record()));
            });
            (ids, snapshots)
        };

        // Check both receipts on disk before any retry could recreate one.
        let bytes = Zeroizing::new(fs::read(root.join("state.json")).unwrap());
        let cache: Cache = serde_json::from_slice(&bytes).unwrap();
        assert_eq!(cache.receipts.len(), 2);
        let receipts = ids.each_ref().map(|id| &cache.receipts[&id.attempt_id]);
        for (id, receipt) in ids.iter().zip(receipts) {
            assert!(receipt.identity == *id);
            assert_eq!(receipt.revision, "r1");
        }
        assert_ne!(receipts[0].committed, receipts[1].committed);
        let winner = usize::from(receipts[1].committed);
        let check_state = |store: &DirectoryJournal| {
            assert_eq!(store.revision("test").unwrap(), "r1");
            let value = store.private_value("test", "claims/used").unwrap().unwrap();
            assert!(value["value"] == WRITERS[winner].1);
        };
        check_state(&open());
        block_on(async {
            let crossed_ids = |i: usize| {
                let other = &ids[1 - i];
                let mut wrong_tx = ids[i].clone();
                wrong_tx.transaction_id = other.transaction_id.clone();
                let mut wrong_digest = ids[i].clone();
                wrong_digest.journal_digest = other.journal_digest.clone();
                let mut wrong_base = ids[i].clone();
                wrong_base.base_revision = "r1".into();
                [wrong_tx, wrong_digest, wrong_base]
            };
            // Match the IndexedDB replay before either terminal record exists.
            for (id, before) in ids.iter().zip(&snapshots) {
                let after = open().load(&id.attempt_id).await.unwrap();
                assert_eq!(after.revision, before.revision);
                assert!(after.private_bytes == before.private_bytes);
            }
            for (index, i) in [0, 1, 1, 0].into_iter().enumerate() {
                let store = open();
                let stored = store.load(&ids[i].attempt_id).await.unwrap();
                assert_eq!(stored.revision, snapshots[i].revision);
                assert!(stored.private_bytes == snapshots[i].private_bytes);
                let record: RecoveryRecord = serde_json::from_slice(&stored.private_bytes).unwrap();
                assert_eq!(record.phase(), Phase::AwaitingCas);
                // Between the two valid retry orders, keep the cache key
                // fixed and change one other identity field at a time.
                if index >= 2 {
                    let mut changed: RecoveryRecord =
                        serde_json::from_slice(&stored.private_bytes).unwrap();
                    for identity in crossed_ids(i) {
                        changed.identity = identity;
                        assert!(store.compare_exchange(&changed).await.is_err());
                        let current = Zeroizing::new(fs::read(root.join("state.json")).unwrap());
                        assert!(current.as_slice() == bytes.as_slice());
                    }
                }
                let replay = store.compare_exchange(&record).await.unwrap();
                assert!(replay.identity == ids[i]);
                assert_eq!(replay.revision, receipts[i].revision);
                assert_eq!(replay.committed, receipts[i].committed);
                check_state(&store);
            }
            for (i, stored) in snapshots.iter().enumerate() {
                let (terminal, opposite) = if i == winner {
                    (DurablePhase::Committed, DurablePhase::Conflicted)
                } else {
                    (DurablePhase::Conflicted, DurablePhase::Committed)
                };
                let store = open();
                let [wrong_tx, wrong_digest, wrong_base] = crossed_ids(i);
                let mut wrong_revision = receipts[i].clone();
                wrong_revision.revision = "r2".into();
                // Vary the record identity separately from the cached receipt and phase.
                for (phase, identity, receipt) in [
                    (terminal, &ids[i], receipts[1 - i]),
                    (opposite, &ids[i], receipts[i]),
                    (terminal, &ids[i], &wrong_revision),
                    (terminal, &wrong_tx, receipts[i]),
                    (terminal, &wrong_digest, receipts[i]),
                    (terminal, &wrong_base, receipts[i]),
                ] {
                    let mut crossed: RecoveryRecord =
                        serde_json::from_slice(&stored.private_bytes).unwrap();
                    crossed.identity = identity.clone();
                    crossed.phase = phase;
                    crossed.cas = Some(receipt.clone());
                    assert!(
                        store
                            .persist(&crossed, Some(stored.revision))
                            .await
                            .is_err()
                    );
                    let unchanged = store.load(&ids[i].attempt_id).await.unwrap();
                    assert_eq!(unchanged.revision, stored.revision);
                    assert!(unchanged.private_bytes == stored.private_bytes);
                    check_state(&store);
                }
            }
            // Let the native client reconcile each attempt and then restart
            // from the two terminal records in the opposite order.
            for (round, order) in [[0, 1], [1, 0]].into_iter().enumerate() {
                for i in order {
                    let store = open();
                    let id = &ids[i];
                    let (name, value) = WRITERS[i];
                    let terminal = if i == winner {
                        Phase::Committed
                    } else {
                        Phase::Conflicted
                    };
                    let mut attempt = SubmissionAttempt::recover(&store, &id.attempt_id)
                        .await
                        .unwrap();
                    assert_eq!(
                        attempt.phase().unwrap(),
                        if round == 0 {
                            Phase::AwaitingCas
                        } else {
                            terminal
                        }
                    );
                    let mut host = runtime(name, attempt.transaction().contract_address(), value);
                    attempt.restore_runtime(&mut host).unwrap();
                    assert_eq!(
                        attempt.commit_private(&mut host, &store, 1).await.err(),
                        Some(Error::Receipt)
                    );
                    attempt
                        .observe_once(&mut host, &chain, &store)
                        .await
                        .unwrap();
                    // Both the pending and terminal paths require the original writes.
                    // Keep all other correlation fields fixed, including the base revision.
                    let address = attempt.transaction().contract_address().to_owned();
                    let original = attempt.record().private_bytes().unwrap();
                    let mut changed = runtime(name, &address, WRITERS[1 - i].1);
                    assert_eq!(attempt.restore_runtime(&mut changed), Err(Error::Identity));
                    let journal = changed.private_journal().unwrap();
                    let digest = journal["journalDigest"].as_str().unwrap();
                    assert!(digest != id.journal_digest);
                    assert!(changed.matches_journal(
                        &id.attempt_id,
                        &id.transaction_id,
                        &id.base_revision,
                        &address,
                        digest,
                    ));
                    assert_eq!(
                        attempt
                            .commit_private(&mut changed, &NoJournalAccess, 1)
                            .await
                            .err(),
                        Some(Error::Identity)
                    );
                    assert!(attempt.record().private_bytes().unwrap() == original);
                    let reply = attempt.commit_private(&mut host, &store, 1).await.unwrap();
                    assert!(reply.identity == *id);
                    assert_eq!(reply.revision, receipts[i].revision);
                    assert_eq!(reply.committed, receipts[i].committed);
                    assert_eq!(attempt.phase().unwrap(), terminal);
                    let durable = store.load(&id.attempt_id).await.unwrap();
                    assert_eq!(durable.revision, snapshots[i].revision + 1);
                    assert!(durable.private_bytes == attempt.record().private_bytes().unwrap());
                    check_state(&store);
                }
            }
        });
        assert_eq!(chain.sent.borrow().len(), 2);
        fs::remove_dir_all(root).unwrap();
    }
}
