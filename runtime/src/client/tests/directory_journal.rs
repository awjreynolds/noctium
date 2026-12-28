#[cfg(all(feature = "localnet", unix))]
#[test]
fn directory_journal_retries_lost_initial_persist_acknowledgement() {
    use crate::localnet::journal::DirectoryJournal;
    use std::time::Duration;
    let root = std::env::temp_dir().join(format!(
        "noctium-journal-retry-{}-{}",
        std::process::id(),
        rand::random::<u64>()
    ));
    block_on(async {
        let open = || DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
        let tx = bound();
        let mut runtime = runtime('a', tx.contract_address(), "42");
        let id = "a".repeat(64);
        let mut attempt = SubmissionAttempt::new(tx, &id, &mut runtime).unwrap();

        // The first durable write reached disk, but its acknowledgement never reached the client.
        attempt.record.phase = DurablePhase::Persisted;
        let first = open().persist(attempt.record(), None).await.unwrap();
        assert_eq!(first.revision, 1);
        let store = open();
        let retry = store.persist(attempt.record(), None).await.unwrap();
        assert_eq!(retry.revision, 1);
        assert!(retry.identity == first.identity);
        assert_eq!(retry.record_sha256, first.record_sha256);
        assert!(store.persist(attempt.record(), Some(0)).await.is_err());

        // The same immutable body with a different phase is a new write, not a retry.
        attempt.record.phase = DurablePhase::Submitted;
        assert!(store.persist(attempt.record(), None).await.is_err());
        assert_eq!(store.load(&id).await.unwrap().revision, 1);
        attempt.record.phase = DurablePhase::Persisted;
        let chain = FakeChain::new();
        chain.submission.set(Submission::Broadcast);
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        assert_eq!(chain.sent.borrow().len(), 1);
        assert!(store.persist(attempt.record(), None).await.is_err());
        assert!(store.persist(attempt.record(), Some(1)).await.is_err());
        let replay = store.persist(attempt.record(), Some(2)).await.unwrap();
        assert_eq!(replay.revision, 2);
        let loaded = store.load(&id).await.unwrap();
        assert_eq!(loaded.revision, 2);
        assert!(loaded.private_bytes == attempt.record().private_bytes().unwrap());
        assert_eq!(store.revision("test").unwrap(), "r0");
    });
    std::fs::remove_dir_all(root).unwrap();
}

#[cfg(all(feature = "localnet", unix))]
#[test]
fn directory_journal_only_one_fresh_attempt_dispatches_identical_bytes() {
    use crate::localnet::journal::DirectoryJournal;
    use futures::{channel::oneshot, pin_mut, poll};
    use std::time::Duration;

    struct HoldFirstAcknowledgement<'a> {
        store: &'a DirectoryJournal,
        release: Cell<Option<oneshot::Receiver<()>>>,
    }

    impl JournalStore for HoldFirstAcknowledgement<'_> {
        async fn load(&self, attempt_id: &str) -> std::result::Result<StoredRecord, HostFailure> {
            self.store.load(attempt_id).await
        }

        async fn persist(
            &self,
            record: &RecoveryRecord,
            expected_revision: Option<u64>,
        ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
            let acknowledgement = self.store.persist(record, expected_revision).await?;
            if let Some(release) = self.release.take() {
                assert_eq!(expected_revision, None);
                assert_eq!(acknowledgement.revision, 1);
                release.await.map_err(|_| HostFailure)?;
            }
            Ok(acknowledgement)
        }

        async fn compare_exchange(
            &self,
            record: &RecoveryRecord,
        ) -> std::result::Result<CasReceipt, HostFailure> {
            self.store.compare_exchange(record).await
        }
    }

    let root = std::env::temp_dir().join(format!(
        "noctium-journal-identical-attempts-{}-{}",
        std::process::id(),
        rand::random::<u64>()
    ));
    block_on(async {
        let open = || DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
        let first_store = open();
        let second_store = open();
        let (release, held) = oneshot::channel();
        let paused_store = HoldFirstAcknowledgement {
            store: &first_store,
            release: Cell::new(Some(held)),
        };
        let (mut first, mut first_host) = prepared_driver_fixture();
        let (mut second, mut second_host) = prepared_driver_fixture();
        assert!(
            first.record().private_bytes().unwrap() == second.record().private_bytes().unwrap()
        );
        let id = first.record().identity().attempt_id.clone();
        let chain = FakeChain::new();
        chain.submission.set(Submission::Broadcast);

        let first_submit = first.submit_once(&mut first_host, &chain, &paused_store);
        pin_mut!(first_submit);
        assert!(poll!(&mut first_submit).is_pending());
        assert_eq!(second_store.load(&id).await.unwrap().revision, 1);
        assert_eq!(
            second
                .submit_once(&mut second_host, &chain, &second_store)
                .await
                .unwrap(),
            Submission::Broadcast
        );

        release.send(()).unwrap();
        assert_eq!(first_submit.await.err(), Some(Error::Persistence));
        assert_eq!(chain.sent.borrow().len(), 1);
        let saved = second_store.load(&id).await.unwrap();
        assert_eq!(saved.revision, 2);
        assert!(saved.private_bytes == second.record().private_bytes().unwrap());
    });
    std::fs::remove_dir_all(root).unwrap();
}

#[cfg(feature = "localnet")]
#[test]
fn directory_journal_restart_stale_writer_conflict_and_private_permissions() {
    use crate::localnet::journal::DirectoryJournal;
    use std::time::Duration;
    let root = std::env::temp_dir().join(format!(
        "noctium-journal-test-{}-{}",
        std::process::id(),
        rand::random::<u64>()
    ));
    block_on(async {
        let store = DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
        let other = DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
        let chain = FakeChain::new();
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut ra = runtime('a', &address, "42");
        let mut a = SubmissionAttempt::new(tx, &"a".repeat(64), &mut ra).unwrap();
        a.submit_once(&mut ra, &chain, &store).await.unwrap();
        let mut stale = SubmissionAttempt::recover(&other, &"a".repeat(64))
            .await
            .unwrap();
        let mut rs = runtime('a', &address, "42");
        stale.restore_runtime(&mut rs).unwrap();
        a.observe_once(&mut ra, &chain, &store).await.unwrap();
        let cas = a.commit_private(&mut ra, &store, 1).await.unwrap();
        assert!(cas.committed);
        assert_eq!(other.revision("test").unwrap(), "r1");
        assert_eq!(
            other.private_value("test", "claims/used").unwrap().unwrap()["value"],
            "42"
        );
        let sent = chain.sent.borrow().len();
        assert_eq!(
            stale.submit_once(&mut rs, &chain, &other).await.err(),
            Some(Error::Persistence)
        );
        assert_eq!(chain.sent.borrow().len(), sent);
        drop((store, other));
        let store = DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
        let mut a = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        let mut ra = runtime('a', &address, "42");
        a.restore_runtime(&mut ra).unwrap();
        assert_eq!(
            a.commit_private(&mut ra, &store, 2).await.err(),
            Some(Error::Receipt)
        );
        a.observe_once(&mut ra, &chain, &store).await.unwrap();
        assert!(
            a.commit_private(&mut ra, &store, 2)
                .await
                .unwrap()
                .committed
        );
        assert_eq!(store.revision("test").unwrap(), "r1");
        let mut rb = runtime('b', &address, "43");
        let mut b = SubmissionAttempt::new(bound(), &"b".repeat(64), &mut rb).unwrap();
        b.submit_once(&mut rb, &chain, &store).await.unwrap();
        b.observe_once(&mut rb, &chain, &store).await.unwrap();
        assert!(
            !b.commit_private(&mut rb, &store, 3)
                .await
                .unwrap()
                .committed
        );
        assert_eq!(
            store.private_value("test", "claims/used").unwrap().unwrap()["value"],
            "42"
        );
        // Advance the namespace after both the commit and the conflict.
        // A new store handle must replay the original outcome and revision.
        let mut rc = runtime_at('c', &address, "44", "r1");
        let mut c = SubmissionAttempt::new(bound(), &"c".repeat(64), &mut rc).unwrap();
        c.submit_once(&mut rc, &chain, &store).await.unwrap();
        assert!(store.compare_exchange(c.record()).await.is_err());
        c.observe_once(&mut rc, &chain, &store).await.unwrap();
        assert!(
            c.commit_private(&mut rc, &store, 4)
                .await
                .unwrap()
                .committed
        );
        drop(store);
        let store = DirectoryJournal::new(&root, Duration::from_millis(100)).unwrap();
        for (record, committed) in [(a.record(), true), (b.record(), false)] {
            for field in ["transactionId", "journalDigest", "baseRevision"] {
                let mut crossed: RecoveryRecord =
                    serde_json::from_slice(&record.private_bytes().unwrap()).unwrap();
                match field {
                    "transactionId" => crossed.identity.transaction_id = "f".repeat(64),
                    "journalDigest" => crossed.identity.journal_digest = "f".repeat(64),
                    _ => crossed.identity.base_revision = "r2".into(),
                }
                assert!(store.compare_exchange(&crossed).await.is_err());
            }
            let replay = store.compare_exchange(record).await.unwrap();
            assert!(replay.identity == *record.identity());
            assert_eq!(replay.committed, committed);
            assert_eq!(replay.revision, "r1");
        }
        assert_eq!(store.revision("test").unwrap(), "r2");
        assert_eq!(
            store.private_value("test", "claims/used").unwrap().unwrap()["value"],
            "44"
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                std::fs::metadata(&root).unwrap().permissions().mode() & 0o777,
                0o700
            );
            assert_eq!(
                std::fs::metadata(root.join("state.json"))
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o600
            );
        }
        // The host directory authenticates the current record. Corruption is rejected,
        // without treating a self-hash from imported caller bytes as authentication.
        let mut state: serde_json::Value =
            serde_json::from_slice(&std::fs::read(root.join("state.json")).unwrap()).unwrap();
        state["attempts"][&"a".repeat(64)]["bytes"][0] = serde_json::json!(0);
        std::fs::write(root.join("state.json"), serde_json::to_vec(&state).unwrap()).unwrap();
        assert_eq!(
            SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .err(),
            Some(Error::Persistence)
        );
    });
    std::fs::remove_dir_all(root).unwrap();
}
