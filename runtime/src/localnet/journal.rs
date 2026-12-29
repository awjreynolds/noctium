pub use super::live_project;
pub use super::store::DirectoryJournal;

pub mod project_session {
    pub use crate::localnet::project_session::*;
}

#[cfg(all(test, unix))]
mod tests {
    use super::{super::store::sync_directory, DirectoryJournal};
    use crate::client::{BoundTransaction, SubmissionAttempt, tests::prepared_driver_fixture};
    use crate::host;
    use crate::{
        client::{CasReceipt, JournalIdentity, JournalStore, RecoveryRecord},
        lifecycle::Phase,
    };
    use futures::executor::block_on;
    use std::{
        collections::BTreeMap,
        fs,
        path::{Path, PathBuf},
        time::{Duration, Instant},
    };
    use std::{
        ffi::CString,
        os::unix::{
            ffi::OsStrExt,
            fs::{PermissionsExt, symlink},
        },
    };
    fn temporary() -> PathBuf {
        std::env::temp_dir().join(format!(
            "noctium-journal-files-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        ))
    }

    struct TemporaryJournal(PathBuf);
    impl TemporaryJournal {
        fn open(&self) -> DirectoryJournal {
            DirectoryJournal::new(&self.0, Duration::from_secs(1)).unwrap()
        }
    }
    impl Drop for TemporaryJournal {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    const KEY: &str = "claims/used";

    async fn accepted_write(
        store: &DirectoryJournal,
        transaction: BoundTransaction,
        attempt: char,
        namespace: &str,
        base_revision: &str,
        value: &str,
    ) -> JournalIdentity {
        let attempt_id = attempt.to_string().repeat(64);
        let context = serde_json::from_value(serde_json::json!({
            "protocolVersion": 1,
            "attemptId": attempt_id,
            "namespace": namespace,
            "baseRevision": base_revision,
            "capabilities": [{
                "id": "store", "namespace": namespace, "keyPrefix": "claims/",
                "operations": [host::STAGE, host::CAS]
            }],
            "operations": [],
            "providers": [],
            "commitCapability": "store"
        }))
        .unwrap();
        let mut runtime = host::Runtime::new(
            context,
            &BTreeMap::new(),
            transaction.contract_address().into(),
            "claim".into(),
        )
        .unwrap();
        runtime
            .stage(host::Stage {
                abi_version: 1,
                operation: host::STAGE.into(),
                capability: "store".into(),
                key: KEY.into(),
                ty: "Native".into(),
                value: serde_json::json!(value),
            })
            .unwrap();
        runtime.execution_finished(true).unwrap();
        let prepared = SubmissionAttempt::new(transaction, &attempt_id, &mut runtime).unwrap();
        let mut revision = store
            .persist(prepared.record(), None)
            .await
            .unwrap()
            .revision;
        // Supply the store's normal durable phases directly. These tests exercise local
        // CAS and receipt retention with host-bound journals and fixture acceptance.
        let mut encoded = serde_json::to_value(prepared.record()).unwrap();
        for phase in ["Submitted", "Accepted"] {
            encoded["phase"] = serde_json::json!(phase);
            let record = serde_json::from_value(encoded.clone()).unwrap();
            revision = store
                .persist(&record, Some(revision))
                .await
                .unwrap()
                .revision;
        }
        prepared.record().identity().clone()
    }

    async fn exchange_saved(store: &DirectoryJournal, identity: &JournalIdentity) -> CasReceipt {
        let stored = store.load(&identity.attempt_id).await.unwrap();
        let record: RecoveryRecord = serde_json::from_slice(&stored.private_bytes).unwrap();
        assert!(record.identity() == identity);
        assert_eq!(record.phase(), Phase::AwaitingCas);
        store.compare_exchange(&record).await.unwrap()
    }

    fn check_receipt(receipt: &CasReceipt, identity: &JournalIdentity, committed: bool) {
        assert!(receipt.identity == *identity);
        assert_eq!(receipt.committed, committed);
        assert_eq!(receipt.revision, "r1");
    }

    fn check_value(store: &DirectoryJournal, namespace: &str, revision: &str, value: &str) {
        assert_eq!(store.revision(namespace).unwrap(), revision);
        assert_eq!(
            store.private_value(namespace, KEY).unwrap(),
            Some(serde_json::json!({"type": "Native", "value": value}))
        );
    }

    async fn accepted_pair(
        store: &DirectoryJournal,
    ) -> (BoundTransaction, JournalIdentity, JournalIdentity) {
        let transaction = prepared_driver_fixture().0.transaction();
        let caller = accepted_write(store, transaction.clone(), 'a', "caller", "r0", "11").await;
        let callee = accepted_write(store, transaction.clone(), 'b', "callee", "r0", "12").await;
        assert_eq!(caller.transaction_id, callee.transaction_id);
        assert_ne!(caller.attempt_id, callee.attempt_id);
        assert_ne!(caller.journal_digest, callee.journal_digest);
        (transaction, caller, callee)
    }

    #[test]
    fn a_reused_process_id_and_stale_private_files_do_not_block_the_journal() {
        let directory = TemporaryJournal(temporary());
        let store = directory.open();
        for sequence in 0..4_096 {
            let name = format!("write-{}-{sequence}", std::process::id());
            fs::write(directory.0.join(name), b"private").unwrap();
        }
        let protected = [
            "write-recovery.json",
            "write-0-1",
            "write-01-2",
            "write-1-02",
            "write-1-2-3",
            "write-+1-2",
            "write-1-+2",
            "write-4294967296-0",
            "write-1-18446744073709551616",
            "write-ABCDEF0123456789abcdef0123456788",
            "write-abcdef0123456789abcdef012345678",
            "write-abcdef0123456789abcdef01234567890",
        ];
        for name in protected {
            fs::write(directory.0.join(name), b"host recovery").unwrap();
        }
        fs::write(
            directory.0.join("write-abcdef0123456789abcdef0123456789"),
            b"private",
        )
        .unwrap();
        fs::create_dir(directory.0.join("write-directory")).unwrap();
        fs::write(directory.0.join("notes"), b"keep").unwrap();
        let (attempt, _) = prepared_driver_fixture();
        let saved = block_on(store.persist(attempt.record(), None));
        assert_eq!(saved.map(|ack| ack.revision).ok(), Some(1));
        let mut names: Vec<_> = fs::read_dir(&directory.0)
            .unwrap()
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect();
        for name in protected {
            assert_eq!(fs::read(directory.0.join(name)).unwrap(), b"host recovery");
        }
        names.retain(|name| !protected.contains(&name.as_str()));
        names.sort();
        assert_eq!(names, ["lock", "notes", "state.json", "write-directory"]);
    }

    #[test]
    fn recovery_tells_an_absent_record_from_an_unreadable_journal() {
        let directory = TemporaryJournal(temporary());
        let store = directory.open();
        let recover = |id: &str| {
            block_on(SubmissionAttempt::recover(&store, id))
                .err()
                .map(|error| error.to_string())
        };
        let id = "a".repeat(64);
        assert_eq!(recover(&id).as_deref(), Some("noctium_client_NoRecord"));
        let (attempt, _) = prepared_driver_fixture();
        block_on(store.persist(attempt.record(), None)).unwrap();
        assert_eq!(recover(&id), None);
        assert_eq!(
            recover(&"b".repeat(64)).as_deref(),
            Some("noctium_client_NoRecord")
        );
        fs::write(directory.0.join("state.json"), b"{").unwrap();
        assert_eq!(recover(&id).as_deref(), Some("noctium_client_Persistence"));
    }

    #[test]
    fn same_transaction_namespaces_recover_independent_commits() {
        let directory = TemporaryJournal(temporary());
        block_on(async {
            let store = directory.open();
            let (_, caller, callee) = accepted_pair(&store).await;
            // Lose the first response after the store has applied the batch.
            drop(exchange_saved(&store, &caller).await);
            drop(store);

            let store = directory.open();
            check_value(&store, "caller", "r1", "11");
            assert_eq!(store.revision("callee").unwrap(), "r0");
            assert!(store.private_value("callee", KEY).unwrap().is_none());
            check_receipt(&exchange_saved(&store, &caller).await, &caller, true);
            check_receipt(&exchange_saved(&store, &callee).await, &callee, true);
            drop(store);

            let store = directory.open();
            check_receipt(&exchange_saved(&store, &callee).await, &callee, true);
            check_receipt(&exchange_saved(&store, &caller).await, &caller, true);
            check_value(&store, "caller", "r1", "11");
            check_value(&store, "callee", "r1", "12");
        });
    }

    #[test]
    fn same_transaction_namespaces_recover_mixed_outcomes() {
        let directory = TemporaryJournal(temporary());
        block_on(async {
            let store = directory.open();
            let (transaction, caller, callee) = accepted_pair(&store).await;
            drop(exchange_saved(&store, &caller).await);
            drop(store);

            let store = directory.open();
            check_value(&store, "caller", "r1", "11");
            let competing =
                accepted_write(&store, transaction.clone(), 'c', "callee", "r0", "13").await;
            check_receipt(&exchange_saved(&store, &competing).await, &competing, true);
            check_receipt(&exchange_saved(&store, &caller).await, &caller, true);
            check_receipt(&exchange_saved(&store, &callee).await, &callee, false);
            check_value(&store, "callee", "r1", "13");

            let later = accepted_write(&store, transaction, 'd', "callee", "r1", "14").await;
            let later_receipt = exchange_saved(&store, &later).await;
            assert!(later_receipt.identity == later && later_receipt.committed);
            assert_eq!(later_receipt.revision, "r2");
            drop(store);

            let store = directory.open();
            check_receipt(&exchange_saved(&store, &callee).await, &callee, false);
            check_receipt(&exchange_saved(&store, &caller).await, &caller, true);
            check_value(&store, "caller", "r1", "11");
            check_value(&store, "callee", "r2", "14");
        });
    }

    fn fifo(path: &Path) {
        let path = CString::new(path.as_os_str().as_bytes()).unwrap();
        assert_eq!(unsafe { libc::mkfifo(path.as_ptr(), 0o600) }, 0);
    }
    #[test]
    fn links_fifos_and_nonregular_files_reject_without_blocking_or_external_creation() {
        let base = temporary();
        let store = DirectoryJournal::new(&base, Duration::from_millis(50)).unwrap();
        let external = base.with_extension("outside");
        for name in ["lock", "state.json"] {
            let path = base.join(name);
            symlink(&external, &path).unwrap();
            let start = Instant::now();
            assert!(store.revision("test").is_err());
            assert!(start.elapsed() < Duration::from_secs(1));
            assert!(!external.exists());
            fs::remove_file(&path).unwrap();
            fifo(&path);
            let start = Instant::now();
            assert!(store.revision("test").is_err());
            assert!(start.elapsed() < Duration::from_secs(1));
            fs::remove_file(&path).unwrap();
            fs::create_dir(&path).unwrap();
            assert!(store.revision("test").is_err());
            fs::remove_dir(&path).unwrap();
        }
        let root_link = base.with_extension("link");
        symlink(&external, &root_link).unwrap();
        assert!(DirectoryJournal::new(&root_link, Duration::from_millis(50)).is_err());
        fs::remove_file(&root_link).unwrap();
        symlink(&base, &root_link).unwrap();
        assert!(DirectoryJournal::new(&root_link, Duration::from_millis(50)).is_err());
        fs::remove_file(&root_link).unwrap();
        let root_fifo = base.with_extension("fifo");
        fifo(&root_fifo);
        assert!(DirectoryJournal::new(&root_fifo, Duration::from_millis(50)).is_err());
        fs::remove_file(root_fifo).unwrap();
        fs::remove_dir_all(base).unwrap();
    }
    #[test]
    fn fresh_nested_directories_are_private_and_synced_before_use() {
        let base = temporary();
        let root = base.join("first").join("journal");
        let store = DirectoryJournal::new(&root, Duration::from_millis(50)).unwrap();
        for path in [&base, &base.join("first"), &root] {
            assert_eq!(
                fs::metadata(path).unwrap().permissions().mode() & 0o777,
                0o700
            );
            sync_directory(path).unwrap();
        }
        assert_eq!(store.revision("test").unwrap(), "r0");
        // Provisioning never treats an existing link as a newly created directory.
        let link = base.join("linked-parent");
        symlink(base.join("first"), &link).unwrap();
        assert!(DirectoryJournal::new(&link.join("absent"), Duration::from_millis(50)).is_err());
        fs::remove_dir_all(base).unwrap();
    }
}
