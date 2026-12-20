mod pair_cas {
    use anyhow::{Result, anyhow, ensure};
    use serde_json::json;
    use std::{
        path::Path,
        sync::atomic::{AtomicBool, AtomicUsize, Ordering},
        time::Duration,
    };

    use crate::{
        client::{
            CasReceipt, HostFailure, JournalStore, RecoveryRecord, StoreAcknowledgement,
            StoredRecord,
        },
        localnet::journal::DirectoryJournal,
    };

    pub(super) struct PairJournal {
        directory: DirectoryJournal,
        exchanges: AtomicUsize,
        lose_reply: AtomicBool,
    }

    impl PairJournal {
        pub(super) fn open(root: &Path, lose_reply: bool) -> Result<Self> {
            let directory = DirectoryJournal::new(root, Duration::from_secs(1))
                .map_err(|_| anyhow!("could not open pair test journal"))?;
            Ok(Self {
                directory,
                exchanges: AtomicUsize::new(0),
                lose_reply: AtomicBool::new(lose_reply),
            })
        }

        pub(super) fn exchanges(&self) -> usize {
            self.exchanges.load(Ordering::Relaxed)
        }

        pub(super) fn check_private(&self, committed: bool) -> Result<()> {
            let revision = self
                .directory
                .revision("noctium")
                .map_err(|_| anyhow!("could not read pair private-state revision"))?;
            let value = self
                .directory
                .private_value("noctium", "cache/last")
                .map_err(|_| anyhow!("could not read pair private-state entry"))?;
            let expected_revision = if committed { "r1" } else { "r0" };
            let expected_value = committed.then(|| json!({"type":"UIntRange<256>", "value":"14"}));
            ensure!(
                revision == expected_revision,
                "wrong pair private-state revision"
            );
            ensure!(value == expected_value, "wrong pair private-state entry");
            Ok(())
        }
    }

    impl JournalStore for PairJournal {
        async fn load(&self, attempt_id: &str) -> Result<StoredRecord, HostFailure> {
            self.directory.load(attempt_id).await
        }

        async fn persist(
            &self,
            record: &RecoveryRecord,
            expected_revision: Option<u64>,
        ) -> Result<StoreAcknowledgement, HostFailure> {
            self.directory.persist(record, expected_revision).await
        }

        async fn compare_exchange(
            &self,
            record: &RecoveryRecord,
        ) -> Result<CasReceipt, HostFailure> {
            self.exchanges.fetch_add(1, Ordering::Relaxed);
            let receipt = self.directory.compare_exchange(record).await?;
            // Drop the reply after the directory has synced the write and receipt.
            if receipt.committed && self.lose_reply.swap(false, Ordering::Relaxed) {
                return Err(HostFailure);
            }
            Ok(receipt)
        }
    }

    #[cfg(unix)]
    #[test]
    fn pair_journal_checks_private_state_without_printing_values() -> Result<()> {
        use std::{
            fs,
            io::{Seek, Write},
            os::unix::fs::{DirBuilderExt, OpenOptionsExt},
            path::PathBuf,
        };

        struct JournalRoot(PathBuf);
        impl Drop for JournalRoot {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        let root = std::env::temp_dir()
            .canonicalize()?
            .join(format!("noctium-pair-journal-{}", rand::random::<u64>()));
        fs::DirBuilder::new().mode(0o700).create(&root)?;
        let root = JournalRoot(root);
        let store = PairJournal::open(&root.0, true)?;
        store.check_private(false)?;
        assert!(store.check_private(true).is_err());
        assert_eq!(store.exchanges(), 0);

        let mut state = fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .mode(0o600)
            .open(root.0.join("state.json"))?;
        let raw_state = json!({
            "version": 1,
            "attempts": {},
            "namespaces": {
                "noctium": {
                    "revision": 1,
                    "values": {"cache/last": {"type": "UIntRange<256>", "value": "14"}}
                }
            },
            "receipts": {}
        });
        state.write_all(&serde_json::to_vec(&raw_state)?)?;
        store.check_private(true)?;
        assert!(store.check_private(false).is_err());

        let mut wrong_state = raw_state;
        wrong_state["namespaces"]["noctium"]["values"]["cache/last"]["value"] =
            json!("unexpected-private-value");
        state.set_len(0)?;
        state.rewind()?;
        state.write_all(&serde_json::to_vec(&wrong_state)?)?;
        assert_eq!(
            store.check_private(true).unwrap_err().to_string(),
            "wrong pair private-state entry"
        );
        Ok(())
    }
}

use pair_cas::PairJournal;
