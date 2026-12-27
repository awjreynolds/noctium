mod pair_cas {
    use crate::refusal::refused;
    use anyhow::{Result, anyhow, bail, ensure};
    use serde_json::json;
    use std::{
        io::{self, Write},
        path::Path,
        sync::atomic::{AtomicBool, AtomicUsize, Ordering},
        time::{Duration, Instant},
    };

    use crate::{
        client::{
            CasReceipt, HostFailure, JournalStore, RecoveryRecord, StoreAcknowledgement,
            StoredRecord,
        },
        localnet::journal::DirectoryJournal,
    };

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub(super) enum PairCas {
        Acknowledge,
        DropReply,
        AwaitKill,
    }

    pub(super) struct PairJournal {
        directory: DirectoryJournal,
        exchanges: AtomicUsize,
        cas: PairCas,
        reply_dropped: AtomicBool,
    }

    impl PairJournal {
        pub(super) fn open(root: &Path, cas: PairCas) -> Result<Self> {
            let directory = DirectoryJournal::new(root, Duration::from_secs(1))
                .map_err(|_| anyhow!("could not open pair test journal"))?;
            Ok(Self {
                directory,
                exchanges: AtomicUsize::new(0),
                cas,
                reply_dropped: AtomicBool::new(false),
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

        fn signal_and_wait_for_kill(&self, output: impl Write, timeout: Duration) -> Result<()> {
            self.check_private(true)?;
            wait_after_sync(output, timeout)
        }
    }

    pub(super) fn wait_after_sync(mut output: impl Write, timeout: Duration) -> Result<()> {
        // Start a fresh line even if libtest has already printed the test name.
        writeln!(output, "\nNOCTIUM_PAIR_CAS_SYNCED {}", std::process::id())?;
        output.flush()?;
        drop(output);

        let deadline = Instant::now() + timeout;
        loop {
            let remaining = deadline.saturating_duration_since(Instant::now());
            if remaining.is_zero() {
                bail!("pair process survived the CAS kill checkpoint");
            }
            std::thread::park_timeout(remaining);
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
            // Interrupt only after the directory has synced the write and receipt.
            if receipt.committed {
                match self.cas {
                    PairCas::DropReply if !self.reply_dropped.swap(true, Ordering::Relaxed) => {
                        return Err(HostFailure);
                    }
                    PairCas::AwaitKill => {
                        self.signal_and_wait_for_kill(io::stdout().lock(), Duration::from_secs(60))
                            .expect("pair CAS kill checkpoint failed");
                    }
                    _ => {}
                }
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
        #[derive(Default)]
        struct Output {
            bytes: Vec<u8>,
            flushed: bool,
        }
        impl Write for Output {
            fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
                self.bytes.write(bytes)
            }

            fn flush(&mut self) -> io::Result<()> {
                self.flushed = true;
                Ok(())
            }
        }

        let store = PairJournal::open(&root.0, PairCas::AwaitKill)?;
        let mut output = Output::default();
        assert_eq!(
            store
                .signal_and_wait_for_kill(&mut output, Duration::ZERO)
                .unwrap_err()
                .to_string(),
            "wrong pair private-state revision"
        );
        assert!(output.bytes.is_empty());
        assert!(!output.flushed);
        store.check_private(false)?;
        refused(
            store.check_private(true),
            "wrong pair private-state revision",
        );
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
        refused(
            store.check_private(false),
            "wrong pair private-state revision",
        );
        assert_eq!(
            store
                .signal_and_wait_for_kill(&mut output, Duration::ZERO)
                .unwrap_err()
                .to_string(),
            "pair process survived the CAS kill checkpoint"
        );
        assert_eq!(
            output.bytes,
            format!("\nNOCTIUM_PAIR_CAS_SYNCED {}\n", std::process::id()).into_bytes()
        );
        assert!(output.flushed);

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

use pair_cas::{PairCas, PairJournal};
