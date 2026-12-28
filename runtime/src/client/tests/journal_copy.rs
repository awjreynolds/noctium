use super::*;
use crate::{localnet::journal::DirectoryJournal, native_client::restore_test_runtime};
use std::{fs, path::PathBuf, time::Duration};

struct Folder(PathBuf);

impl Folder {
    fn new() -> Self {
        Self(std::env::temp_dir().join(format!(
            "noctium-copy-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        )))
    }

    fn open(&self) -> DirectoryJournal {
        DirectoryJournal::new(&self.0, Duration::from_secs(2)).unwrap()
    }

    fn file(&self) -> PathBuf {
        self.0.join("state.json")
    }

    fn copy(&self) -> Self {
        let destination = Self::new();
        drop(destination.open());
        fs::copy(self.file(), destination.file()).unwrap();
        destination
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).expect("remove journal copy");
    }
}

#[test]
fn copied_unanswered_call_recovers_by_observation_once() {
    block_on(async {
        let chain = FakeChain::new();
        let id = "a".repeat(64);
        let (copy, context, transaction) = {
            let source = Folder::new();
            let (mut attempt, mut host) = prepared_call_driver_fixture();
            let context = serde_json::to_vec(&host.recovery_context().unwrap()).unwrap();
            let transaction = attempt.record().identity().transaction_id.clone();
            assert_eq!(
                attempt
                    .submit_once(&mut host, &chain, &source.open())
                    .await
                    .unwrap(),
                Submission::Uncertain
            );
            (source.copy(), context, transaction)
        };
        for (phase, refusal) in [
            (Phase::Uncertain, Error::State),
            (Phase::Committed, Error::Receipt),
        ] {
            let store = copy.open();
            let mut attempt = SubmissionAttempt::recover(&store, &id).await.unwrap();
            assert_eq!(attempt.record().identity().transaction_id, transaction);
            assert_eq!(attempt.phase().unwrap(), phase);
            let mut host = restore_test_runtime(&context, &attempt).unwrap();
            assert_eq!(
                attempt.commit_private(&mut host, &store, 1).await.err(),
                Some(refusal)
            );
            attempt
                .observe_once(&mut host, &chain, &store)
                .await
                .unwrap();
            assert!(
                attempt
                    .commit_private(&mut host, &store, 1)
                    .await
                    .unwrap()
                    .committed
            );
            assert_eq!(store.revision("test").unwrap(), "r1");
            assert_eq!(
                store.private_value("test", "claims/used").unwrap().unwrap()["value"],
                "11"
            );
            assert_eq!(chain.sent.borrow().len(), 1);
        }
    });
}

#[test]
fn damaged_copy_is_never_a_missing_attempt() {
    block_on(async {
        let source = Folder::new();
        let (mut attempt, mut host) = prepared_call_driver_fixture();
        let chain = FakeChain::new();
        attempt
            .submit_once(&mut host, &chain, &source.open())
            .await
            .unwrap();
        let id = &attempt.record().identity().attempt_id;
        let copy = source.copy();
        let bytes = fs::read(copy.file()).unwrap();
        let mut state: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
        let first = &mut state["attempts"][id]["bytes"][0];
        *first = serde_json::json!(first.as_u64().unwrap() ^ 1);
        for damaged in [
            bytes[..bytes.len() / 2].to_vec(),
            serde_json::to_vec(&state).unwrap(),
        ] {
            fs::write(copy.file(), &damaged).unwrap();
            let store = copy.open();
            assert!(!store.is_absent(id).await);
            assert!(matches!(store.load(id).await, Err(HostFailure)));
            assert_eq!(
                SubmissionAttempt::recover(&store, id).await.err(),
                Some(Error::Persistence)
            );
            assert_eq!(fs::read(copy.file()).unwrap(), damaged);
        }
        assert!(SubmissionAttempt::recover(&source.open(), id).await.is_ok());
    });
}
