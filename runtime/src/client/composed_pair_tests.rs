use crate::localnet::journal::DirectoryJournal;
use std::{path::PathBuf, time::Duration};

const PAIRED_NAMESPACES: [&str; 2] = ["caller", "callee"];
const PAIRED_VALUES: [&str; 2] = ["11", "42"];

struct PairedDirectory(PathBuf);

impl PairedDirectory {
    fn new() -> Self {
        Self(std::env::temp_dir().join(format!(
            "noctium-composed-pair-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        )))
    }

    fn open(&self) -> DirectoryJournal {
        DirectoryJournal::new(&self.0, Duration::from_secs(1)).unwrap()
    }
}

impl Drop for PairedDirectory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn paired_ids() -> [String; 2] {
    ["a".repeat(64), "b".repeat(64)]
}

fn paired_runtimes() -> [host::Runtime; 2] {
    [
        pair_runtime(
            caller_address(),
            "claim",
            'a',
            PAIRED_NAMESPACES[0],
            Some(PAIRED_VALUES[0]),
        ),
        pair_runtime(
            callee_address(),
            "advance",
            'b',
            PAIRED_NAMESPACES[1],
            Some(PAIRED_VALUES[1]),
        ),
    ]
}

fn paired_attempt(tx: BoundTransaction) -> ComposedPair {
    let [caller_id, callee_id] = paired_ids();
    let [caller, callee] = paired_runtimes();
    ComposedPair::new(tx, &caller_id, caller, &callee_id, callee).unwrap()
}

async fn paired_recover(store: &DirectoryJournal, digest: &str) -> ComposedPair {
    let [caller_id, callee_id] = paired_ids();
    let [caller, callee] = paired_runtimes();
    ComposedPair::recover(store, &caller_id, caller, &callee_id, callee, digest)
        .await
        .unwrap()
}

fn paired_chain() -> ComposedChain {
    ComposedChain {
        inner: FakeChain::new(),
        observation: RefCell::new(None),
    }
}

fn paired_check_private(store: &DirectoryJournal, expected: [Option<&str>; 2]) {
    for (namespace, value) in PAIRED_NAMESPACES.into_iter().zip(expected) {
        let revision = if value.is_some() { "r1" } else { "r0" };
        assert_eq!(store.revision(namespace).unwrap(), revision);
        let stored = store.private_value(namespace, "claims/used").unwrap();
        assert_eq!(
            stored,
            value.map(|value| serde_json::json!({"type":"Native", "value":value}))
        );
    }
}

async fn paired_check_receipts(
    store: &DirectoryJournal,
    receipts: &[CasReceipt; 2],
    transaction_id: &str,
    outcomes: [bool; 2],
) {
    for ((id, reply), committed) in paired_ids().into_iter().zip(receipts).zip(outcomes) {
        assert_eq!(reply.identity.attempt_id, id);
        assert_eq!(reply.identity.transaction_id, transaction_id);
        assert_eq!(reply.identity.base_revision, "r0");
        assert_eq!(reply.revision, "r1");
        assert_eq!(reply.committed, committed);
        let stored = store.load(&id).await.unwrap();
        let record: RecoveryRecord = serde_json::from_slice(&stored.private_bytes).unwrap();
        assert_eq!(
            record.phase(),
            if committed {
                Phase::Committed
            } else {
                Phase::Conflicted
            }
        );
        let recorded = record.cas_receipt().unwrap();
        assert!(recorded.identity == reply.identity);
        assert_eq!(recorded.revision, reply.revision);
        assert_eq!(recorded.committed, reply.committed);
    }
    assert_ne!(
        receipts[0].identity.journal_digest,
        receipts[1].identity.journal_digest
    );
}

struct PairedLostReply<'a> {
    store: &'a DirectoryJournal,
    lose_attempt: String,
    exchanges: RefCell<Vec<String>>,
}

impl JournalStore for PairedLostReply<'_> {
    async fn load(&self, attempt_id: &str) -> std::result::Result<StoredRecord, HostFailure> {
        self.store.load(attempt_id).await
    }

    async fn persist(
        &self,
        record: &RecoveryRecord,
        expected_revision: Option<u64>,
    ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
        self.store.persist(record, expected_revision).await
    }

    async fn compare_exchange(
        &self,
        record: &RecoveryRecord,
    ) -> std::result::Result<CasReceipt, HostFailure> {
        let reply = self.store.compare_exchange(record).await?;
        let attempt_id = &reply.identity.attempt_id;
        self.exchanges.borrow_mut().push(attempt_id.clone());
        if *attempt_id == self.lose_attempt {
            assert!(reply.committed);
            return Err(HostFailure);
        }
        Ok(reply)
    }
}

#[test]
fn paired_one_submission_commits_both_journals_after_finality() {
    let directory = PairedDirectory::new();
    block_on(async {
        let store = directory.open();
        let chain = paired_chain();
        chain.inner.submission.set(Submission::Broadcast);
        let tx = composed_bound();
        let finalized = receipt(&tx);
        let native_bytes = tx.bytes().to_vec();
        let mut pair = paired_attempt(tx);
        assert_eq!(
            pair.submit_once(&chain, &store).await.unwrap(),
            Submission::Broadcast
        );
        assert_eq!(
            pair.submit_once(&chain, &store).await.err(),
            Some(Error::State)
        );
        assert_eq!(chain.inner.sent.borrow().as_slice(), [native_bytes]);
        paired_check_private(&store, [None, None]);
        chain.observation.replace(Some(Observation::Pending));
        let observed = pair.observe_and_commit(&chain, &store).await;
        assert!(observed.unwrap().is_none());
        paired_check_private(&store, [None, None]);
        for (observation, code) in [
            (Observation::Merged, "noctium_client_IncludedElsewhere"),
            (Observation::Superseded, "noctium_client_StateSuperseded"),
            (Observation::FailedInPart, "noctium_client_FailedInPart"),
            (
                Observation::ReportedExpired,
                "noctium_client_ReportedExpired",
            ),
        ] {
            chain.observation.replace(Some(observation));
            let observed = pair.observe_and_commit(&chain, &store).await;
            let error = observed.err().map(|error| error.to_string());
            assert_eq!(error.as_deref(), Some(code));
            paired_check_private(&store, [None, None]);
        }
        chain
            .observation
            .replace(Some(Observation::Finalized(finalized.clone())));
        let replies = pair
            .observe_and_commit(&chain, &store)
            .await
            .unwrap()
            .unwrap();
        paired_check_receipts(&store, &replies, &finalized.transaction_id, [true, true]).await;
        paired_check_private(&store, PAIRED_VALUES.map(Some));
        assert_eq!(chain.inner.sent.borrow().len(), 1);
    });
}

#[test]
fn paired_cold_recovery_replays_each_lost_cas_acknowledgement() {
    block_on(async {
        let ids = paired_ids();
        for (lost, id) in ids.iter().enumerate() {
            let directory = PairedDirectory::new();
            let chain = paired_chain();
            let tx = composed_bound();
            let transaction_id = tx.transaction_id().to_owned();
            let mut pair = paired_attempt(tx);
            let digest = pair.immutable_digest().unwrap();
            let store = directory.open();
            assert_eq!(
                pair.submit_once(&chain, &store).await.unwrap(),
                Submission::Uncertain
            );
            let lost_reply = PairedLostReply {
                store: &store,
                lose_attempt: id.clone(),
                exchanges: RefCell::new(Vec::new()),
            };
            assert_eq!(
                pair.observe_and_commit(&chain, &lost_reply).await.err(),
                Some(Error::Persistence)
            );
            assert_eq!(lost_reply.exchanges.borrow().as_slice(), &ids[..=lost]);
            drop(lost_reply);
            drop((pair, store));

            let store = directory.open();
            let callee_value = (lost == 1).then_some(PAIRED_VALUES[1]);
            paired_check_private(&store, [Some(PAIRED_VALUES[0]), callee_value]);
            let mut recovered = paired_recover(&store, &digest).await;
            assert_eq!(
                recovered.submit_once(&chain, &store).await.err(),
                Some(Error::State)
            );
            chain.observation.replace(Some(Observation::Pending));
            assert!(
                recovered
                    .observe_and_commit(&chain, &store)
                    .await
                    .unwrap()
                    .is_none()
            );
            paired_check_private(&store, [Some(PAIRED_VALUES[0]), callee_value]);
            let replies = recovered
                .observe_and_commit(&chain, &store)
                .await
                .unwrap()
                .unwrap();
            paired_check_receipts(&store, &replies, &transaction_id, [true, true]).await;
            paired_check_private(&store, PAIRED_VALUES.map(Some));
            assert_eq!(chain.inner.sent.borrow().len(), 1);
            drop((recovered, store));

            let store = directory.open();
            let mut terminal = paired_recover(&store, &digest).await;
            let replies = terminal
                .observe_and_commit(&chain, &store)
                .await
                .unwrap()
                .unwrap();
            paired_check_receipts(&store, &replies, &transaction_id, [true, true]).await;
            paired_check_private(&store, PAIRED_VALUES.map(Some));
            assert_eq!(chain.inner.sent.borrow().len(), 1);
        }
    });
}

#[test]
fn paired_cold_recovery_finishes_an_interrupted_rejection_without_chain_or_cas() {
    struct RejectionStore<'a> {
        store: &'a DirectoryJournal,
        refuse_attempt: Option<&'a str>,
    }

    impl JournalStore for RejectionStore<'_> {
        async fn load(&self, attempt_id: &str) -> std::result::Result<StoredRecord, HostFailure> {
            self.store.load(attempt_id).await
        }

        async fn persist(
            &self,
            record: &RecoveryRecord,
            expected_revision: Option<u64>,
        ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
            if record.phase() == Phase::Rejected
                && self.refuse_attempt == Some(record.identity().attempt_id.as_str())
            {
                return Err(HostFailure);
            }
            self.store.persist(record, expected_revision).await
        }

        async fn compare_exchange(
            &self,
            _: &RecoveryRecord,
        ) -> std::result::Result<CasReceipt, HostFailure> {
            panic!("rejection attempted private CAS");
        }
    }

    async fn check_phase(store: &DirectoryJournal, id: &str, phase: Phase) -> StoredRecord {
        let stored = store.load(id).await.unwrap();
        let record: RecoveryRecord = serde_json::from_slice(&stored.private_bytes).unwrap();
        assert_eq!(record.phase(), phase);
        assert!(record.cas_receipt().is_none());
        stored
    }

    block_on(async {
        let [caller_id, callee_id] = paired_ids();
        for rejected_during_submission in [true, false] {
            let directory = PairedDirectory::new();
            let store = directory.open();
            let chain = paired_chain();
            let mut pair = paired_attempt(composed_bound());
            let digest = pair.immutable_digest().unwrap();
            let interrupted = RejectionStore {
                store: &store,
                refuse_attempt: Some(&callee_id),
            };
            if rejected_during_submission {
                chain.inner.submission.set(Submission::Rejected);
                assert_eq!(
                    pair.submit_once(&chain, &interrupted).await.err(),
                    Some(Error::Persistence)
                );
            } else {
                chain.inner.submission.set(Submission::Broadcast);
                pair.submit_once(&chain, &interrupted).await.unwrap();
                chain.observation.replace(Some(Observation::Rejected));
                assert_eq!(
                    pair.observe_and_commit(&chain, &interrupted).await.err(),
                    Some(Error::Persistence)
                );
            }
            drop((pair, store));

            let caller_rejected_revision = {
                let store = directory.open();
                let caller = check_phase(&store, &caller_id, Phase::Rejected).await;
                check_phase(&store, &callee_id, Phase::Submitted).await;
                paired_check_private(&store, [None, None]);
                caller.revision
            };

            chain.observation.replace(Some(Observation::Pending));
            let mut terminal = None;
            for _ in 0..2 {
                let store = directory.open();
                let mut recovered = paired_recover(&store, &digest).await;
                let guard = RejectionStore {
                    store: &store,
                    refuse_attempt: None,
                };
                assert_eq!(
                    recovered.observe_and_commit(&chain, &guard).await.err(),
                    Some(Error::Rejected)
                );
                assert!(matches!(
                    chain.observation.borrow().as_ref(),
                    Some(Observation::Pending)
                ));
                assert_eq!(chain.inner.sent.borrow().len(), 1);
                paired_check_private(&store, [None, None]);
                let caller = check_phase(&store, &caller_id, Phase::Rejected).await;
                let callee = check_phase(&store, &callee_id, Phase::Rejected).await;
                let revisions = [caller.revision, callee.revision];
                assert_eq!(caller.revision, caller_rejected_revision);
                if let Some(previous) = terminal.replace(revisions) {
                    assert_eq!(revisions, previous);
                }
            }
        }
    });
}

#[test]
fn paired_stale_namespace_conflicts_independently_and_preserves_the_other_commit() {
    block_on(async {
        for (stale, namespace) in PAIRED_NAMESPACES.into_iter().enumerate() {
            let directory = PairedDirectory::new();
            let store = directory.open();
            let chain = paired_chain();
            let tx = composed_bound();
            let transaction_id = tx.transaction_id().to_owned();
            let mut pair = paired_attempt(composed_bound());
            let digest = pair.immutable_digest().unwrap();
            pair.submit_once(&chain, &store).await.unwrap();

            // Advance exactly one namespace with an independent, finalized private CAS.
            let winner_chain = paired_chain();
            let mut winner_runtime = pair_runtime(callee_address(), "advance", 'c', namespace, Some("43"));
            let mut winner =
                SubmissionAttempt::new_composed_callee(tx, &"c".repeat(64), &mut winner_runtime)
                    .unwrap();
            winner
                .submit_once(&mut winner_runtime, &winner_chain, &store)
                .await
                .unwrap();
            winner
                .observe_once(&mut winner_runtime, &winner_chain, &store)
                .await
                .unwrap();
            assert!(
                winner
                    .commit_private(&mut winner_runtime, &store, 1)
                    .await
                    .unwrap()
                    .committed
            );

            let mut expected = PAIRED_VALUES.map(Some);
            expected[stale] = Some("43");
            let mut outcomes = [true, true];
            outcomes[stale] = false;
            let replies = pair
                .observe_and_commit(&chain, &store)
                .await
                .unwrap()
                .unwrap();
            paired_check_receipts(&store, &replies, &transaction_id, outcomes).await;
            paired_check_private(&store, expected);
            drop((pair, store));

            let store = directory.open();
            let mut recovered = paired_recover(&store, &digest).await;
            let replies = recovered
                .observe_and_commit(&chain, &store)
                .await
                .unwrap()
                .unwrap();
            paired_check_receipts(&store, &replies, &transaction_id, outcomes).await;
            paired_check_private(&store, expected);
            assert_eq!(chain.inner.sent.borrow().len(), 1);
        }
    });
}
