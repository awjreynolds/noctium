//! Observation of one bound attempt through the loopback adapter's own RPC, metadata and scan.
use super::{
    ObservedSnapshot,
    error::Error,
    image::DEVELOPMENT_RUNTIME,
    inclusion::applied_report,
    journal,
    node::Node,
    stub_node::{AFTER, Block, Chain, Outcome, serve},
    submission::pool_submission,
};
use crate::{
    Db,
    client::{
        self, BLOCK_TIME_ERROR, BoundTransaction, ChainAdapter, FinalizedReceipt, JournalStore,
        NetworkPolicy, Observation, ObservationReport, OutcomeEvidence, Snapshot, Submission,
        SubmissionAttempt,
        tests::{merged_copy, prepared_driver_fixture, prepared_native_state_driver_fixture},
    },
    lifecycle::Phase,
};
use futures::executor::block_on;
use onchain_runtime::state::ContractState;
use std::{
    sync::{Arc, Mutex},
    time::Duration,
};

const TTL: u64 = 2_000_000_000;
/// The first head time that proves expiry.
const EXPIRED: u64 = TTL + BLOCK_TIME_ERROR as u64 + 1;

fn encoded(state: &ContractState<Db>) -> Vec<u8> {
    let mut bytes = Vec::new();
    serialize::tagged_serialize(state, &mut bytes).unwrap();
    bytes
}

fn node(transaction: &BoundTransaction, blocks: Vec<Option<Block>>, max_replay: u64) -> Node {
    let chain = Chain {
        genesis: transaction.policy().genesis.clone(),
        blocks,
        state: encoded(&ContractState::default()),
        ..Chain::default()
    };
    connect(transaction, &serve(Arc::new(Mutex::new(chain))), max_replay)
}

fn connect(transaction: &BoundTransaction, endpoint: &str, max_replay: u64) -> Node {
    let policy = transaction.policy().clone();
    let timeout = Duration::from_secs(10);
    Node::connect(endpoint, policy, timeout, 1024 * 1024, max_replay).unwrap()
}

fn transaction() -> BoundTransaction {
    let (attempt, _) = prepared_native_state_driver_fixture();
    let transaction = attempt.transaction();
    assert_eq!(transaction.after_height(), AFTER);
    let expired = |time| transaction.expired_at(time).unwrap();
    assert!(expired(EXPIRED) && !expired(EXPIRED - 1));
    transaction
}

/// Observe one transaction on a chain that finalized `blocks` after its snapshot.
fn observe(
    transaction: &BoundTransaction,
    blocks: Vec<Block>,
) -> std::result::Result<Observation, client::HostFailure> {
    let blocks = blocks.into_iter().map(Some).collect();
    block_on(node(transaction, blocks, 100).observe(transaction))
}

#[test]
fn only_the_listed_development_runtime_is_accepted() {
    let mut node = node(&transaction(), vec![], 100);
    let other = (node.runtime_code.clone(), node.metadata.fingerprint.clone());
    let code = DEVELOPMENT_RUNTIME.code.clone();
    let metadata = hex::decode(&DEVELOPMENT_RUNTIME.metadata).unwrap();
    for (code, metadata, expected) in [
        (code.clone(), metadata.clone(), Ok(())),
        (other.0.clone(), metadata, Err(Error::Metadata)),
        (code, other.1.clone(), Err(Error::Metadata)),
        (other.0, other.1, Err(Error::Metadata)),
    ] {
        node.runtime_code = code;
        node.metadata.fingerprint = metadata;
        assert_eq!(node.check_development_runtime(), expected);
    }
}

#[test]
fn an_absent_attempt_is_rejected_only_past_its_ttl_and_the_margin() {
    let transaction = transaction();
    for (now, rejected) in [
        (TTL * 1000 - 1, false),
        (TTL * 1000, false),
        ((TTL + 1) * 1000, false),
        // The last millisecond of the margin's final second.
        (EXPIRED * 1000 - 1, false),
        (EXPIRED * 1000, true),
    ] {
        let blocks = vec![Block::at(TTL - 60), Block::at_millis(now)];
        let observed = observe(&transaction, blocks).unwrap();
        assert_eq!(matches!(observed, Observation::Rejected), rejected, "{now}");
        assert_eq!(matches!(observed, Observation::Pending), !rejected, "{now}");
    }
}

#[test]
fn an_unread_extrinsic_keeps_an_expired_attempt_uncertain() {
    let transaction = transaction();
    let malformed = Block::at(TTL).with_native(b"not a transaction");
    let unread = [
        Block::at(TTL).with(vec![0xff; 9]),
        Block::at(TTL)
            .with_signed()
            .outcome([9; 32], Outcome::Applied),
        Block::at(TTL)
            .with_signed()
            .outcome([9; 32], Outcome::Partial),
        // A call that decodes but is no known ledger call, although the ledger applied it.
        Block::at(TTL)
            .with_wrapped(transaction.bytes())
            .outcome([9; 32], Outcome::Applied),
        Block::at(TTL)
            .with_wrapped(transaction.bytes())
            .outcome([9; 32], Outcome::Partial),
        Block::at(TTL).outcome([9; 32], Outcome::Applied),
        Block::at(TTL).with_unreadable_events(),
    ];
    for (block, reason) in unread
        .into_iter()
        .map(|block| (block, "noctium_localnet_Metadata"))
        .chain([(malformed, "noctium_localnet_State")])
    {
        let node = node(
            &transaction,
            vec![Some(block), Some(Block::at(EXPIRED))],
            100,
        );
        assert!(matches!(
            block_on(node.observe(&transaction)),
            Err(client::HostFailure)
        ));
        crate::refusal::refused(node.finalized_observation(&transaction), reason);
    }
    // An extrinsic that the ledger ignored cannot hold the intent.
    for ignored in [
        Block::at(TTL).with_signed(),
        Block::at(TTL).with_wrapped(transaction.bytes()),
    ] {
        let blocks = vec![Some(ignored), Some(Block::at(EXPIRED))];
        let observed = node(&transaction, blocks, 100).finalized_observation(&transaction);
        assert!(matches!(observed.unwrap(), Observation::Rejected));
    }
}

#[test]
fn an_incomplete_scan_never_rejects_an_expired_attempt() {
    let transaction = transaction();
    let early = || Some(Block::at(TTL));
    let late = || Some(Block::at(EXPIRED));
    let observe = |blocks, limit| block_on(node(&transaction, blocks, limit).observe(&transaction));
    let refused_scan = |blocks, limit, reason: &str| {
        let node = node(&transaction, blocks, limit);
        assert!(matches!(
            block_on(node.observe(&transaction)),
            Err(client::HostFailure)
        ));
        crate::refusal::refused(node.finalized_observation(&transaction), reason);
    };
    // The scan reaches the replay limit before a block that is too late for the attempt.
    refused_scan(vec![early(), early(), late()], 2, "noctium_localnet_Limit");
    assert!(matches!(
        observe(vec![early(), early(), late()], 3),
        Ok(Observation::Rejected)
    ));
    refused_scan(vec![early(), early(), early()], 2, "noctium_localnet_Limit");
    // The node does not have one block of the range.
    refused_scan(
        vec![early(), None, late()],
        100,
        "noctium_localnet_Response",
    );
    // The range has no block, or its head has no readable time.
    assert!(matches!(observe(vec![], 100), Ok(Observation::Pending)));
    assert!(matches!(
        observe(vec![early(), Some(Block::default())], 100),
        Ok(Observation::Pending)
    ));
}

#[test]
fn a_scan_ends_at_the_first_block_that_is_too_late_for_the_attempt() {
    let transaction = transaction();
    let landed = Block::at(TTL).with_deployment(&transaction, Outcome::Applied);
    let absent = Block::at(TTL);
    // Two blocks are enough. The larger limit covers the head too, but the scan ends before it.
    for (first, lands, limit) in [
        (landed.clone(), true, 2),
        (absent.clone(), false, 2),
        (landed, true, 100),
        (absent, false, 100),
    ] {
        let mut blocks = vec![Some(first), Some(Block::at(EXPIRED))];
        // The next batch of 40 blocks starts with one that the node does not have.
        blocks.resize(40, Some(Block::at(EXPIRED + 6)));
        blocks.push(None);
        blocks.push(Some(Block::at(EXPIRED + 12)));
        let chain = Arc::new(Mutex::new(Chain {
            genesis: transaction.policy().genesis.clone(),
            blocks,
            state: encoded(&ContractState::default()),
            ..Chain::default()
        }));
        let node = connect(&transaction, &serve(chain.clone()), limit);
        for upgraded_at in [None, Some(AFTER + 3)] {
            chain.lock().unwrap().upgraded_at = upgraded_at;
            match node.finalized_report(&transaction).unwrap() {
                ObservationReport::Finalized(receipt) => {
                    assert!(lands);
                    assert_eq!(receipt.height, AFTER + 1);
                    assert_eq!(receipt.finalized_height, AFTER + 42);
                }
                ObservationReport::Outcome(OutcomeEvidence::Expired { absence }) => {
                    assert!(!lands);
                    assert_eq!(absence.finalized_height, AFTER + 2);
                    assert_eq!(absence.finalized_hash, format!("{:064x}", AFTER + 2));
                    assert_eq!(absence.block_time, EXPIRED);
                }
                _ => panic!("unexpected report"),
            }
        }
        // A runtime change before the end of the scan leaves the attempt uncertain.
        for first in [AFTER + 1, AFTER + 2] {
            chain.lock().unwrap().upgraded_at = Some(first);
            crate::refusal::refused_in(
                format_args!("{first}"),
                node.finalized_report(&transaction),
                if first == AFTER + 1 {
                    "noctium_localnet_Network"
                } else {
                    "noctium_localnet_Metadata"
                },
            );
        }
    }
}

#[test]
fn other_runtime_code_is_refused_with_and_without_new_blocks() {
    let transaction = transaction();
    for blocks in [vec![], vec![Some(Block::at(TTL))]] {
        let chain = Arc::new(Mutex::new(Chain {
            genesis: transaction.policy().genesis.clone(),
            blocks,
            state: encoded(&ContractState::default()),
            ..Chain::default()
        }));
        let node = connect(&transaction, &serve(chain.clone()), 100);
        let report = node.finalized_report(&transaction).unwrap();
        assert!(matches!(report, ObservationReport::Pending));
        chain.lock().unwrap().recoded = true;
        crate::refusal::refused(
            node.finalized_report(&transaction),
            "noctium_localnet_Metadata",
        );
    }
}

#[test]
fn a_scan_that_reads_the_head_requires_the_finalized_hash() {
    let transaction = transaction();
    let landed = Block::at(TTL).with_deployment(&transaction, Outcome::Applied);
    for (last, fork_matters) in [
        // The last block read is the head, with and without the end of the attempt.
        (vec![Block::at(EXPIRED)], true),
        (vec![Block::at(TTL)], true),
        (vec![landed, Block::at(EXPIRED)], true),
        // The scan ends before the head, whose hash it never compares.
        (vec![Block::at(EXPIRED), Block::at(EXPIRED + 6)], false),
    ] {
        let chain = Arc::new(Mutex::new(Chain {
            genesis: transaction.policy().genesis.clone(),
            blocks: last.into_iter().map(Some).collect(),
            state: encoded(&ContractState::default()),
            ..Chain::default()
        }));
        let node = connect(&transaction, &serve(chain.clone()), 100);
        assert!(node.finalized_report(&transaction).is_ok());
        chain.lock().unwrap().forked_head = true;
        let forked = node.finalized_report(&transaction);
        if fork_matters {
            assert!(matches!(forked, Err(Error::Replay)));
        } else {
            forked.unwrap();
        }
    }
}

#[test]
fn a_scan_reads_forty_blocks_with_their_events_in_two_requests() {
    let transaction = transaction();
    let requests = |length: usize| {
        let chain = Arc::new(Mutex::new(Chain {
            genesis: transaction.policy().genesis.clone(),
            blocks: vec![Some(Block::at(TTL)); length],
            state: encoded(&ContractState::default()),
            ..Chain::default()
        }));
        let node = connect(&transaction, &serve(chain.clone()), 200);
        chain.lock().unwrap().requests = 0;
        let report = node.finalized_report(&transaction).unwrap();
        assert!(matches!(report, ObservationReport::Pending));

        chain.lock().unwrap().requests
    };
    let forty = requests(40);
    assert_eq!(requests(1), forty);
    assert_eq!(requests(80), forty + 2);
    assert_eq!(requests(120), forty + 4);
}

#[test]
fn a_landed_attempt_is_never_rejected_after_its_ttl() {
    let transaction = transaction();
    let landed = |outcome| {
        let block = Block::at(TTL).with_deployment(&transaction, outcome);
        vec![Block::at(TTL - 6), block, Block::at(EXPIRED)]
    };
    assert!(matches!(
        observe(&transaction, landed(Outcome::Applied)),
        Ok(Observation::Finalized(receipt)) if receipt.height == AFTER + 2
    ));
    assert!(matches!(
        observe(&transaction, landed(Outcome::Partial)),
        Ok(Observation::FailedInPart)
    ));
    // The exact bytes are in a block without a ledger outcome.
    assert!(matches!(
        observe(&transaction, landed(Outcome::None)),
        Ok(Observation::Pending)
    ));
    // This fixture binds a state that the chain does not hold at the end of the block.
    let superseded = prepared_driver_fixture().0.transaction();
    let block = Block::at(TTL).with_deployment(&superseded, Outcome::Applied);
    assert!(matches!(
        observe(&superseded, vec![block, Block::at(EXPIRED)]),
        Ok(Observation::Superseded)
    ));
}

#[test]
fn only_a_different_contract_state_is_reported_as_superseded() {
    let transaction = transaction();
    let block = Block::at(TTL).with_deployment(&transaction, Outcome::Applied);
    let Ok(Observation::Finalized(receipt)) = observe(&transaction, vec![block]) else {
        panic!("expected a finalized receipt")
    };
    let mut other_state = receipt.clone();
    other_state.contract_state.push(0);
    assert!(matches!(
        applied_report(&transaction, other_state),
        Ok(ObservationReport::Outcome(
            OutcomeEvidence::Superseded { .. }
        ))
    ));
    let changes: [fn(&mut FinalizedReceipt); 4] = [
        |receipt| receipt.transaction_id = "5".repeat(64),
        |receipt| receipt.chain.genesis = "5".repeat(64),
        |receipt| receipt.height = 0,
        |receipt| receipt.finalized_hash = "5".repeat(64),
    ];
    for change in changes {
        let mut wrong = receipt.clone();
        wrong.contract_state.push(0);
        change(&mut wrong);
        let refused = applied_report(&transaction, wrong);
        assert!(matches!(refused, Err(Error::ReceiptRejected(_))));
    }
}

#[test]
fn a_merged_intent_outranks_expiry() {
    let transaction = transaction();
    let merged = merged_copy(&transaction);
    let observe = |outcome| {
        let block = Block::at(TTL)
            .with_native(&merged)
            .outcome([9; 32], outcome);
        observe(&transaction, vec![block, Block::at(EXPIRED)]).unwrap()
    };
    assert!(matches!(observe(Outcome::Applied), Observation::Merged));
    assert!(matches!(observe(Outcome::Partial), Observation::Merged));
    assert!(matches!(observe(Outcome::None), Observation::Pending));
}

#[test]
fn a_refused_submission_asks_the_chain_for_the_transaction() {
    let transaction = transaction();
    let submit = |refusal, block| {
        let chain = Chain {
            genesis: transaction.policy().genesis.clone(),
            blocks: vec![Some(block)],
            state: encoded(&ContractState::default()),
            refusal,
            ..Chain::default()
        };
        let node = connect(&transaction, &serve(Arc::new(Mutex::new(chain))), 100);
        block_on(node.submit(&transaction)).unwrap()
    };
    let landed = || Block::at(TTL).with_deployment(&transaction, Outcome::Applied);
    assert_eq!(submit(1010, landed()), Submission::Broadcast);
    assert_eq!(submit(1010, Block::at(TTL)), Submission::Uncertain);
    assert_eq!(submit(1010, Block::at(EXPIRED)), Submission::Uncertain);
    assert_eq!(submit(-32603, landed()), Submission::Uncertain);
}

#[test]
fn a_refused_submission_counts_as_broadcast_only_if_the_pool_or_a_final_block_has_it() {
    const ALREADY_IN_THE_POOL: i64 = 1013;
    let transaction = transaction();
    let block = Block::at(TTL).with_deployment(&transaction, Outcome::Applied);
    let Ok(Observation::Finalized(receipt)) = observe(&transaction, vec![block]) else {
        panic!("expected a finalized receipt")
    };
    let partial = client::PartialReceipt {
        receipt: receipt.clone(),
        segments: Default::default(),
        entrypoint: vec![],
    };
    let accepted = || {
        [
            Observation::Finalized(receipt.clone()),
            Observation::Partial(partial.clone()),
        ]
    };
    let others = || {
        [
            Ok(Observation::Pending),
            Ok(Observation::Rejected),
            Ok(Observation::ReportedExpired),
            Ok(Observation::Superseded),
            Ok(Observation::FailedInPart),
            Ok(Observation::Merged),
            Err(Error::Replay),
        ]
    };
    for code in 1010..=1016 {
        for observation in accepted() {
            let submission = pool_submission(Some(code), || Ok(observation));
            assert_eq!(submission, Submission::Broadcast, "{code}");
        }
        let expected = if code == ALREADY_IN_THE_POOL {
            Submission::Broadcast
        } else {
            Submission::Uncertain
        };
        for (case, observed) in others().into_iter().enumerate() {
            let submission = pool_submission(Some(code), || observed);
            assert_eq!(submission, expected, "{code}, case {case}");
        }
    }
    for code in [None, Some(-32603), Some(1009), Some(1017)] {
        for observation in accepted() {
            let submission = pool_submission(code, || Ok(observation));
            assert_eq!(submission, Submission::Uncertain, "{code:?}");
        }
    }
}

#[test]
fn generated_client_submission_replies_match_native_journal_acknowledgements() {
    use crate::native_client::tests::{begin_submission, submit_with_reply};

    let replies: serde_json::Value = serde_json::from_str(include_str!(
        "../../../sdk/typescript/test/submission-replies.json"
    ))
    .unwrap();
    let known = pool_submission(Some(1013), || Ok(Observation::Pending));
    for (name, outcome, phase, revision) in [
        ("alreadyKnown", known, Phase::Submitted, 2),
        ("lost", Submission::Uncertain, Phase::Uncertain, 3),
    ] {
        let driver = submit_with_reply(begin_submission(), outcome, phase, revision);
        let status = driver.status();
        for field in ["status", "phase", "durableAcknowledged"] {
            assert_eq!(status[field], replies[name][field], "{name} {field}");
        }
    }
}

struct JournalDirectory(std::path::PathBuf);
impl Drop for JournalDirectory {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

/// The adapter behind a fixed snapshot, because the stub has no genesis state to replay.
struct Snapshotted(Node, NetworkPolicy);
impl ChainAdapter for Snapshotted {
    async fn snapshot(&self) -> std::result::Result<Snapshot, client::HostFailure> {
        Ok(crate::native_client::tests::test_snapshot(self.1.clone()))
    }
    async fn submit(
        &self,
        transaction: &BoundTransaction,
    ) -> std::result::Result<Submission, client::HostFailure> {
        self.0.submit(transaction).await
    }
    async fn observe(
        &self,
        transaction: &BoundTransaction,
    ) -> std::result::Result<Observation, client::HostFailure> {
        self.0.observe(transaction).await
    }
}

#[test]
fn an_expired_attempt_becomes_durably_rejected() {
    let name = format!("noctium-expired-attempt-{}", rand::random::<u64>());
    let directory = JournalDirectory(std::env::temp_dir().join(name));
    let store = journal::DirectoryJournal::new(&directory.0, Duration::from_secs(1)).unwrap();
    let (mut attempt, mut runtime) = prepared_native_state_driver_fixture();
    let transaction = attempt.transaction();
    let chain = Arc::new(Mutex::new(Chain {
        genesis: transaction.policy().genesis.clone(),
        blocks: vec![Some(Block::at(TTL))],
        state: encoded(&ContractState::default()),
        refusal: 1010,
        ..Chain::default()
    }));
    let node = connect(&transaction, &serve(chain.clone()), 100);
    let node = Snapshotted(node, transaction.policy().clone());
    let id = "a".repeat(64);
    block_on(async {
        let submitted = attempt.submit_once(&mut runtime, &node, &store).await;
        assert_eq!(submitted, Ok(Submission::Uncertain));
        let observed = attempt.observe_once(&mut runtime, &node, &store).await;
        assert!(observed.unwrap().is_none());
        assert_eq!(attempt.phase(), Ok(Phase::Uncertain));
        chain.lock().unwrap().blocks.push(Some(Block::at(EXPIRED)));
        // The node's finalized hash is not its canonical block at that height.
        let saved = store.load(&id).await.unwrap();
        chain.lock().unwrap().forked_head = true;
        let observed = attempt.observe_once(&mut runtime, &node, &store).await;
        assert_eq!(observed.err(), Some(client::Error::Uncertain));
        assert_eq!(attempt.phase(), Ok(Phase::Uncertain));
        let unchanged = store.load(&id).await.unwrap();
        assert_eq!(unchanged.private_bytes, saved.private_bytes);
        assert_eq!(unchanged.revision, saved.revision);
        chain.lock().unwrap().forked_head = false;
        let observed = attempt.observe_once(&mut runtime, &node, &store).await;
        assert_eq!(observed.err(), Some(client::Error::Rejected));
        assert!(store.load(&id).await.is_ok());
        let recovered = SubmissionAttempt::recover(&store, &id).await.unwrap();
        assert_eq!(recovered.phase(), Ok(Phase::Rejected));
        let commit = attempt.commit_private(&mut runtime, &store, 1).await;
        crate::refusal::refused(commit, "noctium_client_State");
    });
    assert_eq!(store.private_value("test", "claims/used").unwrap(), None);
}

#[test]
fn observed_inclusion_and_snapshot_follow_one_client_and_one_committed_receipt() {
    use crate::{
        artifacts::ContractBundleSet,
        bundles::Fixture,
        client::{ObservedReceipt, tests::prepared_deployment_fixture},
        proof::{WitnessContractTarget, key_check_tests::k9},
    };
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("claim", 2)]);
    let target = WitnessContractTarget::from_state_config(
        ContractBundleSet::new(vec![fixture.verified("claim")]).unwrap(),
        br#"{"state":{}}"#,
        TTL,
        &mut rand::rngs::OsRng,
    )
    .unwrap();
    let operation = target.operation("claim", &k9().1, TTL).unwrap();
    let Some(ledger::structure::ContractAction::Deploy(deployment)) = target
        .deployment_intent_for_test()
        .actions
        .iter_deref()
        .next()
    else {
        unreachable!()
    };
    let (mut attempt, mut runtime) = prepared_deployment_fixture((**deployment).clone());
    let tx = attempt.transaction();
    let chain = Arc::new(Mutex::new(Chain {
        genesis: tx.policy().genesis.clone(),
        blocks: vec![
            Some(Block::at(TTL - 6)),
            Some(Block::at(TTL).with_deployment(&tx, Outcome::Applied)),
            Some(Block::at(TTL + 6)),
            Some(Block::at(TTL + 12)),
        ],
        state: tx.expected_state().to_owned(),
        ..Chain::default()
    }));
    let endpoint = serve(chain);
    let adapter = Snapshotted(connect(&tx, &endpoint, 100), tx.policy().clone());
    let other = connect(&tx, &endpoint, 100);
    let directory = JournalDirectory(
        std::env::temp_dir().join(format!("noctium-observed-{}", rand::random::<u64>())),
    );
    let store = journal::DirectoryJournal::new(&directory.0, Duration::from_secs(1)).unwrap();
    let inclusion = block_on(async {
        attempt
            .submit_once(&mut runtime, &adapter, &store)
            .await
            .unwrap();
        let Some(ObservedReceipt::Full(inclusion)) = adapter
            .0
            .observe_attempt_once(&mut attempt, &mut runtime, &store)
            .await
            .unwrap()
        else {
            unreachable!()
        };
        assert_eq!(
            attempt.committed_contract_state(&target, &inclusion).err(),
            Some(client::Error::State)
        );
        attempt
            .commit_private(&mut runtime, &store, 1)
            .await
            .unwrap();
        inclusion
    });
    let current = attempt
        .committed_contract_state(&target, &inclusion)
        .unwrap();
    for change in [
        |receipt: &mut FinalizedReceipt| receipt.height += 1,
        |receipt: &mut FinalizedReceipt| receipt.finalized_height += 1,
        |receipt: &mut FinalizedReceipt| receipt.block_hash = "b".repeat(64),
        |receipt: &mut FinalizedReceipt| receipt.finalized_hash = "c".repeat(64),
        |receipt: &mut FinalizedReceipt| receipt.extrinsic_index += 1,
    ] {
        let mut changed = inclusion.clone();
        change(Arc::make_mut(&mut changed.receipt));
        tx.check_receipt(&changed).unwrap();
        assert_eq!(
            attempt.committed_contract_state(&target, &changed).err(),
            Some(client::Error::Receipt)
        );
    }
    let mut recovered = block_on(SubmissionAttempt::recover(
        &store,
        &attempt.record().identity().attempt_id,
    ))
    .unwrap();
    assert_eq!(
        recovered
            .committed_contract_state(&target, &inclusion)
            .err(),
        Some(client::Error::Receipt)
    );
    let Some(ObservedReceipt::Full(foreign)) =
        block_on(other.observe_attempt_once(&mut recovered, &mut runtime, &store)).unwrap()
    else {
        unreachable!()
    };
    assert!(*inclusion == *foreign);
    recovered
        .committed_contract_state(&target, &foreign)
        .unwrap();
    assert_eq!(
        attempt.committed_contract_state(&target, &foreign).err(),
        Some(client::Error::Receipt)
    );
    let mut snapshot = crate::native_client::tests::test_snapshot(tx.policy().clone());
    snapshot.state.contract = snapshot
        .state
        .contract
        .insert(deployment.address(), deployment.initial_state.clone());
    let mut observed = ObservedSnapshot {
        observer: adapter.0.observer.clone(),
        snapshot,
    };
    for (height, hash, expected) in [
        (inclusion.height - 1, "d".repeat(64), false),
        (inclusion.height, inclusion.block_hash.clone(), true),
        (inclusion.height, "d".repeat(64), false),
        (
            inclusion.finalized_height,
            inclusion.finalized_hash.clone(),
            true,
        ),
        (inclusion.finalized_height, "d".repeat(64), false),
        (inclusion.finalized_height + 1, "d".repeat(64), true),
    ] {
        observed.snapshot.height = height;
        observed.snapshot.finalized_hash = hash;
        assert_eq!(
            operation.finalized_data(&current, &observed).err(),
            (!expected).then_some(crate::proof::Error::BindingMismatch),
            "height {height}, hash {}",
            observed.finalized_hash
        );
    }
    observed.observer = other.observer;
    assert_eq!(
        operation.finalized_data(&current, &observed).err(),
        Some(crate::proof::Error::BindingMismatch)
    );
}
