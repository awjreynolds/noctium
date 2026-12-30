use super::public_reference::MAX_REFERENCE_STATE;
use super::*;
use crate::refusal::refused;
use base_crypto::{hash::HashOutput, time::Timestamp};
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::{ContractDeploy, LedgerState};
use onchain_runtime::{context::BlockContext, state::ContractState};
use rand::{Rng, SeedableRng, rngs::StdRng};
use std::{
    cell::{Cell, RefCell},
    collections::BTreeMap,
};
use storage::arena::Sp;

#[cfg(all(feature = "localnet", unix))]
include!("competing_attempts.rs");

#[cfg(all(feature = "localnet", unix))]
pub(crate) mod forked_child;

#[cfg(all(feature = "localnet", unix))]
mod journal_copy;

mod recorded_composition;

#[cfg(all(feature = "localnet", unix))]
pub(crate) mod project_session;

#[cfg(feature = "localnet")]
include!("shielded_offers.rs");

mod composed_callee {
    include!("composed_callee.rs");
}

mod host_journal {
    include!("host_journal.rs");
}

fn policy() -> NetworkPolicy {
    NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: "1".repeat(64),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 10u128.pow(18),
    }
}
fn chain_identity() -> ChainIdentity {
    let p = policy();
    ChainIdentity {
        network_id: p.network_id,
        genesis: p.genesis,
        spec_version: p.spec_version,
        transaction_version: p.transaction_version,
        profile: p.profile,
    }
}
// A real native deployment encoding supports lifecycle tests. Acceptance here is a
// controlled host report, supplemented by the opt-in real-node integration test.
fn bound() -> BoundTransaction {
    bound_deployment(ContractDeploy {
        initial_state: ContractState::<Db>::default(),
        nonce: HashOutput([3; 32]),
    })
}
fn bound_deployment(deploy: ContractDeploy<Db>) -> BoundTransaction {
    let mut rng = StdRng::from_seed([7; 32]);
    let address = hex::encode(deploy.address().0.0);
    let contract: ProvedNativeIntent = Intent {
        actions: vec![ContractAction::Deploy(Sp::new(deploy))].into(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rng.r#gen(),
        ttl: Timestamp::from_secs(2_000_000_000),
    };
    let sealed = crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, contract).seal(rng);
    let Transaction::Standard(stx) = &sealed else {
        unreachable!()
    };
    let intent_id = hex::encode(
        stx.intents
            .get(&CONTRACT_SEGMENT)
            .unwrap()
            .erase_proofs()
            .erase_signatures()
            .intent_hash(CONTRACT_SEGMENT)
            .0
            .0,
    );
    BoundTransaction {
        finalized_hash: None,
        data: BoundData {
            policy: policy(),
            transaction_id: hex::encode(sealed.transaction_hash().0.0),
            transaction: encode(&sealed).unwrap(),
            intent_id,
            contract_address: address,
            event: ContractEvent::Deploy,
            expected_state: vec![1, 2, 3],
            checkpoint: None,
            call_counts: BTreeMap::new(),
            secondary_states: BTreeMap::new(),
            after_height: 20,
        },
    }
}
fn runtime(attempt: char, address: &str, value: &str) -> host::Runtime {
    runtime_at(attempt, address, value, "r0")
}
fn runtime_at(attempt: char, address: &str, value: &str, base: &str) -> host::Runtime {
    runtime_for_entrypoint(attempt, address, "claim", value, base)
}
fn runtime_for_entrypoint(
    attempt: char,
    address: &str,
    entrypoint: &str,
    value: &str,
    base: &str,
) -> host::Runtime {
    let context = serde_json::from_value(serde_json::json!({"protocolVersion":1,"namespace":"test","baseRevision":base,"attemptId":attempt.to_string().repeat(64),"capabilities":[{"id":"store","namespace":"test","keyPrefix":"claims/","operations":[host::STAGE,host::CAS]}],"operations":[],"providers":[],"commitCapability":"store"})).unwrap();
    let mut runtime =
        host::Runtime::new(context, &BTreeMap::new(), address.into(), entrypoint.into()).unwrap();
    runtime
        .stage(host::Stage {
            abi_version: 1,
            operation: host::STAGE.into(),
            capability: "store".into(),
            key: "claims/used".into(),
            ty: "Native".into(),
            value: serde_json::json!(value),
        })
        .unwrap();
    runtime.execution_finished(true).unwrap();
    runtime
}
/// A valid sealed transaction that shares no intent with any fixture call.
pub(crate) fn unrelated_transaction() -> SealedTransaction {
    let mut rng = StdRng::from_seed([8; 32]);
    let deploy = ContractDeploy {
        initial_state: ContractState::<Db>::default(),
        nonce: HashOutput([4; 32]),
    };
    let other: ProvedNativeIntent = Intent {
        actions: vec![ContractAction::Deploy(Sp::new(deploy))].into(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rng.r#gen(),
        ttl: Timestamp::from_secs(2_000_000_000),
    };
    crate::funding::one_intent("undeployed", 3, other).seal(rng)
}
/// The bound transaction merged with an unrelated deployment by another party.
pub(crate) fn merged_copy(transaction: &BoundTransaction) -> Vec<u8> {
    let own: SealedTransaction = tagged_deserialize(transaction.bytes()).unwrap();
    encode(&own.merge(&unrelated_transaction()).unwrap()).unwrap()
}
pub(crate) fn prepared_driver_fixture() -> (SubmissionAttempt, host::Runtime) {
    prepared_driver_fixture_for(bound())
}
pub(crate) fn prepared_call_driver_fixture() -> (SubmissionAttempt, host::Runtime) {
    prepared_driver_fixture_for(synthetic_public_call_reference().bound_view())
}
pub(crate) fn prepared_native_state_driver_fixture() -> (SubmissionAttempt, host::Runtime) {
    let mut transaction = bound();
    transaction.data.expected_state = encode(&ContractState::<Db>::default()).unwrap();
    prepared_driver_fixture_for(transaction)
}
pub(crate) fn prepared_deployment_fixture(
    deployment: ContractDeploy<Db>,
) -> (SubmissionAttempt, host::Runtime) {
    let bytes = encode(&deployment.initial_state).unwrap();
    let mut transaction = bound_deployment(deployment);
    transaction.data.expected_state = bytes;
    prepared_driver_fixture_for(transaction)
}
fn prepared_driver_fixture_for(bound: BoundTransaction) -> (SubmissionAttempt, host::Runtime) {
    let mut runtime = runtime('a', bound.contract_address(), "11");
    let attempt = SubmissionAttempt::new(bound, &"a".repeat(64), &mut runtime).unwrap();
    (attempt, runtime)
}
pub(crate) fn committed_driver_fixture()
-> (SubmissionAttempt, host::Runtime, Vec<u8>, FinalizedReceipt) {
    let mut bound = bound();
    bound.data.expected_state = encode(&ContractState::<Db>::default()).unwrap();
    let mut runtime = runtime('a', bound.contract_address(), "11");
    let mut attempt = SubmissionAttempt::new(bound, &"a".repeat(64), &mut runtime).unwrap();
    let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
    let finalized = receipt(&attempt.transaction());
    let chain = FakeChain::new();
    let store = MemoryStore::default();
    block_on(async {
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        attempt
            .observe_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        assert!(
            attempt
                .commit_private(&mut runtime, &store, 1)
                .await
                .unwrap()
                .committed
        );
    });
    (attempt, runtime, context, finalized)
}
struct FakeChain {
    state: LedgerState<Db>,
    identity: RefCell<ChainIdentity>,
    submission: Cell<Submission>,
    sent: RefCell<Vec<Vec<u8>>>,
    partial: RefCell<Option<PartialReceipt>>,
    unaccepted: Cell<Option<fn() -> Observation>>,
    block: BlockContext,
}
impl FakeChain {
    fn new() -> Self {
        Self {
            state: LedgerState::new("undeployed"),
            identity: RefCell::new(chain_identity()),
            submission: Cell::new(Submission::Uncertain),
            sent: RefCell::new(Vec::new()),
            partial: RefCell::new(None),
            unaccepted: Cell::new(None),
            block: BlockContext::default(),
        }
    }
}
fn receipt(tx: &BoundTransaction) -> FinalizedReceipt {
    FinalizedReceipt {
        chain: chain_identity(),
        block_hash: "2".repeat(64),
        height: 21,
        finalized_hash: "3".repeat(64),
        finalized_height: 22,
        extrinsic_hash: "4".repeat(64),
        extrinsic_index: 2,
        transaction_id: tx.transaction_id().into(),
        intent_id: tx.intent_id().into(),
        contract_address: tx.contract_address().into(),
        event: tx.event(),
        contract_state: tx.expected_state().to_vec(),
        secondary_states: tx.secondary_states().clone(),
    }
}
fn synthetic_public_call_transaction() -> Vec<u8> {
    synthetic_call_to(Default::default(), 8)
}
fn synthetic_call_to(address: ContractAddress, seed: u8) -> Vec<u8> {
    use ledger::structure::{ContractCall, ProofVersioned};
    use onchain_runtime::{state::EntryPointBuf, transcript::Transcript};
    use transient_crypto::{curve::Fr, proofs::Proof};

    let mut rng = StdRng::from_seed([seed; 32]);
    let transcript = || {
        Sp::new(Transcript {
            gas: Default::default(),
            effects: Default::default(),
            program: vec![Op::Ckpt].into(),
            version: None,
        })
    };
    let call = ContractCall {
        address,
        entry_point: EntryPointBuf(b"claim".to_vec()),
        guaranteed_transcript: Some(transcript()),
        fallible_transcript: Some(transcript()),
        communication_commitment: Fr::from(0u64),
        proof: ProofVersioned::V4(Proof::from_bytes(Vec::new())),
    };
    let intent = Intent {
        actions: vec![ContractAction::Call(Sp::new(call))].into(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rng.r#gen(),
        ttl: Timestamp::from_secs(2_000_000_000),
    };
    let sealed = crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, intent).seal(rng);
    encode(&sealed).unwrap()
}
pub(crate) fn synthetic_public_call_reference() -> PublicTransactionReference {
    let transaction = synthetic_public_call_transaction();
    PublicTransactionReference::from_bytes(policy(), &transaction, 20, &[1, 2, 3]).unwrap()
}
pub(crate) async fn guarded_restart(
    tx: BoundTransaction,
    attempt_id: &str,
    mut runtime: host::Runtime,
    journal: &serde_json::Value,
) {
    use crate::native_client::restore_test_runtime;

    let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
    let chain = FakeChain::new();
    let store = MemoryStore::default();
    let mut attempt = SubmissionAttempt::new(tx, attempt_id, &mut runtime).unwrap();
    assert_eq!(runtime.private_journal().unwrap(), *journal);
    assert_eq!(
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap(),
        Submission::Uncertain
    );
    drop((attempt, runtime));

    let mut recovered = SubmissionAttempt::recover(&store, attempt_id)
        .await
        .unwrap();
    // An exact parent key alone does not cover the nested write.
    let mut exact_only: serde_json::Value = serde_json::from_slice(&context).unwrap();
    for grant in exact_only["context"]["capabilities"]
        .as_array_mut()
        .unwrap()
    {
        if grant["id"] == "private" {
            grant["keyPrefix"] = serde_json::json!("guarded");
        }
    }
    assert!(matches!(
        restore_test_runtime(&serde_json::to_vec(&exact_only).unwrap(), &recovered),
        Err(Error::Identity)
    ));
    let mut restored = restore_test_runtime(&context, &recovered).unwrap();
    assert_eq!(restored.public_status()["phase"], "uncertain");
    assert_eq!(restored.private_journal().unwrap(), *journal);
    assert!(restored.typed_registry().is_some());
    assert_eq!(
        recovered
            .commit_private(&mut restored, &store, 8)
            .await
            .err(),
        Some(Error::State)
    );
    assert_eq!(store.cas_calls.get(), 0);
    chain.submission.set(Submission::Broadcast);
    recovered
        .submit_once(&mut restored, &chain, &store)
        .await
        .unwrap();
    assert_eq!(chain.sent.borrow().len(), 2);
    assert_eq!(chain.sent.borrow()[0], chain.sent.borrow()[1]);
    recovered
        .observe_once(&mut restored, &chain, &store)
        .await
        .unwrap();
    assert_eq!(restored.private_journal().unwrap(), *journal);

    // Lose the terminal record after the store has applied its first CAS.
    store.fail_committed_persist.set(true);
    assert_eq!(
        recovered
            .commit_private(&mut restored, &store, 8)
            .await
            .err(),
        Some(Error::Persistence)
    );
    assert_eq!(store.applies.get(), 1);
    assert_eq!(restored.private_arguments().unwrap()["journal"], *journal);
    drop((recovered, restored));

    let mut retry = SubmissionAttempt::recover(&store, attempt_id)
        .await
        .unwrap();
    let mut restored = restore_test_runtime(&context, &retry).unwrap();
    assert_eq!(restored.private_journal().unwrap(), *journal);
    assert_eq!(
        retry.commit_private(&mut restored, &store, 9).await.err(),
        Some(Error::Receipt)
    );
    retry
        .observe_once(&mut restored, &chain, &store)
        .await
        .unwrap();
    let receipt = retry
        .commit_private(&mut restored, &store, 9)
        .await
        .unwrap();
    assert!(receipt.committed);
    assert_eq!(receipt.identity.journal_digest, journal["journalDigest"]);
    assert_eq!(restored.public_status()["phase"], "committed");
    assert_eq!(store.cas_calls.get(), 2);
    assert_eq!(store.applies.get(), 1);
    assert_eq!(chain.sent.borrow().len(), 2);
}

impl ChainAdapter for FakeChain {
    async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
        Ok(Snapshot {
            chain: self.identity.borrow().clone(),
            finalized_hash: "2".repeat(64),
            height: 20,
            state: self.state.clone(),
            block: self.block.clone(),
        })
    }
    async fn submit(&self, tx: &BoundTransaction) -> std::result::Result<Submission, HostFailure> {
        self.sent.borrow_mut().push(tx.bytes().to_vec());
        Ok(self.submission.get())
    }
    async fn observe(
        &self,
        tx: &BoundTransaction,
    ) -> std::result::Result<Observation, HostFailure> {
        if let Some(observation) = self.unaccepted.get() {
            return Ok(observation());
        }
        Ok(self
            .partial
            .borrow()
            .clone()
            .map(Observation::Partial)
            .unwrap_or_else(|| Observation::Finalized(receipt(tx))))
    }
}
#[derive(Default)]
struct MemoryStore {
    bodies: RefCell<BTreeMap<String, String>>,
    saved: RefCell<BTreeMap<String, Vec<u8>>>,
    receipts: RefCell<BTreeMap<String, CasReceipt>>,
    revision: Cell<u64>,
    applies: Cell<usize>,
    versions: RefCell<BTreeMap<String, u64>>,
    hashes: RefCell<BTreeMap<String, String>>,
    cas_calls: Cell<usize>,
    fail_committed_persist: Cell<bool>,
    refuse_persist: Cell<bool>,
    next_ack_revision: Cell<Option<u64>>,
}
impl JournalStore for MemoryStore {
    async fn load(&self, attempt_id: &str) -> std::result::Result<StoredRecord, HostFailure> {
        let saved = self.saved.borrow();
        let bytes = saved.get(attempt_id).ok_or(HostFailure)?;
        if self.hashes.borrow().get(attempt_id) != Some(&hash(bytes)) {
            return Err(HostFailure);
        }
        Ok(StoredRecord {
            private_bytes: Zeroizing::new(bytes.clone()),
            revision: *self.versions.borrow().get(attempt_id).ok_or(HostFailure)?,
        })
    }
    async fn persist(
        &self,
        record: &RecoveryRecord,
        expected_revision: Option<u64>,
    ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
        if self.refuse_persist.get() {
            return Err(HostFailure);
        }
        if record.phase == DurablePhase::Committed && self.fail_committed_persist.replace(false) {
            return Err(HostFailure);
        }
        let digest = record.immutable_digest().map_err(|_| HostFailure)?;
        let bytes = record.private_bytes().map_err(|_| HostFailure)?;
        let record_sha256 = hash(&bytes);
        let previous = self
            .versions
            .borrow()
            .get(&record.identity.attempt_id)
            .copied();
        if previous != expected_revision {
            return Err(HostFailure);
        }
        let mut bodies = self.bodies.borrow_mut();
        if let Some(old) = bodies.get(&record.identity.attempt_id)
            && old != &digest
        {
            return Err(HostFailure);
        }
        bodies.insert(record.identity.attempt_id.clone(), digest);
        let unchanged =
            self.hashes.borrow().get(&record.identity.attempt_id) == Some(&record_sha256);
        let revision = if unchanged {
            previous.ok_or(HostFailure)?
        } else {
            previous.unwrap_or(0).checked_add(1).ok_or(HostFailure)?
        };
        self.saved
            .borrow_mut()
            .insert(record.identity.attempt_id.clone(), bytes.to_vec());
        self.versions
            .borrow_mut()
            .insert(record.identity.attempt_id.clone(), revision);
        self.hashes
            .borrow_mut()
            .insert(record.identity.attempt_id.clone(), record_sha256.clone());
        Ok(StoreAcknowledgement {
            identity: record.identity.clone(),
            record_sha256,
            revision: self.next_ack_revision.take().unwrap_or(revision),
        })
    }
    async fn compare_exchange(
        &self,
        record: &RecoveryRecord,
    ) -> std::result::Result<CasReceipt, HostFailure> {
        self.cas_calls.set(self.cas_calls.get() + 1);
        if let Some(old) = self.receipts.borrow().get(&record.identity.attempt_id) {
            if old.identity != record.identity {
                return Err(HostFailure);
            }
            return Ok(old.clone());
        }
        let committed = record.identity.base_revision == format!("r{}", self.revision.get());
        if committed {
            self.revision.set(self.revision.get() + 1);
            self.applies.set(self.applies.get() + 1);
        }
        let receipt = CasReceipt {
            identity: record.identity.clone(),
            revision: format!("r{}", self.revision.get()),
            committed,
        };
        self.receipts
            .borrow_mut()
            .insert(record.identity.attempt_id.clone(), receipt.clone());
        Ok(receipt)
    }
}
include!("tests/receipts.rs");
include!("tests/journal.rs");
include!("tests/directory_journal.rs");
include!("tests/broadcast.rs");
include!("tests/signing.rs");
include!("tests/outcomes.rs");
include!("tests/references.rs");
