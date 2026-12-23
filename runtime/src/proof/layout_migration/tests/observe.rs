//! Hosts that find someone else's transaction in the finalized contract.
use super::*;
use client::{BoundTransaction, HostFailure, Submission};
use std::cell::Cell;
use storage::arena::Sp;

const MAINTENANCE: &str = "__noctium_maintenance";

/// One finalized view, with the contract state after every included transaction.
struct Chain {
    ledger: LedgerState<Db>,
    height: u64,
    seconds: u64,
    included: BTreeMap<String, Vec<u8>>,
    submits: Cell<usize>,
    /// A different answer about the attempt than this history gives.
    answer: Option<fn() -> std::result::Result<Observation, HostFailure>>,
}

impl ChainAdapter for Chain {
    async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
        let now = Timestamp::from_secs(self.seconds);
        let mut state = self.ledger.clone();
        // A block's end drops expired intents from the replay protection.
        state.replay_protection = Sp::new(state.replay_protection.post_block_update(now));
        Ok(Snapshot {
            chain: identity(),
            finalized_hash: "3".repeat(64),
            height: self.height,
            state,
            block: BlockContext {
                tblock: now,
                ..BlockContext::default()
            },
        })
    }

    async fn submit(&self, _: &BoundTransaction) -> std::result::Result<Submission, HostFailure> {
        self.submits.set(self.submits.get() + 1);
        Err(HostFailure)
    }

    async fn observe(
        &self,
        transaction: &BoundTransaction,
    ) -> std::result::Result<Observation, HostFailure> {
        if let Some(answer) = self.answer {
            return answer();
        }
        Ok(match self.included.get(transaction.transaction_id()) {
            None => Observation::Pending,
            Some(state) if state != transaction.expected_state() => Observation::Diverged,
            Some(_) => Observation::Finalized(receipt(transaction)),
        })
    }
}

/// A sealed transaction and the contract state that its host predicted.
struct Flight {
    sealed: funding::SealedTransaction,
    predicted: Vec<u8>,
    operation: &'static str,
}

impl Flight {
    fn attempt(&self, phase: &str) -> SubmissionAttempt {
        let commit = ["Committed", "Conflicted"].contains(&phase);
        journaled(&self.sealed, &self.predicted, self.operation, phase, commit)
    }
}

/// The in-memory ledger with its history of sealed transactions.
struct Network {
    deployed: Deployed,
    height: u64,
    included: BTreeMap<String, Vec<u8>>,
}

impl Network {
    /// Store 300 as version 1 and commit that call.
    fn new(seed: u64) -> (Self, CurrentStateContext, Flight) {
        let (deployed, initial) = Deployed::new(seed);
        let mut network = Self {
            deployed,
            height: 20,
            included: BTreeMap::new(),
        };
        let store = network.call("store", initial, &[("newLow", "44"), ("newHigh", "1")]);
        network.include(&store).unwrap();
        let stored = network.settled(&store);
        (network, stored, store)
    }

    /// Also finish the owner's upgrade.
    fn upgraded(seed: u64) -> (Self, CurrentStateContext, Flight) {
        let (mut network, stored, _) = Self::new(seed);
        let upgrade = network.upgrade(&stored);
        network.include(&upgrade).unwrap();
        let current = network.settled(&upgrade);
        (network, current, upgrade)
    }

    fn migration(&self) -> &LayoutMigration {
        &self.deployed.migration
    }

    fn settled(&self, flight: &Flight) -> CurrentStateContext {
        let attempt = flight.attempt("Committed");
        let receipt = receipt_at(&attempt.transaction(), self.height);
        self.migration().admit(&attempt, &receipt).unwrap()
    }

    fn flight(&mut self, intent: ProvedNativeIntent, operation: &'static str) -> Flight {
        let sealed = funding::one_intent("local-test", funding::CONTRACT_SEGMENT, intent)
            .seal(StdRng::from_rng(&mut self.deployed.rng).unwrap());
        let before = self.deployed.ledger.clone();
        self.apply(&sealed).unwrap();
        let predicted = self.deployed.state_bytes();
        self.deployed.ledger = before;
        Flight {
            sealed,
            predicted,
            operation,
        }
    }

    fn call(
        &mut self,
        name: &'static str,
        current: CurrentStateContext,
        values: &[(&str, &str)],
    ) -> Flight {
        let version = match self.migration().stage(&current).unwrap() {
            LayoutStage::Prior => self.migration().prior(),
            LayoutStage::Upgraded => self.migration().migration(),
            LayoutStage::Migrated | LayoutStage::Retired => self.migration().next(),
        };
        let target = self.deployed.target(version, name);
        let proved = self.proved(&target, current, values);
        self.flight(proved.native().clone(), name)
    }

    fn proved(
        &mut self,
        target: &ContractOperationTarget,
        current: CurrentStateContext,
        values: &[(&str, &str)],
    ) -> ProvedIntent {
        let prepared = self.deployed.prepare(target, &mut Some(current), values);
        self.deployed.prove(&prepared.unwrap(), target.k())
    }

    fn signed(&mut self, proposal: &MaintenanceProposal) -> Flight {
        let deployed = &mut self.deployed;
        let signature = deployed
            .owner
            .sign(&mut deployed.rng, &proposal.signing_bytes());
        let signature = encode(&signature).unwrap();
        let mut rng = StdRng::from_rng(&mut deployed.rng).unwrap();
        let intent = deployed
            .migration
            .authorize(proposal, &signature, &mut rng)
            .unwrap();
        self.flight(intent, MAINTENANCE)
    }

    fn upgrade(&mut self, current: &CurrentStateContext) -> Flight {
        let proposal = self.migration().propose_upgrade(current, TTL).unwrap();
        self.signed(&proposal)
    }

    fn retirement(&mut self, current: &CurrentStateContext) -> Flight {
        let proposal = self.migration().propose_retirement(current, TTL).unwrap();
        self.signed(&proposal)
    }

    fn apply(&mut self, sealed: &funding::SealedTransaction) -> std::result::Result<(), Refused> {
        let now = Timestamp::from_secs(0);
        let verified = sealed
            .well_formed(&self.deployed.ledger, strictness(), now)
            .map_err(Refused::Malformed)?;
        self.deployed.include(&verified)
    }

    fn include(&mut self, flight: &Flight) -> std::result::Result<(), Refused> {
        self.apply(&flight.sealed)?;
        self.height += 1;
        let id = hex::encode(flight.sealed.transaction_hash().0.0);
        self.included.insert(id, self.deployed.state_bytes());
        Ok(())
    }

    fn chain_at(&self, seconds: u64) -> Chain {
        Chain {
            ledger: self.deployed.ledger.clone(),
            height: self.height,
            seconds,
            included: self.included.clone(),
            submits: Cell::new(0),
            answer: None,
        }
    }

    fn observe(&self, latest: &SubmissionAttempt) -> Result<CurrentStateContext> {
        self.observe_on(&self.chain_at(0), latest)
    }

    /// Observing never submits and never changes the journal record.
    fn observe_on(&self, chain: &Chain, latest: &SubmissionAttempt) -> Result<CurrentStateContext> {
        let before = latest.record().private_bytes().unwrap();
        let observed = block_on(self.migration().observe(chain, latest));
        assert_eq!(latest.record().private_bytes().unwrap(), before);
        assert_eq!(chain.submits.get(), 0);
        observed
    }

    #[track_caller]
    fn holds(&self, current: &CurrentStateContext, stage: LayoutStage, cells: [&str; 2]) {
        let names = match stage {
            LayoutStage::Prior | LayoutStage::Upgraded => ["low", "high"],
            LayoutStage::Migrated | LayoutStage::Retired => ["sum", "layout"],
        };
        assert_eq!(self.migration().stage(current), Ok(stage));
        assert_eq!(
            self.migration().cells(current).unwrap(),
            inputs(&[(names[0], cells[0]), (names[1], cells[1])])
        );
    }
}

/// The finalized receipt with the state that the transaction itself predicted.
fn receipt(transaction: &BoundTransaction) -> FinalizedReceipt {
    receipt_at(transaction, 21)
}

fn receipt_at(transaction: &BoundTransaction, height: u64) -> FinalizedReceipt {
    FinalizedReceipt {
        chain: identity(),
        block_hash: "2".repeat(64),
        height,
        finalized_hash: "3".repeat(64),
        finalized_height: height + 1,
        extrinsic_hash: "4".repeat(64),
        extrinsic_index: 2,
        transaction_id: transaction.transaction_id().into(),
        intent_id: transaction.intent_id().into(),
        contract_address: transaction.contract_address().into(),
        event: transaction.event(),
        contract_state: transaction.expected_state().to_vec(),
        secondary_states: BTreeMap::new(),
    }
}

fn identity() -> ChainIdentity {
    ChainIdentity {
        network_id: "local-test".into(),
        genesis: "1".repeat(64),
        spec_version: 2_001_100,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
    }
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn a_version_one_call_that_lands_during_the_upgrade_does_not_strand_the_owner() {
    let (mut network, stored, last) = Network::new(1701);
    let upgrade = network.upgrade(&stored);
    let submitted = upgrade.attempt("Submitted");
    let stranger = network.observe(&last.attempt("Committed")).unwrap();
    let store = network.call("store", stranger, &[("newLow", "10"), ("newHigh", "2")]);
    network.include(&store).unwrap();
    assert_eq!(
        network.observe(&submitted).err(),
        Some(Error::UnresolvedAttempt),
        "the upgrade can still land"
    );

    network.include(&upgrade).unwrap();
    let mut settled = receipt_at(&submitted.transaction(), network.height);
    settled.contract_state = network.deployed.state_bytes();
    let committed = upgrade.attempt("Committed");
    assert_eq!(
        network.migration().admit(&committed, &settled).err(),
        Some(Error::BindingMismatch),
        "the owner's attempt did not predict this state"
    );
    let current = network.observe(&submitted).unwrap();
    network.holds(&current, LayoutStage::Upgraded, ["10", "2"]);
    assert!(
        matches!(network.include(&upgrade), Err(Refused::Invalid(_))),
        "the ledger refuses the same bytes twice"
    );

    let migrate = network.call("migrate", current, &[]);
    network.include(&migrate).unwrap();
    let migrated = network.settled(&migrate);
    network.holds(&migrated, LayoutStage::Migrated, ["522", "512"]);
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn an_upgrade_that_never_lands_can_be_proposed_again_after_it_expires() {
    let (mut network, stored, _) = Network::new(1702);
    let lost = network.upgrade(&stored);
    for phase in ["Persisted", "Submitted", "Uncertain", "Rejected"] {
        let attempt = lost.attempt(phase);
        for seconds in [0, TTL - 1, TTL] {
            let refused = network.observe_on(&network.chain_at(seconds), &attempt);
            let refused = refused.err();
            assert_eq!(refused, Some(Error::UnresolvedAttempt), "{phase} {seconds}");
        }
        let expired = network.chain_at(TTL + 1);
        let current = network.observe_on(&expired, &attempt).unwrap();
        network.holds(&current, LayoutStage::Prior, ["44", "1"]);
        assert!(network.migration().propose_upgrade(&current, TTL).is_ok());
    }
    // It landed as predicted, and the host asks only after the ledger forgot the intent.
    network.include(&lost).unwrap();
    let late = network.chain_at(TTL + 1);
    let refused = network.observe_on(&late, &lost.attempt("Submitted"));
    assert_eq!(refused.err(), Some(Error::UnresolvedAttempt));
    network.settled(&lost);
    assert!(
        network
            .observe_on(&late, &lost.attempt("Committed"))
            .is_ok()
    );
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn a_strangers_migration_leaves_the_owner_able_to_retire_the_contract() {
    let (mut network, upgraded, upgrade) = Network::upgraded(1703);
    let own = network.call("migrate", copied(&upgraded), &[]);
    let stranger = network.call("migrate", upgraded, &[]);
    network.include(&stranger).unwrap();
    assert!(matches!(
        network.include(&own),
        Err(Refused::Invalid(TransactionInvalid::Transcript(_)))
    ));

    // The owner's own migration call can never land, but only its expiry proves that.
    let pending = own.attempt("Uncertain");
    let refused = network.observe(&pending);
    assert_eq!(refused.err(), Some(Error::UnresolvedAttempt));
    let current = network
        .observe_on(&network.chain_at(TTL + 1), &pending)
        .unwrap();
    network.holds(&current, LayoutStage::Migrated, ["300", "512"]);

    // A host that prepared nothing after its upgrade continues at once.
    let current = network.observe(&upgrade.attempt("Committed")).unwrap();
    network.holds(&current, LayoutStage::Migrated, ["300", "512"]);
    let retirement = network.retirement(&current);
    network.include(&retirement).unwrap();
    let retired = network.settled(&retirement);
    network.holds(&retired, LayoutStage::Retired, ["300", "512"]);
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn a_strangers_increase_before_retirement_keeps_its_value() {
    let (mut network, upgraded, _) = Network::upgraded(1704);
    let migrate = network.call("migrate", upgraded, &[]);
    network.include(&migrate).unwrap();
    let migrated = network.settled(&migrate);
    let first = network.call("increase", migrated, &[("amount", "50")]);
    network.include(&first).unwrap();
    let current = network.observe(&migrate.attempt("Committed")).unwrap();
    network.holds(&current, LayoutStage::Migrated, ["350", "512"]);

    let retirement = network.retirement(&current);
    let second = network.call("increase", current, &[("amount", "7")]);
    network.include(&second).unwrap();
    network.include(&retirement).unwrap();
    let retired = network.observe(&retirement.attempt("Submitted")).unwrap();
    network.holds(&retired, LayoutStage::Retired, ["357", "512"]);

    let next = network.migration().next();
    let total = network.deployed.target(next, "total");
    let mut rng = StdRng::seed_from_u64(1705);
    let mut call = total
        .prepare_call(
            &mut Some(retired),
            &network.deployed.k7,
            BTreeMap::new(),
            &mut rng,
        )
        .unwrap();
    let result = call.take_call_result().unwrap().encode().unwrap();
    let result: Json = serde_json::from_slice(&result).unwrap();
    assert_eq!(result, serde_json::json!({"value": "357"}));
    let proved = network.deployed.prove(&call, 7);
    network.deployed.execute(&proved).unwrap();
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn older_chain_views_and_uncommitted_attempts_yield_no_token() {
    let (mut network, stored, store) = Network::new(1706);
    let older = network.chain_at(0);
    let upgrade = network.upgrade(&stored);
    network.include(&upgrade).unwrap();

    // The chain already holds exactly what this attempt predicted. Its commit comes first.
    for phase in ["Submitted", "Accepted"] {
        let refused = network.observe(&upgrade.attempt(phase));
        assert_eq!(refused.err(), Some(Error::UnresolvedAttempt), "{phase}");
    }
    let conflicted = network.observe(&upgrade.attempt("Conflicted")).unwrap();
    network.holds(&conflicted, LayoutStage::Upgraded, ["44", "1"]);

    // A lagging node has not seen the committed upgrade.
    let committed = upgrade.attempt("Committed");
    let refused = network.observe_on(&older, &committed);
    assert_eq!(refused.err(), Some(Error::UnresolvedAttempt));
    // It has seen the older call, but this host already admitted a later block.
    let before = store.attempt("Committed");
    let refused = network.observe_on(&older, &before);
    assert_eq!(refused.err(), Some(Error::StaleState));
    let early = receipt_at(&before.transaction(), older.height);
    let refused = network.migration().admit(&before, &early);
    assert_eq!(refused.err(), Some(Error::StaleState));
    // The newest finalized block may be read again.
    assert!(network.observe(&committed).is_ok());
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn the_ledger_and_the_transaction_history_must_both_settle_an_attempt() {
    let (mut network, stored, _) = Network::new(1712);
    let upgrade = network.upgrade(&stored);
    let attempt = upgrade.attempt("Submitted");
    let answers: [(&str, fn() -> std::result::Result<Observation, HostFailure>); 3] = [
        ("pending", || Ok(Observation::Pending)),
        ("rejected", || Ok(Observation::Rejected)),
        ("unavailable", || Err(HostFailure)),
    ];
    let observe = |network: &Network, seconds: u64| {
        answers.map(|(name, answer)| {
            let mut chain = network.chain_at(seconds);
            chain.answer = Some(answer);
            (name, network.observe_on(&chain, &attempt).err())
        })
    };
    let unavailable = ("unavailable", Some(Error::Service));
    // Without the upgrade, a missing or rejected transaction is final once it has expired.
    let expired = [("pending", None), ("rejected", None), unavailable];
    assert_eq!(observe(&network, TTL + 1), expired);
    // The ledger holds the upgrade, so an answer that it is missing is wrong.
    network.include(&upgrade).unwrap();
    let unresolved = Some(Error::UnresolvedAttempt);
    let contained = [
        ("pending", unresolved),
        ("rejected", unresolved),
        unavailable,
    ];
    assert_eq!(observe(&network, 0), contained);
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn a_committed_attempt_also_moves_the_oldest_acceptable_view() {
    let (mut network, stored, store) = Network::new(1711);
    let older = network.chain_at(0);
    let upgrade = network.upgrade(&stored);
    network.include(&upgrade).unwrap();
    network.settled(&upgrade);
    let refused = network.observe_on(&older, &store.attempt("Committed"));
    assert_eq!(refused.err(), Some(Error::StaleState));
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn foreign_contracts_chains_and_data_yield_no_token() {
    let (network, stored, last) = Network::new(1707);
    let (other, foreign, foreign_last) = Network::new(1708);
    let own = last.attempt("Committed");
    let address = parse_contract_address(network.migration().contract_address()).unwrap();
    // One chain holds both contracts. The other contract's attempt is settled there, but it says
    // nothing about this host's own attempts.
    let mut both = other.chain_at(0);
    both.ledger.contract = both.ledger.contract.insert(address, stored.state.clone());
    let refused = network.observe_on(&both, &foreign_last.attempt("Committed"));
    assert_eq!(refused.err(), Some(Error::BindingMismatch));

    let observe = |change: &dyn Fn(&mut ContractState<Db>)| {
        let mut chain = network.chain_at(0);
        let mut state = stored.state.clone();
        change(&mut state);
        chain.ledger.contract = chain.ledger.contract.insert(address, state);
        network.observe_on(&chain, &own).err()
    };
    assert_eq!(observe(&|_| ()), None);
    // The other deployment differs only in its owner.
    let refused = observe(&|state| *state = foreign.state.clone());
    assert_eq!(refused, Some(Error::BindingMismatch));
    let refused = observe(&|state| state.maintenance_authority.counter = 1);
    assert_eq!(refused, Some(Error::BindingMismatch));
    let refused = observe(&|state| {
        let wide = plan(&network.migration().step).unwrap();
        let cells = inputs(&[("sum", "300"), ("layout", "512")]);
        state.data = crate::create_state(&wide, &cells).unwrap();
    });
    assert_eq!(refused, Some(Error::LayoutMismatch));

    let mut absent = network.chain_at(0);
    absent.ledger.contract = absent.ledger.contract.remove(&address);
    let refused = network.observe_on(&absent, &own);
    assert_eq!(refused.err(), Some(Error::BindingMismatch));
    let mut elsewhere = network.chain_at(0);
    elsewhere.ledger.network_id = "another-test".into();
    let refused = network.observe_on(&elsewhere, &own);
    assert_eq!(refused.err(), Some(Error::BindingMismatch));
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn the_ordinary_call_client_refuses_a_migration_call_and_keeps_its_proof() {
    use crate::witness_execution::Error as ClientError;
    let (mut network, upgraded, _) = Network::upgraded(1709);
    let step = network.migration().migration();
    let migrate = network.deployed.target(step, "migrate");
    let mut proved = Some(network.proved(&migrate, upgraded, &[]));
    let step = network.migration().migration();
    let refused = step.start_call_client(&migrate, &mut proved, b"{}", b"{}");
    assert!(matches!(
        refused.err(),
        Some(ClientError::Proof(Error::BindingMismatch))
    ));
    assert!(proved.is_some());

    // A version 1 call gets past this check and fails only at the empty descriptor.
    let (mut network, stored, _) = Network::new(1710);
    let total = network
        .deployed
        .target(network.migration().prior(), "total");
    let mut proved = Some(network.proved(&total, stored, &[]));
    let prior = network.migration().prior();
    let refused = prior.start_call_client(&total, &mut proved, b"{}", b"{}");
    assert!(matches!(
        refused.err(),
        Some(ClientError::InvalidClientDescriptor)
    ));
}
