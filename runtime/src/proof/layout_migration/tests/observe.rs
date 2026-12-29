//! Hosts that find someone else's transaction in the finalized contract.
use super::*;
use client::{BoundTransaction, HostFailure, OutcomeEvidence, PartialReceipt, Submission};
use ledger::structure::{MaintenanceUpdate, SingleUpdate};
use rand::Rng;
use std::cell::Cell;
use storage::arena::Sp;

const MAINTENANCE: &str = "__noctium_maintenance";

/// One finalized transaction and the contract state at the end of its block.
#[derive(Clone)]
struct Included {
    sealed: funding::SealedTransaction,
    landed: Landed,
    state: Vec<u8>,
}

type Answer = fn(&BoundTransaction) -> std::result::Result<Observation, HostFailure>;

/// One finalized view of the ledger and its transactions.
struct Chain {
    ledger: LedgerState<Db>,
    height: u64,
    seconds: u64,
    included: Vec<Included>,
    submits: Cell<usize>,
    /// A different answer about the attempt than this history gives.
    answer: Option<Answer>,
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
            return answer(transaction);
        }
        let exact = |item: &&Included| encode(&item.sealed).unwrap() == transaction.bytes();
        Ok(match self.included.iter().find(exact) {
            None if self
                .included
                .iter()
                .any(|item| transaction.intent_is_in(&item.sealed)) =>
            {
                Observation::Merged
            }
            None => Observation::Pending,
            Some(item) if item.landed == Landed::InPart => {
                let failed = failed_in_part(transaction, receipt(transaction));
                return failed.map_err(|_| HostFailure);
            }
            Some(item) if item.state != transaction.expected_state() => Observation::Superseded,
            Some(_) => Observation::Finalized(receipt(transaction)),
        })
    }
}

fn failed_in_part(
    transaction: &BoundTransaction,
    receipt: FinalizedReceipt,
) -> std::result::Result<Observation, client::Error> {
    transaction.check_outcome(&OutcomeEvidence::FailedInPart {
        receipt,
        checkpoint: None,
    })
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
    included: Vec<Included>,
}

impl Network {
    /// Store 300 as version 1 and commit that call.
    fn new(seed: u64) -> (Self, CurrentStateContext, Flight) {
        let (deployed, initial) = Deployed::new(seed);
        let mut network = Self {
            deployed,
            height: 20,
            included: Vec::new(),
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

    /// Also settle the migration itself.
    fn migrated(seed: u64) -> (Self, CurrentStateContext) {
        let (mut network, upgraded, _) = Self::upgraded(seed);
        let migrate = network.call("migrate", upgraded, &[]);
        network.include(&migrate).unwrap();
        let current = network.settled(&migrate);
        (network, current)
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
        assert_eq!(self.apply(&sealed).unwrap(), Landed::Whole);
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
        self.deployed.prove(&prepared.unwrap())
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
        let proposal = self.deployed.propose(current).unwrap();
        self.signed(&proposal)
    }

    fn retirement(&mut self, current: &CurrentStateContext) -> Flight {
        let proposal = self.migration().propose_retirement(current, TTL).unwrap();
        self.signed(&proposal)
    }

    #[expect(
        clippy::result_large_err,
        reason = "Tests match the full typed ledger refusal by variant"
    )]
    fn apply(
        &mut self,
        sealed: &funding::SealedTransaction,
    ) -> std::result::Result<Landed, Refused> {
        let now = Timestamp::from_secs(0);
        let verified = sealed
            .well_formed(&self.deployed.ledger, strictness(), now)
            .map_err(Refused::Malformed)?;
        self.deployed.include(&verified)
    }

    /// Finalize one transaction in a block of its own.
    #[expect(
        clippy::result_large_err,
        reason = "Tests match the full typed ledger refusal by variant"
    )]
    fn include(&mut self, flight: &Flight) -> std::result::Result<(), Refused> {
        assert_eq!(self.include_block(&[&flight.sealed])?, [Landed::Whole]);
        Ok(())
    }

    /// Finalize several transactions in one block, in this order.
    #[expect(
        clippy::result_large_err,
        reason = "Tests match the full typed ledger refusal by variant"
    )]
    fn include_block(
        &mut self,
        block: &[&funding::SealedTransaction],
    ) -> std::result::Result<Vec<Landed>, Refused> {
        let landed = block
            .iter()
            .map(|sealed| self.apply(sealed))
            .collect::<std::result::Result<Vec<_>, _>>()?;
        self.height += 1;
        let state = self.deployed.state_bytes();
        for (sealed, landed) in block.iter().zip(&landed) {
            self.included.push(Included {
                sealed: (*sealed).clone(),
                landed: *landed,
                state: state.clone(),
            });
        }
        Ok(landed)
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

    fn observe(&self, latest: &SubmissionAttempt) -> Result<(CurrentStateContext, AttemptOutcome)> {
        self.observe_on(&self.chain_at(0), latest)
    }

    /// Observing never submits and never changes the journal record.
    fn observe_on(
        &self,
        chain: &Chain,
        latest: &SubmissionAttempt,
    ) -> Result<(CurrentStateContext, AttemptOutcome)> {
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
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
    }
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_version_one_call_that_lands_during_the_upgrade_does_not_strand_the_owner() {
    let (mut network, stored, last) = Network::new(1701);
    let upgrade = network.upgrade(&stored);
    let submitted = upgrade.attempt("Submitted");
    let (stranger, _) = network.observe(&last.attempt("Committed")).unwrap();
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
    let (current, outcome) = network.observe(&submitted).unwrap();
    assert_eq!(outcome, AttemptOutcome::Included);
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
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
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
        let (current, outcome) = network.observe_on(&expired, &attempt).unwrap();
        assert_eq!(outcome, AttemptOutcome::Absent, "{phase}");
        network.holds(&current, LayoutStage::Prior, ["44", "1"]);
        assert!(network.deployed.propose(&current).is_ok());
    }
    // It landed as predicted, and the host asks only after the ledger forgot the intent.
    network.include(&lost).unwrap();
    let late = network.chain_at(TTL + 1);
    let refused = network.observe_on(&late, &lost.attempt("Submitted"));
    assert_eq!(refused.err(), Some(Error::UnresolvedAttempt));
    network.settled(&lost);
    let committed = network.observe_on(&late, &lost.attempt("Committed"));
    assert_eq!(committed.unwrap().1, AttemptOutcome::Accepted);
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_strangers_migration_leaves_the_owner_able_to_retire_the_contract() {
    let (mut network, upgraded, upgrade) = Network::upgraded(1703);
    let own = network.call("migrate", copied(&upgraded), &[]);
    let stranger = network.call("migrate", upgraded, &[]);
    network.include(&stranger).unwrap();
    assert_eq!(network.deployed.state_bytes(), own.predicted);
    assert!(matches!(
        network.include(&own),
        Err(Refused::Invalid(TransactionInvalid::Transcript(_)))
    ));

    // The owner's own migration call can never land, but only its expiry proves that.
    let pending = own.attempt("Uncertain");
    let refused = network.observe(&pending);
    assert_eq!(refused.err(), Some(Error::UnresolvedAttempt));
    let (current, outcome) = network
        .observe_on(&network.chain_at(TTL + 1), &pending)
        .unwrap();
    assert_eq!(outcome, AttemptOutcome::Absent);
    network.holds(&current, LayoutStage::Migrated, ["300", "512"]);

    // A host that prepared nothing after its upgrade continues at once.
    let (current, outcome) = network.observe(&upgrade.attempt("Committed")).unwrap();
    assert_eq!(outcome, AttemptOutcome::Accepted);
    network.holds(&current, LayoutStage::Migrated, ["300", "512"]);
    let retirement = network.retirement(&current);
    network.include(&retirement).unwrap();
    let retired = network.settled(&retirement);
    network.holds(&retired, LayoutStage::Retired, ["300", "512"]);
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_strangers_increase_before_retirement_keeps_its_value() {
    let (mut network, upgraded, _) = Network::upgraded(1704);
    let migrate = network.call("migrate", upgraded, &[]);
    network.include(&migrate).unwrap();
    let migrated = network.settled(&migrate);
    let first = network.call("increase", migrated, &[("amount", "50")]);
    network.include(&first).unwrap();
    let (current, _) = network.observe(&migrate.attempt("Committed")).unwrap();
    network.holds(&current, LayoutStage::Migrated, ["350", "512"]);

    let retirement = network.retirement(&current);
    let second = network.call("increase", current, &[("amount", "7")]);
    network.include(&second).unwrap();
    network.include(&retirement).unwrap();
    let (retired, outcome) = network.observe(&retirement.attempt("Submitted")).unwrap();
    assert_eq!(outcome, AttemptOutcome::Included);
    network.holds(&retired, LayoutStage::Retired, ["357", "512"]);

    let next = network.migration().next();
    let total = network.deployed.target(next, "total");
    let mut rng = StdRng::seed_from_u64(1705);
    let mut call = total
        .prepare_call(
            &mut Some(retired),
            &network.deployed.k9,
            BTreeMap::new(),
            &ledger::structure::INITIAL_PARAMETERS,
            &mut rng,
        )
        .unwrap();
    let result = call.take_call_result().unwrap().encode().unwrap();
    let result: Json = serde_json::from_slice(&result).unwrap();
    assert_eq!(result, serde_json::json!({"value": "357"}));
    let proved = network.deployed.prove(&call);
    network.deployed.execute(&proved).unwrap();
}

/// Put the signed update of a public transaction into another caller's own intent.
fn copied_update(owned: &Flight) -> funding::SealedTransaction {
    changed_update(owned, |_| {})
}

fn changed_update(
    owned: &Flight,
    change: fn(&mut MaintenanceUpdate<Db>),
) -> funding::SealedTransaction {
    let Transaction::Standard(standard) = &owned.sealed else {
        panic!("standard transaction")
    };
    let intent = standard.intents.get(&funding::CONTRACT_SEGMENT).unwrap();
    let Some(ContractAction::Maintain(update)) = intent.actions.iter_deref().next() else {
        panic!("signed update")
    };
    let mut update = update.clone();
    change(&mut update);
    funding::one_intent(
        "local-test",
        funding::CONTRACT_SEGMENT,
        foreign_intent(vec![ContractAction::Maintain(update)].into()),
    )
    .seal(StdRng::seed_from_u64(1713))
}

fn exchange_two_new_keys(update: &mut MaintenanceUpdate<Db>) {
    let mut updates = Vec::from(&update.updates);
    let mut keys = Vec::new();
    for change in &mut updates {
        if let SingleUpdate::VerifierKeyInsert(_, key) = change {
            keys.push(key);
        }
    }
    let [first, second, ..] = keys.as_mut_slice() else {
        panic!("two new keys")
    };
    assert_ne!(first, second);
    std::mem::swap(*first, *second);
    update.updates = updates.into();
}

/// Combine a public transaction with one of another caller. The owner's intent stays intact.
fn merged(owned: &Flight) -> funding::SealedTransaction {
    let other = funding::one_intent("local-test", 3, foreign_intent(vec![].into()));
    let other = other.seal(StdRng::seed_from_u64(1714));
    owned.sealed.merge(&other).unwrap()
}

fn foreign_intent(
    actions: storage::storage::Array<ContractAction<ProofMarker, Db>, Db>,
) -> ProvedNativeIntent {
    ProvedNativeIntent {
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        actions,
        dust_actions: None,
        ttl: Timestamp::from_secs(TTL),
        binding_commitment: StdRng::seed_from_u64(1712).r#gen(),
    }
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn an_upgrade_that_fails_after_a_copy_of_it_does_not_strand_the_owner() {
    for one_block in [false, true] {
        let (mut network, stored, _) = Network::new(1715);
        let upgrade = network.upgrade(&stored);
        let altered = changed_update(&upgrade, exchange_two_new_keys);
        assert!(matches!(
            network.include_block(&[&altered]),
            Err(Refused::Malformed(
                MalformedTransaction::InvalidCommitteeSignature { key_id: 0, .. }
            ))
        ));
        let copy = copied_update(&upgrade);
        let landed = if one_block {
            network.include_block(&[&copy, &upgrade.sealed]).unwrap()
        } else {
            let mut landed = network.include_block(&[&copy]).unwrap();
            assert_eq!(network.deployed.state_bytes(), upgrade.predicted);
            // The owner's transaction can expire unused although its update took effect.
            let expired = network.chain_at(TTL + 1);
            let observed = network.observe_on(&expired, &upgrade.attempt("Submitted"));
            let (current, outcome) = observed.unwrap();
            assert_eq!(outcome, AttemptOutcome::Absent);
            network.holds(&current, LayoutStage::Upgraded, ["44", "1"]);
            landed.extend(network.include_block(&[&upgrade.sealed]).unwrap());
            landed
        };
        // The counter is stale, but the ledger keeps the owner's intent.
        assert_eq!(landed, [Landed::Whole, Landed::InPart]);
        assert_eq!(network.deployed.state_bytes(), upgrade.predicted);
        for phase in ["Persisted", "Submitted", "Uncertain"] {
            for seconds in [0, TTL + 1] {
                let chain = network.chain_at(seconds);
                let observed = network.observe_on(&chain, &upgrade.attempt(phase));
                let (current, outcome) = observed.unwrap();
                assert_eq!(outcome, AttemptOutcome::Included);
                network.holds(&current, LayoutStage::Upgraded, ["44", "1"]);
            }
        }
    }
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_failed_update_needs_a_receipt_that_names_it() {
    let (mut network, stored, _) = Network::new(1717);
    let upgrade = network.upgrade(&stored);
    let transaction = upgrade.attempt("Submitted").transaction();
    let good = receipt(&transaction);
    assert!(matches!(
        failed_in_part(&transaction, good.clone()),
        Ok(Observation::FailedInPart)
    ));
    let other = || "5".repeat(64);
    let mut transaction_id = good.clone();
    transaction_id.transaction_id = other();
    let mut intent_id = good.clone();
    intent_id.intent_id = other();
    let mut contract_address = good.clone();
    contract_address.contract_address = other();
    let mut height = good.clone();
    height.height = 0;
    let mut genesis = good.clone();
    genesis.chain.genesis = other();
    for (wrong, reason) in [
        (transaction_id, client::Error::Receipt),
        (intent_id, client::Error::Receipt),
        (contract_address, client::Error::Receipt),
        (height, client::Error::StaleReceipt),
        (genesis, client::Error::Network),
    ] {
        assert_eq!(failed_in_part(&transaction, wrong).err(), Some(reason));
    }
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_call_that_landed_inside_a_merged_transaction_is_never_reported_as_absent() {
    let (mut network, migrated) = Network::migrated(1716);
    let increase = network.call("increase", migrated, &[("amount", "50")]);
    let submitted = increase.attempt("Submitted");
    let merged = merged(&increase);
    assert_ne!(
        merged.transaction_hash(),
        increase.sealed.transaction_hash()
    );
    assert_eq!(network.include_block(&[&merged]).unwrap(), [Landed::Whole]);
    // The merged transaction leaves exactly the predicted state. It still is not this attempt.
    assert_eq!(network.deployed.state_bytes(), increase.predicted);
    for seconds in [0, TTL + 1] {
        let observed = network.observe_on(&network.chain_at(seconds), &submitted);
        let (current, outcome) = observed.unwrap();
        assert_eq!(outcome, AttemptOutcome::Included, "{seconds}");
        network.holds(&current, LayoutStage::Migrated, ["350", "512"]);
    }
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_call_that_landed_before_another_in_its_block_is_never_reported_as_absent() {
    let (mut network, migrated) = Network::migrated(1718);
    let own = network.call("increase", migrated, &[("amount", "50")]);
    let before = network.deployed.ledger.clone();
    network.apply(&own.sealed).unwrap();
    let raised = network.settled(&own);
    let later = network.call("increase", raised, &[("amount", "7")]);
    network.deployed.ledger = before;
    let landed = network.include_block(&[&own.sealed, &later.sealed]);
    assert_eq!(landed.unwrap(), [Landed::Whole, Landed::Whole]);
    // The first call did what it predicted, but the block ends with the second one's state.
    for seconds in [0, TTL + 1] {
        let chain = network.chain_at(seconds);
        let observed = network.observe_on(&chain, &own.attempt("Submitted"));
        let (current, outcome) = observed.unwrap();
        assert_eq!(outcome, AttemptOutcome::Included, "{seconds}");
        network.holds(&current, LayoutStage::Migrated, ["357", "512"]);
    }
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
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
    let (conflicted, outcome) = network.observe(&upgrade.attempt("Conflicted")).unwrap();
    assert_eq!(outcome, AttemptOutcome::Accepted);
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
fn only_the_hosts_own_chain_settles_a_missing_attempt() {
    let (attempt, _) = client::tests::prepared_driver_fixture();
    let expired = 2_000_000_001;
    let settle = |seconds, answer| {
        let chain = Chain {
            ledger: LedgerState::new("undeployed"),
            height: 21,
            seconds,
            included: Vec::new(),
            submits: Cell::new(0),
            answer: Some(answer),
        };
        block_on(async {
            let snapshot = chain.snapshot().await.unwrap();
            settled_outcome(&chain, &attempt, &snapshot).await
        })
    };
    let answers: [(Answer, Result<AttemptOutcome>); 3] = [
        (|_| Ok(Observation::Pending), Ok(AttemptOutcome::Absent)),
        (|_| Ok(Observation::Rejected), Ok(AttemptOutcome::Absent)),
        (
            |_| Ok(Observation::ReportedExpired),
            Err(Error::UnresolvedAttempt),
        ),
    ];
    for (answer, outcome) in answers {
        assert_eq!(settle(expired, answer), outcome);
        assert_eq!(settle(expired - 1, answer), Err(Error::UnresolvedAttempt));
    }
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn the_ledger_and_the_transaction_history_must_both_settle_an_attempt() {
    let (mut network, stored, _) = Network::new(1712);
    let upgrade = network.upgrade(&stored);
    let attempt = upgrade.attempt("Submitted");
    let answers: [(&str, Answer); 6] = [
        ("pending", |_| Ok(Observation::Pending)),
        ("rejected", |_| Ok(Observation::Rejected)),
        ("reported expired", |_| Ok(Observation::ReportedExpired)),
        ("unavailable", |_| Err(HostFailure)),
        ("finalized", |own| Ok(Observation::Finalized(receipt(own)))),
        ("partial", |own| {
            Ok(Observation::Partial(PartialReceipt {
                receipt: receipt(own),
                segments: Default::default(),
                entrypoint: Vec::new(),
            }))
        }),
    ];
    let observe = |network: &Network, seconds: u64| {
        answers.map(|(name, answer)| {
            let mut chain = network.chain_at(seconds);
            chain.answer = Some(answer);
            (
                name,
                network.observe_on(&chain, &attempt).map(|seen| seen.1),
            )
        })
    };
    // A report by another party settles nothing, so the host may not repeat the effect.
    let expected = |missing: Result<AttemptOutcome>| {
        [
            ("pending", missing.clone()),
            ("rejected", missing),
            ("reported expired", Err(Error::UnresolvedAttempt)),
            ("unavailable", Err(Error::Service)),
            ("finalized", Err(Error::UnresolvedAttempt)),
            ("partial", Ok(AttemptOutcome::Included)),
        ]
    };
    // Without the upgrade, a missing or rejected transaction is final once it has expired.
    let absent = Ok(AttemptOutcome::Absent);
    assert_eq!(observe(&network, TTL + 1), expected(absent));
    // The ledger holds the upgrade, so an answer that it is missing is wrong.
    network.include(&upgrade).unwrap();
    let unresolved = Err(Error::UnresolvedAttempt);
    assert_eq!(observe(&network, 0), expected(unresolved));
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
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
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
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
        let wide = plan(&network.migration().next).unwrap();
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
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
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
