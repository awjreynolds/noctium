use super::super::ir_maintenance::tests::{apply, strictness, transaction};
use super::*;
use crate::{artifacts, client, funding, host};
use base_crypto::{hash::HashOutput, schnorr::SigningKey, time::Timestamp};
use coin_structure::coin::{TokenType, UnshieldedTokenType};
use futures::executor::block_on;
use ledger::{
    error::{MalformedTransaction, TransactionInvalid},
    semantics::{TransactionContext, TransactionResult},
    structure::VerifiedTransaction,
};
use rand::{SeedableRng, rngs::StdRng};
use std::{env, future::pending, path::PathBuf};

mod observe;

const TTL: u64 = 1800;
const K7: &str = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d";
const K9: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const START: &[u8] = br#"{"state":{"low":"0","high":"0"}}"#;

fn bundles(names: &[&str]) -> ContractBundleSet {
    let root = PathBuf::from(env::var_os("NOCTIUM_LAYOUT_MIGRATION_BUNDLES").unwrap());
    let pins: BTreeMap<String, String> =
        serde_json::from_str(&env::var("NOCTIUM_LAYOUT_MIGRATION_PINS").unwrap()).unwrap();
    let load = |name: &&str| artifacts::verify(&root.join(name), Some(&pins[*name])).unwrap();
    ContractBundleSet::new(names.iter().map(load).collect()).unwrap()
}

fn parameters(k: u8, pin: &str) -> TrustedParameters {
    let directory = PathBuf::from(env::var_os("MIDNIGHT_PP").unwrap());
    let bytes = std::fs::read(directory.join(format!("bls_midnight_2p{k}"))).unwrap();
    TrustedParameters::from_bytes(&bytes, k, pin).unwrap()
}

fn versions(owner: VerifyingKey, rng: &mut StdRng) -> LayoutMigration {
    LayoutMigration::new(
        bundles(&["prior-store", "prior-total"]),
        bundles(&["migration-migrate"]),
        bundles(&["next-increase", "next-total"]),
        START,
        owner,
        TTL,
        rng,
    )
    .unwrap()
}

fn entry(name: &str) -> EntryPointBuf {
    EntryPointBuf(name.as_bytes().to_vec())
}

fn inputs(values: &[(&str, &str)]) -> BTreeMap<String, Json> {
    values
        .iter()
        .map(|(name, value)| ((*name).to_owned(), Json::from(*value)))
        .collect()
}

fn copied(current: &CurrentStateContext) -> CurrentStateContext {
    CurrentStateContext {
        chain_identity: current.chain_identity.clone(),
        contract_set_identity: current.contract_set_identity.clone(),
        deployment_identity: current.deployment_identity.clone(),
        state_schema_sha256: current.state_schema_sha256.clone(),
        address: current.address.clone(),
        identity: current.identity.clone(),
        state_bytes: current.state_bytes.clone(),
        state: current.state.clone(),
    }
}

/// One deployed contract on an in-memory ledger, with real proofs for every call.
struct Deployed {
    migration: LayoutMigration,
    ledger: LedgerState<Db>,
    owner: SigningKey,
    k7: TrustedParameters,
    k9: TrustedParameters,
    rng: StdRng,
}

impl Deployed {
    fn new(seed: u64) -> (Self, CurrentStateContext) {
        let mut rng = StdRng::seed_from_u64(seed);
        let owner = SigningKey::sample(&mut rng);
        let migration = versions(owner.verifying_key(), &mut rng);
        let ledger = apply(
            &LedgerState::<Db>::new("local-test"),
            &transaction(migration.prior().deployment_intent().clone()),
        );
        let deployed = Self {
            migration,
            ledger,
            owner,
            k7: parameters(7, K7),
            k9: parameters(9, K9),
            rng,
        };
        let raw = deployed.state_bytes();
        let binding = deployed.migration.prior().deployment_binding("store");
        let current = binding
            .unwrap()
            .admit_committed_state(&raw, &raw, &artifacts::digest(&raw), true)
            .unwrap();
        (deployed, current)
    }

    fn state_bytes(&self) -> Vec<u8> {
        let address = parse_contract_address(self.migration.contract_address()).unwrap();
        encode(&self.ledger.index(address).unwrap()).unwrap()
    }

    fn admitted(&self, binding: &ContractStateBinding) -> CurrentStateContext {
        let raw = self.state_bytes();
        binding
            .admit_committed_state(
                &raw,
                binding.expected_state(),
                &artifacts::digest(&raw),
                false,
            )
            .unwrap()
    }

    fn target(&self, version: &WitnessContractTarget, name: &str) -> ContractOperationTarget {
        let wide = name == "migrate" || (name == "total" && version.belongs(&self.migration.prior));
        let parameters = if wide { &self.k9 } else { &self.k7 };
        version.operation(name, parameters, TTL).unwrap()
    }

    fn parameters(&self, target: &ContractOperationTarget) -> &TrustedParameters {
        if target.k() == 9 { &self.k9 } else { &self.k7 }
    }

    fn prepare(
        &mut self,
        target: &ContractOperationTarget,
        current: &mut Option<CurrentStateContext>,
        values: &[(&str, &str)],
    ) -> Result<PreparedProof> {
        let mut rng = StdRng::from_rng(&mut self.rng).unwrap();
        self.migration.prepare_call(
            target,
            current,
            self.parameters(target),
            inputs(values),
            &mut rng,
        )
    }

    fn prove(&mut self, prepared: &PreparedProof, k: u8) -> ProvedIntent {
        let prover = LocalProver::new(StdRng::from_rng(&mut self.rng).unwrap());
        let parameters = if k == 9 { &self.k9 } else { &self.k7 };
        block_on(prepared.prove(&prover, parameters, MAX_RESPONSE, pending())).unwrap()
    }

    /// Prove one call and execute it on the ledger. The private result comes back as JSON.
    fn call(
        &mut self,
        target: &ContractOperationTarget,
        current: &mut Option<CurrentStateContext>,
        values: &[(&str, &str)],
    ) -> (CurrentStateContext, Json) {
        let mut prepared = self.prepare(target, current, values).unwrap();
        assert!(current.is_none(), "a prepared call consumes its token");
        let proved = self.prove(&prepared, target.k());
        let result = prepared.take_call_result().unwrap().encode().unwrap();
        self.execute(&proved).unwrap();
        let after = self.admitted(proved.contract_binding().unwrap());
        (after, serde_json::from_slice(&result).unwrap())
    }

    fn execute(&mut self, proved: &ProvedIntent) -> std::result::Result<(), Refused> {
        let now = Timestamp::from_secs(0);
        let verified = unsealed(proved)
            .well_formed(&self.ledger, strictness(), now)
            .map_err(Refused::Malformed)?;
        assert_eq!(self.include(&verified)?, Landed::Whole);
        Ok(())
    }

    fn include(
        &mut self,
        verified: &VerifiedTransaction<Db>,
    ) -> std::result::Result<Landed, Refused> {
        let context = TransactionContext {
            ref_state: self.ledger.clone(),
            block_context: BlockContext::default(),
            whitelist: None,
        };
        match self.ledger.apply(verified, &context) {
            (after, TransactionResult::Success(_)) => {
                self.ledger = after;
                Ok(Landed::Whole)
            }
            // The guaranteed part stays on the ledger, including the replay protection.
            (after, TransactionResult::PartialSuccess(..)) => {
                self.ledger = after;
                Ok(Landed::InPart)
            }
            (_, TransactionResult::Failure(error)) => Err(Refused::Invalid(error)),
        }
    }

    /// Sign the published bytes, run the update and keep the frame checks in one place.
    fn maintain(&mut self, proposal: MaintenanceProposal) -> CurrentStateContext {
        let before: ContractState<Db> = decode(&self.state_bytes()).unwrap();
        let (intent, binding) = proposal.sign(&self.owner, &mut self.rng).unwrap();
        self.ledger = apply(&self.ledger, &transaction(intent));
        let after = self.admitted(&binding);
        assert_eq!(
            after.state.data, before.data,
            "maintenance never writes data"
        );
        assert_eq!(after.state.balance, before.balance);
        after
    }

    fn at_upgraded(&mut self, current: CurrentStateContext) -> CurrentStateContext {
        let store = self.target(&self.migration.prior, "store");
        let values = [("newLow", "44"), ("newHigh", "1")];
        let (stored, _) = self.call(&store, &mut Some(current), &values);
        let proposal = self.migration.propose_upgrade(&stored, TTL).unwrap();
        self.maintain(proposal)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Landed {
    Whole,
    InPart,
}

#[derive(Debug)]
enum Refused {
    Malformed(MalformedTransaction<Db>),
    Invalid(TransactionInvalid<Db>),
}

fn unsealed(proved: &ProvedIntent) -> funding::UnsealedTransaction {
    let segment = funding::CONTRACT_SEGMENT;
    funding::one_intent("local-test", segment, proved.native().clone())
}

impl WitnessContractTarget {
    fn belongs(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.inner, &other.inner)
    }
}

/// Skip every stage check, as a different host could.
fn forged(
    target: &ContractOperationTarget,
    state: &CurrentStateContext,
    parameters: &TrustedParameters,
    values: &[(&str, &str)],
    rng: &mut StdRng,
) -> Result<PreparedProof> {
    let mut state = copied(state);
    for pair in target.inner.ready_state.operations.iter() {
        let (name, operation) = &*pair;
        let operations = &state.state.operations;
        state.state.operations = operations.insert((**name).clone(), (**operation).clone());
    }
    prepare_unlocked(
        target,
        &state,
        parameters,
        SecretInputs(inputs(values)),
        rng,
    )
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn stored_total_moves_to_the_new_layout_exactly_once() {
    let (mut deployed, initial) = Deployed::new(1601);
    let stage =
        |deployed: &Deployed, token: &CurrentStateContext| deployed.migration.stage(token).unwrap();
    assert_eq!(stage(&deployed, &initial), LayoutStage::Prior);
    let old_total = deployed.target(&deployed.migration.prior, "total");
    let store = deployed.target(&deployed.migration.prior, "store");
    let migrate = deployed.target(&deployed.migration.step, "migrate");
    let new_total = deployed.target(&deployed.migration.next, "total");
    let increase = deployed.target(&deployed.migration.next, "increase");

    let values = [("newLow", "44"), ("newHigh", "1")];
    let (stored, _) = deployed.call(&store, &mut Some(initial), &values);
    let (stored, result) = deployed.call(&old_total, &mut Some(stored), &[]);
    assert_eq!(result, serde_json::json!({"value": "300"}));

    // Before the upgrade the host refuses the migration, and the ledger has no such verifier.
    let mut token = Some(copied(&stored));
    for early in [&migrate, &new_total] {
        let refused = deployed.prepare(early, &mut token, &[]);
        assert_eq!(refused.err(), Some(Error::LayoutMismatch));
        assert!(token.is_some(), "a refused call keeps its token");
    }
    let mut rng = StdRng::seed_from_u64(1602);
    let early = forged(&migrate, &stored, &deployed.k9, &[], &mut rng).unwrap();
    let early = deployed.prove(&early, 9);
    assert!(matches!(
        deployed.execute(&early),
        Err(Refused::Malformed(
            MalformedTransaction::VerifierKeyNotPresent { .. }
        ))
    ));
    let late_total = deployed.prepare(&old_total, &mut Some(copied(&stored)), &[]);
    let late_total = deployed.prove(&late_total.unwrap(), 9);
    let late_store = deployed.prepare(&store, &mut Some(copied(&stored)), &values);
    let late_store = deployed.prove(&late_store.unwrap(), 7);

    // One signed update removes both old verifiers and installs the three new ones.
    let proposal = deployed.migration.propose_upgrade(&stored, TTL).unwrap();
    let summary = proposal.summary().unwrap();
    let changes = summary["verifierChanges"].as_array().unwrap();
    let named: Vec<_> = changes
        .iter()
        .map(|change| {
            let present = |side: &str| !change[side].is_null();
            (
                change["operation"].as_str().unwrap().to_owned(),
                present("priorVerifierSha256"),
                present("nextVerifierSha256"),
            )
        })
        .collect();
    assert_eq!(named.len(), 4);
    for expected in [
        ("migrate", false, true),
        ("increase", false, true),
        ("total", true, true),
        ("store", true, false),
    ] {
        assert!(
            named.contains(&(expected.0.into(), expected.1, expected.2)),
            "{expected:?}"
        );
    }
    assert_eq!(summary["locksContract"], false);
    let upgraded = deployed.maintain(proposal);
    assert_eq!(stage(&deployed, &upgraded), LayoutStage::Upgraded);
    assert!(deployed.migration.propose_upgrade(&upgraded, TTL).is_err());
    assert!(
        deployed
            .migration
            .propose_retirement(&upgraded, TTL)
            .is_err()
    );

    // Version 1 is gone on the ledger, and version 2 must not read version 1 cells.
    assert!(matches!(
        deployed.execute(&late_total),
        Err(Refused::Malformed(MalformedTransaction::InvalidProof(_)))
    ));
    assert!(matches!(
        deployed.execute(&late_store),
        Err(Refused::Malformed(
            MalformedTransaction::VerifierKeyNotPresent { .. }
        ))
    ));
    let mut token = Some(copied(&upgraded));
    for unfit in [&store, &old_total, &new_total, &increase] {
        let refused = deployed.prepare(unfit, &mut token, &[]);
        assert_eq!(refused.err(), Some(Error::LayoutMismatch));
    }
    let unread = forged(&new_total, &upgraded, &deployed.k7, &[], &mut rng);
    assert_eq!(
        unread.err(),
        Some(Error::InvalidPrivateInput),
        "the circuit also refuses"
    );

    // Two hosts may both prove the migration. Only the first one changes the contract.
    let racing = deployed.prepare(&migrate, &mut Some(copied(&upgraded)), &[]);
    let racing = deployed.prove(&racing.unwrap(), 9);
    let (migrated, _) = deployed.call(&migrate, &mut Some(upgraded), &[]);
    assert_eq!(stage(&deployed, &migrated), LayoutStage::Migrated);
    assert_eq!(
        deployed.migration.cells(&migrated).unwrap(),
        inputs(&[("sum", "300"), ("layout", "512")])
    );
    let before = deployed.state_bytes();
    assert!(matches!(
        deployed.execute(&racing),
        Err(Refused::Invalid(TransactionInvalid::Transcript(_)))
    ));
    assert_eq!(deployed.state_bytes(), before);
    let mut token = Some(copied(&migrated));
    for unfit in [&migrate, &store, &old_total] {
        let refused = deployed.prepare(unfit, &mut token, &[]);
        assert_eq!(refused.err(), Some(Error::LayoutMismatch));
    }
    let again = forged(&migrate, &migrated, &deployed.k9, &[], &mut rng);
    assert_eq!(
        again.err(),
        Some(Error::InvalidPrivateInput),
        "the circuit also refuses"
    );

    let (kept, result) = deployed.call(&new_total, &mut Some(migrated), &[]);
    assert_eq!(result, serde_json::json!({"value": "300"}));
    let (raised, _) = deployed.call(&increase, &mut Some(kept), &[("amount", "50")]);

    // Retirement leaves version 2 alone, locked and on the ordinary call path.
    let proposal = deployed.migration.propose_retirement(&raised, TTL).unwrap();
    let summary = proposal.summary().unwrap();
    assert_eq!(summary["locksContract"], true);
    assert_eq!(summary["verifierChanges"][0]["operation"], "migrate");
    assert!(summary["verifierChanges"][0]["nextVerifierSha256"].is_null());
    let retired = deployed.maintain(proposal);
    assert_eq!(stage(&deployed, &retired), LayoutStage::Retired);
    assert!(retired.state.operations.get(&entry("migrate")).is_none());
    assert!(retired.state.maintenance_authority.committee.is_empty());
    let k7 = parameters(7, K7);
    let mut token = Some(retired);
    let mut last = new_total
        .prepare_call(&mut token, &k7, BTreeMap::new(), &mut rng)
        .unwrap();
    let result = last.take_call_result().unwrap().encode().unwrap();
    let result: Json = serde_json::from_slice(&result).unwrap();
    assert_eq!(result, serde_json::json!({"value": "350"}));
    let proved = deployed.prove(&last, 7);
    deployed.execute(&proved).unwrap();
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn finalized_data_decides_which_bundle_a_host_may_use() {
    let (mut deployed, initial) = Deployed::new(1603);
    let upgraded = deployed.at_upgraded(initial);
    let with_cells = |low: &str, high: &str| {
        let wide = plan(&deployed.migration.step).unwrap();
        let mut changed = copied(&upgraded);
        let cells = inputs(&[("sum", low), ("layout", high)]);
        changed.state.data = crate::create_state(&wide, &cells).unwrap();
        changed.state_bytes = encode(&changed.state).unwrap();
        changed
    };
    let stage = |token: &CurrentStateContext| deployed.migration.classify(&token.state);
    assert_eq!(
        stage(&with_cells("255", "255")).unwrap(),
        LayoutStage::Upgraded
    );
    assert_eq!(
        stage(&with_cells("0", "512")).unwrap(),
        LayoutStage::Migrated
    );
    assert_eq!(
        stage(&with_cells("65535", "512")).unwrap(),
        LayoutStage::Migrated
    );
    for (low, high) in [("256", "0"), ("0", "256"), ("0", "511"), ("0", "513")] {
        let refused = stage(&with_cells(low, high));
        assert_eq!(refused.err(), Some(Error::LayoutMismatch), "{low} {high}");
    }
    // Migrated data behind a token that names another version is not read either.
    let relabelled = with_cells("300", "512");
    assert_eq!(
        deployed.migration.stage(&relabelled).err(),
        Some(Error::BindingMismatch)
    );
    assert_eq!(
        deployed.migration.cells(&relabelled).err(),
        Some(Error::BindingMismatch)
    );

    let mut short = copied(&upgraded);
    let mut one = plan(&deployed.migration.prior).unwrap();
    one.state.truncate(1);
    short.state.data = crate::create_state(&one, &inputs(&[("low", "1")])).unwrap();
    assert_eq!(stage(&short).err(), Some(Error::LayoutMismatch));

    let mut long = with_cells("300", "512");
    let StateValue::Array(slots) = long.state.data.get_ref() else {
        panic!("root array")
    };
    let extended = slots.push(slots.get(0).unwrap().clone());
    long.state.data = ChargedState::new(StateValue::Array(extended));
    assert_eq!(stage(&long).err(), Some(Error::LayoutMismatch));

    // The verifiers alone never decide the layout, not even before and after the upgrade.
    let mut early = with_cells("300", "512");
    early.state.operations = deployed
        .migration
        .prior
        .inner
        .ready_state
        .operations
        .clone();
    early.state.maintenance_authority.counter = 0;
    assert_eq!(stage(&early).err(), Some(Error::LayoutMismatch));
    let mut done = copied(&upgraded);
    done.state.operations = deployed.migration.next.inner.ready_state.operations.clone();
    done.state.maintenance_authority = deployed.migration.locked_authority();
    assert_eq!(stage(&done).err(), Some(Error::LayoutMismatch));

    let mut foreign = copied(&upgraded);
    foreign.state.maintenance_authority.counter = 2;
    assert_eq!(stage(&foreign).err(), Some(Error::BindingMismatch));
    let mut incomplete = copied(&upgraded);
    let operations = &incomplete.state.operations;
    incomplete.state.operations = operations.remove(&entry("migrate"));
    assert_eq!(stage(&incomplete).err(), Some(Error::BindingMismatch));

    let mut funded = copied(&upgraded);
    let token = TokenType::Unshielded(UnshieldedTokenType(HashOutput([1; 32])));
    funded.state.balance = funded.state.balance.insert(token, 1);
    assert_eq!(stage(&funded).err(), Some(Error::BindingMismatch));

    // A target of another deployment is not part of this migration at all.
    let (other, _) = Deployed::new(1604);
    let unrelated = other.target(&other.migration.step, "migrate");
    let mut token = Some(upgraded);
    let refused = deployed.prepare(&unrelated, &mut token, &[]);
    assert_eq!(refused.err(), Some(Error::BindingMismatch));
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn a_call_whose_result_fits_no_version_keeps_the_state_token() {
    let (mut deployed, initial) = Deployed::new(1609);
    let upgraded = deployed.at_upgraded(initial);
    let migrate = deployed.target(&deployed.migration.step, "migrate");
    let wide = plan(&deployed.migration.step).unwrap();
    // Version 2 now expects 513, so the 512 that `migrate` writes would strand the contract.
    let next = Arc::get_mut(&mut deployed.migration.next.inner).unwrap();
    let cells = inputs(&[("sum", "0"), ("layout", "513")]);
    next.ready_state.data = crate::create_state(&wide, &cells).unwrap();
    let mut token = Some(upgraded);
    let refused = deployed.prepare(&migrate, &mut token, &[]);
    assert_eq!(refused.err(), Some(Error::LayoutMismatch));
    assert!(token.is_some(), "the call was never prepared for proving");
}

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn refuses_versions_that_one_state_could_fit() {
    let mut rng = StdRng::seed_from_u64(1605);
    let owner = SigningKey::sample(&mut rng).verifying_key();
    let next = || bundles(&["next-increase", "next-total"]);
    let mut build = |prior: ContractBundleSet, step: &[&str], next, config: &[u8]| {
        LayoutMigration::new(
            prior,
            bundles(step),
            next,
            config,
            owner.clone(),
            TTL,
            &mut rng,
        )
        .err()
    };
    let empty = br#"{"state":{}}"#;
    assert_eq!(
        build(next(), &["migration-migrate"], next(), empty),
        Some(Error::LayoutMismatch),
        "the sealed number is readable by the earlier version too"
    );
    let prior = ["prior-store", "prior-total"];
    assert_eq!(
        build(bundles(&prior), &prior, next(), START),
        Some(Error::BindingMismatch),
        "version 2 already has one of the entrypoints"
    );
    assert_eq!(
        build(bundles(&prior), &["migration-migrate"], next(), START),
        None
    );

    // Two entrypoints that version 2 lacks could run in either order.
    let mut double = versions(owner, &mut rng);
    double.next = std::mem::replace(
        &mut double.step,
        WitnessContractTarget {
            inner: double.prior.inner.clone(),
        },
    );
    assert_eq!(double.check_versions(), Err(Error::BindingMismatch));
}

#[test]
#[ignore = "requires all eight pinned layout migration bundles and K7 and K9 parameters"]
fn refuses_a_checkpoint_in_any_version() {
    let mut rng = StdRng::seed_from_u64(1606);
    let owner = SigningKey::sample(&mut rng).verifying_key();
    let mut build = |prior: &[&str], step: &[&str], next: &[&str]| {
        let [prior, step, next] = [prior, step, next].map(bundles);
        LayoutMigration::new(prior, step, next, START, owner.clone(), TTL, &mut rng).err()
    };
    let refused = Some(Error::UnsupportedActivity);
    let (prior, step) = (["prior-store", "prior-total"], ["migration-migrate"]);
    let next = ["next-increase", "next-total"];
    assert_eq!(build(&prior, &step, &next), None);
    // Every other rule accepts these versions. The checkpoint in version 1 is guarded.
    assert_eq!(build(&["checkpoint-prior-store"], &step, &next), refused);
    assert_eq!(
        build(&prior, &["checkpoint-migration-migrate"], &next),
        refused
    );
    assert_eq!(build(&prior, &step, &["checkpoint-next-increase"]), refused);
}

struct Stored(Vec<u8>);

impl client::JournalStore for Stored {
    async fn load(
        &self,
        _: &str,
    ) -> std::result::Result<client::StoredRecord, client::HostFailure> {
        Ok(client::StoredRecord {
            private_bytes: self.0.clone().into(),
            revision: 2,
        })
    }

    async fn persist(
        &self,
        _: &client::RecoveryRecord,
        _: Option<u64>,
    ) -> std::result::Result<client::StoreAcknowledgement, client::HostFailure> {
        Err(client::HostFailure)
    }

    async fn compare_exchange(
        &self,
        _: &client::RecoveryRecord,
    ) -> std::result::Result<client::CasReceipt, client::HostFailure> {
        Err(client::HostFailure)
    }
}

/// Reload one attempt as a new process would, in the phase its journal reached.
fn journaled(
    sealed: &funding::SealedTransaction,
    state: &[u8],
    operation: &str,
    phase: &str,
    commit: bool,
) -> SubmissionAttempt {
    let id = "a".repeat(64);
    let policy = NetworkPolicy {
        network_id: "local-test".into(),
        genesis: "1".repeat(64),
        spec_version: 2_001_100,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 1,
    };
    let bytes = encode(sealed).unwrap();
    let bound = client::PublicTransactionReference::from_bytes(policy, &bytes, 20, state)
        .unwrap()
        .bound_view();
    let context = serde_json::json!({
        "protocolVersion": 1, "namespace": "test", "baseRevision": "r0", "attemptId": id,
        "capabilities": [{
            "id": "store", "namespace": "test", "keyPrefix": "cache/", "operations": [host::CAS]
        }], "operations": [], "providers": [], "commitCapability": "store"
    });
    let mut runtime = host::Runtime::new(
        serde_json::from_value(context).unwrap(),
        &BTreeMap::new(),
        bound.contract_address().into(),
        operation.into(),
    )
    .unwrap();
    runtime.execution_finished(true).unwrap();
    let attempt = SubmissionAttempt::new(bound, &id, &mut runtime).unwrap();
    let mut record: Json =
        serde_json::from_slice(&attempt.record().private_bytes().unwrap()).unwrap();
    record["phase"] = phase.into();
    if commit {
        record["cas"] = serde_json::json!({
            "identity": record["identity"], "revision": "r1", "committed": phase != "Conflicted"
        });
    }
    let store = Stored(serde_json::to_vec(&record).unwrap());
    block_on(SubmissionAttempt::recover(&store, &id)).unwrap()
}

fn finalized(attempt: &SubmissionAttempt) -> FinalizedReceipt {
    let transaction = attempt.transaction();
    let policy = transaction.policy();
    FinalizedReceipt {
        chain: ChainIdentity {
            network_id: policy.network_id.clone(),
            genesis: policy.genesis.clone(),
            spec_version: policy.spec_version,
            transaction_version: policy.transaction_version,
            profile: policy.profile.clone(),
        },
        block_hash: "2".repeat(64),
        height: 21,
        finalized_hash: "3".repeat(64),
        finalized_height: 22,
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

#[test]
#[ignore = "requires the five pinned layout migration bundles and K7 and K9 parameters"]
fn a_new_process_finishes_a_migration_interrupted_after_the_upgrade() {
    const MAINTENANCE: &str = "__noctium_maintenance";
    let (mut deployed, initial) = Deployed::new(1606);
    let seal = |intent: ProvedNativeIntent| {
        funding::one_intent("local-test", funding::CONTRACT_SEGMENT, intent)
            .seal(StdRng::seed_from_u64(1607))
    };
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let deployment = crate::native_client::prove_deployment(
        deployed.migration.prior().deployment_intent(),
        parameters,
    )
    .unwrap();
    let deployment = journaled(
        &seal(deployment),
        &deployed.state_bytes(),
        "store",
        "Committed",
        true,
    );

    let store = deployed.target(&deployed.migration.prior, "store");
    let values = [("newLow", "44"), ("newHigh", "1")];
    let (stored, _) = deployed.call(&store, &mut Some(initial), &values);
    let proposal = deployed.migration.propose_upgrade(&stored, TTL).unwrap();
    let signature = deployed
        .owner
        .sign(&mut deployed.rng, &proposal.signing_bytes());
    let signature = encode(&signature).unwrap();
    let mut rng = StdRng::seed_from_u64(1608);
    let foreign = SigningKey::sample(&mut rng).sign(&mut rng, &proposal.signing_bytes());
    let foreign = encode(&foreign).unwrap();
    assert!(
        deployed
            .migration
            .authorize(&proposal, &foreign, &mut rng)
            .is_err()
    );
    let upgrade = deployed
        .migration
        .authorize(&proposal, &signature, &mut rng)
        .unwrap();
    deployed.maintain(proposal);
    let upgrade = seal(upgrade);
    let state = deployed.state_bytes();

    // The first process is gone. The next one has bundles, the owner's public key and a journal.
    let restored = versions(deployed.owner.verifying_key(), &mut rng);
    assert_ne!(
        restored.contract_address(),
        deployed.migration.contract_address()
    );
    let submitted = journaled(&upgrade, &state, MAINTENANCE, "Submitted", false);
    let committed = journaled(&upgrade, &state, MAINTENANCE, "Committed", true);
    let receipt = finalized(&committed);
    assert!(
        restored.admit(&committed, &receipt).is_err(),
        "the address is still unknown"
    );
    let restored = restored
        .restore_deployment(&deployment, TTL, &mut rng)
        .unwrap();
    assert_eq!(
        restored.contract_address(),
        deployed.migration.contract_address()
    );
    // A commit receipt in a journal that never reached the committed phase is not enough.
    let inconsistent = journaled(&upgrade, &state, MAINTENANCE, "Accepted", true);
    for early in [&submitted, &inconsistent] {
        let refused = restored.admit(early, &receipt);
        assert_eq!(refused.err(), Some(Error::BindingMismatch));
    }
    let mut later = receipt.clone();
    later.contract_state[0] ^= 1;
    assert!(restored.admit(&committed, &later).is_err());
    let mut unrelated = receipt.clone();
    unrelated.transaction_id = "5".repeat(64);
    let mut elsewhere = receipt.clone();
    elsewhere.contract_address = "6".repeat(64);
    let mut unfinalized = receipt.clone();
    unfinalized.finalized_height = receipt.height - 1;
    for wrong in [unrelated, elsewhere, unfinalized] {
        let refused = restored.admit(&committed, &wrong);
        assert_eq!(refused.err(), Some(Error::BindingMismatch));
    }
    let crossed = journaled(&upgrade, &state, "migrate", "Committed", true);
    assert!(restored.admit(&crossed, &receipt).is_err());

    let current = restored.admit(&committed, &receipt).unwrap();
    assert_eq!(restored.stage(&current).unwrap(), LayoutStage::Upgraded);
    assert_eq!(
        restored.cells(&current).unwrap(),
        inputs(&[("low", "44"), ("high", "1")])
    );
    deployed.migration = restored;
    let mut token = Some(current);
    let old_total = deployed.target(&deployed.migration.prior, "total");
    let refused = deployed.prepare(&old_total, &mut token, &[]);
    assert_eq!(refused.err(), Some(Error::LayoutMismatch));
    let migrate = deployed.target(&deployed.migration.step, "migrate");
    let (migrated, _) = deployed.call(&migrate, &mut token, &[]);
    assert_eq!(
        deployed.migration.stage(&migrated).unwrap(),
        LayoutStage::Migrated
    );
    let new_total = deployed.target(&deployed.migration.next, "total");
    let (_, result) = deployed.call(&new_total, &mut Some(migrated), &[]);
    assert_eq!(result, serde_json::json!({"value": "300"}));
}
