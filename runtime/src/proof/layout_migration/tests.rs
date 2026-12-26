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
const K9: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const START: &[u8] = br#"{"state":{"low":"0","high":"0"}}"#;

fn bundles(names: &[&str]) -> ContractBundleSet {
    let root = PathBuf::from(env::var_os("NOCTIUM_LAYOUT_MIGRATION_BUNDLES").unwrap());
    let pins: BTreeMap<String, String> =
        serde_json::from_str(&env::var("NOCTIUM_LAYOUT_MIGRATION_PINS").unwrap()).unwrap();
    let load = |name: &&str| artifacts::verify(&root.join(name), Some(&pins[*name])).unwrap();
    ContractBundleSet::new(names.iter().map(load).collect()).unwrap()
}

fn parameters() -> TrustedParameters {
    let directory = PathBuf::from(env::var_os("MIDNIGHT_PP").unwrap());
    let bytes = std::fs::read(directory.join("bls_midnight_2p9")).unwrap();
    TrustedParameters::from_bytes(&bytes, 9, K9).unwrap()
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

fn badge(owner: VerifyingKey, rng: &mut StdRng) -> LayoutMigration {
    let config = serde_json::json!({"state": {
        "count": "0", "active": false, "level": "0", "owner": "0", "label": bytes("bytes", &[0; 32]),
        "note": bytes("opaqueBytes", b"note"), "title": title()
    }});
    LayoutMigration::new(
        bundles(&["kinds-prior-store"]),
        bundles(&["kinds-migration-migrate"]),
        bundles(&["kinds-next-cells"]),
        &serde_json::to_vec(&config).unwrap(),
        owner,
        TTL,
        rng,
    )
    .unwrap()
}

fn wide(owner: VerifyingKey, rng: &mut StdRng) -> LayoutMigration {
    let zeros: BTreeMap<_, _> = (0..16)
        .map(|index| (format!("c{index}"), "0"))
        .chain([("layout".into(), "0")])
        .collect();
    LayoutMigration::new(
        bundles(&["wide-prior-store"]),
        bundles(&["wide-migration-migrate"]),
        bundles(&["wide-next-cells"]),
        &serde_json::to_vec(&serde_json::json!({"state": zeros})).unwrap(),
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

fn bytes(kind: &str, values: &[u8]) -> Json {
    serde_json::json!({"kind": kind, "values": values})
}

fn badge_values(level: &str) -> BTreeMap<String, Json> {
    let mut values = inputs(&[
        ("newCount", "255"),
        ("newLevel", level),
        ("newOwner", "258"),
    ]);
    values.insert("newActive".into(), true.into());
    values.insert("newLabel".into(), bytes("bytes", &[7; 32]));
    values
}

fn title() -> Json {
    serde_json::json!({"kind": "opaqueString", "value": "title"})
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
    k9: TrustedParameters,
    rng: StdRng,
}

impl Deployed {
    fn new(seed: u64) -> (Self, CurrentStateContext) {
        Self::of(versions, seed)
    }

    fn of(
        contract: fn(VerifyingKey, &mut StdRng) -> LayoutMigration,
        seed: u64,
    ) -> (Self, CurrentStateContext) {
        let mut rng = StdRng::seed_from_u64(seed);
        let owner = SigningKey::sample(&mut rng);
        Self::owned(contract, owner, rng)
    }

    fn owned(
        contract: fn(VerifyingKey, &mut StdRng) -> LayoutMigration,
        owner: SigningKey,
        mut rng: StdRng,
    ) -> (Self, CurrentStateContext) {
        let migration = contract(owner.verifying_key(), &mut rng);
        let k9 = parameters();
        for target in [migration.prior(), migration.migration(), migration.next()] {
            target.check_keys(&k9).unwrap();
        }
        let ledger = apply(
            &LedgerState::<Db>::new("local-test"),
            &transaction(migration.prior().deployment_intent().unwrap().clone()),
        );
        let deployed = Self {
            migration,
            ledger,
            owner,
            k9,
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
        version.operation(name, &self.k9, TTL).unwrap()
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
            &self.k9,
            inputs(values),
            &ledger::structure::INITIAL_PARAMETERS,
            &mut rng,
        )
    }

    fn prove(&mut self, prepared: &PreparedProof) -> ProvedIntent {
        let prover = LocalProver::new(StdRng::from_rng(&mut self.rng).unwrap());
        block_on(prepared.prove(&prover, &self.k9, MAX_RESPONSE, pending())).unwrap()
    }

    /// Prove one call and execute it on the ledger. The private result comes back as JSON.
    fn call(
        &mut self,
        target: &ContractOperationTarget,
        current: &mut Option<CurrentStateContext>,
        values: &[(&str, &str)],
    ) -> (CurrentStateContext, Json) {
        let prepared = self.prepare(target, current, values).unwrap();
        assert!(current.is_none(), "a prepared call consumes its token");
        self.finish(prepared)
    }

    fn finish(&mut self, mut prepared: PreparedProof) -> (CurrentStateContext, Json) {
        let proved = self.prove(&prepared);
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

    fn propose(&mut self, current: &CurrentStateContext) -> Result<MaintenanceProposal> {
        self.migration.propose_upgrade(
            current,
            TTL,
            &ledger::structure::INITIAL_PARAMETERS,
            &mut self.rng,
        )
    }

    fn store_badge(&mut self, current: CurrentStateContext, level: &str) -> CurrentStateContext {
        let store = self.target(&self.migration.prior, "store");
        let mut rng = StdRng::from_rng(&mut self.rng).unwrap();
        let (token, values) = (&mut Some(current), badge_values(level));
        let prepared = self.migration.prepare_call(
            &store,
            token,
            &self.k9,
            values,
            &ledger::structure::INITIAL_PARAMETERS,
            &mut rng,
        );
        self.finish(prepared.unwrap()).0
    }

    fn at_upgraded(&mut self, current: CurrentStateContext) -> CurrentStateContext {
        let store = self.target(&self.migration.prior, "store");
        let values = [("newLow", "44"), ("newHigh", "1")];
        let (stored, _) = self.call(&store, &mut Some(current), &values);
        let proposal = self.propose(&stored).unwrap();
        self.maintain(proposal)
    }

    fn at_migrated(&mut self, current: CurrentStateContext) -> CurrentStateContext {
        let upgraded = self.at_upgraded(current);
        let migrate = self.target(&self.migration.step, "migrate");
        self.call(&migrate, &mut Some(upgraded), &[]).0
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
        &ledger::structure::INITIAL_PARAMETERS,
        rng,
    )
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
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
    let early = deployed.prove(&early);
    assert!(matches!(
        deployed.execute(&early),
        Err(Refused::Malformed(
            MalformedTransaction::VerifierKeyNotPresent { .. }
        ))
    ));
    let late_total = deployed.prepare(&old_total, &mut Some(copied(&stored)), &[]);
    let late_total = deployed.prove(&late_total.unwrap());
    let late_store = deployed.prepare(&store, &mut Some(copied(&stored)), &values);
    let late_store = deployed.prove(&late_store.unwrap());

    // One signed update removes both old verifiers and installs the three new ones.
    let proposal = deployed.propose(&stored).unwrap();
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
    let again = deployed.propose(&upgraded);
    assert_eq!(again.err(), Some(Error::BindingMismatch));
    let early = deployed.migration.propose_retirement(&upgraded, TTL);
    assert_eq!(early.err(), Some(Error::BindingMismatch));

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
    let unread = forged(&new_total, &upgraded, &deployed.k9, &[], &mut rng);
    assert_eq!(
        unread.err(),
        Some(Error::InvalidPrivateInput),
        "the circuit also refuses"
    );

    // Two hosts may both prove the migration. Only the first one changes the contract.
    let racing = deployed.prepare(&migrate, &mut Some(copied(&upgraded)), &[]);
    let racing = deployed.prove(&racing.unwrap());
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
    let k9 = parameters();
    let mut token = Some(retired);
    let mut last = new_total
        .prepare_call(
            &mut token,
            &k9,
            BTreeMap::new(),
            &ledger::structure::INITIAL_PARAMETERS,
            &mut rng,
        )
        .unwrap();
    let result = last.take_call_result().unwrap().encode().unwrap();
    let result: Json = serde_json::from_slice(&result).unwrap();
    assert_eq!(result, serde_json::json!({"value": "350"}));
    let proved = deployed.prove(&last);
    deployed.execute(&proved).unwrap();
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn finalized_data_decides_which_bundle_a_host_may_use() {
    let (mut deployed, initial) = Deployed::new(1603);
    let upgraded = deployed.at_upgraded(initial);
    let with_cells = |version: &WitnessContractTarget, [first, second]: [&str; 2]| {
        let layout = plan(version).unwrap();
        let mut changed = copied(&upgraded);
        let cells = [(&layout.state[0], first), (&layout.state[1], second)]
            .map(|(cell, value)| (cell.name.clone(), Json::from(value)));
        changed.state.data = crate::create_state(&layout, &BTreeMap::from(cells)).unwrap();
        changed.state_bytes = encode(&changed.state).unwrap();
        changed
    };
    let stage = |token: &CurrentStateContext| deployed.migration.classify(&token.state);
    let (prior, next) = (deployed.migration.prior(), deployed.migration.next());
    for (version, cells, expected) in [
        (prior, ["255", "255"], LayoutStage::Upgraded),
        (next, ["0", "512"], LayoutStage::Migrated),
        (next, ["65535", "512"], LayoutStage::Migrated),
    ] {
        assert_eq!(
            stage(&with_cells(version, cells)),
            Ok(expected),
            "{cells:?}"
        );
    }
    for cells in [["44", "1"], ["0", "511"], ["0", "513"]] {
        let refused = stage(&with_cells(next, cells));
        assert_eq!(refused.err(), Some(Error::LayoutMismatch), "{cells:?}");
    }
    // Migrated data behind a token that names another version is not read either.
    let relabelled = with_cells(next, ["300", "512"]);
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

    let mut long = with_cells(next, ["300", "512"]);
    let StateValue::Array(slots) = long.state.data.get_ref() else {
        panic!("root array")
    };
    let extended = slots.push(slots.get(0).unwrap().clone());
    long.state.data = ChargedState::new(StateValue::Array(extended));
    assert_eq!(stage(&long).err(), Some(Error::LayoutMismatch));

    // The verifiers alone never decide the layout, not even before and after the upgrade.
    let mut early = with_cells(next, ["300", "512"]);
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
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_state_token_of_another_contract_with_the_same_owner_is_refused() {
    let (mut own, initial) = Deployed::new(1623);
    let rng = StdRng::seed_from_u64(1624);
    let (mut other, foreign) = Deployed::owned(versions, own.owner.clone(), rng);
    let address = own.migration.contract_address();
    assert_ne!(address, other.migration.contract_address());
    assert_eq!(initial.state_bytes, foreign.state_bytes);
    let mismatch = Some(Error::BindingMismatch);

    assert!(other.propose(&foreign).is_ok());
    assert!(own.propose(&initial).is_ok());
    assert_eq!(own.propose(&foreign).err(), mismatch);
    assert!(own.migration.cells(&initial).is_ok());
    assert_eq!(own.migration.cells(&foreign).err(), mismatch);
    let total = own.target(&own.migration.prior, "total");
    assert!(
        own.prepare(&total, &mut Some(copied(&initial)), &[])
            .is_ok()
    );
    let mut token = Some(copied(&foreign));
    assert_eq!(own.prepare(&total, &mut token, &[]).err(), mismatch);
    assert!(token.is_some(), "a refused call keeps its token");

    let changes: [fn(&mut CurrentStateContext); 5] = [
        |token| token.address = "6".repeat(64),
        |token| token.deployment_identity = "6".repeat(64),
        |token| token.contract_set_identity = "6".repeat(64),
        |token| token.state_schema_sha256 = "6".repeat(64),
        |token| token.state_bytes.push(0),
    ];
    assert_eq!(own.migration.stage(&initial), Ok(LayoutStage::Prior));
    for (field, change) in changes.iter().enumerate() {
        let mut changed = copied(&initial);
        change(&mut changed);
        assert_eq!(own.migration.stage(&changed).err(), mismatch, "{field}");
    }
    let mut incomplete = copied(&initial);
    incomplete.state.operations = incomplete.state.operations.remove(&entry("total"));
    incomplete.state_bytes = encode(&incomplete.state).unwrap();
    assert_eq!(own.propose(&incomplete).err(), mismatch);

    let migrated = own.at_migrated(initial);
    let foreign = other.at_migrated(foreign);
    assert_eq!(migrated.state_bytes, foreign.state_bytes);
    assert!(own.migration.propose_retirement(&migrated, TTL).is_ok());
    let refused = own.migration.propose_retirement(&foreign, TTL);
    assert_eq!(refused.err(), mismatch);
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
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
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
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
        "the migration reads the cells of another version"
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
#[ignore = "requires the pinned checkpoint bundles and K9 parameters"]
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
    let with_checkpoint = ["checkpoint-prior-store"];
    assert_eq!(build(&prior, &with_checkpoint, &next), refused, "migration");
    // Every other rule accepts these versions. The checkpoint in version 1 is guarded.
    assert_eq!(build(&["checkpoint-prior-store"], &step, &next), refused);
    assert_eq!(build(&prior, &step, &["checkpoint-next-increase"]), refused);
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_migration_must_name_the_cells_of_both_versions() {
    let mut rng = StdRng::seed_from_u64(1610);
    let owner = SigningKey::sample(&mut rng).verifying_key();
    let migration = versions(owner, &mut rng);
    let next = &migration.next.inner.ready_state.data;
    let check = |change: &dyn Fn(&mut Plan, &mut Plan, &mut Plan)| {
        let [mut old, mut step, mut new] =
            [&migration.prior, &migration.step, &migration.next].map(|v| plan(v).unwrap());
        change(&mut old, &mut step, &mut new);
        check_cells(&old, &step, &new, next.get_ref())
    };
    let uint = |bound: u32| serde_json::json!({"cell": format!("UIntRange<{bound}>")});
    assert_eq!(check(&|_, _, _| ()), Ok(()));

    let contract = Err(Error::BindingMismatch);
    assert_eq!(check(&|_, step, _| step.prior_state = None), contract);
    let cells = &plan(&migration.prior).unwrap().state;
    assert_eq!(
        check(&|old, _, _| old.prior_state = Some(cells.clone())),
        contract
    );
    assert_eq!(
        check(&|_, _, new| new.prior_state = Some(cells.clone())),
        contract
    );

    let other = Err(Error::LayoutMismatch);
    let read = |step: &mut Plan, change: &dyn Fn(&mut Vec<crate::StateDecl>)| {
        change(step.prior_state.as_mut().unwrap());
    };
    assert_eq!(
        check(&|_, step, _| read(step, &|cells| cells[0].name = "sum".into())),
        other
    );
    assert_eq!(
        check(&|_, step, _| read(step, &|cells| cells.swap(0, 1))),
        other
    );
    assert_eq!(
        check(&|_, step, _| read(step, &|cells| cells[1].kind = uint(255))),
        other
    );
    assert_eq!(
        check(&|_, step, _| read(step, &|cells| cells.truncate(1))),
        other
    );
    assert_eq!(
        check(&|_, step, _| step.state[0].name = "low".into()),
        other
    );
    assert_eq!(check(&|_, step, _| step.state[0].kind = uint(65535)), other);
    assert_eq!(check(&|_, step, _| step.state.truncate(1)), other);
    assert_eq!(
        check(&|old, step, _| {
            old.state.truncate(1);
            read(step, &|cells| cells.truncate(1));
        }),
        other,
        "a migration keeps the number of cells"
    );
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn some_slot_must_tell_the_versions_apart() {
    let mut rng = StdRng::seed_from_u64(1611);
    let owner = SigningKey::sample(&mut rng).verifying_key();
    let migration = versions(owner, &mut rng);
    let next = &migration.next.inner.ready_state.data;
    let check = |bound: u32, sealed: bool| {
        let [mut old, mut step, mut new] =
            [&migration.prior, &migration.step, &migration.next].map(|v| plan(v).unwrap());
        for cells in [&mut old.state, step.prior_state.as_mut().unwrap()] {
            for cell in cells {
                cell.kind = serde_json::json!({"cell": format!("UIntRange<{bound}>")});
            }
        }
        new.state[1].sealed = sealed;
        check_cells(&old, &step, &new, next.get_ref())
    };
    assert_eq!(check(256, false), Ok(()), "the widths differ");
    assert_eq!(
        check(512, true),
        Ok(()),
        "version 1 cannot hold the sealed 512"
    );
    assert_eq!(check(513, true), Err(Error::LayoutMismatch));
    assert_eq!(check(512, false), Err(Error::LayoutMismatch));
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_migration_is_never_deployed() {
    let mut rng = StdRng::seed_from_u64(1612);
    let owner = SigningKey::sample(&mut rng).verifying_key();
    let step = plan(&versions(owner, &mut rng).step).unwrap();
    let cells = inputs(&[("sum", "300"), ("layout", "512")]);
    assert_eq!(
        crate::constructor::deployment_state(&step, &cells)
            .unwrap_err()
            .to_string(),
        "a migration changes a deployed contract and cannot be deployed"
    );
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_plan_with_other_prior_cells_than_the_compiler_metadata_is_refused() {
    let bundles = PathBuf::from(env::var_os("NOCTIUM_LAYOUT_MIGRATION_BUNDLES").unwrap());
    let source = bundles.join("migration-migrate");
    let copy = env::temp_dir().canonicalize().unwrap();
    let copy = copy.join(format!("noctium-prior-cells-{}", std::process::id()));
    let mut manifest = artifacts::verify(&source, None).unwrap().manifest().clone();
    for entry in &mut manifest.entries {
        let mut content = std::fs::read(source.join(&entry.path)).unwrap();
        if entry.role == artifacts::Role::Plan {
            let mut plan: Json = serde_json::from_slice(&content).unwrap();
            plan["priorState"][0]["name"] = "sum".into();
            content = serde_json::to_vec(&plan).unwrap();
            entry.sha256 = artifacts::digest(&content);
            entry.size = content.len() as u64;
        }
        let path = copy.join(&entry.path);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, content).unwrap();
    }
    let manifest = artifacts::manifest_bytes(&manifest).unwrap();
    std::fs::write(copy.join("manifest.json"), manifest).unwrap();
    let refused = artifacts::verify(&copy, None).err().unwrap().to_string();
    std::fs::remove_dir_all(&copy).unwrap();
    assert!(
        refused.contains("the prior cells of the plan differ from compiler metadata"),
        "{refused}"
    );
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn cells_of_every_kind_move_to_their_new_form() {
    let (mut deployed, initial) = Deployed::of(badge, 1613);
    let mut rng = StdRng::seed_from_u64(1614);
    let stored = deployed.store_badge(initial, "255");
    let proposal = deployed.propose(&stored).unwrap();
    let upgraded = deployed.maintain(proposal);
    let read = deployed.target(&deployed.migration.next, "cells");
    let early = forged(&read, &upgraded, &deployed.k9, &[], &mut rng);
    assert_eq!(early.err(), Some(Error::InvalidPrivateInput));

    let migrate = deployed.target(&deployed.migration.step, "migrate");
    let (migrated, _) = deployed.call(&migrate, &mut Some(upgraded), &[]);
    assert_eq!(
        deployed.migration.stage(&migrated),
        Ok(LayoutStage::Migrated)
    );
    let again = forged(&migrate, &migrated, &deployed.k9, &[], &mut rng);
    assert_eq!(again.err(), Some(Error::InvalidPrivateInput));
    let cells = deployed.migration.cells(&migrated).unwrap();
    assert_eq!(cells["note"], bytes("opaqueBytes", b"note"));
    assert_eq!(cells["title"], title());
    let (_, result) = deployed.call(&read, &mut Some(migrated), &[]);
    let mut owner = [0; 32];
    owner[..2].copy_from_slice(&[2, 1]);
    assert_eq!(
        result,
        serde_json::json!({
            "shownCount": "255", "shownFlags": "1", "shownLevel": "255",
            "shownOwner": bytes("bytes", &owner), "shownLabel": bytes("bytes", &[7; 32]),
        })
    );
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn no_upgrade_is_proposed_for_cells_that_the_migration_cannot_convert() {
    let (mut deployed, initial) = Deployed::of(badge, 1615);
    let unfit = deployed.store_badge(initial, "256");
    assert_eq!(deployed.propose(&unfit).err(), Some(Error::LayoutMismatch));
    let fit = deployed.store_badge(unfit, "255");
    assert!(deployed.propose(&fit).is_ok());
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn no_upgrade_is_proposed_to_a_version_that_refuses_the_migrated_cells() {
    let mut rng = StdRng::seed_from_u64(1616);
    let owner = SigningKey::sample(&mut rng).verifying_key();
    let refused = LayoutMigration::new(
        bundles(&["prior-store", "prior-total"]),
        bundles(&["migration-migrate"]),
        bundles(&["resealed-next-total"]),
        START,
        owner,
        TTL,
        &mut rng,
    );
    assert_eq!(refused.err(), Some(Error::LayoutMismatch));

    let (mut deployed, initial) = Deployed::new(1617);
    assert!(deployed.propose(&initial).is_ok());
    let layout = plan(&deployed.migration.next).unwrap();
    let sealed = inputs(&[("sum", "0"), ("layout", "513")]);
    let next = Arc::get_mut(&mut deployed.migration.next.inner).unwrap();
    next.ready_state.data = crate::create_state(&layout, &sealed).unwrap();
    let refused = deployed.propose(&initial).err();
    assert_eq!(refused, Some(Error::LayoutMismatch));
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_version_one_call_before_the_upgrade_can_block_the_migration() {
    let (mut deployed, initial) = Deployed::of(badge, 1618);
    let fit = deployed.store_badge(initial, "255");
    let proposal = deployed.propose(&fit).unwrap();
    let unfit = deployed.store_badge(fit, "256");
    let (upgrade, _) = proposal.sign(&deployed.owner, &mut deployed.rng).unwrap();
    deployed.ledger = apply(&deployed.ledger, &transaction(upgrade));

    let state: ContractState<Db> = decode(&deployed.state_bytes()).unwrap();
    let mut upgraded = copied(&unfit);
    upgraded.contract_set_identity = deployed.migration.step.identity().to_owned();
    upgraded.state_schema_sha256 = deployed.migration.step.inner.state_schema_sha256.clone();
    upgraded.state_bytes = deployed.state_bytes();
    upgraded.state = state.clone();
    assert_eq!(
        deployed.migration.stage(&upgraded),
        Ok(LayoutStage::Upgraded)
    );
    let migrate = deployed.target(&deployed.migration.step, "migrate");
    let refused = deployed.prepare(&migrate, &mut Some(copied(&upgraded)), &[]);
    assert_eq!(refused.err(), Some(Error::InvalidPrivateInput));

    let mut returned = state.clone();
    returned.operations = unfit.state.operations.clone();
    returned.maintenance_authority.counter = 2;
    let prior = deployed.migration.prior();
    let removed = state.operations.iter().map(|pair| {
        let (entry, _) = &*pair;
        KeyUpdate::Remove((**entry).clone())
    });
    let store = prior.circuit_verifier("store").unwrap();
    let updates = removed
        .chain([KeyUpdate::Insert(entry("store"), store)])
        .collect();
    let proposal = prior.maintenance_proposal(&upgraded, &returned, updates, TTL);
    let (intent, _) = proposal
        .unwrap()
        .sign(&deployed.owner, &mut deployed.rng)
        .unwrap();
    deployed.ledger = apply(&deployed.ledger, &transaction(intent));
    assert_eq!(deployed.state_bytes(), encode(&returned).unwrap());
    let mut current = copied(&unfit);
    current.state_bytes = encode(&returned).unwrap();
    current.state = returned;
    let stage = deployed.migration.stage(&current);
    assert_eq!(
        stage,
        Err(Error::BindingMismatch),
        "this host has no way back"
    );
    let store = deployed.target(deployed.migration.prior(), "store");
    let values = SecretInputs(badge_values("255"));
    let mut rng = StdRng::seed_from_u64(1619);
    let call = prepare_unlocked(
        &store,
        &current,
        &deployed.k9,
        values,
        &ledger::structure::INITIAL_PARAMETERS,
        &mut rng,
    )
    .unwrap();
    let call = deployed.prove(&call);
    deployed.execute(&call).unwrap();
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_large_number_marks_a_cell_whose_form_stays_until_another_write() {
    let (mut deployed, mut current) = Deployed::new(1620);
    let mut rng = StdRng::seed_from_u64(1621);
    let step = bundles(&["literal-migration-migrate"]);
    let step = migration_target(step, &deployed.migration.prior, TTL, &mut rng).unwrap();
    step.check_keys(&deployed.k9).unwrap();
    let migrate = deployed.target(&step, "migrate");
    let new = plan(&step).unwrap();
    let mut old = new.clone();
    old.state = new.prior_state.clone().unwrap();
    let cells = |plan: &Plan, layout: &str| {
        crate::create_state(plan, &inputs(&[("sum", "300"), ("layout", layout)])).unwrap()
    };
    let address = parse_contract_address(deployed.migration.contract_address()).unwrap();
    let mut place = |deployed: &mut Deployed, data: ChargedState<Db>| {
        current.state.operations = step.inner.ready_state.operations.clone();
        current.state.data = data;
        current.state_bytes = encode(&current.state).unwrap();
        let contracts = &deployed.ledger.contract;
        deployed.ledger.contract = contracts.insert(address, current.state.clone());
        copied(&current)
    };

    let before = place(&mut deployed, cells(&old, "511"));
    let first = forged(&migrate, &before, &deployed.k9, &[], &mut rng).unwrap();
    let racing = forged(&migrate, &before, &deployed.k9, &[], &mut rng).unwrap();
    let (first, racing) = (deployed.prove(&first), deployed.prove(&racing));
    deployed.execute(&first).unwrap();
    let after: ContractState<Db> = decode(&deployed.state_bytes()).unwrap();
    assert_eq!(after.data.get_ref(), cells(&new, "512").get_ref());
    assert!(matches!(
        deployed.execute(&racing),
        Err(Refused::Invalid(TransactionInvalid::Transcript(_)))
    ));
    let marked = place(&mut deployed, after.data);
    let again = forged(&migrate, &marked, &deployed.k9, &[], &mut rng);
    assert_eq!(again.err(), Some(Error::InvalidPrivateInput));

    let unmarked = place(&mut deployed, cells(&new, "7"));
    let again = forged(&migrate, &unmarked, &deployed.k9, &[], &mut rng).unwrap();
    let again = deployed.prove(&again);
    deployed.execute(&again).unwrap();
}

fn with_more_cells(mut plan: Plan, total: usize) -> Plan {
    for cells in [Some(&mut plan.state), plan.prior_state.as_mut()]
        .into_iter()
        .flatten()
    {
        while cells.len() < total {
            cells.push(crate::StateDecl {
                name: format!("more{}", cells.len()),
                kind: serde_json::json!({"cell": "UIntRange<256>"}),
                sealed: false,
            });
        }
    }
    plan
}

fn numbered_cells(plan: &Plan, layout: &str) -> BTreeMap<String, Json> {
    let mut values: BTreeMap<String, Json> = (0..)
        .zip(&plan.state)
        .map(|(slot, cell): (u32, _)| (cell.name.clone(), slot.to_string().into()))
        .collect();
    values.insert("layout".into(), layout.into());
    values
}

fn root(entries: &[&[StateValue<Db>]]) -> ChargedState<Db> {
    let segments: Vec<_> = entries
        .iter()
        .map(|segment| StateValue::Array(segment.to_vec().into()))
        .collect();
    ChargedState::new(StateValue::Array(segments.into()))
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_root_of_segments_is_read_cell_by_cell() {
    let mut rng = StdRng::seed_from_u64(1622);
    let owner = SigningKey::sample(&mut rng).verifying_key();
    let migration = versions(owner, &mut rng);
    for total in [15, 16, 17] {
        let [old, step, new] = [&migration.prior, &migration.step, &migration.next]
            .map(|version| with_more_cells(plan(version).unwrap(), total));
        let values = numbered_cells(&new, "512");
        let sealed = crate::create_state(&new, &values).unwrap();
        let read = |data: &ChargedState<Db>| decode_planned_cells(&new, &sealed, data).unwrap();
        assert_eq!(read(&sealed), Some(values), "{total} cells");
        let resealed = crate::create_state(&new, &numbered_cells(&new, "513")).unwrap();
        assert_eq!(read(&resealed), None, "{total} cells");

        let check = |bound: u32| {
            let (mut old, mut step) = (old.clone(), step.clone());
            for cells in [&mut old.state, step.prior_state.as_mut().unwrap()] {
                for cell in &mut cells[..2] {
                    cell.kind = serde_json::json!({"cell": format!("UIntRange<{bound}>")});
                }
            }
            check_cells(&old, &step, &new, sealed.get_ref())
        };
        assert_eq!(check(512), Ok(()), "{total} cells");
        assert_eq!(check(513), Err(Error::LayoutMismatch), "{total} cells");

        let cells = split_root(sealed.get_ref(), total).unwrap();
        let moved = root(&[&cells[..total - 14], &cells[total - 14..]]);
        assert_eq!(read(&moved), None, "{total} cells");
        let flat = StateValue::Array(cells[..total.min(16)].to_vec().into());
        assert_eq!(read(&ChargedState::new(flat)).is_some(), total == 15);
    }
}

#[test]
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_contract_of_seventeen_cells_migrates_and_a_changed_root_is_refused() {
    let (mut deployed, initial) = Deployed::of(wide, 1623);
    let store = deployed.target(&deployed.migration.prior, "store");
    let values = [("first", "3"), ("last", "250")];
    let (stored, _) = deployed.call(&store, &mut Some(initial), &values);
    let proposal = deployed.propose(&stored).unwrap();
    let upgraded = deployed.maintain(proposal);
    let migrate = deployed.target(&deployed.migration.step, "migrate");
    let (migrated, _) = deployed.call(&migrate, &mut Some(upgraded), &[]);
    let stage = |current: &CurrentStateContext| deployed.migration.stage(current);
    assert_eq!(stage(&migrated), Ok(LayoutStage::Migrated));

    let cells = split_root(migrated.state.data.get_ref(), 17).unwrap();
    let mut changed = copied(&migrated);
    changed.state.data = root(&[&cells[..3], &cells[3..]]);
    assert_eq!(stage(&changed), Err(Error::LayoutMismatch));
    changed.state.data = root(&[&cells[..2], &cells[2..]]);
    assert_eq!(stage(&changed), Ok(LayoutStage::Migrated));

    let read = deployed.target(&deployed.migration.next, "cells");
    let (_, result) = deployed.call(&read, &mut Some(migrated), &[]);
    assert_eq!(result, serde_json::json!({"first": "3", "last": "250"}));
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
        spec_version: 3_000_000,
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
#[ignore = "requires the pinned layout migration bundles and K9 parameters"]
fn a_new_process_finishes_a_migration_interrupted_after_the_upgrade() {
    const MAINTENANCE: &str = "__noctium_maintenance";
    let (mut deployed, initial) = Deployed::new(1606);
    let seal = |intent: ProvedNativeIntent| {
        funding::one_intent("local-test", funding::CONTRACT_SEGMENT, intent)
            .seal(StdRng::seed_from_u64(1607))
    };
    let deployment = crate::native_client::proofless_deployment(
        deployed.migration.prior().deployment_intent().unwrap(),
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
    let proposal = deployed.propose(&stored).unwrap();
    let signature = deployed
        .owner
        .sign(&mut deployed.rng, &proposal.signing_bytes());
    let signature = encode(&signature).unwrap();
    let mut rng = StdRng::seed_from_u64(1608);
    let foreign = SigningKey::sample(&mut rng).sign(&mut rng, &proposal.signing_bytes());
    let foreign = encode(&foreign).unwrap();
    let refused = deployed.migration.authorize(&proposal, &foreign, &mut rng);
    assert_eq!(refused.err(), Some(Error::BindingMismatch));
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
    let unknown = restored.admit(&committed, &receipt);
    assert_eq!(
        unknown.err(),
        Some(Error::BindingMismatch),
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
    let mut unrelated = receipt.clone();
    unrelated.transaction_id = "5".repeat(64);
    let mut elsewhere = receipt.clone();
    elsewhere.contract_address = "6".repeat(64);
    let mut unfinalized = receipt.clone();
    unfinalized.finalized_height = receipt.height - 1;
    for wrong in [later, unrelated, elsewhere, unfinalized] {
        let refused = restored.admit(&committed, &wrong);
        assert_eq!(refused.err(), Some(Error::BindingMismatch));
    }
    let crossed = journaled(&upgrade, &state, "migrate", "Committed", true);
    let refused = restored.admit(&crossed, &receipt);
    assert_eq!(refused.err(), Some(Error::BindingMismatch));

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
