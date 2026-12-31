//! Move one deployed contract to a version whose stored cells mean something else.
//!
//! Ledger 10 maintenance replaces verifiers and the authority. It never writes contract data, so
//! the new layout needs its own finalized call. The owner's one signed update removes every
//! version 1 verifier and installs a one-time migration entrypoint with the version 2 verifiers.
//! That entrypoint then converts the stored cells under a proof.
//!
//! The ledger does not know which layout its data follows. This host decides from the finalized
//! state itself and refuses a bundle whose layout does not fit.
use super::maintenance_proposal::KeyUpdate;
use super::*;
use crate::{
    client::{
        ChainAdapter, ContractEvent, FinalizedReceipt, Observation, Snapshot, SubmissionAttempt,
    },
    funding::SealedTransaction,
    lifecycle::Phase,
    root_layout::split_root,
};
use base_crypto::schnorr::VerifyingKey;
use ledger::{error::TransactionApplicationError, structure::Transaction};
use onchain_runtime::state::{ChargedState, StateValue};
use std::{
    collections::BTreeSet,
    sync::atomic::{AtomicU64, Ordering},
};
use storage::arena::Sp;

/// How far the finalized state has moved. The operation map, the authority and every cell agree.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LayoutStage {
    /// Version 1 verifiers and data.
    Prior,
    /// The migration and version 2 verifiers, still with version 1 data.
    Upgraded,
    /// The same verifiers with version 2 data.
    Migrated,
    /// Only version 2 remains and the contract is locked.
    Retired,
}

/// What became of a host's latest attempt. This says nothing about who wrote the current cells.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AttemptOutcome {
    /// It finalized with the state that it predicted, and its private commit has an outcome.
    Accepted,
    /// It finalized, but the host cannot accept it. Its effect may be in the cells: another
    /// transaction changed the contract before it or later in the same block, its intent landed
    /// inside another transaction, or its update failed. Repeating it can apply the effect twice.
    Included,
    /// It expired and no finalized transaction contains it, so this transaction can never have an
    /// effect. Another transaction may still have applied the same update, for example a copy of
    /// the signed maintenance update. Check the stage and the cells before repeating it.
    Absent,
}

/// Two versions of one contract and the entrypoint that converts between their cells.
/// All three share the version 1 deployment and its address.
pub struct LayoutMigration {
    prior: WitnessContractTarget,
    step: WitnessContractTarget,
    next: WitnessContractTarget,
    owner: ContractMaintenanceAuthority,
    /// Height of the newest finalized state that this host admitted.
    admitted: AtomicU64,
}

impl LayoutMigration {
    /// Prepare a complete version 1 deployment that `owner` can upgrade.
    ///
    /// `step` must come from a `noctium_migration` whose prior cells are those of version 1 and
    /// whose next cells are those of version 2, by name and type. Every declaration must be a
    /// scalar cell. Some slot must tell the versions apart: its stored form differs, or version 2
    /// seals it to a value that version 1 cannot hold. Version 2
    /// needs a constructor without arguments. If the step writes a fixed value to a sealed cell,
    /// it must be the sealed one.
    /// An entrypoint with a checkpoint gives [`Error::UnsupportedActivity`], because
    /// [`Self::observe`] could not settle a call that succeeded only in part.
    pub fn new(
        prior: ContractBundleSet,
        step: ContractBundleSet,
        next: ContractBundleSet,
        prior_state_config: &[u8],
        owner: VerifyingKey,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let owner = ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(owner)],
            threshold: 1,
            counter: 0,
        };
        let mut prior =
            WitnessContractTarget::from_state_config(prior, prior_state_config, ttl, rng)?;
        unlock(&mut prior, &owner, ttl, rng)?;
        let mut next =
            WitnessContractTarget::from_state_config(next, br#"{"state":{}}"#, ttl, rng)?;
        share_deployment(&mut next, &prior, ttl, rng)?;
        let step = migration_target(step, &prior, ttl, rng)?;
        let migration = Self {
            prior,
            step,
            next,
            owner,
            admitted: AtomicU64::new(0),
        };
        migration.check_versions()?;
        Ok(migration)
    }

    pub fn contract_address(&self) -> &str {
        self.prior.contract_address()
    }

    pub fn prior(&self) -> &WitnessContractTarget {
        &self.prior
    }

    /// The one-time migration. It reads the cells of version 1 and writes those of version 2.
    pub fn migration(&self) -> &WitnessContractTarget {
        &self.step
    }

    pub fn next(&self) -> &WitnessContractTarget {
        &self.next
    }

    /// Authenticate the original deployment from a trusted durable attempt.
    pub fn restore_deployment(
        self,
        attempt: &SubmissionAttempt,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let Self {
            prior,
            mut step,
            mut next,
            owner,
            admitted,
        } = self;
        let prior = prior.restore_deployment(attempt, ttl, rng)?;
        share_deployment(&mut step, &prior, ttl, rng)?;
        share_deployment(&mut next, &prior, ttl, rng)?;
        Ok(Self {
            prior,
            step,
            next,
            owner,
            admitted,
        })
    }

    /// Decide the stage from an admitted state. Data that fits neither version is refused.
    pub fn stage(&self, current: &CurrentStateContext) -> Result<LayoutStage> {
        let stage = self.classify(&current.state)?;
        let fitting = self.fitting(stage);
        if current.contract_set_identity != fitting.identity()
            || current.state_schema_sha256 != fitting.inner.state_schema_sha256
            || current.deployment_identity != self.prior.inner.deployment_identity
            || current.address != self.contract_address()
            || encode(&current.state)? != current.state_bytes
        {
            return Err(Error::BindingMismatch);
        }
        Ok(stage)
    }

    /// Read every cell through the version that the finalized state fits.
    pub fn cells(&self, current: &CurrentStateContext) -> Result<BTreeMap<String, Json>> {
        let version = match self.stage(current)? {
            LayoutStage::Prior | LayoutStage::Upgraded => &self.prior,
            LayoutStage::Migrated | LayoutStage::Retired => &self.next,
        };
        decode_cells(version, &current.state.data)?.ok_or(Error::LayoutMismatch)
    }

    /// Draft the atomic verifier change. Contract data stays as it is.
    ///
    /// This first runs the migration on the cells of `current`, without a proof and with the gas
    /// prices and limits of `chain_parameters`. If it fails or leaves cells that version 2 refuses,
    /// the result is [`Error::LayoutMismatch`] and there is nothing to sign. A version 1 call that lands before the upgrade can still store cells on
    /// which the migration fails.
    pub fn propose_upgrade(
        &self,
        current: &CurrentStateContext,
        ttl: u64,
        chain_parameters: &LedgerParameters,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<MaintenanceProposal> {
        if ttl == 0 || self.stage(current)? != LayoutStage::Prior {
            return Err(Error::BindingMismatch);
        }
        let mut expected = current.state.clone();
        expected.operations = self.upgraded_operations();
        expected.maintenance_authority.counter = 1;
        let mut updates = Vec::new();
        for pair in current.state.operations.iter() {
            let (entry, _) = &*pair;
            updates.push(KeyUpdate::Remove((**entry).clone()));
        }
        for pair in expected.operations.iter() {
            let (entry, _) = &*pair;
            let name = std::str::from_utf8(&entry.0).map_err(|_| Error::BindingMismatch)?;
            let migrates = self.step.inner.bundles.operation(name).is_some();
            let version = if migrates { &self.step } else { &self.next };
            updates.push(KeyUpdate::Insert(
                (**entry).clone(),
                version.circuit_verifier(name)?,
            ));
        }
        let proposal = self
            .step
            .maintenance_proposal(current, &expected, updates, ttl)?;
        let after = self.state_after_unproved_migration(&expected, ttl, chain_parameters, rng)?;
        if self.classify(&after)? != LayoutStage::Migrated {
            return Err(Error::LayoutMismatch);
        }
        Ok(proposal)
    }

    fn state_after_unproved_migration(
        &self,
        upgraded: &ContractState<Db>,
        ttl: u64,
        chain_parameters: &LedgerParameters,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<ContractState<Db>> {
        let bundles = &self.step.inner.bundles;
        let (operation, bundle) = bundles.iter().next().ok_or(Error::BindingMismatch)?;
        let material = Material::retained(bundle)?;
        let config = crate::Config {
            inputs: BTreeMap::new(),
            state: BTreeMap::new(),
            negative_cases: Vec::new(),
            replay_reason: Default::default(),
        };
        let (_, after, _) = crate::assembly::prepare_call_for_ready_state(
            &plan(&self.step)?,
            bundles.contract_name(),
            operation,
            &config,
            chain_parameters,
            ContractOperation::new(Some(material.verifier), None),
            &material.circuit,
            ttl,
            &self.step.inner.deployment,
            upgraded,
            upgraded,
            None,
            None,
            rng,
        )
        .map_err(|_| Error::LayoutMismatch)?;
        Ok(after)
    }

    /// Draft the removal of the used migration entrypoint and the contract's lock.
    pub fn propose_retirement(
        &self,
        current: &CurrentStateContext,
        ttl: u64,
    ) -> Result<MaintenanceProposal> {
        if ttl == 0 || self.stage(current)? != LayoutStage::Migrated {
            return Err(Error::BindingMismatch);
        }
        let mut expected = current.state.clone();
        expected.operations = self.next.inner.ready_state.operations.clone();
        expected.maintenance_authority = self.locked_authority();
        let mut updates = Vec::new();
        for pair in self.step.inner.ready_state.operations.iter() {
            let (entry, _) = &*pair;
            updates.push(KeyUpdate::Remove((**entry).clone()));
        }
        updates.push(KeyUpdate::ReplaceAuthority(
            expected.maintenance_authority.clone(),
        ));
        self.next
            .maintenance_proposal(current, &expected, updates, ttl)
    }

    /// Prepare a call on the version that the finalized state fits. Select `target` from
    /// [`Self::prior`], [`Self::migration`] or [`Self::next`]. A refusal keeps the state token.
    /// After retirement, version 2 calls use [`ContractOperationTarget::prepare_call`].
    ///
    /// Settle a migration call through a [`SubmissionAttempt`] and [`Self::admit`].
    /// [`WitnessContractTarget::start_call_client`] refuses it with `BindingMismatch` and keeps
    /// the proof, because the call leaves version 2 data that its own target cannot describe.
    pub fn prepare_call(
        &self,
        target: &ContractOperationTarget,
        current: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        let inputs = SecretInputs(inputs);
        let state = current.as_ref().ok_or(Error::BindingMismatch)?;
        let (version, after) = match self.stage(state)? {
            LayoutStage::Prior => (&self.prior, LayoutStage::Prior),
            LayoutStage::Upgraded => (&self.step, LayoutStage::Migrated),
            LayoutStage::Migrated => (&self.next, LayoutStage::Migrated),
            LayoutStage::Retired => return Err(Error::BindingMismatch),
        };
        if !target.belongs_to(version) {
            return Err(self.refusal(target));
        }
        let mut prepared =
            prepare_unlocked(target, state, parameters, inputs, chain_parameters, rng)?;
        let binding = prepared
            .contract_binding
            .as_mut()
            .ok_or(Error::BindingMismatch)?;
        // A call must not consume the token if its successor cannot be admitted on recovery.
        if self.classify(&decode(binding.expected_state())?)? != after {
            return Err(Error::LayoutMismatch);
        }
        // The migration's successor holds version 2 data.
        let fitting = self.fitting(after);
        binding.contract_set_identity = fitting.identity().to_owned();
        binding.state_schema_sha256 = fitting.inner.state_schema_sha256.clone();
        current.take();
        Ok(prepared)
    }

    /// Attach the owner's signature to a proposal and return the intent to fund.
    pub fn authorize(
        &self,
        proposal: &MaintenanceProposal,
        signature: &[u8],
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<ProvedNativeIntent> {
        let (intent, _) = proposal.authorize(signature, rng)?;
        crate::native_client::proofless_maintenance(&intent).map_err(|_| Error::InvalidIntent)
    }

    /// Admit the finalized state of a privately committed attempt, including one that another
    /// process submitted. The state itself decides the stage. A state that fits neither layout
    /// yields no token.
    pub fn admit(
        &self,
        attempt: &SubmissionAttempt,
        receipt: &FinalizedReceipt,
    ) -> Result<CurrentStateContext> {
        let transaction = attempt.transaction();
        transaction
            .check_receipt(receipt)
            .map_err(|_| Error::BindingMismatch)?;
        let record = attempt.record();
        let cas = record.cas_receipt().ok_or(Error::BindingMismatch)?;
        if record.phase() != Phase::Committed
            || !cas.committed
            || &cas.identity != record.identity()
        {
            return Err(Error::BindingMismatch);
        }
        let binding = self.recovery_binding(attempt)?;
        let checkpoint = serde_json::to_vec(&(receipt, record.identity(), cas))
            .map_err(|_| Error::BindingMismatch)?;
        let state = binding.admit_committed_state_on_chain(
            &receipt.contract_state,
            transaction.expected_state(),
            &hex::encode(Sha256::digest(&checkpoint)),
            transaction.event() == ContractEvent::Deploy,
            &receipt.chain,
        )?;
        self.advance(receipt.height)?;
        Ok(state)
    }

    /// Admit the contract's finalized state itself, whoever produced it.
    ///
    /// Use this when another caller's transaction landed before or between this host's own ones,
    /// so that no attempt of this host predicts the state. The state comes only from the chain
    /// adapter's finalized snapshot. `latest` is the last attempt that this host journaled for the
    /// contract and did not cancel. It is at least the deployment. It must be settled, and the
    /// [`AttemptOutcome`] says how. Repeat its effect only after [`AttemptOutcome::Absent`], and
    /// only if the stage and the cells show that nobody else caused it.
    /// The result is [`Error::UnresolvedAttempt`] while it can still land or needs its private
    /// commit. This neither submits `latest` nor changes its journal record.
    ///
    /// The token says which data the contract holds. It does not say who wrote it. Read
    /// [`Self::cells`] before signing a proposal for it.
    pub async fn observe(
        &self,
        chain: &impl ChainAdapter,
        latest: &SubmissionAttempt,
    ) -> Result<(CurrentStateContext, AttemptOutcome)> {
        let transaction = latest.transaction();
        if transaction.contract_address() != self.contract_address() {
            return Err(Error::BindingMismatch);
        }
        let snapshot = chain.snapshot().await.map_err(|_| Error::Service)?;
        snapshot
            .validate(transaction.policy())
            .map_err(|_| Error::BindingMismatch)?;
        let outcome = settled_outcome(chain, latest, &snapshot).await?;
        let state = snapshot
            .state
            .index(parse_contract_address(self.contract_address())?)
            .ok_or(Error::BindingMismatch)?;
        let fitting = self.fitting(self.classify(&state)?);
        let checkpoint =
            serde_json::to_vec(&(&snapshot.chain, &snapshot.finalized_hash, snapshot.height))
                .map_err(|_| Error::BindingMismatch)?;
        let context = fitting.finalized_state(&encode(&state)?, &checkpoint, &snapshot.chain)?;
        self.advance(snapshot.height)?;
        Ok((context, outcome))
    }

    /// Finalized heights only move forward for one host.
    fn advance(&self, height: u64) -> Result<()> {
        if self.admitted.fetch_max(height, Ordering::Relaxed) > height {
            return Err(Error::StaleState);
        }
        Ok(())
    }

    /// Bind a journaled attempt again. Its expected state decides the stage and the layout.
    fn recovery_binding(&self, attempt: &SubmissionAttempt) -> Result<ContractStateBinding> {
        let transaction = attempt.transaction();
        if transaction.event() == ContractEvent::Deploy {
            return self.prior.recovery_binding(attempt);
        }
        if transaction.contract_address() != self.contract_address()
            || transaction.policy().profile != crate::profile::NAME
        {
            return Err(Error::BindingMismatch);
        }
        let journal: Json = serde_json::from_slice(attempt.record().journal_bytes())
            .map_err(|_| Error::BindingMismatch)?;
        let operation = journal["entrypoint"]
            .as_str()
            .ok_or(Error::BindingMismatch)?;
        let state: ContractState<Db> = decode(transaction.expected_state())?;
        if encode(&state)? != transaction.expected_state() {
            return Err(Error::BindingMismatch);
        }
        let stage = self.classify(&state)?;
        let declares =
            |version: &WitnessContractTarget| version.inner.bundles.operation(operation).is_some();
        let reachable = match (transaction.event(), stage) {
            (ContractEvent::Maintain, LayoutStage::Upgraded | LayoutStage::Retired) => {
                operation == "__noctium_maintenance"
            }
            (ContractEvent::Call, LayoutStage::Prior) => declares(&self.prior),
            (ContractEvent::Call, LayoutStage::Migrated) => {
                declares(&self.step) || declares(&self.next)
            }
            (ContractEvent::Call, LayoutStage::Retired) => declares(&self.next),
            _ => false,
        };
        if !reachable {
            return Err(Error::BindingMismatch);
        }
        self.fitting(stage).recovered_binding(attempt, operation)
    }

    /// The version whose bundle set a token at this stage belongs to.
    fn fitting(&self, stage: LayoutStage) -> &WitnessContractTarget {
        match stage {
            LayoutStage::Prior => &self.prior,
            LayoutStage::Upgraded => &self.step,
            LayoutStage::Migrated | LayoutStage::Retired => &self.next,
        }
    }

    fn classify(&self, state: &ContractState<Db>) -> Result<LayoutStage> {
        let deployed = &self.prior.inner.ready_state;
        if state.balance != deployed.balance {
            return Err(Error::BindingMismatch);
        }
        let mut upgraded = self.owner.clone();
        upgraded.counter = 1;
        let holds = |version| Ok::<_, Error>(decode_cells(version, &state.data)?.is_some());
        let authority = &state.maintenance_authority;
        if state.operations == deployed.operations && *authority == self.owner {
            fits(holds(&self.prior)?, LayoutStage::Prior)
        } else if state.operations == self.upgraded_operations() && *authority == upgraded {
            if holds(&self.prior)? {
                Ok(LayoutStage::Upgraded)
            } else {
                fits(holds(&self.next)?, LayoutStage::Migrated)
            }
        } else if state.operations == self.next.inner.ready_state.operations
            && *authority == self.locked_authority()
        {
            fits(holds(&self.next)?, LayoutStage::Retired)
        } else {
            Err(Error::BindingMismatch)
        }
    }

    fn locked_authority(&self) -> ContractMaintenanceAuthority {
        let mut locked = self.next.inner.ready_state.maintenance_authority.clone();
        locked.counter = 2;
        locked
    }

    fn upgraded_operations(
        &self,
    ) -> storage::storage::HashMap<EntryPointBuf, ContractOperation, Db> {
        let mut operations = self.next.inner.ready_state.operations.clone();
        for pair in self.step.inner.ready_state.operations.iter() {
            let (entry, operation) = &*pair;
            operations = operations.insert((**entry).clone(), (**operation).clone());
        }
        operations
    }

    /// A bundle of this contract that expects other data is a layout mismatch.
    fn refusal(&self, target: &ContractOperationTarget) -> Error {
        if [&self.prior, &self.step, &self.next]
            .into_iter()
            .any(|version| target.belongs_to(version))
        {
            Error::LayoutMismatch
        } else {
            Error::BindingMismatch
        }
    }

    fn check_versions(&self) -> Result<()> {
        for version in [&self.prior, &self.step, &self.next] {
            refuse_checkpoints(version)?;
        }
        let names = |version: &WitnessContractTarget| -> BTreeSet<String> {
            let bundles = &version.inner.bundles;
            bundles.iter().map(|(name, _)| name.to_owned()).collect()
        };
        let contract = self.prior.inner.bundles.contract_name();
        if self.step.inner.bundles.contract_name() != contract
            || self.next.inner.bundles.contract_name() != contract
            || names(&self.step).len() != 1
            || !names(&self.step).is_disjoint(&names(&self.next))
        {
            return Err(Error::BindingMismatch);
        }
        check_cells(
            &plan(&self.prior)?,
            &plan(&self.step)?,
            &plan(&self.next)?,
            self.next.inner.ready_state.data.get_ref(),
        )
    }
}

fn check_cells(old: &Plan, step: &Plan, new: &Plan, sealed: &StateValue<Db>) -> Result<()> {
    let Some(read) = &step.prior_state else {
        return Err(Error::BindingMismatch);
    };
    if old.prior_state.is_some() || new.prior_state.is_some() {
        return Err(Error::BindingMismatch);
    }
    let same = |left: &[crate::StateDecl], right: &[crate::StateDecl]| {
        left.len() == right.len()
            && left
                .iter()
                .zip(right)
                .all(|(left, right)| left.name == right.name && left.kind == right.kind)
    };
    if !same(read, &old.state) || !same(&step.state, &new.state) || read.len() != step.state.len() {
        return Err(Error::LayoutMismatch);
    }
    let fixed = split_root(sealed, crate::ledger_schema::key_codec::root_entries(new))
        .map_err(|_| Error::BindingMismatch)?;
    let mut distinct = false;
    for (slot, (old, new)) in old.state.iter().zip(&new.state).enumerate() {
        distinct |= stored_form(old)? != stored_form(new)?
            || new.sealed
                && fixed.get(slot).is_some_and(|value| {
                    crate::ledger_schema::record_values::root_cell_value(old, value).is_err()
                });
    }
    let kept = writes_that_use_no_prior_cell(step)?
        .into_iter()
        .all(|(slot, written)| {
            let sealed = new.state.get(slot).is_some_and(|cell| cell.sealed);
            !sealed || fixed.get(slot).is_some_and(|value| *value == written)
        });
    if distinct && kept {
        Ok(())
    } else {
        Err(Error::LayoutMismatch)
    }
}

fn writes_that_use_no_prior_cell(step: &Plan) -> Result<Vec<(usize, StateValue<Db>)>> {
    let mut writes = Vec::new();
    for operations in step.operations.windows(3) {
        let [
            crate::Instruction::Push {
                storage: false,
                expression: key,
                ..
            },
            crate::Instruction::Push {
                storage: true,
                expression,
                alignment,
            },
            crate::Instruction::Insert { n: 1 },
        ] = operations
        else {
            continue;
        };
        let Ok(value) = crate::evaluate(expression, &crate::Environment::new()) else {
            continue;
        };
        let written = crate::value::encoding::aligned(&value, alignment)
            .map_err(|_| Error::InvalidArtifacts)?;
        let key = crate::evaluate(key, &crate::Environment::new())
            .and_then(|key| key.field_encoding())
            .map_err(|_| Error::InvalidArtifacts)?;
        let slot = (0..step.state.len())
            .find(|slot| Fr::from(*slot as u64) == key)
            .ok_or(Error::InvalidArtifacts)?;
        writes.push((slot, StateValue::Cell(Sp::new(written))));
    }
    Ok(writes)
}

fn stored_form(cell: &crate::StateDecl) -> Result<String> {
    let ty = crate::constructor::cell_type(cell).map_err(|_| Error::BindingMismatch)?;
    let ty = crate::ScalarType::parse(ty).map_err(|_| Error::InvalidArtifacts)?;
    Ok(
        match crate::value::encoding::stored_alignment(&ty).as_ref() {
            "bytes32" => "bytes:32".to_owned(),
            form => form.to_owned(),
        },
    )
}

/// Refuse while `attempt` could still change the contract or needs its private commit.
///
/// The snapshot's replay protection names every intent it contains until that intent expires, and
/// the ledger refuses an expired one. A snapshot from before a committed attempt is refused too.
async fn settled_outcome(
    chain: &impl ChainAdapter,
    attempt: &SubmissionAttempt,
    snapshot: &Snapshot,
) -> Result<AttemptOutcome> {
    let transaction = attempt.transaction();
    let sealed: SealedTransaction = decode(transaction.bytes())?;
    let Transaction::Standard(sealed) = &sealed else {
        return Err(Error::InvalidIntent);
    };
    let contained = match snapshot.state.replay_protection.apply_tx(
        sealed,
        snapshot.block.tblock,
        snapshot.state.parameters.global_ttl,
    ) {
        Err(TransactionApplicationError::IntentAlreadyExists) => true,
        Err(TransactionApplicationError::IntentTtlExpired(..)) => false,
        Ok(_) | Err(_) => return Err(Error::UnresolvedAttempt),
    };
    // A conflicted attempt lost its private commit to another writer and has nothing left to do.
    if [Phase::Committed, Phase::Conflicted].contains(&attempt.record().phase()) {
        return Ok(AttemptOutcome::Accepted);
    }
    match chain
        .observe(&transaction)
        .await
        .map_err(|_| Error::Service)?
    {
        Observation::Superseded
        | Observation::FailedInPart
        | Observation::Merged
        | Observation::Partial(_) => Ok(AttemptOutcome::Included),
        Observation::Pending | Observation::Rejected if !contained => Ok(AttemptOutcome::Absent),
        // Another party's report settles nothing. The transaction may still land.
        Observation::Pending
        | Observation::ReportedExpired
        | Observation::Rejected
        | Observation::Finalized(_) => Err(Error::UnresolvedAttempt),
    }
}

impl WitnessContractTarget {
    /// Name a classified finalized state as this version's current state.
    fn finalized_state(
        &self,
        state: &[u8],
        checkpoint: &[u8],
        chain: &ChainIdentity,
    ) -> Result<CurrentStateContext> {
        let checkpoint = hex::encode(Sha256::digest(checkpoint));
        ContractStateBinding {
            contract_set_identity: self.identity().to_owned(),
            deployment_identity: self.inner.deployment_identity.clone(),
            state_schema_sha256: self.inner.state_schema_sha256.clone(),
            address: self.contract_address().to_owned(),
            operation: String::new(),
            context_identity: checkpoint.clone(),
            current_state_sha256: Some(hex::encode(Sha256::digest(state))),
            current_state: Some(state.to_vec()),
            expected_state: state.to_vec(),
            deployment: false,
        }
        .admit_committed_state_on_chain(state, state, &checkpoint, false, chain)
    }
}

fn fits(matches: bool, stage: LayoutStage) -> Result<LayoutStage> {
    if matches {
        Ok(stage)
    } else {
        Err(Error::LayoutMismatch)
    }
}

fn plan(target: &WitnessContractTarget) -> Result<Plan> {
    serde_json::from_slice(
        target
            .deployment_bundle()?
            .file(Role::Plan)
            .map_err(|_| Error::InvalidArtifacts)?,
    )
    .map_err(|_| Error::InvalidArtifacts)
}

/// The runtime turns each planned checkpoint into the ledger instruction that splits a call.
/// A guarded checkpoint may run, so it counts too.
fn refuse_checkpoints(version: &WitnessContractTarget) -> Result<()> {
    for (_, bundle) in version.inner.bundles.iter() {
        let plan = bundle
            .file(Role::Plan)
            .map_err(|_| Error::InvalidArtifacts)?;
        let plan: Plan = serde_json::from_slice(plan).map_err(|_| Error::InvalidArtifacts)?;
        let splits = plan.operations.iter().any(|operation| {
            let (operation, _) = crate::plan::unguarded_operation(operation);
            matches!(operation, crate::Instruction::Checkpoint)
        });
        if splits {
            return Err(Error::UnsupportedActivity);
        }
    }
    Ok(())
}

/// Decode every root cell with the declared types. Sealed cells must hold their fixed values.
fn decode_cells(
    version: &WitnessContractTarget,
    data: &ChargedState<Db>,
) -> Result<Option<BTreeMap<String, Json>>> {
    decode_planned_cells(&plan(version)?, &version.inner.ready_state.data, data)
}

fn decode_planned_cells(
    plan: &Plan,
    fixed: &ChargedState<Db>,
    data: &ChargedState<Db>,
) -> Result<Option<BTreeMap<String, Json>>> {
    let Ok(slots) = split_root(
        data.get_ref(),
        crate::ledger_schema::key_codec::root_entries(plan),
    ) else {
        return Ok(None);
    };
    let fits = crate::ledger_schema::key_codec::validate_declared_opaque_bytes_state(plan, data)
        .and_then(|()| crate::constructor::check_sealed_state(plan, fixed, data));
    if fits.is_err() {
        return Ok(None);
    }
    let mut cells = BTreeMap::new();
    for (index, declaration) in plan.state.iter().enumerate() {
        let Some(Ok(value)) = slots
            .get(index)
            .map(|slot| crate::ledger_schema::record_values::root_cell_value(declaration, slot))
        else {
            return Ok(None);
        };
        cells.insert(declaration.name.clone(), value);
    }
    Ok(Some(cells))
}

/// Keep every version 1 verifier and give the deployment to the owner.
fn unlock(
    prior: &mut WitnessContractTarget,
    owner: &ContractMaintenanceAuthority,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<()> {
    let inner = Arc::get_mut(&mut prior.inner).ok_or(Error::BindingMismatch)?;
    let (entry, operation) = {
        let pair = inner.ready_state.operations.iter().next();
        let pair = pair.ok_or(Error::BindingMismatch)?;
        let (entry, operation) = &*pair;
        ((**entry).clone(), (**operation).clone())
    };
    // The deployment builder replaces one verifier with a different one. Restoring the
    // planned verifier changes only the authority.
    let blank = ContractOperation::new(None, None);
    for operation in [blank, operation] {
        inner.deployment = inner
            .deployment
            .with_initial_verifier(entry.clone(), operation, owner.clone(), ttl, rng)
            .map_err(|_| Error::BindingMismatch)?;
    }
    inner.deployment_identity = deployment_identity(inner.deployment.intent())?;
    Ok(())
}

fn share_deployment(
    version: &mut WitnessContractTarget,
    prior: &WitnessContractTarget,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<()> {
    let inner = Arc::get_mut(&mut version.inner).ok_or(Error::BindingMismatch)?;
    inner.deployment = shared_deployment(prior, ttl, rng)?;
    inner.deployment_identity = prior.inner.deployment_identity.clone();
    inner.initial_keys_checked = false;
    Ok(())
}

fn shared_deployment(
    prior: &WitnessContractTarget,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<crate::assembly::PreparedOperationMapDeployment> {
    let deployment = &prior.inner.deployment;
    let Some(ContractAction::Deploy(deploy)) = deployment.intent().actions.iter_deref().next()
    else {
        return Err(Error::InvalidIntent);
    };
    deployment
        .with_retained_deployment((**deploy).clone(), ttl, rng)
        .map_err(|_| Error::BindingMismatch)
}

/// The migration entrypoint never deploys. Its target reuses the version 1 deployment, and its
/// operation map never equals a deployed one, so the ordinary call path always refuses it.
fn migration_target(
    bundles: ContractBundleSet,
    prior: &WitnessContractTarget,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<WitnessContractTarget> {
    let AuthenticatedOperations {
        state_schema_sha256,
        operations,
        ..
    } = AuthenticatedOperations::new(&bundles)?;
    let mut ready_state = prior.inner.ready_state.clone();
    ready_state.operations = operations
        .into_iter()
        .map(|(name, operation)| (EntryPointBuf(name.into_bytes()), operation))
        .collect();
    Ok(WitnessContractTarget {
        inner: Arc::new(WitnessContractInner {
            initial_keys_checked: false,
            replacement: None,
            bundles,
            deployment: shared_deployment(prior, ttl, rng)?,
            deployment_identity: prior.inner.deployment_identity.clone(),
            state_schema_sha256,
            ready_state,
        }),
    })
}

/// Build a call on an unlocked contract. The caller has already checked the version and stage.
fn prepare_unlocked(
    target: &ContractOperationTarget,
    state: &CurrentStateContext,
    parameters: &TrustedParameters,
    inputs: SecretInputs,
    chain_parameters: &LedgerParameters,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<PreparedProof> {
    let bundle = target.bundle()?;
    let material = target.selected_material()?;
    if bundle.file(Role::WitnessControl).is_ok()
        || bundle.authenticated_manifest_sha256() != Some(target.manifest.as_str())
    {
        return Err(Error::BindingMismatch);
    }
    if parameters.k() != target.k || parameters.sha256() != target.proof_parameters_sha256 {
        return Err(Error::InvalidParameters);
    }
    PreparedProof::from_checked_contract_call(
        target,
        state,
        inputs,
        material,
        bundle,
        &state.state,
        chain_parameters,
        None,
        None,
        rng,
    )
}

#[cfg(test)]
mod tests;
