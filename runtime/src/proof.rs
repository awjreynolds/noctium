//! Native proof service boundary. Public artifacts stay retained, private values have no Debug.
//! This API proves frozen native call intents. It does not fund, sign, or submit transactions.
use crate::{
    CheckedCircuit, Db, Plan,
    artifacts::{ContractBundleSet, Role, VerifiedBundle},
    assembly::NativeIntent,
    circuit_keys::{
        CircuitTooLarge, CircuitVerifier, KeyLayout, MAX_K, UnpackedSize, WrongProverKeySize,
    },
    client::{ChainIdentity, NetworkPolicy, Snapshot},
    unshielded_caller::{SnapshotUnshieldedSpendScope, check_snapshot_spend},
    zkir::IrSource,
};
use base_crypto::cost_model::CostDuration;
use futures::{Future, FutureExt, pin_mut, select_biased};
use ledger::structure::{
    ContractAction, ContractCall, Intent, LedgerParameters, LedgerState, ProofKind, ProofMarker,
    ProofPreimageVersioned, ProofVersioned, Signature, UtxoSpend,
};
use midnight_proofs::{poly::kzg::params::ParamsKZG, utils::SerdeFormat};
use midnight_zk_stdlib::{KZG, MidnightPCS, MidnightPK, Relation, ZkStdLibArch};
use onchain_runtime::context::BlockContext;
use onchain_runtime::state::{
    ContractMaintenanceAuthority, ContractMaintenanceVerifyingKey, ContractOperation,
    ContractState, EntryPointBuf,
};
use rand::{CryptoRng, Rng};
use serde_json::Value as Json;
use serialize::{
    Deserializable, Serializable, Tagged, tagged_deserialize, tagged_serialize,
    tagged_serialized_size,
};
use sha2::{Digest, Sha256};
use std::{
    cell::RefCell,
    collections::BTreeMap,
    fmt,
    io::{self, Read},
    rc::Rc,
    sync::Arc,
};
use transient_crypto::{
    commitment::{Pedersen, PedersenRandomness},
    curve::Fr,
    proofs::{
        KeyLocation, ParamsProver, ParamsProverProvider, ParamsVerifier, Proof, ProofPreimage,
        ProverKey, ProvingKeyMaterial, ProvingProvider, Resolver, VerifierKey, Zkir,
    },
};

pub type ProvedNativeIntent = Intent<Signature, ProofMarker, PedersenRandomness, Db>;
pub type PublicProvedNativeIntent = Intent<Signature, ProofMarker, Pedersen, Db>;
mod composition;
mod ir_maintenance;
mod layout_migration;
mod maintenance_proposal;
mod staged_calls;
pub use composition::{
    CompositionDraft, CompositionMaterial, IndependentComposition, PreparedComposition,
};
#[cfg(all(test, feature = "localnet"))]
pub(crate) use ir_maintenance::{IrMaintenanceAction, build_ir_update};
pub use layout_migration::{AttemptOutcome, LayoutMigration, LayoutStage};
use maintenance_proposal::KeyUpdate;
pub use maintenance_proposal::{MaintenanceAction, MaintenanceProposal, MaintenanceRequest};

#[cfg(test)]
mod block_context_tests;

// Recorded guarded proof fixtures are pinned to the 3.2.1 native target.
#[cfg(test)]
mod guarded_partials;
#[cfg(test)]
mod guarded_reads;
#[cfg(test)]
pub(crate) mod key_check_tests;

const MAX_RESPONSE: usize = 1_048_576;
const MAX_PRIVATE_CONFIG: usize = 1_048_576;
const MAX_NATIVE_STATE: usize = crate::native_ffi::MAX_CONTRACT_STATE_BYTES;

struct CallPreview<P: ProofKind<Db>> {
    call: ContractCall<P, Db>,
    statement: Vec<Fr>,
}

fn preview_transcript_activity(
    old: &onchain_runtime::transcript::Transcript<Db>,
    activity: &[Option<usize>],
    cursor: &mut usize,
    cost_model: &onchain_runtime::cost_model::CostModel,
) -> Result<onchain_runtime::transcript::Transcript<Db>> {
    let mut program = Vec::new();
    for op in old.program.iter_deref() {
        while let Some(Some(skip)) = activity.get(*cursor) {
            let skip = u32::try_from(*skip).map_err(|_| Error::UnsupportedActivity)?;
            program.push(onchain_runtime::ops::Op::Noop { n: skip });
            *cursor = (*cursor).checked_add(1).ok_or(Error::UnsupportedActivity)?;
        }
        if !matches!(activity.get(*cursor), Some(None)) {
            return Err(Error::UnsupportedActivity);
        }
        program.push((*op).clone());
        *cursor = (*cursor).checked_add(1).ok_or(Error::UnsupportedActivity)?;
    }
    while let Some(Some(skip)) = activity.get(*cursor) {
        let skip = u32::try_from(*skip).map_err(|_| Error::UnsupportedActivity)?;
        program.push(onchain_runtime::ops::Op::Noop { n: skip });
        *cursor = (*cursor).checked_add(1).ok_or(Error::UnsupportedActivity)?;
    }

    let mut merged = Vec::with_capacity(program.len());
    let mut pending_noop = 0u32;
    let mut added_gas = 0u64;
    for op in program {
        match op {
            onchain_runtime::ops::Op::Noop { n } => {
                pending_noop = pending_noop
                    .checked_add(n)
                    .ok_or(Error::UnsupportedActivity)?;
            }
            op => {
                if pending_noop != 0 {
                    added_gas = added_gas
                        .checked_add(noop_gas(cost_model, pending_noop)?)
                        .ok_or(Error::UnsupportedActivity)?;
                    merged.push(onchain_runtime::ops::Op::Noop { n: pending_noop });
                    pending_noop = 0;
                }
                merged.push(op);
            }
        }
    }
    if pending_noop != 0 {
        added_gas = added_gas
            .checked_add(noop_gas(cost_model, pending_noop)?)
            .ok_or(Error::UnsupportedActivity)?;
        merged.push(onchain_runtime::ops::Op::Noop { n: pending_noop });
    }
    let original_gas = old.gas.compute_time.into_picoseconds();
    let compute_time = original_gas
        .checked_add(added_gas)
        .ok_or(Error::UnsupportedActivity)?;
    let mut transcript = old.clone();
    transcript.program = merged.into();
    transcript.gas.compute_time = CostDuration::from_picoseconds(compute_time);
    Ok(transcript)
}

fn noop_gas(cost_model: &onchain_runtime::cost_model::CostModel, count: u32) -> Result<u64> {
    let linear = cost_model
        .noop_coeff_arg
        .into_picoseconds()
        .checked_mul(u64::from(count))
        .ok_or(Error::UnsupportedActivity)?;
    cost_model
        .noop_constant
        .into_picoseconds()
        .checked_add(linear)
        .ok_or(Error::UnsupportedActivity)
}

fn preview_call_activity<P: ProofKind<Db>>(
    call: &ContractCall<P, Db>,
    activity: &[Option<usize>],
    binding_commitment: Pedersen,
    cost_model: &onchain_runtime::cost_model::CostModel,
) -> Result<CallPreview<P>> {
    let op_count = call
        .guaranteed_transcript
        .iter()
        .chain(call.fallible_transcript.iter())
        .try_fold(0usize, |count, transcript| {
            count.checked_add(transcript.program.len())
        })
        .ok_or(Error::UnsupportedActivity)?;
    if activity.iter().filter(|entry| entry.is_none()).count() != op_count {
        return Err(Error::UnsupportedActivity);
    }
    let mut call = call.clone();
    let mut cursor = 0usize;
    if let Some(old) = call.guaranteed_transcript.as_ref() {
        call.guaranteed_transcript = Some(storage::arena::Sp::new(preview_transcript_activity(
            old,
            activity,
            &mut cursor,
            cost_model,
        )?));
    }
    if let Some(old) = call.fallible_transcript.as_ref() {
        call.fallible_transcript = Some(storage::arena::Sp::new(preview_transcript_activity(
            old,
            activity,
            &mut cursor,
            cost_model,
        )?));
    }
    if cursor != activity.len() {
        return Err(Error::UnsupportedActivity);
    }
    let statement = call
        .public_inputs(binding_commitment)
        .map_err(|_| Error::InvalidIntent)?;
    Ok(CallPreview { call, statement })
}

#[derive(serde::Deserialize)]
#[serde(deny_unknown_fields)]
struct DeploymentArguments {
    #[serde(
        rename = "state",
        deserialize_with = "crate::private_config::deserialize_unique_config_map"
    )]
    arguments: BTreeMap<String, Json>,
}
impl Drop for DeploymentArguments {
    fn drop(&mut self) {
        for value in self.arguments.values_mut() {
            crate::host::private_json::wipe_json(value);
        }
    }
}

pub(crate) struct SecretInputs(pub(crate) BTreeMap<String, Json>);
impl Drop for SecretInputs {
    fn drop(&mut self) {
        for value in self.0.values_mut() {
            crate::host::private_json::wipe_json(value);
        }
    }
}

struct SecretConfig(crate::Config);
impl Drop for SecretConfig {
    fn drop(&mut self) {
        for value in self.0.inputs.values_mut() {
            crate::host::private_json::wipe_json(value);
        }
    }
}

/// A one-use target made before source witness execution. The exact deployment nonce and
/// initial state stay with this value so the later call cannot select a different address.
pub struct WitnessTarget {
    manifest: String,
    contract: String,
    entrypoint: String,
    circuit_file: String,
    k: u8,
    proof_parameters_sha256: String,
    ttl: u64,
    deployment: crate::assembly::PreparedDeployment,
}

/// Authenticated complete operation map and its one retained deployment identity.
/// Per-operation parameters and call TTLs are selected separately.
pub struct WitnessContractTarget {
    inner: Arc<WitnessContractInner>,
}

struct WitnessContractInner {
    replacement: Option<(String, String)>,
    initial_keys_checked: bool,
    bundles: ContractBundleSet,
    deployment: crate::assembly::PreparedOperationMapDeployment,
    deployment_identity: String,
    state_schema_sha256: String,
    ready_state: ContractState<Db>,
}

/// An operation-specific target. It binds its own circuit degree and trusted SRS before
/// source callbacks begin, while sharing the original deployment address and operation map.
#[derive(Clone)]
pub struct ContractOperationTarget {
    inner: Arc<WitnessContractInner>,
    operation: String,
    manifest: String,
    k: u8,
    proof_parameters_sha256: String,
    ttl: u64,
}

/// Opaque current state admitted by the native client after its receipt and private commit.
/// The token is moved into one source invocation and cannot be cloned or reconstructed publicly.
pub struct CurrentStateContext {
    #[cfg(feature = "localnet")]
    pub(crate) inclusion: Option<crate::localnet::ObservedInclusion>,
    chain_identity: Option<ChainIdentity>,
    contract_set_identity: String,
    deployment_identity: String,
    state_schema_sha256: String,
    address: String,
    identity: String,
    state_bytes: Vec<u8>,
    state: ContractState<Db>,
}

#[cfg(test)]
impl CurrentStateContext {
    pub(crate) fn data_for_test(&self) -> &onchain_runtime::state::ChargedState<Db> {
        &self.state.data
    }
}

/// One of the two calls of a composition. The state token moves only after the
/// complete, snapshot-checked composition has been prepared.
#[cfg(feature = "localnet")]
pub struct CurrentStateCompositionCall<'target, 'state> {
    pub target: &'target ContractOperationTarget,
    pub current: &'state mut Option<CurrentStateContext>,
    pub parameters: &'target TrustedParameters,
    pub inputs: BTreeMap<String, Json>,
}

/// Private binding carried from prepared source call through client receipt validation.
#[derive(Clone)]
pub(crate) struct ContractStateBinding {
    contract_set_identity: String,
    deployment_identity: String,
    state_schema_sha256: String,
    address: String,
    operation: String,
    context_identity: String,
    current_state_sha256: Option<String>,
    current_state: Option<Vec<u8>>,
    expected_state: Vec<u8>,
    deployment: bool,
}

/// One contract version's plan, state schema and verifiers after every retained bundle agrees.
struct AuthenticatedOperations {
    plan: Plan,
    contract: String,
    state_schema_sha256: String,
    operations: Vec<(String, ContractOperation)>,
}

impl AuthenticatedOperations {
    fn new(bundles: &ContractBundleSet) -> Result<Self> {
        let (first_name, first_bundle) = bundles.iter().next().ok_or(Error::InvalidArtifacts)?;
        let plan_bytes = first_bundle
            .file(Role::Plan)
            .map_err(|_| Error::InvalidArtifacts)?;
        let plan: Plan = serde_json::from_slice(plan_bytes).map_err(|_| Error::InvalidArtifacts)?;
        let plan_json: Json =
            serde_json::from_slice(plan_bytes).map_err(|_| Error::InvalidArtifacts)?;
        let contract = plan_json["contractName"]
            .as_str()
            .filter(|name| *name == bundles.contract_name())
            .ok_or(Error::BindingMismatch)?;
        if plan.entrypoint != first_name {
            return Err(Error::BindingMismatch);
        }
        let schema_bytes =
            serde_json::to_vec(&plan_json["state"]).map_err(|_| Error::InvalidArtifacts)?;
        let state_schema_sha256 = hex::encode(Sha256::digest(&schema_bytes));

        let mut operations = Vec::new();
        for (name, bundle) in bundles.iter() {
            let material = Material::retained(bundle)?;
            let selected_plan: Json = serde_json::from_slice(
                bundle
                    .file(Role::Plan)
                    .map_err(|_| Error::InvalidArtifacts)?,
            )
            .map_err(|_| Error::InvalidArtifacts)?;
            if material.entrypoint != name
                || selected_plan["contractName"] != contract
                || selected_plan["entrypoint"] != name
                || serde_json::to_vec(&selected_plan["state"])
                    .map_err(|_| Error::InvalidArtifacts)?
                    != schema_bytes
            {
                return Err(Error::BindingMismatch);
            }
            operations.push((
                name.to_owned(),
                ContractOperation::new(Some(material.verifier), None),
            ));
        }
        Ok(Self {
            contract: contract.to_owned(),
            plan,
            state_schema_sha256,
            operations,
        })
    }
}

impl WitnessContractTarget {
    pub(crate) fn shared_for_recovery(&self) -> Self {
        Self {
            inner: Arc::clone(&self.inner),
        }
    }

    /// Authenticate every retained operation verifier and freeze one complete-map deployment.
    pub fn from_state_config(
        bundles: ContractBundleSet,
        state_config: &[u8],
        deployment_ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        Self::from_state_config_inner(bundles, state_config, deployment_ttl, rng, None)
    }

    /// Bootstrap a complete authenticated contract through a smaller initial verifier map.
    /// Calls remain unavailable until every verifier is installed and the authority is locked.
    pub fn from_staged_state_config(
        bundles: ContractBundleSet,
        state_config: &[u8],
        initial_operations: &[String],
        bootstrap_key: base_crypto::schnorr::VerifyingKey,
        deployment_ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        Self::from_state_config_inner(
            bundles,
            state_config,
            deployment_ttl,
            rng,
            Some((initial_operations, bootstrap_key)),
        )
    }

    /// Bootstrap an unlocked development contract with one authenticated prior verifier.
    /// The complete bundle set supplies the intended replacement and all sibling verifiers.
    pub fn from_staged_verifier_replacement_config(
        bundles: ContractBundleSet,
        prior_bundle: &VerifiedBundle,
        state_config: &[u8],
        bootstrap_key: base_crypto::schnorr::VerifyingKey,
        deployment_ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let prior = Material::retained(prior_bundle)?;
        let old_plan: Json = serde_json::from_slice(
            prior_bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        let next = bundles
            .operation(&prior.entrypoint)
            .ok_or(Error::BindingMismatch)?;
        let next_plan: Json =
            serde_json::from_slice(next.file(Role::Plan).map_err(|_| Error::InvalidArtifacts)?)
                .map_err(|_| Error::InvalidArtifacts)?;
        if old_plan["contractName"] != bundles.contract_name()
            || old_plan["entrypoint"] != prior.entrypoint
            || old_plan["state"] != next_plan["state"]
        {
            return Err(Error::BindingMismatch);
        }

        let mut target = Self::from_state_config(bundles, state_config, deployment_ttl, rng)?;
        let inner = Arc::get_mut(&mut target.inner).ok_or(Error::BindingMismatch)?;
        inner.replacement = Some((
            prior.entrypoint.clone(),
            prior_bundle
                .authenticated_manifest_sha256()
                .ok_or(Error::UnauthenticatedBundle)?
                .to_owned(),
        ));
        inner.initial_keys_checked = prior_bundle.circuit_verifier().is_some();
        inner.deployment = inner
            .deployment
            .with_initial_verifier(
                EntryPointBuf(prior.entrypoint.into_bytes()),
                ContractOperation::new(Some(prior.verifier), None),
                ContractMaintenanceAuthority {
                    committee: vec![ContractMaintenanceVerifyingKey::Schnorr(bootstrap_key)],
                    threshold: 1,
                    counter: 0,
                },
                deployment_ttl,
                rng,
            )
            .map_err(|_| Error::BindingMismatch)?;
        inner.deployment_identity = deployment_identity(inner.deployment.intent())?;
        Ok(target)
    }

    fn from_state_config_inner(
        bundles: ContractBundleSet,
        state_config: &[u8],
        deployment_ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
        staging: Option<(&[String], base_crypto::schnorr::VerifyingKey)>,
    ) -> Result<Self> {
        if state_config.len() > MAX_PRIVATE_CONFIG {
            return Err(Error::Limit);
        }
        let state: DeploymentArguments =
            serde_json::from_slice(state_config).map_err(|_| Error::InvalidPrivateInput)?;
        let AuthenticatedOperations {
            plan,
            contract,
            state_schema_sha256,
            operations,
        } = AuthenticatedOperations::new(&bundles)?;
        let expected_operations = operations
            .iter()
            .map(|(name, _)| name.clone())
            .collect::<Vec<_>>();
        let mut deployment = crate::assembly::prepare_operation_map_deployment_target(
            &plan,
            &contract,
            &state.arguments,
            &expected_operations,
            operations,
            deployment_ttl,
            rng,
        )
        .map_err(|_| Error::InvalidPrivateInput)?;
        let ready_state = deployment.ready_state().map_err(|_| Error::InvalidIntent)?;
        if let Some((names, key)) = staging {
            let installed: std::collections::BTreeSet<_> = names.iter().cloned().collect();
            if installed.len() != names.len() {
                return Err(Error::BindingMismatch);
            }
            deployment = deployment
                .with_installation_subset(
                    &installed,
                    ContractMaintenanceAuthority {
                        committee: vec![ContractMaintenanceVerifyingKey::Schnorr(key)],
                        threshold: 1,
                        counter: 0,
                    },
                    deployment_ttl,
                    rng,
                )
                .map_err(|_| Error::InvalidIntent)?;
        }
        let deployment_identity = deployment_identity(deployment.intent())?;
        Ok(Self {
            inner: Arc::new(WitnessContractInner {
                replacement: None,
                initial_keys_checked: true,
                bundles,
                deployment,
                deployment_identity,
                state_schema_sha256,
                ready_state,
            }),
        })
    }

    pub fn contract_address(&self) -> &str {
        self.inner.deployment.address()
    }

    pub fn identity(&self) -> &str {
        self.inner.bundles.identity()
    }

    /// Authenticate the original deployment from a trusted durable attempt.
    /// Receipt and private-CAS recovery remain necessary before state admission.
    pub fn restore_deployment(
        self,
        attempt: &crate::client::SubmissionAttempt,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        if attempt.transaction().event() != crate::client::ContractEvent::Deploy
            || attempt.transaction().policy().profile != crate::profile::NAME
        {
            return Err(Error::BindingMismatch);
        }
        let transaction: crate::funding::SealedTransaction = decode(attempt.transaction().bytes())?;
        let ledger::structure::Transaction::Standard(transaction) = transaction else {
            return Err(Error::BindingMismatch);
        };
        let intent = transaction
            .intents
            .get(&crate::funding::CONTRACT_SEGMENT)
            .ok_or(Error::BindingMismatch)?;
        if intent.actions.len() != 1 {
            return Err(Error::BindingMismatch);
        }
        let Some(ContractAction::Deploy(deployment)) = intent.actions.iter_deref().next() else {
            return Err(Error::BindingMismatch);
        };
        let mut inner = Arc::try_unwrap(self.inner).map_err(|_| Error::BindingMismatch)?;
        inner.deployment = inner
            .deployment
            .with_retained_deployment((**deployment).clone(), ttl, rng)
            .map_err(|_| Error::BindingMismatch)?;
        if inner.deployment.address() != attempt.transaction().contract_address()
            || encode(
                &inner
                    .deployment
                    .ready_state()
                    .map_err(|_| Error::BindingMismatch)?,
            )? != attempt.transaction().expected_state()
        {
            return Err(Error::BindingMismatch);
        }
        inner.deployment_identity = deployment_identity(inner.deployment.intent())?;
        Ok(Self {
            inner: Arc::new(inner),
        })
    }

    pub(crate) fn recovery_binding(
        &self,
        attempt: &crate::client::SubmissionAttempt,
    ) -> Result<ContractStateBinding> {
        use crate::client::ContractEvent;
        let transaction = attempt.transaction();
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
        match transaction.event() {
            ContractEvent::Deploy => {
                let expected = self
                    .inner
                    .deployment
                    .ready_state()
                    .map_err(|_| Error::BindingMismatch)?;
                if state != expected || self.inner.bundles.operation(operation).is_none() {
                    return Err(Error::BindingMismatch);
                }
            }
            ContractEvent::Maintain => {
                if operation != "__noctium_maintenance"
                    || !supported_maintenance_authority(&state.maintenance_authority)
                    || !self.inner.admits_maintenance_successor(&state)
                    || !ir_maintenance::recoverable_operations(
                        &self.inner.ready_state,
                        &state,
                        |name| {
                            self.inner
                                .bundles
                                .operation(name)
                                .and_then(|bundle| bundle.file(Role::Circuit).ok())
                                .map(|bytes| bytes.to_vec())
                        },
                    )
                {
                    return Err(Error::BindingMismatch);
                }
            }
            ContractEvent::Call => {
                let locked = state.operations == self.inner.ready_state.operations
                    && state.maintenance_authority.committee
                        == self.inner.ready_state.maintenance_authority.committee
                    && state.maintenance_authority.threshold
                        == self.inner.ready_state.maintenance_authority.threshold;
                if self.inner.bundles.operation(operation).is_none()
                    || !(locked
                        || self.inner.matches_staged_state(&state, operation, false)
                        || self.inner.matches_staged_state(&state, operation, true))
                {
                    return Err(Error::BindingMismatch);
                }
                let plan: Plan = serde_json::from_slice(
                    self.deployment_bundle()?
                        .file(Role::Plan)
                        .map_err(|_| Error::InvalidArtifacts)?,
                )
                .map_err(|_| Error::InvalidArtifacts)?;
                crate::constructor::check_sealed_state(
                    &plan,
                    &self.inner.ready_state.data,
                    &state.data,
                )
                .map_err(|_| Error::BindingMismatch)?;
            }
        }
        self.recovered_binding(attempt, operation)
    }

    /// Bind a journaled attempt after its operation and expected state have been checked.
    fn recovered_binding(
        &self,
        attempt: &crate::client::SubmissionAttempt,
        operation: &str,
    ) -> Result<ContractStateBinding> {
        use crate::client::ContractEvent;
        let transaction = attempt.transaction();
        let checkpoint = attempt
            .record()
            .immutable_digest()
            .map_err(|_| Error::BindingMismatch)?;
        // Recovery admits a verified post-state, not an unexecuted source pre-state.
        let previous = (transaction.event() != ContractEvent::Deploy)
            .then(|| transaction.expected_state().to_vec());
        Ok(ContractStateBinding {
            contract_set_identity: self.identity().to_owned(),
            deployment_identity: self.inner.deployment_identity.clone(),
            state_schema_sha256: self.inner.state_schema_sha256.clone(),
            address: self.contract_address().to_owned(),
            operation: operation.to_owned(),
            context_identity: checkpoint,
            current_state_sha256: previous
                .as_ref()
                .map(|bytes| hex::encode(Sha256::digest(bytes))),
            current_state: previous,
            expected_state: transaction.expected_state().to_vec(),
            deployment: transaction.event() == ContractEvent::Deploy,
        })
    }

    /// Select one operation with its own trusted parameters and fresh native call TTL.
    pub fn operation(
        &self,
        operation: &str,
        parameters: &TrustedParameters,
        ttl: u64,
    ) -> Result<ContractOperationTarget> {
        if ttl == 0 {
            return Err(Error::InvalidIntent);
        }
        let bundle = self
            .inner
            .bundles
            .operation(operation)
            .ok_or(Error::BindingMismatch)?;
        let material = Material::retained(bundle)?;
        if material.entrypoint != operation || material.circuit.k() != parameters.k() {
            return Err(Error::InvalidParameters);
        }
        let plan: Json = serde_json::from_slice(
            bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        if plan["contractName"] != self.inner.bundles.contract_name()
            || plan["entrypoint"] != operation
        {
            return Err(Error::BindingMismatch);
        }
        Ok(ContractOperationTarget {
            inner: self.inner.clone(),
            operation: operation.to_owned(),
            manifest: bundle
                .authenticated_manifest_sha256()
                .ok_or(Error::UnauthenticatedBundle)?
                .to_owned(),
            k: material.circuit.k(),
            proof_parameters_sha256: parameters.sha256().to_owned(),
            ttl,
        })
    }

    /// Check every operation's keys against its circuit. A host that deploys the contract or
    /// changes a verifier key does this first. A host that only calls it does not need to.
    pub fn check_keys(
        &self,
        parameters: &impl ParamsProverProvider,
    ) -> crate::artifacts::Result<()> {
        self.inner.bundles.check_keys(parameters)
    }

    fn require_checked_keys(&self) -> Result<()> {
        let mut bundles = self.inner.bundles.iter();
        if bundles.all(|(_, bundle)| bundle.circuit_verifier().is_some()) {
            Ok(())
        } else {
            Err(Error::KeysNotChecked)
        }
    }

    fn circuit_verifier(&self, operation: &str) -> Result<CircuitVerifier> {
        self.require_checked_keys()?;
        let bundle = self.inner.bundles.operation(operation);
        let verifier = bundle.and_then(VerifiedBundle::circuit_verifier);
        verifier.cloned().ok_or(Error::KeysNotChecked)
    }

    pub fn deployment_intent(&self) -> Result<&NativeIntent> {
        self.require_checked_keys()?;
        if !self.inner.initial_keys_checked {
            return Err(Error::KeysNotChecked);
        }
        Ok(self.inner.deployment.intent())
    }

    #[cfg(test)]
    pub(crate) fn deployment_intent_for_test(&self) -> &NativeIntent {
        self.inner.deployment.intent()
    }

    pub(crate) fn deployment_bundle(&self) -> Result<&VerifiedBundle> {
        self.inner
            .bundles
            .iter()
            .next()
            .map(|(_, bundle)| bundle)
            .ok_or(Error::InvalidArtifacts)
    }

    pub(crate) fn deployment_binding(&self, operation: &str) -> Result<ContractStateBinding> {
        let bundle = self
            .inner
            .bundles
            .operation(operation)
            .ok_or(Error::BindingMismatch)?;
        let deployment = self
            .inner
            .deployment
            .intent()
            .actions
            .iter_deref()
            .next()
            .ok_or(Error::InvalidIntent)?;
        let ContractAction::Deploy(deployment) = deployment else {
            return Err(Error::InvalidIntent);
        };
        let expected_state = encode(&deployment.initial_state)?;
        Ok(ContractStateBinding {
            contract_set_identity: self.identity().to_owned(),
            deployment_identity: self.inner.deployment_identity.clone(),
            state_schema_sha256: self.inner.state_schema_sha256.clone(),
            address: self.contract_address().to_owned(),
            operation: operation.to_owned(),
            context_identity: digest_parts(&[
                self.identity().as_bytes(),
                self.inner.deployment_identity.as_bytes(),
                operation.as_bytes(),
                bundle
                    .authenticated_manifest_sha256()
                    .ok_or(Error::UnauthenticatedBundle)?
                    .as_bytes(),
            ]),
            current_state_sha256: None,
            current_state: None,
            expected_state,
            deployment: true,
        })
    }

    pub(crate) fn prepare_installation(
        &self,
        current: &CurrentStateContext,
        names: &[String],
        signer: &base_crypto::schnorr::SigningKey,
        lock: bool,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        self.draft_installation(current, names, lock, ttl)?
            .sign(signer, rng)
    }

    fn draft_installation(
        &self,
        current: &CurrentStateContext,
        names: &[String],
        lock: bool,
        ttl: u64,
    ) -> Result<MaintenanceProposal> {
        if ttl == 0
            || current.contract_set_identity != self.identity()
            || current.deployment_identity != self.inner.deployment_identity
            || current.state_schema_sha256 != self.inner.state_schema_sha256
            || current.address != self.contract_address()
            || (current.state.data != self.inner.ready_state.data
                && !(lock
                    && names.is_empty()
                    && current.state.maintenance_authority.counter > 0
                    && self.inner.replacement.as_ref().is_some_and(|(name, _)| {
                        self.inner.matches_staged_storage(&current.state, name)
                    })))
            || (current.state.balance != self.inner.ready_state.balance
                && !(lock
                    && names.is_empty()
                    && self.inner.replacement.is_some()
                    && current.state.maintenance_authority.counter > 0))
            || (names.is_empty() && !lock)
            || names.len() > self.inner.bundles.iter().count()
        {
            return Err(Error::BindingMismatch);
        }
        for pair in current.state.operations.iter() {
            let (entry, operation) = &*pair;
            if self.inner.ready_state.operations.get(&**entry).as_deref() != Some(&**operation) {
                return Err(Error::BindingMismatch);
            }
        }
        let mut expected = current.state.clone();
        expected.maintenance_authority.counter = expected
            .maintenance_authority
            .counter
            .checked_add(1)
            .ok_or(Error::BindingMismatch)?;
        let mut updates = Vec::new();
        let mut unique = std::collections::BTreeSet::new();
        for name in names {
            if !unique.insert(name) {
                return Err(Error::BindingMismatch);
            }
            let entry = EntryPointBuf(name.as_bytes().to_vec());
            if expected.operations.get(&entry).is_some() {
                return Err(Error::BindingMismatch);
            }
            let operation = self
                .inner
                .ready_state
                .operations
                .get(&entry)
                .ok_or(Error::BindingMismatch)?;
            updates.push(KeyUpdate::Insert(
                entry.clone(),
                self.circuit_verifier(name)?,
            ));
            expected.operations = expected.operations.insert(entry, (*operation).clone());
        }
        if lock {
            if expected.operations != self.inner.ready_state.operations {
                return Err(Error::BindingMismatch);
            }
            let counter = expected.maintenance_authority.counter;
            expected.maintenance_authority = self.inner.ready_state.maintenance_authority.clone();
            expected.maintenance_authority.counter = counter;
            updates.push(KeyUpdate::ReplaceAuthority(
                expected.maintenance_authority.clone(),
            ));
        }
        self.maintenance_proposal(current, &expected, updates, ttl)
    }

    pub(crate) fn prepare_authority_rotation(
        &self,
        current: &CurrentStateContext,
        signer: &base_crypto::schnorr::SigningKey,
        next_key: base_crypto::schnorr::VerifyingKey,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        if ttl == 0
            || !self.maintenance_context_matches(current)
            || current.state.maintenance_authority.threshold != 1
            || current.state.maintenance_authority.committee
                != vec![ContractMaintenanceVerifyingKey::Schnorr(
                    signer.verifying_key(),
                )]
            || current.state.maintenance_authority.counter == u32::MAX
            || next_key == signer.verifying_key()
            || encode(&current.state)? != current.state_bytes
        {
            return Err(Error::BindingMismatch);
        }

        let next_counter = current.state.maintenance_authority.counter + 1;
        let next_authority = ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(next_key)],
            threshold: 1,
            counter: next_counter,
        };
        let mut expected = current.state.clone();
        expected.maintenance_authority = next_authority.clone();
        let address = coin_structure::contract::ContractAddress(base_crypto::hash::HashOutput(
            hex::decode(self.contract_address())
                .map_err(|_| Error::BindingMismatch)?
                .try_into()
                .map_err(|_| Error::BindingMismatch)?,
        ));
        let update = signed_authority_rotation(
            address,
            current.state.maintenance_authority.counter,
            next_authority,
            signer,
            rng,
        );
        let intent = NativeIntent::empty(rng, base_crypto::time::Timestamp::from_secs(ttl))
            .add_maintenance_update(update);
        Ok((intent, self.maintenance_binding(current, &expected)?))
    }

    pub(crate) fn prepare_verifier_key_replacement(
        &self,
        current: &CurrentStateContext,
        operation: &str,
        signer: &base_crypto::schnorr::SigningKey,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        self.draft_verifier_key_replacement(current, operation, ttl)?
            .sign(signer, rng)
    }

    fn draft_verifier_key_replacement(
        &self,
        current: &CurrentStateContext,
        operation: &str,
        ttl: u64,
    ) -> Result<MaintenanceProposal> {
        if ttl == 0
            || current.contract_set_identity != self.identity()
            || current.deployment_identity != self.inner.deployment_identity
            || current.state_schema_sha256 != self.inner.state_schema_sha256
            || current.address != self.contract_address()
            || !self
                .inner
                .matches_staged_state(&current.state, operation, false)
            || encode(&current.state)? != current.state_bytes
        {
            return Err(Error::BindingMismatch);
        }

        let entry = EntryPointBuf(operation.as_bytes().to_vec());
        let old = current
            .state
            .operations
            .get(&entry)
            .ok_or(Error::BindingMismatch)?;
        let next = self
            .inner
            .ready_state
            .operations
            .get(&entry)
            .ok_or(Error::BindingMismatch)?;
        if old.v4.is_none() || old.v4 == next.v4 {
            return Err(Error::BindingMismatch);
        }
        let mut expected = current.state.clone();
        expected.operations = expected.operations.insert(entry.clone(), (*next).clone());
        if expected.operations != self.inner.ready_state.operations {
            return Err(Error::BindingMismatch);
        }
        expected.maintenance_authority.counter = expected
            .maintenance_authority
            .counter
            .checked_add(1)
            .ok_or(Error::BindingMismatch)?;

        let updates = vec![
            KeyUpdate::Remove(entry.clone()),
            KeyUpdate::Insert(entry, self.circuit_verifier(operation)?),
        ];
        self.maintenance_proposal(current, &expected, updates, ttl)
    }

    #[cfg(test)]
    pub(crate) fn prepare_unlocked_verifier_fixture_call(
        &self,
        current: &CurrentStateContext,
        bundle: &VerifiedBundle,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        let material = Material::retained(bundle)?;
        let plan = serde_json::from_slice(
            bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        let config = SecretConfig(crate::Config {
            inputs,
            state: BTreeMap::new(),
            negative_cases: Vec::new(),
            replay_reason: Default::default(),
        });
        let (call, predicted, _) = crate::assembly::prepare_call_for_ready_state(
            &plan,
            self.inner.bundles.contract_name(),
            &material.entrypoint,
            &config.0,
            chain_parameters,
            ContractOperation::new(Some(material.verifier.clone()), None),
            &material.circuit,
            ttl,
            &self.inner.deployment,
            &current.state,
            &current.state,
            None,
            None,
            rng,
        )
        .map_err(|_| Error::InvalidPrivateInput)?;
        let mut prepared = PreparedProof::freeze(material, call, chain_parameters)?;
        prepared.contract_binding = Some(ContractStateBinding::test_call(
            self.contract_address().into(),
            current.state_bytes.clone(),
            encode(&predicted)?,
        ));
        Ok(prepared)
    }

    fn maintenance_context_matches(&self, current: &CurrentStateContext) -> bool {
        current.contract_set_identity == self.identity()
            && current.deployment_identity == self.inner.deployment_identity
            && current.state_schema_sha256 == self.inner.state_schema_sha256
            && current.address == self.contract_address()
            && current.state.operations == self.inner.ready_state.operations
            && supported_maintenance_authority(&current.state.maintenance_authority)
    }
}

fn signed_authority_rotation(
    address: coin_structure::contract::ContractAddress,
    counter: u32,
    next_authority: ContractMaintenanceAuthority,
    signer: &base_crypto::schnorr::SigningKey,
    rng: &mut (impl Rng + CryptoRng),
) -> ledger::structure::MaintenanceUpdate<Db> {
    use ledger::structure::{MaintenanceUpdate, SingleUpdate};

    let mut update = MaintenanceUpdate::<Db> {
        address,
        updates: vec![SingleUpdate::ReplaceAuthority(next_authority)].into(),
        counter,
        signatures: vec![].into(),
    };
    let signature = Signature::Schnorr(signer.sign(rng, &update.data_to_sign()));
    update.signatures = vec![ledger::structure::SignaturesValue(0, signature)].into();
    update
}

impl ContractOperationTarget {
    #[cfg(feature = "localnet")]
    pub fn finalized_data<'a>(
        &self,
        current: &'a CurrentStateContext,
        snapshot: &crate::localnet::ObservedSnapshot,
    ) -> Result<&'a onchain_runtime::state::ChargedState<Db>> {
        if !current
            .inclusion
            .as_ref()
            .is_some_and(|receipt| receipt.included_in(snapshot))
        {
            return Err(Error::BindingMismatch);
        }
        ensure_current_state_matches_verified_snapshot(self, current, snapshot)?;
        Ok(&current.state.data)
    }

    pub fn operation(&self) -> &str {
        &self.operation
    }

    pub fn contract_address(&self) -> &str {
        self.inner.deployment.address()
    }

    /// Prepare a contract CALL without a witness-control sidecar from scalar inputs and one admitted current-state
    /// token. The selected operation target pins its own SRS identity and call TTL. Public
    /// target and state checks run before the token moves, and any preparation error preserves
    /// the token for a corrected attempt. Contracts without a witness-control sidecar use this
    /// path directly. `chain_parameters` are the current parameters of the chain.
    pub fn prepare_call(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        self.prepare_call_with_context(
            current_state,
            parameters,
            inputs,
            chain_parameters,
            None,
            None,
            rng,
        )
    }

    /// Prepare a call using the explicit prospective block context supplied by the host.
    /// Ledger execution rechecks any clock predicate in the resulting transcript.
    pub fn prepare_call_in_block(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        block: &BlockContext,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        self.prepare_call_with_context(
            current_state,
            parameters,
            inputs,
            chain_parameters,
            Some(block),
            None,
            rng,
        )
    }

    /// Derive a top-level user caller from one selected unshielded coin in the snapshot.
    /// The proof attaches an exact balanced return offer for later approval and signing.
    #[expect(
        clippy::too_many_arguments,
        reason = "Preserve the native proof call signature and its separate state and signing inputs"
    )]
    pub fn prepare_call_with_unshielded_caller(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
        spend: &UtxoSpend,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        let mut inputs = SecretInputs(inputs);
        snapshot
            .validate(policy)
            .map_err(|_| Error::BindingMismatch)?;
        let scope = check_snapshot_spend(snapshot, spend).map_err(|_| Error::InvalidIntent)?;
        self.prepare_call_with_context(
            current_state,
            parameters,
            std::mem::take(&mut inputs.0),
            &snapshot.state.parameters,
            Some(&snapshot.block),
            Some(&scope),
            rng,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Preserve the native proof call signature and its separate state and signing inputs"
    )]
    fn prepare_call_with_context(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        block: Option<&BlockContext>,
        unshielded_scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        let mut inputs = SecretInputs(inputs);
        if parameters.k() != self.k || parameters.sha256() != self.proof_parameters_sha256 {
            return Err(Error::InvalidParameters);
        }
        let state = current_state.as_ref().ok_or(Error::BindingMismatch)?;
        if !self.context_matches(state) {
            return Err(Error::BindingMismatch);
        }
        let prepared = PreparedProof::from_contract_witness_inputs_with_context(
            self,
            state,
            std::mem::take(&mut inputs.0),
            chain_parameters,
            block,
            unshielded_scope.map(|scope| &scope.snapshot().state),
            unshielded_scope,
            rng,
        )?;
        current_state.take().ok_or(Error::BindingMismatch)?;
        Ok(prepared)
    }

    pub(crate) fn belongs_to(&self, contract: &WitnessContractTarget) -> bool {
        Arc::ptr_eq(&self.inner, &contract.inner)
    }

    pub(crate) fn bundle(&self) -> Result<&VerifiedBundle> {
        self.inner
            .bundles
            .operation(&self.operation)
            .ok_or(Error::BindingMismatch)
    }

    pub(crate) fn authenticated_control_target(
        &self,
        context_id: u64,
    ) -> Result<crate::control::AuthenticatedNativeTarget> {
        let bundle = self.bundle()?;
        if bundle.authenticated_manifest_sha256() != Some(self.manifest.as_str()) {
            return Err(Error::BindingMismatch);
        }
        let target = authenticated_control_target(
            context_id,
            bundle,
            self.inner.bundles.contract_name(),
            &self.operation,
            bundle
                .manifest()
                .entries
                .iter()
                .find(|entry| entry.role == Role::Circuit)
                .map(|entry| entry.name.as_str())
                .ok_or(Error::InvalidArtifacts)?,
            self.contract_address(),
        )?;
        Ok(target)
    }

    pub(crate) fn preparation_cursor(
        &self,
        state: &CurrentStateContext,
        inputs: &BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
    ) -> Result<crate::PreparationCursor> {
        if !self.context_matches(state) {
            return Err(Error::BindingMismatch);
        }
        preparation_cursor(
            self.bundle()?,
            &state.state,
            self.contract_address(),
            inputs,
            chain_parameters,
        )
    }

    pub(crate) fn context_matches(&self, state: &CurrentStateContext) -> bool {
        // Bootstrap advances the replay counter; readiness depends on the locked authority policy.
        state.contract_set_identity == self.inner.bundles.identity()
            && state.deployment_identity == self.inner.deployment_identity
            && state.state_schema_sha256 == self.inner.state_schema_sha256
            && state.address == self.contract_address()
            && state.state.operations == self.inner.ready_state.operations
            && state.state.maintenance_authority.committee
                == self.inner.ready_state.maintenance_authority.committee
            && state.state.maintenance_authority.threshold
                == self.inner.ready_state.maintenance_authority.threshold
    }

    pub(crate) fn parameters_sha256(&self) -> &str {
        &self.proof_parameters_sha256
    }

    pub(crate) fn ttl(&self) -> u64 {
        self.ttl
    }

    pub(crate) fn k(&self) -> u8 {
        self.k
    }

    pub(crate) fn contract_set_identity(&self) -> &str {
        self.inner.bundles.identity()
    }

    pub(crate) fn deployment_identity(&self) -> &str {
        &self.inner.deployment_identity
    }

    pub(crate) fn state_schema_sha256(&self) -> &str {
        &self.inner.state_schema_sha256
    }

    fn selected_material(&self) -> Result<Material> {
        let material = Material::retained(self.bundle()?)?;
        if material.entrypoint != self.operation || material.circuit.k() != self.k {
            return Err(Error::BindingMismatch);
        }
        Ok(material)
    }
}

fn supported_maintenance_authority(authority: &ContractMaintenanceAuthority) -> bool {
    authority.threshold == 1
        && (authority.committee.is_empty()
            || matches!(
                authority.committee.as_slice(),
                [ContractMaintenanceVerifyingKey::Schnorr(_)]
            ))
}

impl ContractStateBinding {
    #[cfg(test)]
    pub(crate) fn test_deployment(address: String, expected_state: Vec<u8>) -> Self {
        Self {
            contract_set_identity: "11".repeat(32),
            deployment_identity: "22".repeat(32),
            state_schema_sha256: "33".repeat(32),
            address,
            operation: "claim".into(),
            context_identity: "44".repeat(32),
            current_state_sha256: None,
            current_state: None,
            expected_state,
            deployment: true,
        }
    }

    #[cfg(test)]
    pub(crate) fn test_call(
        address: String,
        current_state: Vec<u8>,
        expected_state: Vec<u8>,
    ) -> Self {
        Self {
            current_state_sha256: Some(crate::artifacts::digest(&current_state)),
            current_state: Some(current_state),
            deployment: false,
            ..Self::test_deployment(address, expected_state)
        }
    }

    /// Native client calls this only after BoundTransaction receipt validation, exact state
    /// comparison, finality, and the required private journal commit.
    pub(crate) fn admit_committed_state(
        &self,
        state_bytes: &[u8],
        expected_state: &[u8],
        checkpoint_identity: &str,
        deployment: bool,
    ) -> Result<CurrentStateContext> {
        let current_state_sha256 = self
            .current_state
            .as_deref()
            .map(|current| hex::encode(Sha256::digest(current)));
        if state_bytes.len() > MAX_NATIVE_STATE
            || state_bytes != expected_state
            || state_bytes != self.expected_state
            || deployment != self.deployment
            || checkpoint_identity.len() != 64
            || (!self.deployment
                && current_state_sha256.as_deref() != self.current_state_sha256.as_deref())
            || !checkpoint_identity
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        {
            return Err(Error::BindingMismatch);
        }
        let state: ContractState<Db> = decode(state_bytes)?;
        if encode(&state)? != state_bytes {
            return Err(Error::BindingMismatch);
        }
        let state_sha256 = hex::encode(Sha256::digest(state_bytes));
        let identity = digest_parts(&[
            self.contract_set_identity.as_bytes(),
            self.deployment_identity.as_bytes(),
            self.address.as_bytes(),
            self.state_schema_sha256.as_bytes(),
            state_sha256.as_bytes(),
            checkpoint_identity.as_bytes(),
        ]);
        Ok(CurrentStateContext {
            #[cfg(feature = "localnet")]
            inclusion: None,
            chain_identity: None,
            contract_set_identity: self.contract_set_identity.clone(),
            deployment_identity: self.deployment_identity.clone(),
            state_schema_sha256: self.state_schema_sha256.clone(),
            address: self.address.clone(),
            identity,
            state_bytes: state_bytes.to_vec(),
            state,
        })
    }

    pub(crate) fn admit_committed_state_on_chain(
        &self,
        state_bytes: &[u8],
        expected_state: &[u8],
        checkpoint_identity: &str,
        deployment: bool,
        chain_identity: &ChainIdentity,
    ) -> Result<CurrentStateContext> {
        let mut context = self.admit_committed_state(
            state_bytes,
            expected_state,
            checkpoint_identity,
            deployment,
        )?;
        context.chain_identity = Some(chain_identity.clone());
        Ok(context)
    }

    pub(crate) fn current_state_bytes(&self) -> Option<&[u8]> {
        self.current_state.as_deref()
    }

    pub(crate) fn expected_state(&self) -> &[u8] {
        &self.expected_state
    }

    pub(crate) fn context_identity(&self) -> &str {
        &self.context_identity
    }

    pub(crate) fn matches_event(&self, deployment: bool) -> bool {
        self.deployment == deployment
    }

    pub(crate) fn matches_target(&self, address: &str, operation: &str) -> bool {
        self.address == address && self.operation == operation
    }

    pub(crate) fn matches_operation_target(&self, target: &ContractOperationTarget) -> bool {
        if self.deployment
            || self.contract_set_identity != target.contract_set_identity()
            || self.deployment_identity != target.deployment_identity()
            || self.state_schema_sha256 != target.state_schema_sha256()
            || self.address != target.contract_address()
            || self.operation != target.operation
        {
            return false;
        }
        let Some(current_state) = self.current_state.as_deref() else {
            return false;
        };
        self.current_state_sha256.as_deref()
            == Some(hex::encode(Sha256::digest(current_state)).as_str())
            && self.context_identity.len() == 64
            && self
                .context_identity
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
    }
}

fn digest_parts(parts: &[&[u8]]) -> String {
    let mut hash = Sha256::new();
    for part in parts {
        hash.update((part.len() as u64).to_le_bytes());
        hash.update(part);
    }
    hex::encode(hash.finalize())
}

fn deployment_identity(intent: &NativeIntent) -> Result<String> {
    let Some(ContractAction::Deploy(deployment)) = intent.actions.iter_deref().next() else {
        return Err(Error::InvalidIntent);
    };
    Ok(hex::encode(Sha256::digest(encode(&**deployment)?)))
}

fn authenticated_control_target(
    context_id: u64,
    bundle: &VerifiedBundle,
    contract: &str,
    entrypoint: &str,
    circuit_file: &str,
    address: &str,
) -> Result<crate::control::AuthenticatedNativeTarget> {
    let control_plan_bytes = bundle
        .file(Role::WitnessControl)
        .map_err(|_| Error::InvalidArtifacts)?
        .to_vec();
    let control_plan: Json =
        serde_json::from_slice(&control_plan_bytes).map_err(|_| Error::InvalidArtifacts)?;
    let binding_bytes = bundle
        .file(Role::WitnessBinding)
        .map_err(|_| Error::InvalidArtifacts)?
        .to_vec();
    let relation: Json = serde_json::from_slice(
        bundle
            .file(Role::Circuit)
            .map_err(|_| Error::InvalidArtifacts)?,
    )
    .map_err(|_| Error::InvalidArtifacts)?;
    let selected_plan: Json = serde_json::from_slice(
        bundle
            .file(Role::Plan)
            .map_err(|_| Error::InvalidArtifacts)?,
    )
    .map_err(|_| Error::InvalidArtifacts)?;
    if selected_plan["contractName"] != contract
        || selected_plan["entrypoint"] != entrypoint
        || selected_plan["nativeCircuitFile"] != circuit_file
    {
        return Err(Error::BindingMismatch);
    }
    crate::control::validate_witness_artifacts(
        &control_plan,
        &binding_bytes,
        &relation,
        &selected_plan,
        contract,
        entrypoint,
        circuit_file,
        crate::profile::NAME,
    )
    .map_err(|_| Error::BindingMismatch)?;
    Ok(crate::control::AuthenticatedNativeTarget {
        context_id,
        contract_address: address.to_owned(),
        entrypoint: entrypoint.to_owned(),
        control_plan,
        control_plan_bytes,
        binding_bytes,
        relation,
    })
}

impl WitnessTarget {
    pub fn from_state_config(
        bundle: &VerifiedBundle,
        state_config: &[u8],
        parameters: &TrustedParameters,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        if state_config.len() > MAX_PRIVATE_CONFIG {
            return Err(Error::Limit);
        }
        let manifest = bundle
            .authenticated_manifest_sha256()
            .ok_or(Error::UnauthenticatedBundle)?
            .to_owned();
        let material = Material::retained(bundle)?;
        if material.circuit.k() != parameters.k() {
            return Err(Error::InvalidParameters);
        }
        let verifier = bundle.check_keys(parameters).map_err(key_error)?;
        let state: DeploymentArguments =
            serde_json::from_slice(state_config).map_err(|_| Error::InvalidPrivateInput)?;
        let plan_bytes = bundle
            .file(Role::Plan)
            .map_err(|_| Error::InvalidArtifacts)?;
        let plan: Plan = serde_json::from_slice(plan_bytes).map_err(|_| Error::InvalidArtifacts)?;
        let plan_json: Json =
            serde_json::from_slice(plan_bytes).map_err(|_| Error::InvalidArtifacts)?;
        let contract = plan_json["contractName"]
            .as_str()
            .filter(|name| !name.is_empty())
            .ok_or(Error::InvalidArtifacts)?
            .to_owned();
        let circuit_file = bundle
            .manifest()
            .entries
            .iter()
            .find(|entry| entry.role == Role::Circuit)
            .map(|entry| entry.name.clone())
            .ok_or(Error::InvalidArtifacts)?;
        let deployment = crate::assembly::prepare_deployment_target(
            &plan,
            &state.arguments,
            &verifier,
            ttl,
            rng,
        )
        .map_err(|_| Error::InvalidPrivateInput)?;
        let target = Self {
            manifest,
            contract,
            entrypoint: plan.entrypoint,
            circuit_file,
            k: material.circuit.k(),
            proof_parameters_sha256: parameters.sha256().to_owned(),
            ttl,
            deployment,
        };
        target.authenticated_control_target(0, bundle)?;
        Ok(target)
    }

    pub(crate) fn context_matches(&self, manifest: &str, profile: &str, ttl: u64) -> bool {
        self.manifest == manifest && profile == crate::profile::NAME && self.ttl == ttl
    }

    pub(crate) fn manifest_sha256(&self) -> &str {
        &self.manifest
    }

    pub fn contract_address(&self) -> &str {
        &self.deployment.address
    }

    pub fn entrypoint(&self) -> &str {
        &self.entrypoint
    }

    pub(crate) fn preparation_cursor(
        &self,
        bundle: &VerifiedBundle,
        inputs: &BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
    ) -> Result<crate::PreparationCursor> {
        if bundle.authenticated_manifest_sha256() != Some(self.manifest.as_str()) {
            return Err(Error::BindingMismatch);
        }
        let Some(ContractAction::Deploy(deployment)) =
            self.deployment.intent.actions.iter_deref().next()
        else {
            return Err(Error::InvalidIntent);
        };
        preparation_cursor(
            bundle,
            &deployment.initial_state,
            self.contract_address(),
            inputs,
            chain_parameters,
        )
    }

    pub(crate) fn k(&self) -> u8 {
        self.k
    }

    pub(crate) fn proof_parameters_sha256(&self) -> &str {
        &self.proof_parameters_sha256
    }

    pub(crate) fn authenticated_control_target(
        &self,
        context_id: u64,
        bundle: &VerifiedBundle,
    ) -> Result<crate::control::AuthenticatedNativeTarget> {
        if bundle.authenticated_manifest_sha256() != Some(self.manifest.as_str()) {
            return Err(Error::BindingMismatch);
        }
        authenticated_control_target(
            context_id,
            bundle,
            &self.contract,
            &self.entrypoint,
            &self.circuit_file,
            self.contract_address(),
        )
    }
}

fn preparation_cursor(
    bundle: &VerifiedBundle,
    state: &ContractState<Db>,
    address: &str,
    inputs: &BTreeMap<String, Json>,
    chain_parameters: &LedgerParameters,
) -> Result<crate::PreparationCursor> {
    let plan: Plan = serde_json::from_slice(
        bundle
            .file(Role::Plan)
            .map_err(|_| Error::InvalidArtifacts)?,
    )
    .map_err(|_| Error::InvalidArtifacts)?;
    let address = coin_structure::contract::ContractAddress(base_crypto::hash::HashOutput(
        hex::decode(address)
            .map_err(|_| Error::BindingMismatch)?
            .try_into()
            .map_err(|_| Error::BindingMismatch)?,
    ));
    let mut context = onchain_runtime::context::QueryContext::new(state.data.clone(), address);
    context.call_context.balance = state.balance.clone();
    crate::PreparationCursor::from_context(&plan, inputs, context, chain_parameters, false)
        .map_err(|_| Error::InvalidPrivateInput)
}

/// Fixed diagnostics deliberately discard upstream value-bearing causes.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    UnauthenticatedBundle,
    InvalidArtifacts,
    Limit,
    /// Midnight cannot prove a circuit of this size. Split the entry.
    CircuitTooLarge(CircuitTooLarge),
    /// The prover key was not made for the circuit of this entry, or the file is damaged.
    WrongProverKeySize(WrongProverKeySize),
    InvalidPrivateInput,
    InvalidIntent,
    UnsupportedActivity,
    InvalidParameters,
    /// The bytes given as the chain's ledger parameters are empty or malformed.
    InvalidChainParameters,
    /// The chain changed its ledger parameters after this session began. Begin a new one.
    ChainParametersChanged,
    Service,
    InvalidResponse,
    InvalidProof,
    BindingMismatch,
    /// A key was made from another circuit or from other proof parameters.
    KeyMismatch,
    /// Call `check_keys` before a deployment or a verifier key change.
    KeysNotChecked,
    LayoutMismatch,
    /// The host's own attempt can still settle or be committed. Finish it first.
    UnresolvedAttempt,
    /// The chain view is older than a state this host already admitted.
    StaleState,
    Cancelled,
    Deadline,
    Attachment,
}
impl Error {
    /// Whether the input is refused because of its size and not because it is wrong.
    pub fn is_limit(&self) -> bool {
        matches!(self, Self::Limit | Self::CircuitTooLarge(_))
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CircuitTooLarge(refusal) => {
                write!(f, "noctium_proof_CircuitTooLarge: {refusal}")
            }
            Self::WrongProverKeySize(refusal) => {
                write!(f, "noctium_proof_WrongProverKeySize: {refusal}")
            }
            _ => write!(f, "noctium_proof_{self:?}"),
        }
    }
}
impl std::error::Error for Error {}
pub(crate) type Result<T> = std::result::Result<T, Error>;
fn decode<T: Deserializable + Tagged>(data: &[u8]) -> Result<T> {
    let mut reader = data;
    let value = tagged_deserialize(&mut reader).map_err(|_| Error::InvalidArtifacts)?;
    if !reader.is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    Ok(value)
}
fn encode<T: Serializable + Tagged>(value: &T) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    tagged_serialize(value, &mut bytes).map_err(|_| Error::Attachment)?;
    Ok(bytes)
}

fn take<'a>(reader: &mut &'a [u8], len: usize) -> Result<&'a [u8]> {
    let (value, rest) = reader
        .split_at_checked(len)
        .ok_or(Error::InvalidArtifacts)?;
    *reader = rest;
    Ok(value)
}
fn key_payload<T: Tagged>(bytes: &[u8]) -> Result<&[u8]> {
    let prefix = format!("midnight:{}:", T::tag());
    let mut reader = bytes
        .strip_prefix(prefix.as_bytes())
        .ok_or(Error::InvalidArtifacts)?;
    let len = <u32 as Deserializable>::deserialize(&mut reader, 0)
        .map_err(|_| Error::InvalidArtifacts)? as usize;
    if len != reader.len() {
        return Err(Error::InvalidArtifacts);
    }
    Ok(reader)
}
fn check_vk_body(reader: &mut &[u8], layout: &KeyLayout, point_bytes: usize) -> Result<()> {
    if take(reader, 2)? != [3, layout.size.k] {
        return Err(Error::InvalidArtifacts);
    }
    take(reader, (layout.fixed + layout.permutation) * point_bytes)?;
    Ok(())
}
const LARGEST_DEFLATE_RATIO: u64 = 1032;

fn inflate_exact(compressed: &[u8], layout: &KeyLayout) -> Result<Vec<u8>> {
    let expected = layout.size.prover_key_bytes;
    let mut decoder = flate2::bufread::GzDecoder::new(compressed);
    let mut raw = Vec::new();
    let capacity = expected.min(compressed.len() as u64 * LARGEST_DEFLATE_RATIO);
    let capacity = usize::try_from(capacity).map_err(|_| Error::Limit)?;
    raw.try_reserve_exact(capacity).map_err(|_| Error::Limit)?;
    (&mut decoder)
        .take(expected)
        .read_to_end(&mut raw)
        .map_err(|_| Error::InvalidArtifacts)?;
    // The checksum is read together with the end of the stream.
    let next = decoder
        .read(&mut [0u8; 1])
        .map_err(|_| Error::InvalidArtifacts)?;
    let wrong_size = |found| Err(Error::WrongProverKeySize(layout.wrong_size(found)));
    if next != 0 {
        return wrong_size(UnpackedSize::Longer);
    }
    if (raw.len() as u64) < expected {
        return wrong_size(UnpackedSize::Shorter(raw.len() as u64));
    }
    if !decoder.into_inner().is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    Ok(raw)
}
fn checked_prover(bytes: &[u8], layout: &KeyLayout) -> Result<ProverKey<IrSource>> {
    let compressed = key_payload::<ProverKey<IrSource>>(bytes)?;
    let raw = &inflate_exact(compressed, layout)?[..];
    // Reject arbitrary embedded relations before the native parser configures their chips.
    let mut reader = raw
        .strip_prefix(layout.relation.as_slice())
        .ok_or(Error::InvalidArtifacts)?;
    check_vk_body(&mut reader, layout, 96)?;
    for expected in [layout.fixed, layout.permutation] {
        let count = u32::from_be_bytes(take(&mut reader, 4)?.try_into().unwrap()) as usize;
        if count != expected {
            return Err(Error::InvalidArtifacts);
        }
        for _ in 0..count {
            let len = u32::from_be_bytes(take(&mut reader, 4)?.try_into().unwrap()) as usize;
            if len != 1usize << layout.size.k {
                return Err(Error::InvalidArtifacts);
            }
            // The pinned Fq raw reader omits its modulus check, even in RawBytes mode.
            // Montgomery limbs still require the same [0, modulus) numeric bound.
            if take(&mut reader, len * 32)?
                .as_chunks::<32>()
                .0
                .iter()
                .any(|scalar| Fr::from_le_bytes(scalar).is_none())
            {
                return Err(Error::InvalidArtifacts);
            }
        }
    }
    if !reader.is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    let mut reader = raw;
    let key = MidnightPK::<IrSource, KZG>::read(&mut reader, SerdeFormat::RawBytes)
        .map_err(|_| Error::InvalidArtifacts)?;
    if !reader.is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    Ok(ProverKey::from_raw(key))
}
/// Read a verifier key made for this circuit, with the same checks before the native parser.
fn checked_verifier(
    bytes: &[u8],
    circuit: &CheckedCircuit,
    layout: &KeyLayout,
) -> Result<VerifierKey> {
    let mut reader = key_payload::<VerifierKey>(bytes)?;
    // The circuits of this compiler never verify another proof, so no accumulator is expected.
    if take(&mut reader, 4)? != [0; 4] || take(&mut reader, 1)? != [KZG::ID] {
        return Err(Error::InvalidArtifacts);
    }
    let architecture = ZkStdLibArch::read(&mut reader).map_err(|_| Error::InvalidArtifacts)?;
    if architecture != circuit.used_chips() || take(&mut reader, 1)? != [layout.size.k] {
        return Err(Error::InvalidArtifacts);
    }
    let inputs = u32::from_le_bytes(take(&mut reader, 4)?.try_into().unwrap());
    if inputs == 0 || inputs > (1u32 << layout.size.k) {
        return Err(Error::InvalidArtifacts);
    }
    check_vk_body(&mut reader, layout, 48)?;
    if !reader.is_empty() {
        return Err(Error::InvalidArtifacts);
    }
    let verifier: VerifierKey = decode(bytes)?;
    verifier.init().map_err(|_| Error::InvalidArtifacts)?;
    Ok(verifier)
}

/// The host supplies trusted SRS identity independently of untrusted provider responses.
/// A matching digest authenticates bytes, not their ceremony or provenance.
pub struct TrustedParameters {
    k: u8,
    sha256: String,
    prover: ParamsProver,
    verifier: ParamsVerifier,
}
const fn parameter_bytes(k: u8) -> u64 {
    let (degree, g1_arrays, g1_point, g2_points) = (4, 2, 96, 2 * 192);
    degree + (1u64 << k) * g1_arrays * g1_point + g2_points
}

impl TrustedParameters {
    /// The size of the largest public parameters, or half of the address space of a smaller host.
    pub const MAX_BYTES: usize = {
        let largest = parameter_bytes(MAX_K);
        if largest > isize::MAX as u64 {
            isize::MAX as usize
        } else {
            largest as usize
        }
    };

    pub fn from_bytes(bytes: &[u8], k: u8, trusted_sha256: &str) -> Result<Self> {
        if bytes.is_empty() || bytes.len() > Self::MAX_BYTES {
            return Err(Error::Limit);
        }
        if !(1..=MAX_K).contains(&k)
            || trusted_sha256.len() != 64
            || !trusted_sha256
                .bytes()
                .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
            || hex::encode(Sha256::digest(bytes)) != trusted_sha256
        {
            return Err(Error::InvalidParameters);
        }
        // Check before the upstream parser shifts or allocates from its header.
        if bytes.len() as u64 != parameter_bytes(k) || bytes[..4] != u32::from(k).to_le_bytes() {
            return Err(Error::InvalidParameters);
        }
        let mut reader = bytes;
        let native = ParamsKZG::read(&mut reader, SerdeFormat::RawBytes)
            .map_err(|_| Error::InvalidParameters)?;
        if !reader.is_empty() {
            return Err(Error::InvalidParameters);
        }
        let prover = ParamsProver(Arc::new(native));
        // ParamsVerifier exposes only the unchecked reader. All points and the
        // complete encoding have already passed the checked native parser above.
        let verifier = ParamsVerifier::read(bytes).map_err(|_| Error::InvalidParameters)?;
        Ok(Self {
            k,
            sha256: trusted_sha256.to_owned(),
            prover,
            verifier,
        })
    }
    pub fn k(&self) -> u8 {
        self.k
    }
    pub fn sha256(&self) -> &str {
        &self.sha256
    }
}
impl ParamsProverProvider for TrustedParameters {
    async fn get_params(&self, k: u8) -> io::Result<ParamsProver> {
        if k == self.k {
            return Ok(self.prover.clone());
        }
        if k > self.k {
            return Err(io::Error::other("noctium_parameter_degree_mismatch"));
        }
        let mut smaller = (*self.prover.0).clone();
        smaller.downsize(k.into());
        Ok(ParamsProver(Arc::new(smaller)))
    }
}

fn key_error(error: crate::artifacts::BundleError) -> Error {
    if error.code == "key_mismatch" {
        Error::KeyMismatch
    } else {
        Error::InvalidParameters
    }
}

struct Material {
    native: ProvingKeyMaterial,
    prover: ProverKey<IrSource>,
    circuit: CheckedCircuit,
    verifier: VerifierKey,
    entrypoint: String,
}

impl Material {
    fn retained(bundle: &VerifiedBundle) -> Result<Self> {
        if bundle.authenticated_manifest_sha256().is_none() {
            return Err(Error::UnauthenticatedBundle);
        }
        let get = |role| bundle.file(role).map_err(|_| Error::InvalidArtifacts);
        let plan: Plan =
            serde_json::from_slice(get(Role::Plan)?).map_err(|_| Error::InvalidArtifacts)?;
        if !crate::profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()) {
            return Err(Error::InvalidArtifacts);
        }
        let native = ProvingKeyMaterial {
            prover_key: get(Role::ProverKey)?.to_vec(),
            verifier_key: get(Role::VerifierKey)?.to_vec(),
            ir_source: get(Role::Circuit)?.to_vec(),
        };
        let circuit = crate::load_circuit(native.ir_source.as_slice())
            .map_err(|_| Error::InvalidArtifacts)?;
        if !circuit.do_communications_commitment {
            return Err(Error::InvalidArtifacts);
        }
        let entry = bundle.entry_name().map_err(|_| Error::InvalidArtifacts)?;
        let layout = KeyLayout::of(entry, &circuit).map_err(|error| {
            error
                .downcast()
                .map_or(Error::InvalidArtifacts, Error::CircuitTooLarge)
        })?;
        let prover = checked_prover(&native.prover_key, &layout)?;
        let verifier = checked_verifier(&native.verifier_key, &circuit, &layout)?;
        Ok(Self {
            native,
            prover,
            circuit,
            verifier,
            entrypoint: plan.entrypoint,
        })
    }
}

/// Local application data. Never attach clear return values to the public intent.
pub(crate) struct PrivateCallResult(pub(crate) SecretInputs);

impl PrivateCallResult {
    pub(crate) fn encode(&self) -> Result<zeroize::Zeroizing<Vec<u8>>> {
        let SecretInputs(values) = &self.0;
        let mut wire = zeroize::Zeroizing::new(Vec::new());
        if values.is_empty() {
            wire.extend_from_slice(b"null");
        } else {
            serde_json::to_writer(&mut *wire, values).map_err(|_| Error::InvalidPrivateInput)?;
        }
        Ok(wire)
    }
}

/// Frozen intent and exact native statement. No private preimage accessor or Debug implementation.
pub struct PreparedProof {
    intent: NativeIntent,
    deployment: Option<NativeIntent>,
    material: Material,
    chain_parameters: LedgerParameters,
    statement: Vec<Fr>,
    activity: Vec<Option<usize>>,
    required_parameters_sha256: Option<String>,
    // Only the retained contract path has the checked execution that built this call.
    call_result: Option<PrivateCallResult>,
    contract_binding: Option<ContractStateBinding>,
    #[cfg(feature = "localnet")]
    shielded_actions: Vec<crate::ShieldedAction>,
}

#[cfg(test)]
impl PreparedProof {
    /// Admit the predicted state only inside host-control tests. No receipt is observed.
    pub(crate) fn admit_predicted_state_for_test(&self) -> Result<CurrentStateContext> {
        let binding = self
            .contract_binding
            .as_ref()
            .ok_or(Error::BindingMismatch)?;
        binding.admit_committed_state(
            binding.expected_state(),
            binding.expected_state(),
            &"e".repeat(64),
            false,
        )
    }
}
impl PreparedProof {
    pub(crate) fn take_call_result(&mut self) -> Option<PrivateCallResult> {
        self.call_result.take()
    }

    /// Construct the source-selected call in memory using host-owned cryptographic entropy.
    /// `chain_parameters` are the current parameters of the chain that will run the call.
    /// Authentication and public material validation precede private input parsing.
    pub fn from_config(
        bundle: &VerifiedBundle,
        private_config: &[u8],
        chain_parameters: &LedgerParameters,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        Self::from_config_with_context(bundle, private_config, chain_parameters, ttl, None, rng)
    }

    /// Prepare using an explicit prospective block context from the host.
    /// Ledger execution rechecks any clock predicate in the resulting transcript.
    pub fn from_config_in_block(
        bundle: &VerifiedBundle,
        private_config: &[u8],
        chain_parameters: &LedgerParameters,
        ttl: u64,
        block: &BlockContext,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let block = Some(block);
        Self::from_config_with_context(bundle, private_config, chain_parameters, ttl, block, rng)
    }

    fn from_config_with_context(
        bundle: &VerifiedBundle,
        private_config: &[u8],
        chain_parameters: &LedgerParameters,
        ttl: u64,
        block: Option<&BlockContext>,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let material = Material::retained(bundle)?;
        let verifier = bundle.circuit_verifier().ok_or(Error::KeysNotChecked)?;
        if private_config.len() > 1_048_576 {
            return Err(Error::Limit);
        }
        let config =
            crate::parse_private_config(private_config).map_err(|_| Error::InvalidPrivateInput)?;
        let plan: Plan = serde_json::from_slice(
            bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        let (deploy, intent) = crate::assembly::prepare_call(
            &plan,
            &config,
            chain_parameters,
            verifier,
            &material.circuit,
            ttl,
            block,
            rng,
        )
        .map_err(|_| Error::InvalidPrivateInput)?;
        let mut prepared = Self::freeze(material, intent, chain_parameters)?;
        prepared.deployment = Some(deploy);
        Ok(prepared)
    }

    /// Prepare a proof from the exact native source input map and retained deployment target.
    /// Callers must obtain `inputs` from a completed authenticated Control invocation.
    pub fn from_witness_inputs(
        bundle: &VerifiedBundle,
        target: &WitnessTarget,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let mut inputs = SecretInputs(inputs);
        if !target.context_matches(
            bundle.authenticated_manifest_sha256().unwrap_or_default(),
            crate::profile::NAME,
            ttl,
        ) {
            return Err(Error::BindingMismatch);
        }
        target.authenticated_control_target(0, bundle)?;
        let material = Material::retained(bundle)?;
        if material.circuit.k() != target.k {
            return Err(Error::InvalidParameters);
        }
        let plan: Plan = serde_json::from_slice(
            bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        let config = SecretConfig(crate::Config {
            inputs: std::mem::take(&mut inputs.0),
            state: BTreeMap::new(),
            negative_cases: Vec::new(),
            replay_reason: Default::default(),
        });
        let call = crate::assembly::prepare_call_for_target(
            &plan,
            &config.0,
            chain_parameters,
            material.verifier.clone(),
            &material.circuit,
            ttl,
            &target.deployment,
            rng,
        );
        let call = call.map_err(|_| Error::InvalidPrivateInput)?;
        let mut prepared = Self::freeze(material, call, chain_parameters)?;
        prepared.deployment = Some(target.deployment.intent.clone());
        prepared.required_parameters_sha256 = Some(target.proof_parameters_sha256.clone());
        let (address, entrypoint) = prepared.call_target()?;
        if address != target.contract_address() || entrypoint != target.entrypoint() {
            return Err(Error::BindingMismatch);
        }
        Ok(prepared)
    }

    pub(crate) fn from_contract_witness_inputs(
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        Self::from_contract_witness_inputs_with_context(
            target,
            current,
            inputs,
            chain_parameters,
            None,
            None,
            None,
            rng,
        )
    }

    #[cfg(any(test, feature = "localnet"))]
    pub(crate) fn from_contract_witness_inputs_at_snapshot(
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Json>,
        snapshot: &Snapshot,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        Self::from_contract_witness_inputs_with_context(
            target,
            current,
            inputs,
            &snapshot.state.parameters,
            Some(&snapshot.block),
            Some(&snapshot.state),
            None,
            rng,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Preserve the native proof call signature and its separate state and signing inputs"
    )]
    fn from_contract_witness_inputs_with_context(
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        block: Option<&BlockContext>,
        snapshot: Option<&LedgerState<Db>>,
        unshielded_scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let inputs = SecretInputs(inputs);
        if !target.context_matches(current) {
            return Err(Error::BindingMismatch);
        }
        let material = target.selected_material()?;
        if let Some(snapshot) = snapshot {
            ensure_current_state_matches_snapshot(target, current, snapshot)?;
        }
        let bundle = target.bundle()?;
        if bundle.authenticated_manifest_sha256() != Some(target.manifest.as_str()) {
            return Err(Error::BindingMismatch);
        }
        Self::from_checked_contract_call(
            target,
            current,
            inputs,
            material,
            bundle,
            &target.inner.ready_state,
            chain_parameters,
            block,
            unshielded_scope,
            rng,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Preserve the native proof call signature and its separate state and signing inputs"
    )]
    fn from_checked_contract_call(
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        mut inputs: SecretInputs,
        material: Material,
        bundle: &VerifiedBundle,
        ready: &ContractState<Db>,
        chain_parameters: &LedgerParameters,
        block: Option<&BlockContext>,
        unshielded_scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let plan: Plan = serde_json::from_slice(
            bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        let config = SecretConfig(crate::Config {
            inputs: std::mem::take(&mut inputs.0),
            state: BTreeMap::new(),
            negative_cases: Vec::new(),
            replay_reason: Default::default(),
        });
        let (call, predicted, execution) = crate::assembly::prepare_call_for_ready_state(
            &plan,
            target.inner.bundles.contract_name(),
            &target.operation,
            &config.0,
            chain_parameters,
            ContractOperation::new(Some(material.verifier.clone()), None),
            &material.circuit,
            target.ttl,
            &target.inner.deployment,
            ready,
            &current.state,
            block,
            unshielded_scope,
            rng,
        )
        .map_err(|_| Error::InvalidPrivateInput)?;
        let expected_state = encode(&predicted)?;
        let mut prepared =
            Self::freeze_with_unshielded_scope(material, call, chain_parameters, unshielded_scope)?;
        prepared.required_parameters_sha256 = Some(target.proof_parameters_sha256.clone());
        let (address, entrypoint) = prepared.call_target()?;
        if address != target.contract_address() || entrypoint != target.operation {
            return Err(Error::BindingMismatch);
        }
        // Use only the explicit return layout from the same execution whose
        // aligned output was committed in the verified call preimage.
        prepared.call_result = Some(PrivateCallResult(SecretInputs(execution.returns_json())));
        #[cfg(feature = "localnet")]
        {
            prepared.shielded_actions = execution.shielded_actions().to_vec();
        }
        prepared.contract_binding = Some(ContractStateBinding {
            contract_set_identity: target.contract_set_identity().to_owned(),
            deployment_identity: target.deployment_identity().to_owned(),
            state_schema_sha256: target.state_schema_sha256().to_owned(),
            address,
            operation: entrypoint,
            context_identity: current.identity.clone(),
            current_state_sha256: Some(hex::encode(Sha256::digest(&current.state_bytes))),
            current_state: Some(current.state_bytes.clone()),
            expected_state,
            deployment: false,
        });
        Ok(prepared)
    }

    fn freeze(
        material: Material,
        intent: NativeIntent,
        chain_parameters: &LedgerParameters,
    ) -> Result<Self> {
        Self::freeze_with_unshielded_scope(material, intent, chain_parameters, None)
    }

    fn freeze_with_unshielded_scope(
        material: Material,
        mut intent: NativeIntent,
        chain_parameters: &LedgerParameters,
        scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
    ) -> Result<Self> {
        if intent.actions.len() != 1
            || intent.dust_actions.is_some()
            || intent.guaranteed_unshielded_offer.is_some()
            || intent.fallible_unshielded_offer.is_some()
        {
            return Err(Error::InvalidIntent);
        }
        intent.guaranteed_unshielded_offer = scope
            .map(SnapshotUnshieldedSpendScope::guaranteed_offer)
            .map(storage::arena::Sp::new);
        let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        if call.entry_point.0 != material.entrypoint.as_bytes() {
            return Err(Error::InvalidIntent);
        }
        let ProofPreimageVersioned::V2(preimage) = &call.proof else {
            return Err(Error::InvalidIntent);
        };
        if preimage.key_location.0.as_ref() != material.entrypoint {
            return Err(Error::InvalidIntent);
        }
        let activity = preimage
            .check(material.circuit.as_ir())
            .map_err(|_| Error::InvalidIntent)?;
        let preview = preview_call_activity(
            call,
            &activity,
            intent.binding_commitment.into(),
            &chain_parameters.cost_model.runtime_cost_model,
        )?;
        let statement = preview.statement;
        if statement.get(1) != Some(&call.communication_commitment)
            || preimage
                .communications_commitment
                .map(|(commitment, _)| commitment)
                != Some(call.communication_commitment)
        {
            return Err(Error::BindingMismatch);
        }
        let result = Self {
            intent,
            deployment: None,
            material,
            chain_parameters: chain_parameters.clone(),
            statement,
            activity,
            required_parameters_sha256: None,
            call_result: None,
            contract_binding: None,
            #[cfg(feature = "localnet")]
            shielded_actions: Vec::new(),
        };
        result.validate_statement_preimage()?;
        Ok(result)
    }
    fn preimage(&self) -> Result<&ProofPreimage> {
        let Some(ContractAction::Call(call)) = self.intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        let ProofPreimageVersioned::V2(preimage) = &call.proof else {
            return Err(Error::InvalidIntent);
        };
        Ok(preimage)
    }
    fn validate_statement_preimage(&self) -> Result<()> {
        let mut preimage = self.preimage()?.clone();
        preimage.binding_input = self.statement[0];
        // The selected IR checks exact input/output packing and communication binding.
        let activity = preimage
            .check(self.material.circuit.as_ir())
            .map_err(|_| Error::BindingMismatch)?;
        if activity != self.activity {
            return Err(Error::UnsupportedActivity);
        }
        let Some(ContractAction::Call(call)) = self.intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        let preview = preview_call_activity(
            call,
            &activity,
            self.intent.binding_commitment.into(),
            &self.chain_parameters.cost_model.runtime_cost_model,
        )?;
        if preview.statement != self.statement {
            return Err(Error::BindingMismatch);
        }
        Ok(())
    }
    pub fn deployment_intent(&self) -> Option<&NativeIntent> {
        self.deployment.as_ref()
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn coins(&self) -> Result<crate::CallCoins<'_>> {
        let Some(ContractAction::Call(call)) = self.intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        Ok(call_coins(call, &self.shielded_actions))
    }

    pub(crate) fn call_target(&self) -> Result<(String, String)> {
        let Some(ContractAction::Call(call)) = self.intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        let entrypoint =
            String::from_utf8(call.entry_point.0.clone()).map_err(|_| Error::InvalidIntent)?;
        Ok((hex::encode(call.address.0.0), entrypoint))
    }
    pub fn k(&self) -> u8 {
        self.material.circuit.k()
    }
    pub fn profile(&self) -> &'static str {
        crate::profile::NAME
    }
    fn validate_parameters(&self, params: &TrustedParameters) -> Result<()> {
        if params.k != self.k()
            || self
                .required_parameters_sha256
                .as_deref()
                .is_some_and(|digest| digest != params.sha256())
        {
            return Err(Error::InvalidParameters);
        }
        Ok(())
    }
    /// Explicit private serialization for durable retries. Re-proving requires fresh entropy.
    pub fn private_intent_bytes(&self) -> Result<Vec<u8>> {
        encode(&self.intent)
    }
    /// Retain an explicit private service request without retaining a future or callback.
    /// The preimage uses the same frozen binding checked by the native intent prover.
    pub fn private_request_payload(
        &self,
        params: &TrustedParameters,
        max_response_bytes: usize,
    ) -> Result<zeroize::Zeroizing<Vec<u8>>> {
        if max_response_bytes == 0 || max_response_bytes > MAX_RESPONSE {
            return Err(Error::Limit);
        }
        self.validate_parameters(params)?;
        self.validate_statement_preimage()?;
        let mut preimage = self.preimage()?.clone();
        preimage.binding_input = self.statement[0];
        ProofRequest {
            preimage: &preimage,
            material: &self.material.native,
            prover: &self.material.prover,
            parameters: params,
            max_response_bytes,
            expected_statement: &self.statement,
            expected_activity: &self.activity,
        }
        .private_wire_payload()
    }
    /// Resume a pulled service request through the same verifier and native attachment path.
    pub async fn attach_response(
        &self,
        params: &TrustedParameters,
        response: &[u8],
        max_response_bytes: usize,
    ) -> Result<ProvedIntent> {
        struct Supplied<'a>(&'a [u8]);
        impl ProofService for Supplied<'_> {
            async fn prove(
                &self,
                _: ProofRequest<'_>,
            ) -> std::result::Result<Vec<u8>, ServiceError> {
                Ok(self.0.to_vec())
            }
        }
        if response.is_empty() || response.len() > max_response_bytes {
            return Err(Error::Limit);
        }
        self.prove(
            &Supplied(response),
            params,
            max_response_bytes,
            futures::future::pending(),
        )
        .await
    }
    /// Explicit local service adapter for a host worker with fresh host-owned entropy.
    /// Returns the verified proof in the encoding of the proof server.
    pub async fn local_response(
        &self,
        params: &TrustedParameters,
        max_response_bytes: usize,
        rng: impl Rng + CryptoRng,
    ) -> Result<Vec<u8>> {
        let proved = self
            .prove(
                &LocalProver::new(rng),
                params,
                max_response_bytes,
                futures::future::pending(),
            )
            .await?;
        let Some(ContractAction::Call(call)) = proved.native().actions.iter_deref().next() else {
            return Err(Error::Attachment);
        };
        if !matches!(call.proof, ProofVersioned::V4(_)) {
            return Err(Error::Attachment);
        }
        encode(&call.proof)
    }
    /// Verify a versioned service response against this frozen call, retained key and trusted SRS.
    /// This does not attach, sign or submit anything.
    pub fn verify_response(
        &self,
        params: &TrustedParameters,
        response: &[u8],
        max_response_bytes: usize,
    ) -> Result<()> {
        self.verified_response(params, response, max_response_bytes)
            .map(|_| ())
    }
    fn verified_response(
        &self,
        params: &TrustedParameters,
        response: &[u8],
        max_response_bytes: usize,
    ) -> Result<Proof> {
        self.validate_parameters(params)?;
        verify_service_response(
            &self.material.verifier,
            params,
            &self.statement,
            response,
            max_response_bytes,
        )
    }
    /// Race proof construction against a host timer/cancellation future. Dropping this future
    /// drops the provider future. CPU-only native proving requires a host worker for hard stop.
    pub async fn prove<S: ProofService>(
        &self,
        service: &S,
        params: &TrustedParameters,
        max_response_bytes: usize,
        stop: impl Future<Output = Abort>,
    ) -> Result<ProvedIntent> {
        if max_response_bytes == 0 || max_response_bytes > MAX_RESPONSE {
            return Err(Error::Limit);
        }
        self.validate_parameters(params)?;
        let preimage = self.preimage()?;
        let calls = [SelectedProof {
            key: &preimage.key_location,
            material: &self.material,
            statement: &self.statement,
            activity: &self.activity,
            parameters: params,
        }];
        let intent = prove_intent(
            &self.intent,
            &calls,
            &self.chain_parameters,
            service,
            max_response_bytes,
            stop,
        )
        .await?;
        if intent.guaranteed_unshielded_offer != self.intent.guaranteed_unshielded_offer
            || intent.fallible_unshielded_offer != self.intent.fallible_unshielded_offer
        {
            return Err(Error::BindingMismatch);
        }
        let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
            return Err(Error::Attachment);
        };
        if call
            .public_inputs(intent.binding_commitment.into())
            .map_err(|_| Error::Attachment)?
            != self.statement
        {
            return Err(Error::BindingMismatch);
        }
        let ProofVersioned::V4(proof) = &call.proof else {
            return Err(Error::Attachment);
        };
        self.material
            .verifier
            .verify(&params.verifier, proof, self.statement.iter().copied())
            .map_err(|_| Error::InvalidProof)?;
        let mut proved = ProvedIntent::checked_encoding(
            intent,
            self.contract_binding.clone(),
            &self.chain_parameters,
        )?;
        if let Some(binding) = &self.contract_binding {
            proved.proved_from.insert(
                parse_contract_address(&binding.address)?,
                binding
                    .current_state_bytes()
                    .ok_or(Error::BindingMismatch)?
                    .to_vec(),
            );
        } else if let Some(deployment) = &self.deployment {
            let Some(ContractAction::Deploy(deploy)) = deployment.actions.iter_deref().next()
            else {
                return Err(Error::InvalidIntent);
            };
            proved
                .proved_from
                .insert(deploy.address(), encode(&deploy.initial_state)?);
        }
        Ok(proved)
    }
}

#[cfg(feature = "localnet")]
pub(crate) fn prepare_relay_destination_composition<'target, 'state>(
    relay: CurrentStateCompositionCall<'target, 'state>,
    destination: CurrentStateCompositionCall<'target, 'state>,
    snapshot: &LedgerState<Db>,
    destination_communication_commitment_rand: Fr,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<(
    PreparedComposition<'target>,
    [ContractStateBinding; 2],
    [Vec<crate::ShieldedAction>; 2],
)> {
    let CurrentStateCompositionCall {
        target: relay_target,
        current: relay_current_slot,
        parameters: relay_parameters,
        inputs: relay_input_values,
    } = relay;
    let CurrentStateCompositionCall {
        target: destination_target,
        current: destination_current_slot,
        parameters: destination_parameters,
        inputs: destination_input_values,
    } = destination;
    let relay_config = SecretConfig(crate::Config {
        inputs: relay_input_values,
        state: BTreeMap::new(),
        negative_cases: Vec::new(),
        replay_reason: Default::default(),
    });
    let destination_config = SecretConfig(crate::Config {
        inputs: destination_input_values,
        state: BTreeMap::new(),
        negative_cases: Vec::new(),
        replay_reason: Default::default(),
    });

    if destination_communication_commitment_rand == Fr::from(0u64)
        || relay_target.ttl == 0
        || relay_target.ttl != destination_target.ttl
        || relay_target.contract_address() == destination_target.contract_address()
    {
        return Err(Error::BindingMismatch);
    }
    let relay_current = relay_current_slot.as_ref().ok_or(Error::BindingMismatch)?;
    let destination_current = destination_current_slot
        .as_ref()
        .ok_or(Error::BindingMismatch)?;
    ensure_current_state_matches_snapshot(relay_target, relay_current, snapshot)?;
    ensure_current_state_matches_snapshot(destination_target, destination_current, snapshot)?;

    let relay_material = relay_target.selected_material()?;
    let destination_material = destination_target.selected_material()?;
    ensure_target_parameters(relay_target, relay_parameters, &relay_material)?;
    ensure_target_parameters(
        destination_target,
        destination_parameters,
        &destination_material,
    )?;
    let relay_plan = target_plan(relay_target)?;
    let destination_plan = target_plan(destination_target)?;
    let ttl = relay_target.ttl;
    let relay_name = relay_target.inner.bundles.contract_name();
    let destination_name = destination_target.inner.bundles.contract_name();
    let relay_call = crate::assembly::prepare_checked_call_for_ready_state(
        &relay_plan,
        relay_name,
        &relay_target.operation,
        &relay_config.0,
        &snapshot.parameters,
        ContractOperation::new(Some(relay_material.verifier.clone()), None),
        &relay_material.circuit,
        ttl,
        &relay_target.inner.deployment,
        &relay_target.inner.ready_state,
        &relay_current.state,
        None,
        None,
        rng,
    )
    .map_err(|_| Error::InvalidPrivateInput)?;
    let relay_address = parse_contract_address(relay_target.contract_address())?;
    let destination_call = crate::assembly::prepare_checked_call_for_ready_state(
        &destination_plan,
        destination_name,
        &destination_target.operation,
        &destination_config.0,
        &snapshot.parameters,
        ContractOperation::new(Some(destination_material.verifier.clone()), None),
        &destination_material.circuit,
        ttl,
        &destination_target.inner.deployment,
        &destination_target.inner.ready_state,
        &destination_current.state,
        Some(relay_address),
        Some(destination_communication_commitment_rand),
        rng,
    )
    .map_err(|_| Error::InvalidPrivateInput)?;

    let checked_calls = [
        crate::assembly::CheckedNativeCall {
            execution: &relay_call.execution,
            circuit: &relay_material.circuit,
            initial_context: relay_call.initial_context.clone(),
            entry_point: relay_call.entry_point.clone(),
            communication_commitment_rand: relay_call.communication_commitment_rand,
        },
        crate::assembly::CheckedNativeCall {
            execution: &destination_call.execution,
            circuit: &destination_material.circuit,
            initial_context: destination_call.initial_context.clone(),
            entry_point: destination_call.entry_point.clone(),
            communication_commitment_rand: destination_call.communication_commitment_rand,
        },
    ];
    let intent =
        crate::assembly::assemble_checked_calls(&checked_calls, &snapshot.parameters, ttl, rng)
            .map_err(|_| Error::InvalidIntent)?;
    let selections = [
        CompositionMaterial {
            bundle: relay_target.bundle()?,
            parameters: relay_parameters,
        },
        CompositionMaterial {
            bundle: &destination_target.inner.bundles,
            parameters: destination_parameters,
        },
    ];
    let prepared = PreparedComposition::from_intent(intent, snapshot, &selections)?;
    let bindings = [
        current_state_binding(relay_target, relay_current, &relay_call.predicted)?,
        current_state_binding(
            destination_target,
            destination_current,
            &destination_call.predicted,
        )?,
    ];

    // These tokens are single-use. Keep both intact for every earlier error path.
    let _relay_token = relay_current_slot.take().ok_or(Error::BindingMismatch)?;
    let _destination_token = destination_current_slot
        .take()
        .ok_or(Error::BindingMismatch)?;
    let actions =
        [&relay_call, &destination_call].map(|call| call.execution.shielded_actions().to_vec());
    Ok((prepared, bindings, actions))
}

#[cfg(feature = "localnet")]
pub(crate) fn call_coins<'a>(
    call: &'a ContractCall<ledger::structure::ProofPreimageMarker, Db>,
    actions: &'a [crate::ShieldedAction],
) -> crate::CallCoins<'a> {
    crate::CallCoins {
        address: call.address,
        actions,
        guaranteed: call
            .guaranteed_transcript
            .as_ref()
            .map(|part| &part.effects),
        fallible: call.fallible_transcript.as_ref().map(|part| &part.effects),
    }
}

pub(crate) fn ensure_current_state_matches_snapshot(
    target: &ContractOperationTarget,
    current: &CurrentStateContext,
    snapshot: &LedgerState<Db>,
) -> Result<()> {
    if !target.context_matches(current) || current.state_bytes.len() > MAX_NATIVE_STATE {
        return Err(Error::BindingMismatch);
    }
    let address = parse_contract_address(target.contract_address())?;
    let deployed = snapshot
        .contract
        .get(&address)
        .ok_or(Error::BindingMismatch)?;
    if encode(deployed)? != current.state_bytes || encode(&current.state)? != current.state_bytes {
        return Err(Error::BindingMismatch);
    }
    Ok(())
}

#[cfg(any(test, feature = "localnet"))]
pub(crate) fn ensure_current_state_matches_verified_snapshot(
    target: &ContractOperationTarget,
    current: &CurrentStateContext,
    snapshot: &Snapshot,
) -> Result<()> {
    if current.chain_identity.as_ref() != Some(&snapshot.chain) {
        return Err(Error::BindingMismatch);
    }
    ensure_current_state_matches_snapshot(target, current, &snapshot.state)
}

#[cfg(feature = "localnet")]
fn ensure_target_parameters(
    target: &ContractOperationTarget,
    parameters: &TrustedParameters,
    material: &Material,
) -> Result<()> {
    if parameters.k() != target.k
        || parameters.sha256() != target.proof_parameters_sha256.as_str()
        || material.circuit.k() != target.k
    {
        return Err(Error::InvalidParameters);
    }
    Ok(())
}

#[cfg(feature = "localnet")]
fn target_plan(target: &ContractOperationTarget) -> Result<Plan> {
    serde_json::from_slice(
        target
            .bundle()?
            .file(Role::Plan)
            .map_err(|_| Error::InvalidArtifacts)?,
    )
    .map_err(|_| Error::InvalidArtifacts)
}

fn parse_contract_address(address: &str) -> Result<coin_structure::contract::ContractAddress> {
    let bytes: [u8; 32] = hex::decode(address)
        .map_err(|_| Error::BindingMismatch)?
        .try_into()
        .map_err(|_| Error::BindingMismatch)?;
    Ok(coin_structure::contract::ContractAddress(
        base_crypto::hash::HashOutput(bytes),
    ))
}

#[cfg(feature = "localnet")]
fn current_state_binding(
    target: &ContractOperationTarget,
    current: &CurrentStateContext,
    predicted: &ContractState<Db>,
) -> Result<ContractStateBinding> {
    Ok(ContractStateBinding {
        contract_set_identity: target.contract_set_identity().to_owned(),
        deployment_identity: target.deployment_identity().to_owned(),
        state_schema_sha256: target.state_schema_sha256().to_owned(),
        address: target.contract_address().to_owned(),
        operation: target.operation.clone(),
        context_identity: current.identity.clone(),
        current_state_sha256: Some(hex::encode(Sha256::digest(&current.state_bytes))),
        current_state: Some(current.state_bytes.clone()),
        expected_state: encode(predicted)?,
        deployment: false,
    })
}

/// Native attached result only becomes available after local cryptographic verification.
/// The binding is frozen. Subsequent changes to bound call/intent fields require re-proving.
pub struct ProvedIntent {
    proved_from: BTreeMap<coin_structure::contract::ContractAddress, Vec<u8>>,
    intent: ProvedNativeIntent,
    bytes: Vec<u8>,
    contract_binding: Option<ContractStateBinding>,
    chain_parameters: LedgerParameters,
}
impl ProvedIntent {
    fn checked_encoding(
        intent: ProvedNativeIntent,
        contract_binding: Option<ContractStateBinding>,
        chain_parameters: &LedgerParameters,
    ) -> Result<Self> {
        let bytes = encode(&intent)?;
        let decoded: ProvedNativeIntent = decode(&bytes).map_err(|_| Error::Attachment)?;
        if encode(&decoded)? != bytes {
            return Err(Error::Attachment);
        }
        Ok(Self {
            proved_from: BTreeMap::new(),
            intent: decoded,
            bytes,
            contract_binding,
            chain_parameters: chain_parameters.clone(),
        })
    }

    #[cfg(test)]
    pub(crate) fn test_unbound(intent: ProvedNativeIntent) -> Self {
        Self::checked_encoding(intent, None, &ledger::structure::INITIAL_PARAMETERS).unwrap()
    }

    pub fn origin(&self) -> crate::client::CallOrigin<'_> {
        crate::client::CallOrigin {
            states: self.proved_from.clone(),
            chain_parameters: &self.chain_parameters,
        }
    }

    pub fn native(&self) -> &ProvedNativeIntent {
        &self.intent
    }
    pub fn serialized(&self) -> &[u8] {
        &self.bytes
    }
    pub(crate) fn contract_binding(&self) -> Option<&ContractStateBinding> {
        self.contract_binding.as_ref()
    }
    pub(crate) fn chain_parameters(&self) -> &LedgerParameters {
        &self.chain_parameters
    }
    /// Public proof result. The private unsealed binding randomness is replaced by its commitment.
    /// This projection supplies neither funding nor the sealed transaction binding proof.
    pub fn public_serialized(&self) -> Result<Vec<u8>> {
        let intent: PublicProvedNativeIntent = Intent {
            guaranteed_unshielded_offer: self.intent.guaranteed_unshielded_offer.clone(),
            fallible_unshielded_offer: self.intent.fallible_unshielded_offer.clone(),
            actions: self.intent.actions.clone(),
            dust_actions: self.intent.dust_actions.clone(),
            ttl: self.intent.ttl,
            binding_commitment: self.intent.binding_commitment.into(),
        };
        let bytes = encode(&intent)?;
        let decoded: PublicProvedNativeIntent = decode(&bytes)?;
        if encode(&decoded)? != bytes {
            return Err(Error::Attachment);
        }
        Ok(bytes)
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Abort {
    Cancelled,
    Deadline,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ServiceError;
impl fmt::Display for ServiceError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("noctium_proof_service_failure")
    }
}
impl std::error::Error for ServiceError {}

/// Explicit private-data disclosure to a host-authorized proof service.
/// No ambient network/filesystem behavior lives in this trait or in the core.
#[allow(async_fn_in_trait)]
pub trait ProofService {
    async fn prove(&self, request: ProofRequest<'_>) -> std::result::Result<Vec<u8>, ServiceError>;
}
/// Private request, intentionally lacks Debug. A remote adapter must obtain host authority
/// before transmitting this witness-bearing material and enforce limits while reading bytes.
pub struct ProofRequest<'a> {
    preimage: &'a ProofPreimage,
    material: &'a ProvingKeyMaterial,
    prover: &'a ProverKey<IrSource>,
    pub parameters: &'a TrustedParameters,
    pub max_response_bytes: usize,
    expected_statement: &'a [Fr],
    expected_activity: &'a [Option<usize>],
}

fn refuse_oversized_request(parts: &[usize], largest: u64) -> Result<()> {
    let mut total = 0u64;
    for &part in parts {
        let part = u32::try_from(part).map_err(|_| Error::Limit)?;
        total += u64::from(part);
    }
    if total > largest {
        return Err(Error::Limit);
    }
    Ok(())
}

struct WireMaterial<'a> {
    keys: &'a ProvingKeyMaterial,
    tagged_ir: Vec<u8>,
}

impl Tagged for WireMaterial<'_> {
    fn tag() -> std::borrow::Cow<'static, str> {
        ProvingKeyMaterial::tag()
    }

    fn tag_unique_factor() -> String {
        ProvingKeyMaterial::tag_unique_factor()
    }
}

impl Serializable for WireMaterial<'_> {
    fn serialize(&self, writer: &mut impl io::Write) -> io::Result<()> {
        self.keys.prover_key.serialize(writer)?;
        self.keys.verifier_key.serialize(writer)?;
        self.tagged_ir.serialize(writer)
    }

    fn serialized_size(&self) -> usize {
        self.keys.prover_key.serialized_size()
            + self.keys.verifier_key.serialized_size()
            + self.tagged_ir.serialized_size()
    }
}

fn private_proof_wire_payload(
    preimage: &ProofPreimage,
    material: &ProvingKeyMaterial,
) -> Result<zeroize::Zeroizing<Vec<u8>>> {
    let circuit =
        crate::load_circuit(material.ir_source.as_slice()).map_err(|_| Error::InvalidArtifacts)?;
    let mut tagged_ir = Vec::new();
    tagged_serialize(circuit.as_ir(), &mut tagged_ir).map_err(|_| Error::InvalidArtifacts)?;
    let round_trip = IrSource::load_ir_from_tagged(std::io::Cursor::new(&tagged_ir))
        .map_err(|_| Error::InvalidArtifacts)?;
    if round_trip != *circuit {
        return Err(Error::InvalidArtifacts);
    }

    let wire_material = WireMaterial {
        keys: material,
        tagged_ir,
    };
    let preimage = ProofPreimageVersioned::V2(Arc::new(preimage.clone()));
    let parts = [
        material.prover_key.len(),
        material.verifier_key.len(),
        wire_material.tagged_ir.len(),
        preimage.serialized_size(),
    ];
    refuse_oversized_request(&parts, isize::MAX as u64)?;
    let value = (preimage, Some(wire_material), Option::<Fr>::None);
    let mut request = zeroize::Zeroizing::new(Vec::new());
    request
        .try_reserve_exact(tagged_serialized_size(&value))
        .map_err(|_| Error::Limit)?;
    tagged_serialize(&value, &mut *request).map_err(|_| Error::Attachment)?;
    Ok(request)
}

impl ProofRequest<'_> {
    /// Official /prove wire payload: (versioned preimage, retained keys+IR, no binding override).
    /// Binding is already replaced by the upstream native intent prover's exact value.
    pub fn private_wire_payload(&self) -> Result<zeroize::Zeroizing<Vec<u8>>> {
        private_proof_wire_payload(self.preimage, self.material)
    }
    /// Run the selected pinned native prover with host-supplied entropy and parameters.
    pub async fn prove_locally(
        self,
        rng: impl Rng + CryptoRng,
    ) -> std::result::Result<Vec<u8>, ServiceError> {
        let ir =
            crate::load_circuit(self.material.ir_source.as_slice()).map_err(|_| ServiceError)?;
        let (proof, statement, activity) = ir
            .prove(rng, self.parameters, self.prover.clone(), self.preimage)
            .await
            .map_err(|_| ServiceError)?;
        if statement != self.expected_statement || activity != self.expected_activity {
            return Err(ServiceError);
        }
        let response = encode(&ProofVersioned::V4(proof)).map_err(|_| ServiceError)?;
        if response.len() > self.max_response_bytes {
            return Err(ServiceError);
        }
        Ok(response)
    }
}
/// One-use local prover. The host supplies fresh entropy for every attempt.
pub struct LocalProver<R>(RefCell<Option<R>>);
impl<R: Rng + CryptoRng> LocalProver<R> {
    pub fn new(rng: R) -> Self {
        Self(RefCell::new(Some(rng)))
    }
}
impl<R: Rng + CryptoRng> ProofService for LocalProver<R> {
    async fn prove(&self, request: ProofRequest<'_>) -> std::result::Result<Vec<u8>, ServiceError> {
        let rng = self.0.borrow_mut().take().ok_or(ServiceError)?;
        request.prove_locally(rng).await
    }
}
/// Return a size-bounded V4 proof only if the supplied key verifies the statement.
fn verify_service_response(
    verifier: &VerifierKey,
    params: &TrustedParameters,
    statement: &[Fr],
    response: &[u8],
    max_response_bytes: usize,
) -> Result<Proof> {
    if max_response_bytes == 0
        || max_response_bytes > MAX_RESPONSE
        || response.is_empty()
        || response.len() > max_response_bytes
    {
        return Err(Error::Limit);
    }
    let ProofVersioned::V4(proof) = decode(response).map_err(|_| Error::InvalidResponse)? else {
        return Err(Error::InvalidResponse);
    };
    verifier
        .verify(&params.verifier, &proof, statement.iter().copied())
        .map_err(|_| Error::InvalidProof)?;
    Ok(proof)
}

struct SelectedProof<'a> {
    key: &'a KeyLocation,
    material: &'a Material,
    statement: &'a [Fr],
    activity: &'a [Option<usize>],
    parameters: &'a TrustedParameters,
}

async fn prove_intent<S: ProofService>(
    intent: &NativeIntent,
    calls: &[SelectedProof<'_>],
    chain_parameters: &LedgerParameters,
    service: &S,
    max_response_bytes: usize,
    stop: impl Future<Output = Abort>,
) -> Result<ProvedNativeIntent> {
    if max_response_bytes == 0 || max_response_bytes > MAX_RESPONSE {
        return Err(Error::Limit);
    }
    if calls.is_empty() {
        return Err(Error::InvalidIntent);
    }
    let outcome = Rc::new(RefCell::new(None));
    let provider = CheckedProvider {
        calls,
        service,
        max_response_bytes,
        outcome: outcome.clone(),
    };
    let work = intent
        .prove(0, provider, &chain_parameters.cost_model.runtime_cost_model)
        .fuse();
    let stop = stop.fuse();
    pin_mut!(work, stop);
    let result = select_biased! {
        reason = stop => return Err(match reason { Abort::Cancelled => Error::Cancelled, Abort::Deadline => Error::Deadline }),
        result = work => result,
    };
    result
        .map(|(_, intent)| intent)
        .map_err(|_| outcome.take().unwrap_or(Error::Attachment))
}

struct CheckedProvider<'a, S> {
    calls: &'a [SelectedProof<'a>],
    service: &'a S,
    max_response_bytes: usize,
    outcome: Rc<RefCell<Option<Error>>>,
}
impl<S> Clone for CheckedProvider<'_, S> {
    fn clone(&self) -> Self {
        Self {
            calls: self.calls,
            service: self.service,
            max_response_bytes: self.max_response_bytes,
            outcome: self.outcome.clone(),
        }
    }
}
impl<S> Resolver for CheckedProvider<'_, S> {
    async fn resolve_key(&self, key: KeyLocation) -> io::Result<Option<ProvingKeyMaterial>> {
        Ok(self
            .calls
            .iter()
            .find(|call| *call.key == key)
            .map(|call| call.material.native.clone()))
    }
}
impl<S: ProofService> ProvingProvider for CheckedProvider<'_, S> {
    async fn check(&self, preimage: &ProofPreimage) -> anyhow::Result<Vec<Option<usize>>> {
        let result = self.selected(preimage).and_then(|selected| {
            preimage
                .check(selected.material.circuit.as_ir())
                .ok()
                .filter(|activity| *activity == selected.activity)
                .ok_or(Error::InvalidIntent)
        });
        if let Err(error) = &result {
            *self.outcome.borrow_mut() = Some(error.clone());
        }
        result.map_err(Into::into)
    }
    async fn prove(self, preimage: &ProofPreimage, overwrite: Option<Fr>) -> anyhow::Result<Proof> {
        let result = self.checked_prove(preimage, overwrite).await;
        if let Err(error) = &result {
            *self.outcome.borrow_mut() = Some(error.clone());
        }
        result.map_err(Into::into)
    }
    fn split(&mut self) -> Self {
        self.clone()
    }
    fn resolver(&self) -> &impl Resolver {
        self
    }
}
impl<S: ProofService> CheckedProvider<'_, S> {
    fn selected(&self, preimage: &ProofPreimage) -> Result<&SelectedProof<'_>> {
        let commitment = preimage
            .communications_commitment
            .ok_or(Error::BindingMismatch)?
            .0;
        self.calls
            .iter()
            .find(|call| {
                *call.key == preimage.key_location && call.statement.get(1) == Some(&commitment)
            })
            .ok_or(Error::BindingMismatch)
    }

    async fn checked_prove(
        &self,
        preimage: &ProofPreimage,
        overwrite: Option<Fr>,
    ) -> Result<Proof> {
        let selected = self.selected(preimage)?;
        if overwrite != selected.statement.first().copied() {
            return Err(Error::BindingMismatch);
        }
        let mut preimage = preimage.clone();
        preimage.binding_input = overwrite.ok_or(Error::BindingMismatch)?;
        let response = self
            .service
            .prove(ProofRequest {
                preimage: &preimage,
                material: &selected.material.native,
                prover: &selected.material.prover,
                parameters: selected.parameters,
                max_response_bytes: self.max_response_bytes,
                expected_statement: selected.statement,
                expected_activity: selected.activity,
            })
            .await
            .map_err(|_| Error::Service)?;
        verify_service_response(
            &selected.material.verifier,
            selected.parameters,
            selected.statement,
            &response,
            self.max_response_bytes,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::refusal::refused;
    use futures::{executor::block_on, future::pending};
    use rand::rngs::StdRng;
    use rand::{SeedableRng, rngs::OsRng};

    fn bounded_scalars_call(parameters: &LedgerParameters) -> (NativeIntent, ContractState<Db>) {
        let mut plan_value: Json =
            serde_json::from_str(include_str!("../tests/fixtures/unsigned/plan.json")).unwrap();
        plan_value["target"] = Json::String(crate::profile::NAME.into());
        plan_value["targetProfile"] = crate::profile::target_json();
        let plan: Plan = serde_json::from_value(plan_value).unwrap();
        let circuit =
            crate::load_circuit(&include_bytes!("../tests/fixtures/unsigned/circuit.zkir")[..])
                .unwrap();
        let config: crate::Config = serde_json::from_value(serde_json::json!({
            "inputs": {"left":"255","right":"255","expected":"510"},
            "state":{}
        }))
        .unwrap();
        let ttl = 2_000_000_000;
        let target = crate::assembly::prepare_operation_map_deployment_target(
            &plan,
            "BoundedScalars",
            &config.state,
            &["apply".into()],
            vec![("apply".into(), ContractOperation::new(None, None))],
            ttl,
            &mut StdRng::seed_from_u64(41),
        )
        .unwrap();
        let ready = target.ready_state().unwrap();
        let (intent, _, _) = crate::assembly::prepare_call_for_ready_state(
            &plan,
            "BoundedScalars",
            "apply",
            &config,
            parameters,
            ContractOperation::new(None, None),
            &circuit,
            ttl,
            &target,
            &ready,
            &ready,
            None,
            None,
            &mut StdRng::seed_from_u64(42),
        )
        .unwrap();
        assert_eq!(intent.ttl.to_secs(), ttl);
        (intent, ready)
    }

    #[test]
    fn a_skipped_operation_gets_the_gas_that_the_ledger_charges_for_it() {
        use onchain_runtime::{ops::Op, result_mode::ResultModeVerify, state::StateValue};

        let chain: LedgerParameters = decode(include_bytes!(
            "../tests/fixtures/ledger-parameters/development.params"
        ))
        .unwrap();
        let mut cost_model = chain.cost_model.runtime_cost_model.clone();
        cost_model.noop_coeff_arg = CostDuration::from_picoseconds(7);
        let context = onchain_runtime::context::QueryContext::<Db>::new(
            onchain_runtime::state::ChargedState::new(StateValue::Null),
            Default::default(),
        );
        let gas = |program: &[Op<ResultModeVerify, Db>]| {
            let result = context.query(program, None, &cost_model).unwrap();
            result.gas_cost.compute_time.into_picoseconds()
        };
        for n in [1, 2, 40] {
            let charged = gas(&[Op::Noop { n }]) - gas(&[]);
            assert_eq!(noop_gas(&cost_model, n), Ok(charged), "{n}");
        }

        let mut old = onchain_runtime::transcript::Transcript::<Db> {
            gas: Default::default(),
            effects: Default::default(),
            program: vec![Op::Ckpt].into(),
            version: None,
        };
        old.gas.compute_time = CostDuration::from_picoseconds(1_000);
        let charged = gas(&[Op::Noop { n: 3 }]) - gas(&[]);
        let before = [Op::Noop { n: 3 }, Op::Ckpt];
        let after = [Op::Ckpt, Op::Noop { n: 3 }];
        for (activity, program) in [
            (vec![Some(3), None], &before),
            (vec![Some(1), Some(2), None], &before),
            (vec![None, Some(3)], &after),
        ] {
            let transcript =
                preview_transcript_activity(&old, &activity, &mut 0, &cost_model).unwrap();
            let found: Vec<_> = transcript.program.iter_deref().cloned().collect();
            assert_eq!(found, program, "{activity:?}");
            let grown = transcript.gas.compute_time.into_picoseconds() - 1_000;
            assert_eq!(grown, charged, "{activity:?}");
        }
    }

    #[test]
    fn skipped_fields_are_bounded_and_coalesced_within_each_partition() {
        use onchain_runtime::ops::Op;
        let model = &ledger::structure::INITIAL_PARAMETERS
            .cost_model
            .runtime_cost_model;
        let old = onchain_runtime::transcript::Transcript::<Db> {
            gas: Default::default(),
            effects: Default::default(),
            program: vec![Op::Ckpt].into(),
            version: None,
        };
        let activity = [Some(0), None, Some(2), Some(3), None, Some(4)];
        let mut cursor = 0;
        for n in [5, 4] {
            let next = preview_transcript_activity(&old, &activity, &mut cursor, model).unwrap();
            assert_eq!(
                next.program.iter_deref().cloned().collect::<Vec<_>>(),
                [Op::Ckpt, Op::Noop { n }]
            );
        }
        assert_eq!(cursor, activity.len());
        for activity in [
            [Some(u32::MAX as usize), Some(1), None],
            [None, Some(u32::MAX as usize), Some(1)],
        ] {
            assert_eq!(
                preview_transcript_activity(&old, &activity, &mut 0, model).unwrap_err(),
                Error::UnsupportedActivity
            );
        }
    }

    #[test]
    fn preview_rejects_an_extra_active_operation() {
        let parameters = &ledger::structure::INITIAL_PARAMETERS;
        let (intent, _) = bounded_scalars_call(parameters);
        let call = intent.calls().next().unwrap();
        let preview = |activity: &[Option<usize>]| {
            preview_call_activity(
                call,
                activity,
                intent.binding_commitment.into(),
                &parameters.cost_model.runtime_cost_model,
            )
        };
        preview(&[None; 8]).unwrap();
        assert_eq!(preview(&[None; 9]).err(), Some(Error::UnsupportedActivity));
    }

    #[test]
    fn deployment_arguments_reject_repeated_names() {
        let error = serde_json::from_str::<DeploymentArguments>(
            r#"{"state":{"seed":"1","s\u0065ed":"2"}}"#,
        )
        .err()
        .expect("duplicate argument accepted");
        assert!(error.to_string().contains("duplicate"));
    }

    #[test]
    fn live_fee_price_drift_keeps_the_native_call_statement() {
        use base_crypto::cost_model::FixedPoint;

        let prepared = ledger::structure::INITIAL_PARAMETERS.clone();
        let mut live = prepared.clone();
        live.fee_prices.overall_price = FixedPoint::from_u64_div(11, 1);
        let statement = |parameters: &LedgerParameters| {
            let (intent, _) = bounded_scalars_call(parameters);
            let call = intent.calls().next().unwrap();
            call.public_inputs(intent.binding_commitment.into())
                .unwrap()
        };
        assert_eq!(statement(&prepared), statement(&live));
    }

    #[test]
    #[expect(
        clippy::result_large_err,
        reason = "Match the exact upstream transcript rejection in the test"
    )]
    fn a_call_carries_the_gas_of_the_chain_and_not_of_the_ledger_constant() {
        let chain: LedgerParameters = decode(include_bytes!(
            "../tests/fixtures/ledger-parameters/development.params"
        ))
        .unwrap();
        let runs_on_the_chain = |parameters: &LedgerParameters| {
            let (intent, state) = bounded_scalars_call(parameters);
            let call = intent.calls().next().unwrap();
            let transcript = call.guaranteed_transcript.as_ref().unwrap();
            let program: Vec<_> = transcript.program.iter_deref().cloned().collect();
            onchain_runtime::context::QueryContext::new(state.data.clone(), call.address)
                .query(
                    &program,
                    Some(transcript.gas),
                    &chain.cost_model.runtime_cost_model,
                )
                .map(|result| result.gas_cost.compute_time <= transcript.gas.compute_time)
        };
        assert!(runs_on_the_chain(&chain).unwrap());
        assert!(matches!(
            runs_on_the_chain(&ledger::structure::INITIAL_PARAMETERS),
            Err(onchain_runtime::error::TranscriptRejected::Execution(
                onchain_runtime::vm_error::OnchainProgramError::OutOfGas
            ))
        ));
    }

    #[test]
    fn authority_rotation_abi_fixture() {
        let signer = base_crypto::schnorr::SigningKey::from_bytes(&[29; 32]).unwrap();
        let replacement = base_crypto::schnorr::SigningKey::from_bytes(&[30; 32]).unwrap();
        let address_hex = "181c38c2de305c3b00e899c2bd417448bb245dffe130f6b734f34687087f336d";
        let address = coin_structure::contract::ContractAddress(base_crypto::hash::HashOutput(
            hex::decode(address_hex).unwrap().try_into().unwrap(),
        ));
        let next_authority = ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
                replacement.verifying_key(),
            )],
            threshold: 1,
            counter: 2,
        };
        let update = signed_authority_rotation(
            address,
            1,
            next_authority.clone(),
            &signer,
            &mut rand::rngs::StdRng::seed_from_u64(1660),
        );
        assert_eq!(update.counter, 1);
        assert_eq!(update.updates.len(), 1);
        assert!(matches!(
            update.updates.iter_deref().next(),
            Some(ledger::structure::SingleUpdate::ReplaceAuthority(authority))
                if authority == &next_authority
        ));
        let signed = update.data_to_sign();
        let signed_by = update.signatures.iter_deref().next().unwrap();
        assert_eq!(signed_by.0, 0);
        let Signature::Schnorr(signature) = &signed_by.1 else {
            panic!("expected Schnorr signature");
        };
        assert!(signer.verifying_key().verify(&signed, signature));
        assert!(!replacement.verifying_key().verify(&signed, signature));
        let mut signature_bytes = Vec::new();
        signature.serialize(&mut signature_bytes).unwrap();
        let mut signer_key_bytes = Vec::new();
        signer
            .verifying_key()
            .serialize(&mut signer_key_bytes)
            .unwrap();
        let mut next_key_bytes = Vec::new();
        replacement
            .verifying_key()
            .serialize(&mut next_key_bytes)
            .unwrap();
        println!(
            "{}",
            serde_json::json!({
                "authorityRotationAbiFixture": {
                    "address": address_hex,
                    "counter": update.counter,
                    "nextCounter": next_authority.counter,
                    "threshold": next_authority.threshold,
                    "tag": "ReplaceAuthority",
                    "signerKeyHex": hex::encode(signer_key_bytes),
                    "nextKeyHex": hex::encode(next_key_bytes),
                    "dataToSignHex": hex::encode(signed),
                    "signatureHex": hex::encode(signature_bytes),
                }
            })
        );
    }

    #[test]
    #[ignore = "requires the externally pinned confidential-token bundle index"]
    fn staged_installation_and_authority_rotation_bind_current_state() {
        let index = std::fs::read(std::env::var("NOCTIUM_STAGED_BUNDLE_INDEX").unwrap()).unwrap();
        assert_eq!(
            crate::artifacts::digest(&index),
            std::env::var("NOCTIUM_STAGED_BUNDLE_INDEX_SHA256").unwrap()
        );
        let locations: Json = serde_json::from_slice(&index).unwrap();
        let locations = locations.as_array().unwrap();
        let names: Vec<_> = locations
            .iter()
            .map(|entry| entry["name"].as_str().unwrap().to_owned())
            .collect();
        let bundles = ContractBundleSet::new(
            locations
                .iter()
                .map(|entry| {
                    crate::artifacts::verify(
                        std::path::Path::new(entry["directory"].as_str().unwrap()),
                        Some(entry["manifestSha256"].as_str().unwrap()),
                    )
                    .unwrap()
                })
                .collect(),
        )
        .unwrap();
        let owner = base_crypto::schnorr::SigningKey::sample(OsRng);
        let foreign = base_crypto::schnorr::SigningKey::sample(OsRng);
        let target = WitnessContractTarget::from_staged_state_config(
            bundles,
            br#"{"state":{"name_":"Noctium Token","symbol_":"NOC","decimals_":"6"}}"#,
            &names[..8],
            owner.verifying_key(),
            2_000_000_000,
            &mut OsRng,
        )
        .unwrap();
        let initial = target.inner.deployment.ready_state().unwrap();
        assert_eq!(initial.maintenance_authority.counter, 0);
        let bytes = encode(&initial).unwrap();
        let current = target
            .deployment_binding("registerWithKey")
            .unwrap()
            .admit_committed_state(&bytes, &bytes, &"a".repeat(64), true)
            .unwrap();
        assert_eq!(initial.operations.size(), 8);
        assert_eq!(
            target
                .prepare_installation(
                    &current,
                    &names[8..],
                    &owner,
                    true,
                    2_000_000_000,
                    &mut OsRng,
                )
                .err(),
            Some(Error::KeysNotChecked)
        );
        target
            .check_keys(&crate::circuit_keys::local_parameters().unwrap())
            .unwrap();
        assert!(
            target
                .prepare_installation(
                    &current,
                    &names[8..],
                    &foreign,
                    true,
                    2_000_000_000,
                    &mut OsRng
                )
                .is_err()
        );
        assert!(
            target
                .prepare_installation(
                    &current,
                    &names[..1],
                    &owner,
                    false,
                    2_000_000_000,
                    &mut OsRng
                )
                .is_err()
        );
        assert!(
            target
                .prepare_installation(
                    &current,
                    &names[8..9],
                    &owner,
                    true,
                    2_000_000_000,
                    &mut OsRng
                )
                .is_err()
        );
        let (intent, binding) = target
            .prepare_installation(
                &current,
                &names[8..],
                &owner,
                true,
                2_000_000_000,
                &mut OsRng,
            )
            .unwrap();
        let expected: ContractState<Db> = decode(&binding.expected_state).unwrap();
        let mut ready = target.inner.ready_state.clone();
        ready.maintenance_authority.counter = 1;
        assert!(expected == ready);
        assert_eq!(expected.operations.size(), 16);
        assert!(expected.maintenance_authority.committee.is_empty());
        let Some(ContractAction::Maintain(update)) = intent.actions.iter_deref().next() else {
            panic!("expected native maintenance")
        };
        assert_eq!(update.counter, 0);
        let signature = update.signatures.iter_deref().next().unwrap();
        let Signature::Schnorr(signature) = &signature.1 else {
            panic!("expected Schnorr signature")
        };
        assert!(
            owner
                .verifying_key()
                .verify(&update.data_to_sign(), signature)
        );
        let proved = crate::native_client::proofless_maintenance(&intent).unwrap();
        assert_eq!(proved.actions.len(), 1);
        let admitted = binding
            .admit_committed_state(
                &binding.expected_state,
                &binding.expected_state,
                &"b".repeat(64),
                false,
            )
            .unwrap();
        assert!(admitted.state.operations == target.inner.ready_state.operations);
        assert!(admitted.state.maintenance_authority == ready.maintenance_authority);

        let next_owner = base_crypto::schnorr::SigningKey::sample(OsRng);
        let (install_intent, install_binding) = target
            .prepare_installation(
                &current,
                &names[8..],
                &owner,
                false,
                2_000_000_000,
                &mut OsRng,
            )
            .unwrap();
        let installed_state: ContractState<Db> = decode(&install_binding.expected_state).unwrap();
        assert_eq!(
            installed_state.operations,
            target.inner.ready_state.operations
        );
        assert_eq!(installed_state.maintenance_authority.counter, 1);
        assert_eq!(
            installed_state.maintenance_authority.committee,
            vec![ContractMaintenanceVerifyingKey::Schnorr(
                owner.verifying_key()
            )]
        );
        assert!(matches!(
            install_intent.actions.iter_deref().next(),
            Some(ContractAction::Maintain(_))
        ));
        let call_target = ContractOperationTarget {
            inner: target.inner.clone(),
            operation: names[0].clone(),
            manifest: String::new(),
            k: 1,
            proof_parameters_sha256: String::new(),
            ttl: 1,
        };
        let installed = install_binding
            .admit_committed_state(
                &install_binding.expected_state,
                &install_binding.expected_state,
                &"c".repeat(64),
                false,
            )
            .unwrap();
        assert!(
            !call_target.context_matches(&installed),
            "calls must stay blocked until the maintenance authority is locked"
        );

        assert!(
            target
                .prepare_authority_rotation(
                    &installed,
                    &foreign,
                    next_owner.verifying_key(),
                    2_000_000_000,
                    &mut OsRng,
                )
                .is_err()
        );
        let (rotation, binding) = target
            .prepare_authority_rotation(
                &installed,
                &owner,
                next_owner.verifying_key(),
                2_000_000_000,
                &mut OsRng,
            )
            .unwrap();
        let expected: ContractState<Db> = decode(&binding.expected_state).unwrap();
        assert_eq!(expected.operations, installed.state.operations);
        assert_eq!(expected.data, installed.state.data);
        assert_eq!(expected.balance, installed.state.balance);
        assert_eq!(expected.maintenance_authority.counter, 2);
        assert_eq!(
            expected.maintenance_authority.committee,
            vec![ContractMaintenanceVerifyingKey::Schnorr(
                next_owner.verifying_key()
            )]
        );
        let Some(ContractAction::Maintain(update)) = rotation.actions.iter_deref().next() else {
            panic!("expected signed authority rotation")
        };
        assert_eq!(update.counter, 1);
        assert_eq!(update.updates.len(), 1);
        let Some(ledger::structure::SingleUpdate::ReplaceAuthority(authority)) =
            update.updates.iter_deref().next()
        else {
            panic!("rotation must replace only the maintenance authority")
        };
        assert_eq!(authority, &expected.maintenance_authority);
        let signature = update.signatures.iter_deref().next().unwrap();
        let Signature::Schnorr(signature) = &signature.1 else {
            panic!("expected a Schnorr maintenance signature")
        };
        assert!(
            owner
                .verifying_key()
                .verify(&update.data_to_sign(), signature)
        );
        assert!(crate::native_client::proofless_maintenance(&rotation).is_ok());

        let rotated = binding
            .admit_committed_state(
                &binding.expected_state,
                &binding.expected_state,
                &"d".repeat(64),
                false,
            )
            .unwrap();
        assert!(target.maintenance_context_matches(&rotated));
        assert!(!call_target.context_matches(&rotated));
        assert!(
            target
                .prepare_authority_rotation(
                    &rotated,
                    &owner,
                    foreign.verifying_key(),
                    2_000_000_000,
                    &mut OsRng,
                )
                .is_err()
        );

        let unbound = CurrentStateContext {
            #[cfg(feature = "localnet")]
            inclusion: None,
            chain_identity: None,
            contract_set_identity: "different contract set".into(),
            deployment_identity: rotated.deployment_identity.clone(),
            state_schema_sha256: rotated.state_schema_sha256.clone(),
            address: rotated.address.clone(),
            identity: rotated.identity.clone(),
            state_bytes: rotated.state_bytes.clone(),
            state: rotated.state.clone(),
        };
        assert!(
            target
                .prepare_authority_rotation(
                    &unbound,
                    &next_owner,
                    foreign.verifying_key(),
                    2_000_000_000,
                    &mut OsRng,
                )
                .is_err()
        );

        let (next_rotation, _) = target
            .prepare_authority_rotation(
                &rotated,
                &next_owner,
                foreign.verifying_key(),
                2_000_000_000,
                &mut OsRng,
            )
            .unwrap();
        let Some(ContractAction::Maintain(update)) = next_rotation.actions.iter_deref().next()
        else {
            panic!("new authority must be able to rotate the next key")
        };
        assert_eq!(update.counter, 2);

        let mut altered = expected;
        altered.maintenance_authority.counter += 1;
        let altered_bytes = encode(&altered).unwrap();
        assert!(
            binding
                .admit_committed_state(&altered_bytes, &altered_bytes, &"e".repeat(64), false)
                .is_err()
        );

        let (lock, lock_binding) = target
            .prepare_installation(&rotated, &[], &next_owner, true, 2_000_000_000, &mut OsRng)
            .unwrap();
        assert!(matches!(
            lock.actions.iter_deref().next(),
            Some(ContractAction::Maintain(_))
        ));
        let locked_state: ContractState<Db> = decode(&lock_binding.expected_state).unwrap();
        assert_eq!(locked_state.operations, target.inner.ready_state.operations);
        assert_eq!(locked_state.operations.size(), 16);
        assert_eq!(locked_state.maintenance_authority.counter, 3);
        assert!(locked_state.maintenance_authority.committee.is_empty());
        assert_eq!(locked_state.maintenance_authority.threshold, 1);
        let locked = lock_binding
            .admit_committed_state(
                &lock_binding.expected_state,
                &lock_binding.expected_state,
                &"f".repeat(64),
                false,
            )
            .unwrap();
        assert!(call_target.context_matches(&locked));
    }

    fn issue67_supply_fixture(name: &str) -> String {
        std::env::var(format!("NOCTIUM_ISSUE67_SUPPLY_{name}"))
            .unwrap_or_else(|_| panic!("missing NOCTIUM_ISSUE67_SUPPLY_{name}"))
    }

    fn issue67_supply_total(state_bytes: &[u8]) -> String {
        use onchain_runtime::state::StateValue;
        use transient_crypto::fab::AlignedValueExt;

        let state: ContractState<Db> = decode(state_bytes).unwrap();
        let StateValue::Array(array) = state.data.get_ref() else {
            panic!("expected contract state array")
        };
        let StateValue::Cell(value) = array.get(0).unwrap() else {
            panic!("expected totalSupply cell")
        };
        let mut fields = Vec::new();
        value.value_only_field_repr(&mut fields);
        assert_eq!(fields.len(), 1);
        crate::field_decimal(fields[0])
    }

    fn issue67_supply_bundles() -> ContractBundleSet {
        macro_rules! committed {
            ($operation:literal, $extension:literal) => {
                include_bytes!(concat!(
                    "../tests/fixtures/openzeppelin-supply/321/OpenZeppelinPort.PublicSupply.",
                    $operation,
                    $extension
                ))
                .as_slice()
            };
        }
        // The committed plan also names its circuit file. The bundled plan does not.
        let without_file_name = |plan: &[u8]| {
            let mut plan: Json = serde_json::from_slice(plan).unwrap();
            plan["circuit"].as_object_mut().unwrap().remove("file");
            plan
        };
        let bundle = |tag: &str, plan: &[u8], circuit: &[u8]| {
            let bundle = crate::artifacts::verify(
                std::path::Path::new(&issue67_supply_fixture(&format!("{tag}_BUNDLE"))),
                Some(&issue67_supply_fixture(&format!("{tag}_MANIFEST_SHA256"))),
            )
            .unwrap();
            assert_eq!(
                without_file_name(bundle.file(Role::Plan).unwrap()),
                without_file_name(plan)
            );
            assert_eq!(bundle.file(Role::Circuit).unwrap(), circuit);
            bundle
        };
        ContractBundleSet::new(vec![
            bundle(
                "ADD",
                committed!("addSupply", ".impact.json"),
                committed!("addSupply", ".zkir"),
            ),
            bundle(
                "SUB",
                committed!("subSupply", ".impact.json"),
                committed!("subSupply", ".zkir"),
            ),
        ])
        .unwrap()
    }

    fn issue67_supply_parameters(name: &str, k: u8, digest: &str) -> TrustedParameters {
        let bytes = std::fs::read(issue67_supply_fixture(name)).unwrap();
        TrustedParameters::from_bytes(&bytes, k, digest).unwrap()
    }

    fn issue67_client_descriptor() -> Vec<u8> {
        serde_json::to_vec(&serde_json::json!({
            "abiVersion": 1,
            "policy": {
                "networkId": "noctium-test",
                "genesis": "8".repeat(64),
                "specVersion": 1,
                "transactionVersion": 4,
                "profile": crate::profile::NAME,
                "maxDust": "1"
            },
            "capabilities": {
                "chain": "chain",
                "funding": "wallet",
                "signing": "signer",
                "journal": "store"
            }
        }))
        .unwrap()
    }

    fn issue67_client_setup() -> Vec<u8> {
        serde_json::to_vec(&serde_json::json!({
            "hostContext": {
                "protocolVersion": 1,
                "namespace": "noctium-test",
                "baseRevision": "r0",
                "attemptId": "c".repeat(64),
                "capabilities": [{
                    "id": "commit",
                    "namespace": "noctium-test",
                    "keyPrefix": "cache/",
                    "operations": [crate::host::CAS]
                }],
                "operations": [],
                "providers": [],
                "commitCapability": "commit"
            },
            "stages": []
        }))
        .unwrap()
    }

    fn issue43_fixture(name: &str) -> String {
        std::env::var(format!("NOCTIUM_ISSUE43_{name}"))
            .unwrap_or_else(|_| panic!("missing NOCTIUM_ISSUE43_{name}"))
    }

    fn issue43_empty_activity_fixture(name: &str) -> String {
        std::env::var(format!("NOCTIUM_ISSUE43_EMPTY_{name}"))
            .unwrap_or_else(|_| panic!("missing NOCTIUM_ISSUE43_EMPTY_{name}"))
    }

    #[test]
    fn contract_state_binding_rejects_wrong_operation_and_successor() {
        let state = ContractState::<Db>::default();
        let expected = encode(&state).unwrap();
        let binding = ContractStateBinding {
            contract_set_identity: "11".repeat(32),
            deployment_identity: "22".repeat(32),
            state_schema_sha256: "33".repeat(32),
            address: "44".repeat(32),
            operation: "apply".into(),
            context_identity: "55".repeat(32),
            current_state_sha256: Some(hex::encode(Sha256::digest(&expected))),
            current_state: Some(expected.clone()),
            expected_state: expected.clone(),
            deployment: false,
        };
        assert!(binding.matches_target("44".repeat(32).as_str(), "apply"));
        assert!(!binding.matches_target("44".repeat(32).as_str(), "claim"));
        let token = binding
            .admit_committed_state(&expected, &expected, &"aa".repeat(32), false)
            .unwrap();
        assert_eq!(token.state_bytes, expected);
        let mut wrong_successor = expected.clone();
        wrong_successor.push(0);
        refused(
            binding.admit_committed_state(
                &wrong_successor,
                &wrong_successor,
                &"aa".repeat(32),
                false,
            ),
            "BindingMismatch",
        );
    }

    #[test]
    #[ignore = "requires authenticated PublicSupply operation bundles and trusted K9 and K10 SRS fixtures"]
    fn public_supply_scalar_handoff_binds_operation_and_current_state() {
        let bundles = issue67_supply_bundles();
        let state_config = br#"{"state":{}}"#;
        let ttl = 2_000_000_000;
        let contract =
            WitnessContractTarget::from_state_config(bundles, state_config, ttl, &mut OsRng)
                .unwrap();
        let params9 = issue67_supply_parameters(
            "PARAMETERS_K9",
            9,
            "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
        );
        let params10 = issue67_supply_parameters(
            "PARAMETERS_K10",
            10,
            "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42",
        );
        let add = contract.operation("addSupply", &params9, ttl).unwrap();
        let sub = contract.operation("subSupply", &params9, ttl).unwrap();
        assert_eq!(add.contract_address(), sub.contract_address());
        assert_eq!(add.k(), 9);
        assert_eq!(sub.k(), 9);

        // This test-only admission stands in for the later native client receipt/checkpoint
        // owner. It does not claim finalized-ledger evidence.
        let deployment_binding = contract.deployment_binding("addSupply").unwrap();
        let initial_bytes = deployment_binding.expected_state.clone();
        let mut current = Some(
            deployment_binding
                .admit_committed_state(&initial_bytes, &initial_bytes, &"a".repeat(64), true)
                .unwrap(),
        );
        assert_eq!(issue67_supply_total(&initial_bytes), "0");

        let amount5 = BTreeMap::from([("amount".to_owned(), serde_json::json!("5"))]);
        assert!(matches!(
            add.prepare_call(
                &mut current,
                &params10,
                amount5.clone(),
                &ledger::structure::INITIAL_PARAMETERS,
                &mut OsRng
            ),
            Err(Error::InvalidParameters)
        ));
        assert!(current.is_some(), "bad SRS must preserve the state token");
        let prepared_add = add
            .prepare_call(
                &mut current,
                &params9,
                amount5,
                &ledger::structure::INITIAL_PARAMETERS,
                &mut OsRng,
            )
            .unwrap();
        assert!(
            current.is_none(),
            "successful preparation consumes the token"
        );
        let add_binding = prepared_add.contract_binding.as_ref().unwrap();
        assert!(add_binding.matches_operation_target(&add));
        let state5_bytes = add_binding.expected_state.clone();
        assert_eq!(issue67_supply_total(&state5_bytes), "5");

        // One local proof exercises the public typed client handoff. A wrong selected operation
        // is rejected first and leaves the proved value available for the correct operation.
        let proved = block_on(prepared_add.prove(
            &LocalProver::new(OsRng),
            &params9,
            MAX_RESPONSE,
            pending(),
        ))
        .unwrap();
        let mut proved = Some(proved);
        let descriptor = issue67_client_descriptor();
        let setup = issue67_client_setup();
        assert!(matches!(
            contract.start_call_client(&sub, &mut proved, &descriptor, &setup),
            Err(crate::witness_execution::Error::Proof(
                Error::BindingMismatch
            ))
        ));
        assert!(
            proved.is_some(),
            "wrong operation must preserve the proved value"
        );
        let client = contract
            .start_call_client(&add, &mut proved, &descriptor, &setup)
            .unwrap();
        assert_eq!(client.status()["status"], "ready");
        assert!(
            proved.is_none(),
            "successful startup consumes the proved value"
        );

        let mut current5 = Some(
            add_binding
                .admit_committed_state(&state5_bytes, &state5_bytes, &"b".repeat(64), false)
                .unwrap(),
        );
        let amount2 = BTreeMap::from([("amount".to_owned(), serde_json::json!("2"))]);
        assert!(matches!(
            sub.prepare_call(
                &mut current5,
                &params10,
                amount2.clone(),
                &ledger::structure::INITIAL_PARAMETERS,
                &mut OsRng
            ),
            Err(Error::InvalidParameters)
        ));
        assert!(
            current5.is_some(),
            "bad per-operation SRS must preserve state"
        );

        // A fresh deployment over the same immutable bundle set has a different retained
        // address/deployment identity, so its test token cannot satisfy this selected CALL.
        let other = WitnessContractTarget::from_state_config(
            issue67_supply_bundles(),
            state_config,
            ttl,
            &mut OsRng,
        )
        .unwrap();
        let other_binding = other.deployment_binding("subSupply").unwrap();
        let other_initial = other_binding.expected_state.clone();
        let mut wrong_state = Some(
            other_binding
                .admit_committed_state(&other_initial, &other_initial, &"d".repeat(64), true)
                .unwrap(),
        );
        assert!(matches!(
            sub.prepare_call(
                &mut wrong_state,
                &params9,
                amount2.clone(),
                &ledger::structure::INITIAL_PARAMETERS,
                &mut OsRng
            ),
            Err(Error::BindingMismatch)
        ));
        assert!(
            wrong_state.is_some(),
            "foreign deployment token must remain owned"
        );

        let prepared_sub = sub
            .prepare_call(
                &mut current5,
                &params9,
                amount2,
                &ledger::structure::INITIAL_PARAMETERS,
                &mut OsRng,
            )
            .unwrap();
        assert!(current5.is_none());
        let sub_binding = prepared_sub.contract_binding.as_ref().unwrap();
        assert!(sub_binding.matches_operation_target(&sub));
        assert_eq!(sub_binding.address, add_binding.address);
        assert_eq!(
            sub_binding.deployment_identity,
            add_binding.deployment_identity
        );
        assert_eq!(issue67_supply_total(&sub_binding.expected_state), "3");
    }

    #[test]
    #[ignore = "requires authenticated conditional-write bundle, private config and trusted SRS"]
    fn inactive_guarded_write_matches_native_noop_preview_and_binds_skipped_fields() {
        let bundle_dir = issue43_fixture("BUNDLE");
        let manifest_digest = issue43_fixture("MANIFEST_SHA256");
        let bundle =
            crate::artifacts::verify(std::path::Path::new(&bundle_dir), Some(&manifest_digest))
                .unwrap();
        let config_bytes = std::fs::read(issue43_fixture("PRIVATE_CONFIG")).unwrap();
        let parameters_bytes = std::fs::read(issue43_fixture("PROOF_PARAMETERS")).unwrap();
        let parameters_digest = issue43_fixture("PROOF_PARAMETERS_SHA256");
        let ttl = 2_000_000_000;
        bundle
            .check_keys(&crate::circuit_keys::local_parameters().unwrap())
            .unwrap();
        let mut prepared = PreparedProof::from_config(
            &bundle,
            &config_bytes,
            &ledger::structure::INITIAL_PARAMETERS,
            ttl,
            &mut OsRng,
        )
        .unwrap();
        let parameters =
            TrustedParameters::from_bytes(&parameters_bytes, prepared.k(), &parameters_digest)
                .unwrap();
        assert_eq!(
            prepared.activity,
            [
                None,
                None,
                Some(5),
                Some(5),
                Some(1),
                Some(4),
                Some(5),
                Some(5),
                Some(1),
            ]
        );
        let ContractAction::Call(source_call) =
            prepared.intent.actions.iter_deref().next().unwrap()
        else {
            unreachable!()
        };
        let preview = preview_call_activity(
            source_call,
            &prepared.activity,
            prepared.intent.binding_commitment.into(),
            &prepared.chain_parameters.cost_model.runtime_cost_model,
        )
        .unwrap();
        assert_eq!(preview.statement, prepared.statement);

        let cost_model = &prepared.chain_parameters.cost_model.runtime_cost_model;
        let noop_charge = |count: u32| {
            u128::from(cost_model.noop_constant.into_picoseconds())
                + u128::from(cost_model.noop_coeff_arg.into_picoseconds()) * u128::from(count)
        };
        for (source, previewed) in [
            (
                source_call.guaranteed_transcript.as_deref(),
                preview.call.guaranteed_transcript.as_deref(),
            ),
            (
                source_call.fallible_transcript.as_deref(),
                preview.call.fallible_transcript.as_deref(),
            ),
        ] {
            match (source, previewed) {
                (Some(source), Some(previewed)) => {
                    let added_noop_gas: u128 = previewed
                        .program
                        .iter_deref()
                        .filter_map(|op| match op {
                            onchain_runtime::ops::Op::Noop { n } => Some(noop_charge(*n)),
                            _ => None,
                        })
                        .sum();
                    assert_eq!(
                        u128::from(previewed.gas.compute_time.into_picoseconds()),
                        u128::from(source.gas.compute_time.into_picoseconds()) + added_noop_gas,
                        "each present partition charges its own inserted Noops"
                    );
                }
                (None, None) => {}
                _ => panic!("preview changed transcript partition presence"),
            }
        }

        let mut bad_active_count = prepared.activity.clone();
        bad_active_count.push(None);
        assert_eq!(
            preview_call_activity(
                source_call,
                &bad_active_count,
                prepared.intent.binding_commitment.into(),
                cost_model,
            )
            .err(),
            Some(Error::UnsupportedActivity)
        );

        let proved = block_on(prepared.prove(
            &LocalProver::new(OsRng),
            &parameters,
            MAX_RESPONSE,
            pending(),
        ))
        .unwrap();
        let ContractAction::Call(actual) = proved.native().actions.iter_deref().next().unwrap()
        else {
            unreachable!()
        };
        assert_eq!(
            actual.guaranteed_transcript,
            preview.call.guaranteed_transcript
        );
        assert_eq!(actual.fallible_transcript, preview.call.fallible_transcript);
        assert_eq!(
            actual
                .public_inputs(proved.native().binding_commitment.into())
                .unwrap(),
            prepared.statement
        );
        let noop_fields = actual
            .guaranteed_transcript
            .iter()
            .chain(actual.fallible_transcript.iter())
            .flat_map(|transcript| transcript.program.iter_deref())
            .filter_map(|op| match op {
                onchain_runtime::ops::Op::Noop { n } => Some(*n),
                _ => None,
            })
            .try_fold(0u32, u32::checked_add)
            .unwrap();
        assert_eq!(noop_fields, 26);

        let ContractAction::Call(call) = proved.native().actions.iter_deref().next().unwrap()
        else {
            unreachable!()
        };
        let ProofVersioned::V4(proof) = &call.proof else {
            unreachable!()
        };
        let response = encode(&ProofVersioned::V4(proof.clone())).unwrap();
        assert_eq!(
            prepared.verify_response(&parameters, &response, MAX_RESPONSE),
            Ok(())
        );
        let skipped_field = prepared
            .statement
            .iter()
            .enumerate()
            .skip(2)
            .find_map(|(index, field)| (*field == Fr::from(0u64)).then_some(index))
            .expect("skipped Noop fields are public zero elements");
        prepared.statement[skipped_field] = Fr::from(1u64);
        assert_eq!(
            prepared.verify_response(&parameters, &response, MAX_RESPONSE),
            Err(Error::InvalidProof)
        );

        let bundle_dir = issue43_empty_activity_fixture("BUNDLE");
        let manifest_digest = issue43_empty_activity_fixture("MANIFEST_SHA256");
        let bundle =
            crate::artifacts::verify(std::path::Path::new(&bundle_dir), Some(&manifest_digest))
                .unwrap();
        let config_bytes = std::fs::read(issue43_empty_activity_fixture("PRIVATE_CONFIG")).unwrap();
        let parameters_bytes =
            std::fs::read(issue43_empty_activity_fixture("PROOF_PARAMETERS")).unwrap();
        let parameters_digest = issue43_empty_activity_fixture("PROOF_PARAMETERS_SHA256");
        bundle
            .check_keys(&crate::circuit_keys::local_parameters().unwrap())
            .unwrap();
        let empty_prepared = PreparedProof::from_config(
            &bundle,
            &config_bytes,
            &ledger::structure::INITIAL_PARAMETERS,
            ttl,
            &mut OsRng,
        )
        .unwrap();
        assert!(empty_prepared.activity.iter().all(Option::is_some));
        assert_eq!(empty_prepared.activity.iter().flatten().sum::<usize>(), 26);
        let ContractAction::Call(empty_source_call) =
            empty_prepared.intent.actions.iter_deref().next().unwrap()
        else {
            unreachable!()
        };
        let empty_source_transcript = empty_source_call
            .guaranteed_transcript
            .as_ref()
            .expect("all-inactive source retains an empty transcript container");
        assert_eq!(empty_source_transcript.program.len(), 0);
        assert!(empty_source_call.fallible_transcript.is_none());
        let empty_cost = &ledger::structure::INITIAL_PARAMETERS
            .cost_model
            .runtime_cost_model;
        let empty_preview = preview_call_activity(
            empty_source_call,
            &empty_prepared.activity,
            empty_prepared.intent.binding_commitment.into(),
            empty_cost,
        )
        .unwrap();
        assert_eq!(empty_preview.statement, empty_prepared.statement);
        assert!(empty_preview.call.fallible_transcript.is_none());
        let empty_preview_transcript = empty_preview
            .call
            .guaranteed_transcript
            .as_ref()
            .expect("preview keeps the empty guaranteed partition");
        assert_eq!(
            empty_preview_transcript
                .program
                .iter_deref()
                .filter_map(|op| match op {
                    onchain_runtime::ops::Op::Noop { n } => Some(*n),
                    _ => None,
                })
                .collect::<Vec<_>>(),
            [26]
        );
        assert_eq!(
            u128::from(empty_preview_transcript.gas.compute_time.into_picoseconds()),
            u128::from(empty_source_transcript.gas.compute_time.into_picoseconds())
                + u128::from(empty_cost.noop_constant.into_picoseconds())
                + 26 * u128::from(empty_cost.noop_coeff_arg.into_picoseconds()),
            "the empty partition charges its trailing Noop"
        );
        let empty_parameters = TrustedParameters::from_bytes(
            &parameters_bytes,
            empty_prepared.k(),
            &parameters_digest,
        )
        .unwrap();
        let empty_proved = block_on(empty_prepared.prove(
            &LocalProver::new(OsRng),
            &empty_parameters,
            MAX_RESPONSE,
            pending(),
        ))
        .unwrap();
        let ContractAction::Call(empty_actual) =
            empty_proved.native().actions.iter_deref().next().unwrap()
        else {
            unreachable!()
        };
        assert_eq!(
            empty_actual.guaranteed_transcript,
            empty_preview.call.guaranteed_transcript
        );
        assert_eq!(
            empty_actual.fallible_transcript,
            empty_preview.call.fallible_transcript
        );
        assert_eq!(
            empty_actual
                .public_inputs(empty_proved.native().binding_commitment.into())
                .unwrap(),
            empty_prepared.statement
        );
        let empty_noop_fields = empty_actual
            .guaranteed_transcript
            .iter()
            .chain(empty_actual.fallible_transcript.iter())
            .flat_map(|transcript| transcript.program.iter_deref())
            .filter_map(|op| match op {
                onchain_runtime::ops::Op::Noop { n } => Some(*n),
                _ => None,
            })
            .try_fold(0u32, u32::checked_add)
            .unwrap();
        assert_eq!(empty_noop_fields, 26);
        assert_eq!(
            empty_actual
                .guaranteed_transcript
                .as_ref()
                .unwrap()
                .program
                .iter_deref()
                .filter(|op| !matches!(op, onchain_runtime::ops::Op::Noop { .. }))
                .count(),
            0
        );
    }

    #[test]
    #[ignore = "requires the NativeCaller bundle, its private inputs, the K9 parameters and another verifier key"]
    fn real_crypto_rejects_each_statement_field_and_wrong_key() {
        let root = std::env::var("NOCTIUM_TEST_BUNDLE").unwrap();
        let digest = std::env::var("NOCTIUM_TEST_MANIFEST_SHA256").unwrap();
        let config = std::fs::read(std::env::var("NOCTIUM_TEST_PRIVATE_CONFIG").unwrap()).unwrap();
        let parameters =
            std::fs::read(std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS").unwrap()).unwrap();
        let parameter_digest = std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS_SHA256").unwrap();
        let bundle = crate::artifacts::verify(root.as_ref(), Some(&digest)).unwrap();
        bundle
            .check_keys(&crate::circuit_keys::local_parameters().unwrap())
            .unwrap();
        let mut prepared = PreparedProof::from_config(
            &bundle,
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            2_000_000_000,
            &mut OsRng,
        )
        .unwrap();
        let params =
            TrustedParameters::from_bytes(&parameters, prepared.k(), &parameter_digest).unwrap();
        let proved =
            block_on(prepared.prove(&LocalProver::new(OsRng), &params, MAX_RESPONSE, pending()))
                .unwrap();
        let ContractAction::Call(call) = proved.native().actions.iter_deref().next().unwrap()
        else {
            unreachable!()
        };
        let ProofVersioned::V4(proof) = &call.proof else {
            unreachable!()
        };
        let response = encode(&ProofVersioned::V4(proof.clone())).unwrap();
        prepared
            .verify_response(&params, &response, MAX_RESPONSE)
            .unwrap();
        // Binding, communication commitment and every public statement field receive independent tests.
        for index in 0..prepared.statement.len() {
            let old = prepared.statement[index];
            prepared.statement[index] = old + Fr::from(1u64);
            assert_eq!(
                prepared.verify_response(&params, &response, MAX_RESPONSE),
                Err(Error::InvalidProof),
                "statement index {index}"
            );
            prepared.statement[index] = old;
        }
        let other = std::fs::read(std::env::var("NOCTIUM_TEST_OTHER_VERIFIER").unwrap()).unwrap();
        let other: VerifierKey = decode(&other).unwrap();
        other.init().unwrap();
        prepared.material.verifier = other;
        assert_eq!(
            prepared.verify_response(&params, &response, MAX_RESPONSE),
            Err(Error::InvalidProof)
        );
    }
}
