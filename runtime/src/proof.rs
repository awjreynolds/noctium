//! Native proof service boundary. Public artifacts stay retained, private values have no Debug.
//! This API proves frozen native call intents. It does not fund, sign, or submit transactions.
pub(crate) use crate::proof_error::Result;
use crate::{
    CheckedCircuit, Db, Plan,
    artifacts::{ContractBundleSet, Role, VerifiedBundle},
    assembly::NativeIntent,
    circuit_keys::{CircuitVerifier, KeyLayout, UnpackedSize},
    client::{ChainIdentity, NetworkPolicy, Snapshot},
    unshielded_caller::{SnapshotUnshieldedSpendScope, check_snapshot_spend},
    zkir::IrSource,
};
pub use crate::{
    proof_error::Error,
    proof_parameters::TrustedParameters,
    transaction_types::{ProvedNativeIntent, PublicProvedNativeIntent},
};
use base_crypto::cost_model::CostDuration;
use futures::{Future, FutureExt, pin_mut, select_biased};
use ledger::structure::{
    ContractAction, ContractCall, Intent, LedgerParameters, LedgerState, ProofKind, ProofMarker,
    ProofPreimageVersioned, ProofVersioned, Signature, UtxoSpend,
};
use midnight_proofs::utils::SerdeFormat;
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
    commitment::Pedersen,
    curve::Fr,
    proofs::{
        KeyLocation, ParamsProverProvider, Proof, ProofPreimage, ProverKey, ProvingKeyMaterial,
        ProvingProvider, Resolver, VerifierKey, Zkir,
    },
};

mod composition;
mod ir_maintenance;
mod layout_migration;
mod maintenance_proposal;
mod project_target;
mod staged_calls;
pub use composition::{
    CompositionDraft, CompositionMaterial, IndependentComposition, PreparedComposition,
};
#[cfg(all(test, feature = "localnet"))]
pub(crate) use ir_maintenance::{IrMaintenanceAction, build_ir_update};
pub use layout_migration::{AttemptOutcome, LayoutMigration, LayoutStage};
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
const MAX_NATIVE_STATE: usize = crate::primitives::MAX_CONTRACT_STATE_BYTES;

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
    pub(crate) inclusion: Option<crate::observed::ObservedInclusion>,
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
        .map_err(Error::private_input)?;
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
        .map_err(Error::private_input)?;
        let mut prepared = PreparedProof::freeze(material, call, chain_parameters)?;
        prepared.contract_binding = Some(ContractStateBinding::test_call(
            self.contract_address().into(),
            current.state_bytes.clone(),
            encode(&predicted)?,
        ));
        Ok(prepared)
    }
}

impl ContractOperationTarget {
    #[cfg(feature = "localnet")]
    pub fn finalized_data<'a>(
        &self,
        current: &'a CurrentStateContext,
        snapshot: &crate::observed::ObservedSnapshot,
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
        .map_err(Error::private_input)?;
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
        .map_err(Error::private_input)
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

fn parse_contract_address(address: &str) -> Result<coin_structure::contract::ContractAddress> {
    let bytes: [u8; 32] = hex::decode(address)
        .map_err(|_| Error::BindingMismatch)?
        .try_into()
        .map_err(|_| Error::BindingMismatch)?;
    Ok(coin_structure::contract::ContractAddress(
        base_crypto::hash::HashOutput(bytes),
    ))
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

struct SelectedProof<'a> {
    key: &'a KeyLocation,
    material: &'a Material,
    statement: &'a [Fr],
    activity: &'a [Option<usize>],
    parameters: &'a TrustedParameters,
}

#[cfg(test)]
mod tests;

mod encoding;
use encoding::{decode, encode};
mod maintenance;
mod restore;
#[cfg(test)]
use maintenance::signed_authority_rotation;
#[cfg(feature = "localnet")]
mod state_composition;
#[cfg(feature = "localnet")]
pub use state_composition::CurrentStateCompositionCall;
#[cfg(feature = "localnet")]
pub(crate) use state_composition::prepare_relay_destination_composition;
mod operation_call;
mod prepared;
pub use prepared::PreparedProof;
mod current_state;
mod gas_preview;
mod proving;
use gas_preview::preview_call_activity;
#[cfg(test)]
use gas_preview::{noop_gas, preview_transcript_activity};
mod key_material;
use key_material::{Material, key_error};
mod service;
pub use service::LocalProver;
#[cfg(test)]
use service::refuse_oversized_request;

#[cfg(all(test, feature = "localnet"))]
pub(crate) fn preview_checked_call(
    intent: &NativeIntent,
    circuit: &CheckedCircuit,
    parameters: &LedgerParameters,
) -> Result<ContractCall<ledger::structure::ProofPreimageMarker, Db>> {
    let call = intent.calls().next().ok_or(Error::InvalidIntent)?;
    let ProofPreimageVersioned::V2(preimage) = &call.proof else {
        return Err(Error::InvalidIntent);
    };
    let activity = preimage
        .check(circuit.as_ir())
        .map_err(|_| Error::InvalidIntent)?;
    Ok(preview_call_activity(
        call,
        &activity,
        intent.binding_commitment.into(),
        &parameters.cost_model.runtime_cost_model,
    )?
    .call)
}
