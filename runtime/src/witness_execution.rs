//! Owned Rust API for executing source witnesses and preparing their native client call.
//!
//! A `WitnessExecution` owns one authenticated source invocation and its frozen deployment
//! target. `prepare_proof` keeps that invocation available until every proof-side check passes,
//! then moves its private Runtime into `WitnessProof`. Outside this crate the Runtime never
//! leaves an opaque proof/client owner as a detached value.

#[cfg(feature = "localnet")]
mod project_call;
use crate::{
    artifacts::{Role, VerifiedBundle},
    client,
    control::{self, TypedResponse},
    funding::{SealedTransaction, UnsealedTransaction},
    host,
    native_client::{self, Command, Contract, Descriptor, Driver, RecoveryScope, ServiceReply},
    proof::{
        self, ContractOperationTarget, CurrentStateContext, PreparedProof, ProofService,
        ProvedIntent, ProvedNativeIntent, TrustedParameters, WitnessContractTarget,
    },
};
use futures::Future;
use ledger::structure::LedgerParameters;
use rand::{CryptoRng, Rng};
use serde_json::Value as Json;
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    ops::Deref,
    sync::atomic::{AtomicU64, Ordering},
};
use zeroize::Zeroizing;

static NEXT_RUST_TARGET_CONTEXT: AtomicU64 = AtomicU64::new(1);

fn next_context_id() -> Result<u64> {
    NEXT_RUST_TARGET_CONTEXT
        .try_update(Ordering::Relaxed, Ordering::Relaxed, |value| {
            value.checked_add(1).filter(|next| *next != 0)
        })
        .map_err(|_| Error::ResourceLimit)
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Error {
    State,
    ResourceLimit,
    InvalidArtifacts,
    InvalidSource,
    InvalidClientDescriptor,
    Proof(proof::Error),
    Client(client::Error),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::State => f.write_str("noctium_witness_execution_state"),
            Self::ResourceLimit => f.write_str("noctium_witness_execution_limit"),
            Self::InvalidArtifacts => f.write_str("noctium_witness_execution_artifacts"),
            Self::InvalidSource => f.write_str("noctium_witness_execution_source"),
            Self::InvalidClientDescriptor => {
                f.write_str("noctium_witness_execution_client_descriptor")
            }
            Self::Proof(error) => error.fmt(f),
            Self::Client(error) => error.fmt(f),
        }
    }
}
impl std::error::Error for Error {}
pub type Result<T> = std::result::Result<T, Error>;

/// Exact public witness control expected by a generated Rust entrypoint module.
pub struct GeneratedBinding {
    control: &'static [u8],
}

impl GeneratedBinding {
    pub const fn new(control: &'static [u8]) -> Self {
        Self { control }
    }

    pub fn check_bundle(&self, bundle: &VerifiedBundle) -> Result<()> {
        if bundle.authenticated_manifest_sha256().is_none()
            || bundle.file(Role::WitnessControl).ok() != Some(self.control)
        {
            return Err(Error::InvalidArtifacts);
        }
        // The bundle verifier already checked the binding embedded in this exact control file.
        Ok(())
    }

    pub fn check_operation(&self, target: &ContractOperationTarget) -> Result<()> {
        self.check_bundle(target.bundle().map_err(Error::Proof)?)
    }

    /// Build a correlated reply for a declared provider. The session still validates the reply.
    pub fn reply(
        request: &Json,
        attempt_id: &str,
        provider: (&str, &str, &str, &str),
        value: Json,
    ) -> Result<TypedResponse> {
        let (name, operation, capability, schema) = provider;
        let response = TypedResponse {
            protocol_version: 2,
            request_id: request["requestId"].as_str().unwrap_or_default().into(),
            attempt_id: attempt_id.into(),
            outcome: "value".into(),
            operation: operation.into(),
            capability: capability.into(),
            schema: schema.into(),
            value: Some(value),
            error: None,
        };
        if request["name"] != name
            || request["operation"] != operation
            || request["capability"] != capability
            || request["schema"] != schema
            || response.request_id.is_empty()
        {
            return Err(Error::InvalidSource);
        }
        Ok(response)
    }
}

/// JSON returned by source execution. Treat the contents as private, even when the status is
/// public, because completion includes the source result.
pub struct PrivateJson {
    value: Json,
    _reservations: Vec<control::AggregateReservation>,
}
impl PrivateJson {
    fn from_accounted(value: control::AccountedJson) -> Self {
        let (value, reservations) = value.into_parts();
        Self {
            value,
            _reservations: reservations,
        }
    }
    pub fn as_json(&self) -> &Json {
        &self.value
    }
}
impl Deref for PrivateJson {
    type Target = Json;
    fn deref(&self) -> &Self::Target {
        &self.value
    }
}
impl Drop for PrivateJson {
    fn drop(&mut self) {
        crate::host::private_json::wipe_json(&mut self.value);
    }
}

struct SecretInputs(BTreeMap<String, Json>);
impl Drop for SecretInputs {
    fn drop(&mut self) {
        for value in self.0.values_mut() {
            crate::host::private_json::wipe_json(value);
        }
    }
}

// The native cursor owns the only ledger execution prefix. Source callbacks never supply state reads.
struct LedgerPreparation {
    cursor: crate::PreparationCursor,
    supplied: BTreeSet<String>,
    operation_end: usize,
}
impl LedgerPreparation {
    fn new(cursor: crate::PreparationCursor, inputs: &BTreeMap<String, Json>) -> Self {
        Self {
            cursor,
            supplied: inputs.keys().cloned().collect(),
            operation_end: 0,
        }
    }
    fn resume(&mut self, session: &mut control::Session) -> anyhow::Result<()> {
        let call = session
            .pending_ledger_call()?
            .ok_or_else(|| anyhow::anyhow!("missing internal ledger callback"))?;
        let mut inputs = session.partial_native_inputs()?;
        let mut additions = SecretInputs(std::mem::take(&mut inputs.values));
        additions.0.retain(|name, _| !self.supplied.contains(name));
        if !additions.0.is_empty() {
            self.cursor.supply_inputs(&additions.0)?;
        }
        self.supplied.extend(additions.0.keys().cloned());
        anyhow::ensure!(
            call.operation_end > self.operation_end,
            "ledger callback operation order mismatch"
        );
        let mut observed = None;
        while self.operation_end < call.operation_end {
            match self.cursor.step()? {
                crate::PreparationStep::Operation { index, read } => {
                    anyhow::ensure!(
                        index == self.operation_end,
                        "native preparation operation order mismatch"
                    );
                    self.operation_end = index + 1;
                    if self.operation_end == call.operation_end {
                        observed = read;
                    }
                }
                crate::PreparationStep::PendingInputs(_) => {
                    anyhow::bail!("ledger callback depends on an unavailable witness")
                }
                crate::PreparationStep::Complete => {
                    anyhow::bail!("ledger callback exceeds native preparation")
                }
            }
        }
        let value = match &call.read {
            Some(name) => {
                let read =
                    observed.ok_or_else(|| anyhow::anyhow!("ledger callback read is absent"))?;
                anyhow::ensure!(
                    read.active && read.name == *name,
                    "ledger callback read mismatch"
                );
                read.values
                    .get(name)
                    .ok_or_else(|| anyhow::anyhow!("ledger callback value is absent"))?
                    .public_json()
            }
            None => serde_json::json!({"kind":"unit"}),
        };
        session.resume_ledger(value)?;
        Ok(())
    }
}

/// A running host-neutral source witness invocation bound to one authenticated bundle target.
pub struct WitnessExecution {
    target: Option<proof::WitnessTarget>,
    contract_target: Option<ContractOperationTarget>,
    current_state: Option<CurrentStateContext>,
    session: Option<control::Session>,
    ledger: Option<LedgerPreparation>,
    context_id: u64,
    ttl: u64,
    proof_parameters_sha256: String,
    chain_parameters: LedgerParameters,
    contract_address: String,
    entrypoint: String,
}

impl WitnessExecution {
    /// Authenticate the typed source artifacts, freeze the deployment address, and begin source
    /// execution. `source_inputs` contains the original public and private Lean arguments.
    /// `chain_parameters` are the current parameters of the chain that will run the call.
    #[expect(
        clippy::too_many_arguments,
        reason = "Mirror the host request fields at the witness entry point"
    )]
    pub fn begin(
        bundle: &VerifiedBundle,
        state_config: &[u8],
        source_inputs: BTreeMap<String, Json>,
        host_context: host::Context,
        parameters: &TrustedParameters,
        chain_parameters: &LedgerParameters,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let mut source_inputs = SecretInputs(source_inputs);
        let target =
            proof::WitnessTarget::from_state_config(bundle, state_config, parameters, ttl, rng)
                .map_err(Error::Proof)?;
        Self::from_target(
            bundle,
            target,
            std::mem::take(&mut source_inputs.0),
            host_context,
            parameters,
            chain_parameters,
            ttl,
        )
    }

    /// Begin source execution with a target prepared earlier from the same authenticated bundle.
    /// This lets hosts choose the private-state namespace from the frozen contract address.
    pub fn from_target(
        bundle: &VerifiedBundle,
        target: proof::WitnessTarget,
        source_inputs: BTreeMap<String, Json>,
        host_context: host::Context,
        parameters: &TrustedParameters,
        chain_parameters: &LedgerParameters,
        ttl: u64,
    ) -> Result<Self> {
        let mut source_inputs = SecretInputs(source_inputs);
        let manifest = bundle.authenticated_manifest_sha256().unwrap_or_default();
        if !target.context_matches(manifest, crate::profile::NAME, ttl)
            || target.proof_parameters_sha256() != parameters.sha256()
        {
            return Err(Error::Proof(proof::Error::BindingMismatch));
        }
        let context_id = next_context_id()?;
        let authenticated = target
            .authenticated_control_target(context_id, bundle)
            .map_err(Error::Proof)?;
        let plan_bytes = bundle
            .file(Role::WitnessControl)
            .map_err(|_| Error::InvalidArtifacts)?;
        let mut session = control::Session::from_authenticated_native_target(
            plan_bytes,
            std::mem::take(&mut source_inputs.0),
            host_context,
            authenticated,
        )
        .map_err(|_| Error::InvalidSource)?;
        let ledger = if session.has_ledger_calls() {
            let inputs = session
                .partial_native_inputs()
                .map_err(|_| Error::InvalidSource)?;
            let cursor = target
                .preparation_cursor(bundle, &inputs.values, chain_parameters)
                .map_err(Error::Proof)?;
            Some(LedgerPreparation::new(cursor, &inputs.values))
        } else {
            None
        };
        Ok(Self {
            contract_address: target.contract_address().to_owned(),
            entrypoint: target.entrypoint().to_owned(),
            target: Some(target),
            contract_target: None,
            current_state: None,
            session: Some(session),
            ledger,
            context_id,
            ttl,
            proof_parameters_sha256: parameters.sha256().to_owned(),
            chain_parameters: chain_parameters.clone(),
        })
    }

    /// Begin a complete-contract operation after the native client admits its exact current
    /// state. The caller retains the token if any public or source-construction check fails.
    /// Public target, SRS, operation, address, and state checks run before callbacks.
    pub fn begin_contract_operation(
        target: &ContractOperationTarget,
        current_state: &mut Option<CurrentStateContext>,
        source_inputs: BTreeMap<String, Json>,
        host_context: host::Context,
        parameters: &TrustedParameters,
        chain_parameters: &LedgerParameters,
    ) -> Result<Self> {
        let mut source_inputs = SecretInputs(source_inputs);
        let current_state_ref = current_state.as_ref().ok_or(Error::State)?;
        if parameters.sha256() != target.parameters_sha256()
            || parameters.k() != target.k()
            || !target.context_matches(current_state_ref)
        {
            return Err(Error::Proof(proof::Error::BindingMismatch));
        }
        let context_id = next_context_id()?;
        let authenticated = target
            .authenticated_control_target(context_id)
            .map_err(Error::Proof)?;
        let bundle = target.bundle().map_err(Error::Proof)?;
        let plan_bytes = bundle
            .file(Role::WitnessControl)
            .map_err(|_| Error::InvalidArtifacts)?;
        let mut session = control::Session::from_authenticated_native_target(
            plan_bytes,
            std::mem::take(&mut source_inputs.0),
            host_context,
            authenticated,
        )
        .map_err(|_| Error::InvalidSource)?;
        let ledger = if session.has_ledger_calls() {
            let inputs = session
                .partial_native_inputs()
                .map_err(|_| Error::InvalidSource)?;
            let cursor = target
                .preparation_cursor(current_state_ref, &inputs.values, chain_parameters)
                .map_err(Error::Proof)?;
            Some(LedgerPreparation::new(cursor, &inputs.values))
        } else {
            None
        };
        let current_state = current_state.take().ok_or(Error::State)?;
        let ttl = target.ttl();
        let contract_address = target.contract_address().to_owned();
        let entrypoint = target.operation().to_owned();
        Ok(Self {
            target: None,
            contract_target: Some(target.clone()),
            current_state: Some(current_state),
            session: Some(session),
            ledger,
            context_id,
            ttl,
            proof_parameters_sha256: parameters.sha256().to_owned(),
            chain_parameters: chain_parameters.clone(),
            contract_address,
            entrypoint,
        })
    }

    pub fn contract_address(&self) -> &str {
        &self.contract_address
    }

    pub fn entrypoint(&self) -> &str {
        &self.entrypoint
    }

    /// Resume pending ledger calls until the session yields a private result or an error.
    pub fn advance(&mut self) -> Result<PrivateJson> {
        let session = self.session.as_mut().ok_or(Error::State)?;
        loop {
            let result = session
                .advance_accounted()
                .map(PrivateJson::from_accounted)
                .map_err(|_| Error::InvalidSource)?;
            if session
                .pending_ledger_call()
                .map_err(|_| Error::InvalidSource)?
                .is_none()
            {
                return Ok(result);
            }
            let resumed = self
                .ledger
                .as_mut()
                .ok_or(Error::InvalidSource)?
                .resume(session);
            if resumed.is_err() {
                let _ = session.cancel();
                self.ledger = None;
                return Err(Error::InvalidSource);
            }
        }
    }

    pub fn private_request(&mut self) -> Result<PrivateJson> {
        self.session
            .as_mut()
            .ok_or(Error::State)?
            .private_request_accounted()
            .map(PrivateJson::from_accounted)
            .map_err(|_| Error::InvalidSource)
    }

    pub fn resume_typed(&mut self, response: TypedResponse) -> Result<Json> {
        self.session
            .as_mut()
            .ok_or(Error::State)?
            .resume_typed(response)
            .map_err(|_| Error::InvalidSource)
    }

    pub fn cancel(&mut self) -> Result<Json> {
        if self.contract_target.is_some() {
            return Err(Error::State);
        }
        self.cancel_session()
    }

    /// Cancel an unprepared complete-contract invocation and return its exact validated state
    /// token for a corrected retry. The source Session clears staged writes before the token
    /// leaves this owner. Once preparation consumes the token, this method returns State.
    pub fn cancel_contract_operation(&mut self) -> Result<(Json, CurrentStateContext)> {
        if self.contract_target.is_none() || self.current_state.is_none() {
            return Err(Error::State);
        }
        let result = self.cancel_session()?;
        self.contract_target = None;
        let current_state = self.current_state.take().ok_or(Error::State)?;
        Ok((result, current_state))
    }

    fn cancel_session(&mut self) -> Result<Json> {
        let result = self
            .session
            .as_mut()
            .ok_or(Error::State)?
            .cancel()
            .map_err(|_| Error::InvalidSource)?;
        self.session = None;
        self.ledger = None;
        self.target = None;
        Ok(result)
    }

    /// Prepare from the completed invocation, then consume its Runtime only after all exact
    /// bundle, relation, target and input-map checks pass. A failed preparation leaves this
    /// completed invocation available for a corrected retry without provider re-execution.
    pub fn prepare_proof(
        &mut self,
        bundle: &VerifiedBundle,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessProof> {
        let target = self.target.as_ref().ok_or(Error::State)?;
        let session = self.session.as_mut().ok_or(Error::State)?;
        if ttl != self.ttl {
            return Err(Error::Proof(proof::Error::BindingMismatch));
        }
        if target.proof_parameters_sha256() != self.proof_parameters_sha256 {
            return Err(Error::Proof(proof::Error::BindingMismatch));
        }
        let authenticated = target
            .authenticated_control_target(self.context_id, bundle)
            .map_err(Error::Proof)?;
        let mut inputs = session
            .peek_completed_invocation(
                self.context_id,
                &authenticated.contract_address,
                &authenticated.entrypoint,
                &authenticated.control_plan,
                &authenticated.binding_bytes,
                &authenticated.relation,
            )
            .map_err(|_| Error::InvalidSource)?;
        let expected_inputs = inputs
            .try_clone_accounted()
            .map_err(|_| Error::ResourceLimit)?;
        let prepared = PreparedProof::from_witness_inputs(
            bundle,
            target,
            std::mem::take(&mut inputs.values),
            &self.chain_parameters,
            ttl,
            rng,
        )
        .map_err(Error::Proof)?;
        let deployment = prepared
            .deployment_intent()
            .map(native_client::proofless_deployment)
            .transpose()
            .map_err(|_| Error::InvalidArtifacts)?;
        let completed = session
            .take_completed_invocation(
                self.context_id,
                &authenticated.control_plan,
                &authenticated.binding_bytes,
                &authenticated.relation,
                &expected_inputs,
                &authenticated.contract_address,
                &authenticated.entrypoint,
            )
            .map_err(|_| Error::InvalidSource)?;
        let runtime = completed.runtime;
        self.session = None;
        self.ledger = None;
        self.target = None;
        Ok(WitnessProof {
            prepared: Some(prepared),
            deployment,
            runtime: Some(runtime),
            proof_parameters_sha256: self.proof_parameters_sha256.clone(),
            contract_address: self.contract_address.clone(),
            entrypoint: self.entrypoint.clone(),
        })
    }

    /// Freeze an authenticated contract-set CALL from this exact completed source invocation.
    pub fn prepare_contract_proof(
        &mut self,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessProof> {
        let chain_parameters = self.chain_parameters.clone();
        self.prepare_contract_proof_with(|target, state, inputs| {
            PreparedProof::from_contract_witness_inputs(
                target,
                state,
                inputs,
                &chain_parameters,
                rng,
            )
        })
    }

    #[cfg(any(test, feature = "localnet"))]
    pub(crate) fn prepare_contract_proof_with_snapshot(
        &mut self,
        snapshot: &client::Snapshot,
        policy: &client::NetworkPolicy,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessProof> {
        snapshot
            .validate(policy)
            .map_err(|_| Error::Proof(proof::Error::BindingMismatch))?;
        let target = self.contract_target.as_ref().ok_or(Error::State)?;
        let current_state = self.current_state.as_ref().ok_or(Error::State)?;
        proof::ensure_current_state_matches_verified_snapshot(target, current_state, snapshot)
            .map_err(Error::Proof)?;
        if !crate::chain_parameters::price_calls_alike(
            &self.chain_parameters,
            &snapshot.state.parameters,
        ) {
            return Err(Error::Proof(proof::Error::ChainParametersChanged));
        }
        self.prepare_contract_proof_with(|target, state, inputs| {
            PreparedProof::from_contract_witness_inputs_at_snapshot(
                target, state, inputs, snapshot, rng,
            )
        })
    }

    fn prepare_contract_proof_with(
        &mut self,
        prepare: impl FnOnce(
            &ContractOperationTarget,
            &CurrentStateContext,
            BTreeMap<String, Json>,
        ) -> proof::Result<PreparedProof>,
    ) -> Result<WitnessProof> {
        let target = self.contract_target.as_ref().ok_or(Error::State)?;
        let current_state = self.current_state.as_ref().ok_or(Error::State)?;
        let session = self.session.as_mut().ok_or(Error::State)?;
        if target.ttl() != self.ttl
            || target.parameters_sha256() != self.proof_parameters_sha256
            || !target.context_matches(current_state)
        {
            return Err(Error::Proof(proof::Error::BindingMismatch));
        }
        let authenticated = target
            .authenticated_control_target(self.context_id)
            .map_err(Error::Proof)?;
        let mut inputs = session
            .peek_completed_invocation(
                self.context_id,
                &authenticated.contract_address,
                &authenticated.entrypoint,
                &authenticated.control_plan,
                &authenticated.binding_bytes,
                &authenticated.relation,
            )
            .map_err(|_| Error::InvalidSource)?;
        let expected_inputs = inputs
            .try_clone_accounted()
            .map_err(|_| Error::ResourceLimit)?;
        let prepared = prepare(target, current_state, std::mem::take(&mut inputs.values))
            .map_err(Error::Proof)?;
        let completed = session
            .take_completed_invocation(
                self.context_id,
                &authenticated.control_plan,
                &authenticated.binding_bytes,
                &authenticated.relation,
                &expected_inputs,
                &authenticated.contract_address,
                &authenticated.entrypoint,
            )
            .map_err(|_| Error::InvalidSource)?;
        let runtime = completed.runtime;
        self.session = None;
        self.contract_target = None;
        self.current_state = None;
        self.ledger = None;
        Ok(WitnessProof {
            prepared: Some(prepared),
            deployment: None,
            runtime: Some(runtime),
            proof_parameters_sha256: self.proof_parameters_sha256.clone(),
            contract_address: self.contract_address.clone(),
            entrypoint: self.entrypoint.clone(),
        })
    }
}

/// A prepared native proof that still owns the exact source Runtime and target.
pub struct WitnessProof {
    prepared: Option<PreparedProof>,
    deployment: Option<ProvedNativeIntent>,
    runtime: Option<host::Runtime>,
    proof_parameters_sha256: String,
    contract_address: String,
    entrypoint: String,
}

impl WitnessProof {
    /// Prove against the frozen source call. Provider or verification errors retain the proof
    /// and Runtime inside this value, so the caller can retry the proof service safely. An
    /// explicit Abort or dropping a polled proof future discards the source Runtime and makes
    /// this value terminal. Dropping a future before its first poll leaves this value untouched.
    pub async fn prove<S: ProofService>(
        &mut self,
        service: &S,
        parameters: &TrustedParameters,
        max_response_bytes: usize,
        stop: impl Future<Output = proof::Abort>,
    ) -> Result<WitnessProvedCall> {
        if self.prepared.is_none() || self.runtime.is_none() {
            return Err(Error::State);
        }
        if parameters.sha256() != self.proof_parameters_sha256 {
            return Err(Error::Proof(proof::Error::InvalidParameters));
        }
        let mut attempt = ProofAttempt {
            owner: self,
            completed: false,
        };
        let result = {
            let prepared = attempt.owner.prepared.as_ref().ok_or(Error::State)?;
            prepared
                .prove(service, parameters, max_response_bytes, stop)
                .await
        };
        match result {
            Ok(proved) => {
                attempt.completed = true;
                let call_result = attempt
                    .owner
                    .prepared
                    .take()
                    .and_then(|mut p| p.take_call_result());
                Ok(WitnessProvedCall {
                    call_result,
                    proved,
                    deployment: attempt.owner.deployment.take(),
                    runtime: attempt.owner.runtime.take(),
                    contract_address: attempt.owner.contract_address.clone(),
                    entrypoint: attempt.owner.entrypoint.clone(),
                    deployment_client_started: false,
                })
            }
            Err(error @ (proof::Error::Cancelled | proof::Error::Deadline)) => {
                attempt.owner.discard();
                attempt.completed = true;
                Err(Error::Proof(error))
            }
            Err(error) => {
                attempt.completed = true;
                Err(Error::Proof(error))
            }
        }
    }

    fn discard(&mut self) {
        self.prepared = None;
        self.deployment = None;
        self.runtime = None;
    }
}

struct ProofAttempt<'a> {
    owner: &'a mut WitnessProof,
    completed: bool,
}
impl Drop for ProofAttempt<'_> {
    fn drop(&mut self) {
        if !self.completed {
            self.owner.discard();
        }
    }
}

/// A proved CALL that keeps the source Runtime private until the native call client consumes it.
pub struct WitnessProvedCall {
    call_result: Option<proof::PrivateCallResult>,
    proved: ProvedIntent,
    deployment: Option<ProvedNativeIntent>,
    runtime: Option<host::Runtime>,
    contract_address: String,
    entrypoint: String,
    deployment_client_started: bool,
}

impl WitnessProvedCall {
    /// Return the locally proved contract's declared outputs as private application JSON.
    /// Unit encodes as null. A source witness reply is never a substitute for a return.
    /// Available only for a retained contract before the call client takes ownership.
    /// This is not evidence of submission or settlement.
    pub fn private_call_result(&self) -> Result<Zeroizing<Vec<u8>>> {
        self.call_result
            .as_ref()
            .ok_or(Error::State)?
            .encode()
            .map_err(Error::Proof)
    }

    pub fn intent_sha256(&self) -> String {
        crate::artifacts::digest(self.proved.serialized())
    }

    pub fn deployment_intent_sha256(&self) -> Result<Option<String>> {
        self.deployment
            .as_ref()
            .map(native_client::intent_sha256)
            .transpose()
            .map_err(Error::Client)
    }

    /// Public proof projection. The unsealed binding randomness and source Runtime stay here.
    pub fn public_serialized(&self) -> Result<Vec<u8>> {
        self.proved.public_serialized().map_err(Error::Proof)
    }

    pub fn contract_address(&self) -> &str {
        &self.contract_address
    }

    pub fn entrypoint(&self) -> &str {
        &self.entrypoint
    }

    /// Start the separate deployment client. Its Setup context does not consume the source
    /// Runtime, which remains attached to this proved CALL for later execution.
    pub fn start_deployment_client(
        &mut self,
        descriptor_json: &[u8],
        setup_json: &[u8],
    ) -> Result<WitnessClient> {
        if self.deployment_client_started {
            return Err(Error::State);
        }
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        let intent = self.deployment.as_ref().ok_or(Error::State)?.clone();
        let driver = Driver::start(
            descriptor,
            setup_json,
            Contract::Deployment {
                intent,
                entrypoint: self.entrypoint.clone(),
            },
        )
        .map_err(Error::Client)?;
        self.deployment_client_started = true;
        Ok(WitnessClient { driver })
    }

    /// Transfer the source Runtime into the client for the proved CALL. Descriptor and target
    /// checks happen before Runtime consumption. A rejected start leaves this object retryable.
    pub fn start_call_client(&mut self, descriptor_json: &[u8]) -> Result<WitnessClient> {
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        let contract = Contract::call(&self.proved);
        let driver = if let Some(binding) = self.proved.contract_binding().cloned() {
            Driver::start_with_runtime_and_binding(descriptor, &mut self.runtime, contract, binding)
        } else {
            let proved_state = self
                .deployment
                .as_ref()
                .map(|deployment| native_client::proved_deployment_state(&contract, deployment))
                .transpose()
                .map_err(Error::Client)?;
            Driver::start_with_runtime(descriptor, &mut self.runtime, contract).and_then(
                |mut driver| {
                    if let Some(proved_state) = proved_state {
                        driver.require_deployed_state(proved_state)?;
                    }
                    Ok(driver)
                },
            )
        }
        .map_err(Error::Client)?;
        self.call_result = None;
        self.runtime = None;
        Ok(WitnessClient { driver })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WitnessClientCommand {
    Prepare,
    Submit,
    Observe,
    Commit,
    Cancel,
    Deadline,
    Reload,
}

/// A host reply for an existing native client request.
#[expect(
    clippy::large_enum_variant,
    reason = "Keep the public payload types unchanged for callers matching replies by value"
)]
pub enum WitnessClientReply {
    Snapshot(client::Snapshot),
    Funded(UnsealedTransaction),
    Signed(SealedTransaction),
    Submitted(client::Submission),
    Observed(client::Observation),
    /// An outcome from an untyped relay, and the host clock in whole seconds when it arrived. The
    /// client checks it against its own transaction. Evidence that does not match leaves the attempt
    /// uncertain.
    Outcome {
        evidence: client::OutcomeEvidence,
        host_time: u64,
    },
    Loaded(client::StoredRecord),
    /// The journal holds no record for the requested attempt.
    Absent,
    Persisted(client::StoreAcknowledgement),
    Cas(client::CasReceipt),
    Failure,
}

/// One pending native host request. Private payload bytes zeroize on drop.
pub struct WitnessClientRequest {
    pub id: u64,
    pub metadata: Json,
    private_payload: Option<Zeroizing<Vec<u8>>>,
    transaction: Option<client::BoundTransaction>,
}
impl WitnessClientRequest {
    pub fn private_payload(&self) -> Option<&[u8]> {
        self.private_payload.as_deref().map(Vec::as_slice)
    }

    /// Exact immutable transaction binding for submit and observe adapters.
    pub fn transaction(&self) -> Option<&client::BoundTransaction> {
        self.transaction.as_ref()
    }
}

/// Thin Rust facade over the existing native client driver. It adds no transaction state machine.
pub struct WitnessClient {
    driver: Driver,
}
impl WitnessClient {
    pub(crate) fn into_driver(self) -> Driver {
        self.driver
    }

    #[cfg(test)]
    pub(crate) fn from_driver(driver: Driver) -> Self {
        Self { driver }
    }

    #[cfg(test)]
    pub(crate) fn driver_for_test(&mut self) -> &mut Driver {
        &mut self.driver
    }

    /// Restore a client from the exact private context in its trusted journal domain. The journal
    /// record must hold `transaction_id`, which the caller saved outside the journal.
    pub fn recover(descriptor_json: &[u8], context: &[u8], transaction_id: &str) -> Result<Self> {
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        let driver =
            Driver::recover_checked(descriptor, context, transaction_id).map_err(Error::Client)?;
        Ok(Self { driver })
    }

    /// Check the client configuration before opening the recovery journal.
    pub fn validate_descriptor(descriptor_json: &[u8]) -> Result<()> {
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        Driver::validate_descriptor(&descriptor).map_err(Error::Client)
    }

    /// Check that an authenticated recovery record belongs to this exact client policy.
    pub fn validate_recovery_policy(
        descriptor_json: &[u8],
        policy: &client::NetworkPolicy,
    ) -> Result<()> {
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        Driver::validate_descriptor(&descriptor).map_err(Error::Client)?;
        if &descriptor.policy != policy {
            return Err(Error::Client(client::Error::Network));
        }
        Ok(())
    }

    pub fn recovery_context(&self) -> Result<&[u8]> {
        self.driver.recovery_context().ok_or(Error::State)
    }

    /// Return request metadata without materializing its private arguments.
    pub fn request_metadata(&self) -> Result<Option<Json>> {
        let Some(request) = self.driver.request() else {
            return Ok(None);
        };
        let mut metadata = request.metadata();
        if let native_client::RequestData::Persist {
            record,
            expected_revision,
        } = &request.data
        {
            metadata["expectedRevision"] =
                serde_json::json!(expected_revision.map(|revision| revision.to_string()));
            metadata["immutableDigest"] =
                Json::String(record.immutable_digest().map_err(Error::Client)?);
        }
        Ok(Some(metadata))
    }

    pub fn status(&self) -> Json {
        self.driver.status()
    }

    pub fn request(&self) -> Result<Option<WitnessClientRequest>> {
        let Some(request) = self.driver.request() else {
            return Ok(None);
        };
        let metadata = request.metadata();
        let private_payload = if metadata["hasPrivateArguments"] == true {
            Some(request.private_bytes().map_err(Error::Client)?)
        } else {
            None
        };
        let transaction = match &request.data {
            native_client::RequestData::Submit(transaction)
            | native_client::RequestData::Observe(transaction) => Some(transaction.clone()),
            _ => None,
        };
        Ok(Some(WitnessClientRequest {
            id: request.id,
            metadata,
            private_payload,
            transaction,
        }))
    }

    pub fn command(&mut self, command: WitnessClientCommand) -> Result<Json> {
        let command = match command {
            WitnessClientCommand::Prepare => Command::Prepare,
            WitnessClientCommand::Submit => Command::Submit,
            WitnessClientCommand::Observe => Command::Observe,
            WitnessClientCommand::Commit => Command::Commit,
            WitnessClientCommand::Cancel => Command::Cancel,
            WitnessClientCommand::Deadline => Command::Deadline,
            WitnessClientCommand::Reload => Command::Reload,
        };
        self.driver.command(command).map_err(Error::Client)?;
        self.driver.poll().map_err(Error::Client)?;
        Ok(self.driver.status())
    }

    pub fn poll(&mut self) -> Result<Json> {
        self.driver.poll().map_err(Error::Client)?;
        Ok(self.driver.status())
    }

    fn checked_outcome(
        &self,
        evidence: &client::OutcomeEvidence,
        host_time: u64,
    ) -> Result<ServiceReply> {
        let request = self.driver.request().ok_or(Error::State)?;
        let native_client::RequestData::Observe(transaction) = &request.data else {
            return Err(Error::Client(client::Error::Identity));
        };
        Ok(transaction
            .check_relayed_outcome(evidence, host_time)
            .map_or(ServiceReply::Failure, ServiceReply::Observed))
    }

    pub fn complete(&mut self, id: u64, reply: WitnessClientReply) -> Result<Json> {
        let reply = match reply {
            WitnessClientReply::Snapshot(value) => ServiceReply::Snapshot(value),
            WitnessClientReply::Funded(value) => ServiceReply::Funded(value),
            WitnessClientReply::Signed(value) => ServiceReply::Signed(value),
            WitnessClientReply::Submitted(value) => ServiceReply::Submitted(value),
            WitnessClientReply::Observed(value) => ServiceReply::Observed(value),
            WitnessClientReply::Outcome {
                evidence,
                host_time,
            } => self.checked_outcome(&evidence, host_time)?,
            WitnessClientReply::Loaded(value) => ServiceReply::Loaded(value),
            WitnessClientReply::Absent => ServiceReply::Absent,
            WitnessClientReply::Persisted(value) => ServiceReply::Persisted(value),
            WitnessClientReply::Cas(value) => ServiceReply::Cas(value),
            WitnessClientReply::Failure => ServiceReply::Failure,
        };
        self.driver.complete(id, reply).map_err(Error::Client)?;
        self.driver.poll().map_err(Error::Client)?;
        Ok(self.driver.status())
    }

    pub fn detachable(&self) -> bool {
        self.driver.detachable()
    }

    /// Return the retained signed transaction for a native host transport.
    pub fn transaction(&self) -> Result<Vec<u8>> {
        self.driver.transaction().map_err(Error::Client)
    }

    /// Return the exact contract state from the verified finalized receipt.
    pub fn receipt_state(&self) -> Result<Vec<u8>> {
        self.driver.receipt_state().map_err(Error::Client)
    }

    /// Return the next opaque state token after the target-bound client verifies finality
    /// and acknowledges the private journal commit.
    pub fn current_state_context(&mut self) -> Result<CurrentStateContext> {
        self.driver.current_state_context().map_err(Error::Client)
    }
}

#[cfg(test)]
mod tests;

// These ledger witness suites consume recorded 3.2.1 plans and relations.
#[cfg(test)]
mod ledger_tests;

#[cfg(test)]
mod typed_ledger_tests;

#[cfg(test)]
mod range_ledger_tests;

#[cfg(test)]
mod nested_witness_range_tests;

#[cfg(test)]
mod iteration_ledger_tests;

#[cfg(test)]
mod wallet_key_tests;

#[cfg(test)]
mod named_result_tests;

mod contract_client;
