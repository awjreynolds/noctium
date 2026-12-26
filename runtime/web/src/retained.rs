use js_sys::{Array, Function, Promise, Uint8Array};
use noctium_runtime::{
    artifacts::{self, ContractBundleSet, VerifiedBundle},
    browser_transport::{MAX_REPLY_BYTES, decode_bootstrap_key, decode_reply},
    client::{
        CasReceipt, HostFailure, JournalStore, RecoveryRecord, StoreAcknowledgement, StoredRecord,
        SubmissionAttempt,
    },
    control_ffi as ffi, profile,
    proof::{CurrentStateContext, MaintenanceRequest, WitnessContractTarget},
    witness_execution::{Error, WitnessClient, WitnessClientReply, WitnessExecution},
};
use serde::Deserialize;
use wasm_bindgen::{JsCast, prelude::*};
use wasm_bindgen_futures::JsFuture;

use crate::{
    MAX_BYTES,
    client::{BrowserClient, MAX_DESCRIPTOR, MAX_RECOVERY_CONTEXT, host_time, json},
    input,
    proved::{
        self, AuthenticatedWitness, decode_begin, execution_failure, fresh_rng, trusted_parameters,
    },
};

const MAX_SIGNATURE: usize = 1024;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct OperationBundle {
    trusted_manifest_sha256: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct ContractTargetDescriptor {
    abi_version: u32,
    profile: String,
    ttl: u64,
    operations: Vec<OperationBundle>,
    staged_verifier: Option<StagedVerifier>,
}

/// The verifier a staged deployment starts with. Its bundle follows the operations in
/// the manifest and payload arrays.
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct StagedVerifier {
    prior: OperationBundle,
    bootstrap_key_hex: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct OperationDescriptor {
    abi_version: u32,
    operation: String,
    k: u8,
    ttl: u64,
    proof_parameters_sha256: String,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct DeploymentCheckpoint {
    attempt_id: String,
    transaction_id: String,
    contract_address: String,
}

impl DeploymentCheckpoint {
    fn validate(&self) -> Result<(), JsValue> {
        [
            &self.attempt_id,
            &self.transaction_id,
            &self.contract_address,
        ]
        .iter()
        .all(|value| {
            value.len() == 64
                && value
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        })
        .then_some(())
        .ok_or_else(|| JsValue::from(ffi::INVALID_ARGUMENT))
    }
}

/// The callback is supplied by the trusted host and reads its authoritative journal.
/// Its response uses the same bounded wire format as a BrowserClient load reply.
struct DeploymentJournal(Function);

impl JournalStore for DeploymentJournal {
    async fn load(&self, attempt_id: &str) -> Result<StoredRecord, HostFailure> {
        let pending = self
            .0
            .call1(&JsValue::UNDEFINED, &JsValue::from_str(attempt_id))
            .map_err(|_| HostFailure)?;
        let wire: Uint8Array = JsFuture::from(Promise::resolve(&pending))
            .await
            .map_err(|_| HostFailure)?
            .dyn_into()
            .map_err(|_| HostFailure)?;
        let bytes = input(&wire, MAX_REPLY_BYTES);
        // The callback transfers this fresh response buffer to Rust.
        wire.fill(0, 0, wire.length());
        let reply = decode_reply(&bytes.map_err(|_| HostFailure)?, host_time());
        match reply.map_err(|_| HostFailure)? {
            WitnessClientReply::Loaded(record) => Ok(record),
            _ => Err(HostFailure),
        }
    }

    async fn persist(
        &self,
        _record: &RecoveryRecord,
        _expected_revision: Option<u64>,
    ) -> Result<StoreAcknowledgement, HostFailure> {
        Err(HostFailure)
    }

    async fn compare_exchange(&self, _record: &RecoveryRecord) -> Result<CasReceipt, HostFailure> {
        Err(HostFailure)
    }
}

fn artifact_error(error: artifacts::BundleError) -> JsValue {
    JsValue::from(if error.is_limit() {
        ffi::LIMIT
    } else {
        ffi::INVALID_ARGUMENT
    })
}

pub(crate) fn verify_browser_bundle(
    manifest: &Uint8Array,
    payloads: &Array,
    trusted_manifest_sha256: &str,
) -> Result<VerifiedBundle, JsValue> {
    artifacts::verify_memory(
        &input(manifest, artifacts::MAX_JSON_BYTES as usize)?,
        trusted_manifest_sha256,
        payloads.length() as usize,
        |index, size| {
            let bytes = payloads.get(index as u32).dyn_into::<Uint8Array>().ok()?;
            (bytes.length() as usize == size).then(|| bytes.to_vec())
        },
    )
    .map_err(artifact_error)
}

/// Owns the authenticated operation map and the original deployment identity.
#[wasm_bindgen]
pub struct BrowserContractTarget {
    target: WitnessContractTarget,
    deployment_started: bool,
}

#[wasm_bindgen]
impl BrowserContractTarget {
    /// Each pinned manifest has a payload array in its canonical manifest order.
    #[wasm_bindgen(constructor)]
    pub fn new(
        descriptor: &Uint8Array,
        manifests: &Array,
        operation_payloads: &Array,
        state: &Uint8Array,
    ) -> Result<BrowserContractTarget, JsValue> {
        let begin = Self::target_descriptor(descriptor)?;
        // Staged deployments are created elsewhere. This constructor opens fresh ones only.
        if begin.staged_verifier.is_some() {
            return Err(JsValue::from(ffi::INVALID_ARGUMENT));
        }
        let target = Self::authenticated_target(&begin, manifests, operation_payloads, state)?;
        Ok(Self {
            target,
            deployment_started: false,
        })
    }

    /// Restore the original deployment through the host's trusted journal.
    /// The checkpoint contains public attempt, transaction and contract identifiers only.
    /// The load callback receives the attempt ID and returns a fresh `journal.load.v1`
    /// response buffer. Ownership of that buffer transfers to this method.
    /// For a staged deployment the descriptor names the prior verifier and the public
    /// bootstrap key, and the prior bundle follows the operations in both arrays.
    #[wasm_bindgen(js_name = restoreDeployment)]
    pub async fn restore_deployment(
        descriptor: Uint8Array,
        manifests: Array,
        operation_payloads: Array,
        state: Uint8Array,
        client_descriptor: Uint8Array,
        checkpoint: Uint8Array,
        load: Function,
    ) -> Result<BrowserContractTarget, JsValue> {
        let checkpoint: DeploymentCheckpoint =
            serde_json::from_slice(&input(&checkpoint, MAX_DESCRIPTOR)?)
                .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))?;
        checkpoint.validate()?;
        let client_descriptor = input(&client_descriptor, MAX_DESCRIPTOR)?;
        WitnessClient::validate_descriptor(&client_descriptor).map_err(execution_failure)?;
        let begin = Self::target_descriptor(&descriptor)?;
        let target = Self::authenticated_target(&begin, &manifests, &operation_payloads, &state)?;
        let attempt = SubmissionAttempt::recover(&DeploymentJournal(load), &checkpoint.attempt_id)
            .await
            .map_err(|_| JsValue::from(ffi::INVALID_RESPONSE))?;
        let transaction = attempt.transaction();
        WitnessClient::validate_recovery_policy(&client_descriptor, transaction.policy())
            .map_err(|_| JsValue::from(ffi::INVALID_RESPONSE))?;
        if transaction.transaction_id() != checkpoint.transaction_id
            || transaction.contract_address() != checkpoint.contract_address
        {
            return Err(JsValue::from(ffi::INVALID_RESPONSE));
        }
        let target = target
            .restore_deployment(&attempt, begin.ttl, &mut fresh_rng()?)
            .map_err(|_| JsValue::from(ffi::INVALID_RESPONSE))?;
        Ok(Self {
            target,
            deployment_started: true,
        })
    }

    /// Reload the exact saved CALL for this deployment through the trusted journal service.
    #[wasm_bindgen(js_name = recoverClient)]
    pub fn recover_client(
        &self,
        transaction_id: &str,
        descriptor: &Uint8Array,
        context: &Uint8Array,
    ) -> Result<BrowserClient, JsValue> {
        self.recover(descriptor, context, |target, descriptor, context| {
            target.recover_client_via_service(transaction_id, descriptor, context)
        })
    }

    /// Reload the exact saved maintenance transaction to observe and commit it.
    /// The recovered client cannot submit.
    #[wasm_bindgen(js_name = recoverMaintenance)]
    pub fn recover_maintenance(
        &self,
        transaction_id: &str,
        descriptor: &Uint8Array,
        context: &Uint8Array,
    ) -> Result<BrowserClient, JsValue> {
        self.recover(descriptor, context, |target, descriptor, context| {
            target.recover_maintenance_client_via_service(transaction_id, descriptor, context)
        })
    }

    /// Describe an unsigned maintenance update for the held contract state.
    /// The state stays with the caller.
    #[wasm_bindgen(js_name = proposeMaintenance)]
    pub fn propose_maintenance(
        &self,
        state: &BrowserContractState,
        request: &Uint8Array,
    ) -> Result<Uint8Array, JsValue> {
        let current = self.maintained(&state.0)?;
        let request = maintenance_request(request)?;
        let summary = self
            .target
            .propose_maintenance(current, &request)
            .and_then(|proposal| proposal.summary())
            .map_err(|error| execution_failure(Error::Proof(error)))?;
        json(&summary, MAX_BYTES)
    }

    /// Start a maintenance client from the owner's canonical tagged Schnorr signature.
    /// The update is derived again from the held state. A refused signature keeps the state.
    #[wasm_bindgen(js_name = startMaintenance)]
    pub fn start_maintenance(
        &self,
        state: &mut BrowserContractState,
        request: &Uint8Array,
        signature: &Uint8Array,
        descriptor: &Uint8Array,
        setup: &Uint8Array,
    ) -> Result<BrowserClient, JsValue> {
        self.maintained(&state.0)?;
        let request = maintenance_request(request)?;
        let signature = input(signature, MAX_SIGNATURE)?;
        let descriptor = input(descriptor, MAX_DESCRIPTOR)?;
        let setup = input(setup, MAX_BYTES)?;
        self.target
            .start_authorized_maintenance_client(
                &mut state.0,
                &request,
                &signature,
                &descriptor,
                &setup,
                &mut fresh_rng()?,
            )
            .map(BrowserClient)
            .map_err(execution_failure)
    }

    #[wasm_bindgen(js_name = contractAddress)]
    pub fn contract_address(&self) -> String {
        self.target.contract_address().to_owned()
    }

    /// Make every operation's keys again from its circuit and compare them with the bundles.
    /// A deployment and a verifier replacement are refused before this check.
    /// Parameters for the largest circuit serve the smaller ones.
    #[wasm_bindgen(js_name = checkKeys)]
    pub fn check_keys(&self, srs: &Uint8Array, k: u8, sha256: &str) -> Result<(), JsValue> {
        self.target
            .check_keys(&trusted_parameters(srs, k, sha256)?)
            .map_err(artifact_error)
    }

    #[wasm_bindgen(js_name = startDeployment)]
    pub fn start_deployment(
        &mut self,
        operation: &str,
        descriptor: &Uint8Array,
        setup: &Uint8Array,
    ) -> Result<BrowserClient, JsValue> {
        if self.deployment_started {
            return Err(JsValue::from(ffi::INVALID_STATE));
        }
        let descriptor = input(descriptor, MAX_DESCRIPTOR)?;
        let setup = input(setup, MAX_BYTES)?;
        let client = self
            .target
            .start_deployment_client(operation, &descriptor, &setup)
            .map_err(execution_failure)?;
        self.deployment_started = true;
        Ok(BrowserClient(client))
    }

    /// Move the verified current state into one witness only after startup succeeds.
    /// `chain_parameters` holds the chain's current LedgerParameters in tagged encoding.
    #[wasm_bindgen(js_name = beginWitness)]
    pub fn begin_witness(
        &self,
        state: &mut BrowserContractState,
        descriptor: &Uint8Array,
        chain_parameters: &Uint8Array,
        srs: &Uint8Array,
        begin: &Uint8Array,
    ) -> Result<AuthenticatedWitness, JsValue> {
        if !self.deployment_started || state.0.is_none() {
            return Err(JsValue::from(ffi::INVALID_STATE));
        }
        let descriptor: OperationDescriptor =
            serde_json::from_slice(&input(descriptor, MAX_DESCRIPTOR)?)
                .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))?;
        if descriptor.abi_version != 1 || descriptor.operation.is_empty() || descriptor.ttl == 0 {
            return Err(JsValue::from(ffi::INVALID_ARGUMENT));
        }
        let chain_parameters = proved::chain_parameters(chain_parameters)?;
        let parameters =
            trusted_parameters(srs, descriptor.k, &descriptor.proof_parameters_sha256)?;
        let operation = self
            .target
            .operation(&descriptor.operation, &parameters, descriptor.ttl)
            .map_err(|error| execution_failure(Error::Proof(error)))?;
        let (inputs, host_context) = decode_begin(begin)?;
        let execution = WitnessExecution::begin_contract_operation(
            &operation,
            &mut state.0,
            inputs,
            host_context,
            &parameters,
            &chain_parameters,
        )
        .map_err(execution_failure)?;
        Ok(AuthenticatedWitness::from_contract_operation(
            execution, parameters,
        ))
    }
}

fn maintenance_request(request: &Uint8Array) -> Result<MaintenanceRequest, JsValue> {
    MaintenanceRequest::parse(&input(request, MAX_DESCRIPTOR)?)
        .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))
}

impl BrowserContractTarget {
    fn recover(
        &self,
        descriptor: &Uint8Array,
        context: &Uint8Array,
        open: impl FnOnce(&WitnessContractTarget, &[u8], &[u8]) -> Result<WitnessClient, Error>,
    ) -> Result<BrowserClient, JsValue> {
        if !self.deployment_started {
            return Err(JsValue::from(ffi::INVALID_STATE));
        }
        let descriptor = input(descriptor, MAX_DESCRIPTOR)?;
        let context = input(context, MAX_RECOVERY_CONTEXT)?;
        let mut client = open(&self.target, &descriptor, &context).map_err(execution_failure)?;
        client
            .poll()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        Ok(BrowserClient(client))
    }

    fn maintained<'a>(
        &self,
        state: &'a Option<CurrentStateContext>,
    ) -> Result<&'a CurrentStateContext, JsValue> {
        state
            .as_ref()
            .filter(|_| self.deployment_started)
            .ok_or_else(|| JsValue::from(ffi::INVALID_STATE))
    }

    fn target_descriptor(descriptor: &Uint8Array) -> Result<ContractTargetDescriptor, JsValue> {
        let begin: ContractTargetDescriptor =
            serde_json::from_slice(&input(descriptor, MAX_DESCRIPTOR)?)
                .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))?;
        if begin.abi_version != 1
            || begin.profile != profile::NAME
            || begin.ttl == 0
            || begin.operations.is_empty()
            || begin.operations.len() > artifacts::MAX_ENTRIES
        {
            return Err(JsValue::from(ffi::INVALID_ARGUMENT));
        }
        Ok(begin)
    }

    fn authenticated_target(
        begin: &ContractTargetDescriptor,
        manifests: &Array,
        operation_payloads: &Array,
        state: &Uint8Array,
    ) -> Result<WitnessContractTarget, JsValue> {
        let staged = begin.staged_verifier.as_ref();
        let pins: Vec<_> = begin
            .operations
            .iter()
            .chain(staged.map(|staged| &staged.prior))
            .collect();
        if pins.len() != manifests.length() as usize
            || pins.len() != operation_payloads.length() as usize
        {
            return Err(JsValue::from(ffi::INVALID_ARGUMENT));
        }

        let mut bundles = Vec::with_capacity(pins.len());
        let invalid = |_| JsValue::from(ffi::INVALID_ARGUMENT);
        for (index, pin) in pins.iter().enumerate() {
            let manifest = manifests.get(index as u32).dyn_into().map_err(invalid)?;
            let payloads = operation_payloads
                .get(index as u32)
                .dyn_into()
                .map_err(invalid)?;
            bundles.push(verify_browser_bundle(
                &manifest,
                &payloads,
                &pin.trusted_manifest_sha256,
            )?);
        }
        let prior = bundles.split_off(begin.operations.len()).pop();
        let bundles = ContractBundleSet::new(bundles).map_err(artifact_error)?;
        let state = input(state, MAX_BYTES)?;
        let mut rng = fresh_rng()?;
        match (staged, prior) {
            (Some(staged), Some(prior)) => {
                let key = decode_bootstrap_key(&staged.bootstrap_key_hex)
                    .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))?;
                WitnessContractTarget::from_staged_verifier_replacement_config(
                    bundles, &prior, &state, key, begin.ttl, &mut rng,
                )
            }
            _ => WitnessContractTarget::from_state_config(bundles, &state, begin.ttl, &mut rng),
        }
        .map_err(|error| execution_failure(Error::Proof(error)))
    }
}

/// A verified state checkpoint. Only a committed client or cancellation can produce it.
#[wasm_bindgen]
pub struct BrowserContractState(Option<CurrentStateContext>);

impl BrowserContractState {
    pub(crate) fn new(state: CurrentStateContext) -> Self {
        Self(Some(state))
    }
}

#[wasm_bindgen]
impl BrowserClient {
    /// Obtain this client's checkpoint once, after verified finality and durable private commit.
    #[wasm_bindgen(js_name = takeState)]
    pub fn take_state(&mut self) -> Result<BrowserContractState, JsValue> {
        self.0
            .current_state_context()
            .map(BrowserContractState::new)
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))
    }
}
