use js_sys::{Array, Uint8Array};
use noctium_runtime::{
    artifacts::{self, ContractBundleSet, VerifiedBundle},
    control_ffi as ffi, profile,
    proof::{CurrentStateContext, WitnessContractTarget},
    witness_execution::{Error, WitnessExecution},
};
use serde::Deserialize;
use wasm_bindgen::{JsCast, prelude::*};

use crate::{
    MAX_BYTES,
    client::{BrowserClient, MAX_DESCRIPTOR},
    input,
    proved::{
        AuthenticatedWitness, decode_begin, execution_failure, fresh_rng, trusted_parameters,
    },
};

pub(crate) const MAX_BUNDLE_BYTES: u64 = 16 * 1024 * 1024;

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

fn artifact_error(error: artifacts::BundleError) -> JsValue {
    JsValue::from(if error.code == "limit_exceeded" {
        ffi::LIMIT
    } else {
        ffi::INVALID_ARGUMENT
    })
}

pub(crate) fn verify_browser_bundle(
    manifest: &Uint8Array,
    payloads: &Array,
    trusted_manifest_sha256: &str,
    budget: u64,
) -> Result<VerifiedBundle, JsValue> {
    if budget == 0 {
        return Err(JsValue::from(ffi::LIMIT));
    }
    artifacts::verify_memory_with_limit(
        &input(manifest, artifacts::MAX_JSON_BYTES as usize)?,
        trusted_manifest_sha256,
        budget,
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
        let begin: ContractTargetDescriptor =
            serde_json::from_slice(&input(descriptor, MAX_DESCRIPTOR)?)
                .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))?;
        if begin.abi_version != 1
            || begin.profile != profile::NAME
            || begin.ttl == 0
            || begin.operations.is_empty()
            || begin.operations.len() > artifacts::MAX_ENTRIES
            || begin.operations.len() != manifests.length() as usize
            || begin.operations.len() != operation_payloads.length() as usize
        {
            return Err(JsValue::from(ffi::INVALID_ARGUMENT));
        }

        let mut remaining = MAX_BUNDLE_BYTES;
        let mut bundles = Vec::with_capacity(begin.operations.len());
        let invalid = |_| JsValue::from(ffi::INVALID_ARGUMENT);
        for (index, operation) in begin.operations.iter().enumerate() {
            let manifest = manifests.get(index as u32).dyn_into().map_err(invalid)?;
            let payloads = operation_payloads
                .get(index as u32)
                .dyn_into()
                .map_err(invalid)?;
            let bundle = verify_browser_bundle(
                &manifest,
                &payloads,
                &operation.trusted_manifest_sha256,
                remaining,
            )?;
            // Bundle verification already checked the sum against the remaining budget.
            remaining -= bundle
                .manifest()
                .entries
                .iter()
                .map(|entry| entry.size)
                .sum::<u64>();
            bundles.push(bundle);
        }
        let bundles = ContractBundleSet::new(bundles).map_err(artifact_error)?;
        let state = input(state, MAX_BYTES)?;
        let target =
            WitnessContractTarget::from_state_config(bundles, &state, begin.ttl, &mut fresh_rng()?)
                .map_err(|error| execution_failure(Error::Proof(error)))?;
        Ok(Self {
            target,
            deployment_started: false,
        })
    }

    #[wasm_bindgen(js_name = contractAddress)]
    pub fn contract_address(&self) -> String {
        self.target.contract_address().to_owned()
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
    #[wasm_bindgen(js_name = beginWitness)]
    pub fn begin_witness(
        &self,
        state: &mut BrowserContractState,
        descriptor: &Uint8Array,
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
        )
        .map_err(execution_failure)?;
        Ok(AuthenticatedWitness::from_contract_operation(
            execution, parameters,
        ))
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
