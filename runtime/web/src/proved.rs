use std::{collections::BTreeMap, future::pending};

use js_sys::{Array, Uint8Array};
use noctium_runtime::{
    artifacts::VerifiedBundle,
    chain_parameters::{LedgerParameters, decode_chain_parameters},
    control_ffi as ffi, host, native_ffi, profile,
    proof::{self, LocalProver, TrustedParameters},
    witness_execution::{Error, WitnessExecution, WitnessProof, WitnessProvedCall},
};
use rand::{
    RngCore, SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde::Deserialize;
use serde_json::Value;
use wasm_bindgen::prelude::*;
use zeroize::Zeroizing;

use crate::{
    MAX_BYTES,
    client::{BrowserClient, MAX_DESCRIPTOR},
    input,
    retained::{BrowserContractState, verify_browser_bundle},
};

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Target {
    abi_version: u32,
    profile: String,
    trusted_manifest_sha256: String,
    proof_parameters_sha256: String,
    k: u8,
    ttl: u64,
}

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Begin {
    abi_version: u32,
    host_context: host::Context,
    inputs: BTreeMap<String, Value>,
}

pub(crate) fn fresh_rng() -> Result<StdRng, JsValue> {
    let mut seed = Zeroizing::new([0; 32]);
    OsRng
        .try_fill_bytes(seed.as_mut())
        .map_err(|_| JsValue::from(ffi::INTERNAL))?;
    Ok(StdRng::from_seed(*seed))
}

pub(crate) fn execution_failure(error: Error) -> JsValue {
    JsValue::from(match error {
        Error::State | Error::InvalidSource | Error::Proof(proof::Error::KeysNotChecked) => {
            ffi::INVALID_STATE
        }
        Error::ResourceLimit => ffi::LIMIT,
        Error::Proof(ref refusal) if refusal.is_limit() => ffi::LIMIT,
        Error::Proof(proof::Error::InvalidProof | proof::Error::InvalidResponse) => {
            ffi::INVALID_RESPONSE
        }
        _ => ffi::INVALID_ARGUMENT,
    })
}

fn encode(value: &Value) -> Result<Uint8Array, JsValue> {
    let bytes =
        Zeroizing::new(serde_json::to_vec(value).map_err(|_| JsValue::from(ffi::INTERNAL))?);
    if bytes.len() > MAX_BYTES {
        return Err(JsValue::from(ffi::LIMIT));
    }
    Ok(Uint8Array::from(bytes.as_slice()))
}

pub(crate) fn decode_begin(
    begin: &Uint8Array,
) -> Result<(BTreeMap<String, Value>, host::Context), JsValue> {
    let begin: Begin = serde_json::from_slice(&input(begin, MAX_BYTES)?)
        .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))?;
    if begin.abi_version != 1 {
        return Err(JsValue::from(ffi::INVALID_ARGUMENT));
    }
    Ok((begin.inputs, begin.host_context))
}

pub(crate) fn trusted_parameters(
    srs: &Uint8Array,
    k: u8,
    sha256: &str,
) -> Result<TrustedParameters, JsValue> {
    TrustedParameters::from_bytes(&input(srs, TrustedParameters::MAX_BYTES)?, k, sha256)
        .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))
}

/// The current ledger parameters, exactly as the page read them from the chain.
pub(crate) fn chain_parameters(bytes: &Uint8Array) -> Result<LedgerParameters, JsValue> {
    let refused = || JsValue::from(native_ffi::INVALID_CHAIN_PARAMETERS);
    if bytes.length() == 0 || bytes.length() as usize > MAX_BYTES {
        return Err(refused());
    }
    decode_chain_parameters(&input(bytes, MAX_BYTES)?).map_err(|_| refused())
}

fn transaction_completion(status: &Value) -> Option<Value> {
    let fields = status.as_object()?;
    if fields.len() != 3
        || status["abiVersion"].as_u64() != Some(1)
        || status["status"] != "completed"
        || !fields.contains_key("result")
    {
        return None;
    }
    Some(serde_json::json!({"abiVersion":1,"status":"completed"}))
}

enum ProofTarget {
    Fresh {
        bundle: Box<VerifiedBundle>,
        ttl: u64,
    },
    Contract,
}

#[derive(Clone, Copy, PartialEq)]
enum WitnessMode {
    Transaction,
    Evaluation,
}

struct Invocation {
    mode: Option<WitnessMode>,
    target: ProofTarget,
    execution: WitnessExecution,
    parameters: TrustedParameters,
}

/// Runs the exact witness in a pinned bundle with its matching proof parameters.
#[wasm_bindgen]
pub struct AuthenticatedWitness(Option<Invocation>);

#[wasm_bindgen]
impl AuthenticatedWitness {
    /// Supply payloads in the canonical manifest entry order, and the chain's current
    /// LedgerParameters in canonical tagged encoding.
    #[wasm_bindgen(constructor)]
    pub fn new(
        descriptor: &Uint8Array,
        manifest: &Uint8Array,
        payloads: &Array,
        chain_parameters: &Uint8Array,
        srs: &Uint8Array,
        state: &Uint8Array,
        begin: &Uint8Array,
    ) -> Result<AuthenticatedWitness, JsValue> {
        let invalid = |_| JsValue::from(ffi::INVALID_ARGUMENT);
        let target: Target =
            serde_json::from_slice(&input(descriptor, 65_536)?).map_err(invalid)?;
        if target.abi_version != 1 || target.profile != profile::NAME || target.ttl == 0 {
            return Err(JsValue::from(ffi::INVALID_ARGUMENT));
        }
        let chain_parameters = self::chain_parameters(chain_parameters)?;
        let bundle = verify_browser_bundle(manifest, payloads, &target.trusted_manifest_sha256)?;
        let parameters = trusted_parameters(srs, target.k, &target.proof_parameters_sha256)?;
        let state = input(state, native_ffi::MAX_CONTRACT_STATE_BYTES)?;
        let mut rng = fresh_rng()?;
        let (inputs, host_context) = decode_begin(begin)?;
        let execution = WitnessExecution::begin(
            &bundle,
            &state,
            inputs,
            host_context,
            &parameters,
            &chain_parameters,
            target.ttl,
            &mut rng,
        )
        .map_err(execution_failure)?;
        Ok(Self(Some(Invocation {
            mode: None,
            target: ProofTarget::Fresh {
                bundle: Box::new(bundle),
                ttl: target.ttl,
            },
            execution,
            parameters,
        })))
    }

    pub fn advance(&mut self) -> Result<Uint8Array, JsValue> {
        self.step(WitnessMode::Evaluation)
    }

    #[wasm_bindgen(js_name = advanceTransaction)]
    pub fn advance_transaction(&mut self) -> Result<Uint8Array, JsValue> {
        self.step(WitnessMode::Transaction)
    }

    #[wasm_bindgen(js_name = privateRequest)]
    pub fn private_request(&mut self) -> Result<Uint8Array, JsValue> {
        let result = self
            .active()?
            .execution
            .private_request()
            .map_err(execution_failure)?;
        encode(result.as_json())
    }

    pub fn resume(&mut self, response: &Uint8Array) -> Result<Uint8Array, JsValue> {
        let bytes = input(response, MAX_BYTES)?;
        let invalid = |_| JsValue::from(ffi::INVALID_RESPONSE);
        let reply = serde_json::from_slice(&bytes).map_err(invalid)?;
        encode(
            &self
                .active()?
                .execution
                .resume_typed(reply)
                .map_err(|_| JsValue::from(ffi::INVALID_RESPONSE))?,
        )
    }

    pub fn cancel(&mut self) -> Result<Uint8Array, JsValue> {
        encode(
            &self
                .active()?
                .execution
                .cancel()
                .map_err(execution_failure)?,
        )
    }

    /// Cancel an unprepared retained call and release its original state to the caller.
    #[wasm_bindgen(js_name = cancelToState)]
    pub fn cancel_to_state(&mut self) -> Result<BrowserContractState, JsValue> {
        let (_, state) = self
            .active()?
            .execution
            .cancel_contract_operation()
            .map_err(execution_failure)?;
        self.0 = None;
        Ok(BrowserContractState::new(state))
    }

    #[wasm_bindgen(js_name = prepareProof)]
    pub fn prepare_proof(&mut self) -> Result<BrowserProof, JsValue> {
        let invocation = self.active()?;
        if invocation.mode != Some(WitnessMode::Transaction) {
            return Err(JsValue::from(ffi::INVALID_STATE));
        }
        let mut rng = fresh_rng()?;
        let proof = match &invocation.target {
            ProofTarget::Fresh { bundle, ttl } => {
                invocation.execution.prepare_proof(bundle, *ttl, &mut rng)
            }
            ProofTarget::Contract => invocation.execution.prepare_contract_proof(&mut rng),
        }
        .map_err(execution_failure)?;
        let invocation = self
            .0
            .take()
            .ok_or_else(|| JsValue::from(ffi::INVALID_STATE))?;
        Ok(BrowserProof {
            proof,
            parameters: invocation.parameters,
        })
    }
}

impl AuthenticatedWitness {
    pub(crate) fn from_contract_operation(
        execution: WitnessExecution,
        parameters: TrustedParameters,
    ) -> Self {
        Self(Some(Invocation {
            mode: Some(WitnessMode::Transaction),
            target: ProofTarget::Contract,
            execution,
            parameters,
        }))
    }

    fn step(&mut self, mode: WitnessMode) -> Result<Uint8Array, JsValue> {
        let active = self.active()?;
        if *active.mode.get_or_insert(mode) != mode {
            return Err(JsValue::from(ffi::INVALID_STATE));
        }
        let result = active.execution.advance().map_err(execution_failure)?;
        let status = result.as_json();
        if mode == WitnessMode::Evaluation {
            return encode(status);
        }
        match status["status"].as_str() {
            Some("completed") => encode(
                &transaction_completion(status).ok_or_else(|| JsValue::from(ffi::INVALID_STATE))?,
            ),
            Some("need_host" | "failed") if status.get("result").is_none() => encode(status),
            _ => Err(JsValue::from(ffi::INVALID_STATE)),
        }
    }

    fn active(&mut self) -> Result<&mut Invocation, JsValue> {
        self.0
            .as_mut()
            .ok_or_else(|| JsValue::from(ffi::INVALID_STATE))
    }
}

#[wasm_bindgen]
pub struct BrowserProof {
    proof: WitnessProof,
    parameters: TrustedParameters,
}

#[wasm_bindgen]
impl BrowserProof {
    /// Produce and verify the native call proof in the same worker.
    #[wasm_bindgen(js_name = proveLocally)]
    pub async fn prove_locally(&mut self) -> Result<BrowserProvedCall, JsValue> {
        let prover = LocalProver::new(fresh_rng()?);
        self.proof
            .prove(&prover, &self.parameters, MAX_BYTES, pending())
            .await
            .map(BrowserProvedCall)
            .map_err(execution_failure)
    }
}

#[wasm_bindgen]
pub struct BrowserProvedCall(WitnessProvedCall);

#[wasm_bindgen]
impl BrowserProvedCall {
    /// Start the proved call with its original private source Runtime.
    #[wasm_bindgen(js_name = startCallClient)]
    pub fn start_call_client(&mut self, descriptor: &Uint8Array) -> Result<BrowserClient, JsValue> {
        let descriptor = input(descriptor, MAX_DESCRIPTOR)?;
        self.0
            .start_call_client(&descriptor)
            .map(BrowserClient)
            .map_err(execution_failure)
    }

    /// Start deployment for the same proved call with a separate host context.
    #[wasm_bindgen(js_name = startDeploymentClient)]
    pub fn start_deployment_client(
        &mut self,
        descriptor: &Uint8Array,
        setup: &Uint8Array,
    ) -> Result<BrowserClient, JsValue> {
        let descriptor = input(descriptor, MAX_DESCRIPTOR)?;
        let setup = input(setup, MAX_BYTES)?;
        self.0
            .start_deployment_client(&descriptor, &setup)
            .map(BrowserClient)
            .map_err(execution_failure)
    }

    /// Explicit private source result for a proved named call. The witness completion stays redacted.
    #[wasm_bindgen(js_name = privateCallResult)]
    pub fn private_call_result(&self) -> Result<Uint8Array, JsValue> {
        let bytes = self.0.private_call_result().map_err(execution_failure)?;
        if bytes.len() > MAX_BYTES {
            return Err(JsValue::from(ffi::LIMIT));
        }
        Ok(Uint8Array::from(bytes.as_slice()))
    }

    #[wasm_bindgen(js_name = intentSha256)]
    pub fn intent_sha256(&self) -> String {
        self.0.intent_sha256()
    }

    #[wasm_bindgen(js_name = deploymentIntentSha256)]
    pub fn deployment_intent_sha256(&self) -> Result<Option<String>, JsValue> {
        self.0.deployment_intent_sha256().map_err(execution_failure)
    }

    /// Public projection of an unsealed call. The source Runtime and opening stay in WASM.
    #[wasm_bindgen(js_name = publicIntent)]
    pub fn public_intent(&self) -> Result<Uint8Array, JsValue> {
        let bytes = self.0.public_serialized().map_err(execution_failure)?;
        if bytes.len() > MAX_BYTES {
            return Err(JsValue::from(ffi::LIMIT));
        }
        Ok(Uint8Array::from(bytes.as_slice()))
    }
}

#[cfg(test)]
mod tests {
    use super::transaction_completion;
    use serde_json::json;

    #[test]
    fn transaction_completion_keeps_the_scalar_witness_result_inside_wasm() {
        let completed = json!({"abiVersion":1,"status":"completed","result":"14"});
        let public = json!({"abiVersion":1,"status":"completed"});
        assert_eq!(transaction_completion(&completed), Some(public.clone()));
        assert_eq!(transaction_completion(&public), None);
        for (field, value) in [
            ("abiVersion", json!(2)),
            ("status", json!("failed")),
            ("extra", json!(true)),
        ] {
            let mut malformed = completed.clone();
            malformed[field] = value;
            assert_eq!(transaction_completion(&malformed), None);
        }
    }
}
