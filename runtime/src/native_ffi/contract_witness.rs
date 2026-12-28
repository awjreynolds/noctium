use super::buffers::{
    NativePrivateInputs, chain_input, encoded, entropy, input, output, service_private_bytes,
    service_private_revoke,
};
use super::contract_state::{ContractStateRegistration, ContractStateReservation};
use super::contract_target::ContractTargetReservation;
use super::registry::{ResultRegistration, Work, registry, release};
use super::slots::{ContractWitness, ContractWitnessSlot};
use super::status::{
    INTERNAL, INVALID_ARGUMENT, INVALID_HANDLE, INVALID_RESPONSE, INVALID_STATE, LIMIT, MAX_BYTES,
    MAX_DESCRIPTOR, MAX_SESSIONS,
};
use crate::{
    abi_guard::guard,
    artifacts,
    proof::{LocalProver, TrustedParameters},
    witness_execution::WitnessExecution,
};
use futures::executor::block_on;
use rand::rngs::StdRng;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::sync::Arc;
use zeroize::Zeroizing;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
pub(super) struct ContractCallBegin {
    pub(super) abi_version: u32,
    pub(super) operation: String,
    pub(super) k: u8,
    pub(super) ttl: u64,
    pub(super) proof_parameters_sha256: String,
}

struct ContractWitnessRegistration {
    token: u64,
    committed: bool,
}

impl ContractWitnessRegistration {
    fn reserve(state: u64, target: u64) -> Result<Self, i32> {
        registry(|r| {
            let state_slot = r.contract_states.get(&state).ok_or(INVALID_HANDLE)?;
            if !state_slot.busy || state_slot.current.is_some() {
                return Err(INVALID_STATE);
            }
            // The witness replaces this reserved state context when begin commits.
            if r.live_contexts() > MAX_SESSIONS {
                return Err(LIMIT);
            }
            let target_slot = r.contract_targets.get(&target).ok_or(INVALID_HANDLE)?;
            if !target_slot.busy {
                return Err(INVALID_STATE);
            }
            let token = r.token()?;
            r.contract_witnesses.insert(
                token,
                ContractWitnessSlot {
                    witness: None,
                    busy: true,
                    target_token: target,
                },
            );
            Ok(Self {
                token,
                committed: false,
            })
        })
    }

    fn commit(
        mut self,
        state: &mut ContractStateReservation,
        witness: &mut Option<ContractWitness>,
    ) -> Result<u64, i32> {
        let result = registry(|r| {
            let state_slot = r.contract_states.get(&state.token).ok_or(INVALID_HANDLE)?;
            if !state_slot.busy || state_slot.current.is_some() {
                return Err(INVALID_STATE);
            }
            let slot = r.contract_witnesses.get_mut(&self.token).ok_or(INTERNAL)?;
            if !slot.busy
                || slot.witness.is_some()
                || slot.target_token != witness.as_ref().ok_or(INTERNAL)?.target_token
            {
                return Err(INTERNAL);
            }
            r.contract_states.remove(&state.token);
            slot.witness = witness.take();
            slot.busy = false;
            Ok(())
        });
        match result {
            Ok(()) => {
                state.replaced = true;
                self.committed = true;
                Ok(self.token)
            }
            Err(code) => Err(code),
        }
    }
}

impl Drop for ContractWitnessRegistration {
    fn drop(&mut self) {
        if !self.committed {
            let _ = release(|r| {
                r.contract_witnesses.remove(&self.token).ok_or(INTERNAL)?;
                Ok(())
            });
        }
    }
}

pub(super) struct ContractWitnessLease {
    token: u64,
    witness: Option<ContractWitness>,
    finished: bool,
}

impl ContractWitnessLease {
    pub(super) fn reserve(token: u64) -> Result<Self, i32> {
        registry(|r| {
            let slot = r.contract_witnesses.get_mut(&token).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            if slot.witness.is_none() {
                return Err(INVALID_STATE);
            }
            let witness = slot.witness.take();
            slot.busy = true;
            Ok(Self {
                token,
                witness,
                finished: false,
            })
        })
    }

    pub(super) fn witness(&mut self) -> Result<&mut ContractWitness, i32> {
        self.witness.as_mut().ok_or(INVALID_STATE)
    }

    pub(super) fn finish(mut self) -> Result<(), i32> {
        registry(|r| {
            let slot = r
                .contract_witnesses
                .get(&self.token)
                .ok_or(INVALID_HANDLE)?;
            if !slot.busy || slot.witness.is_some() {
                return Err(INVALID_STATE);
            }
            r.contract_witnesses.remove(&self.token).ok_or(INTERNAL)?;
            r.revoke_private(self.token);
            Ok(())
        })?;
        self.finished = true;
        drop(self.witness.take());
        Ok(())
    }
}

impl Drop for ContractWitnessLease {
    fn drop(&mut self) {
        if self.finished {
            return;
        }
        if let Some(witness) = self.witness.take() {
            let _ = release(|r| {
                let slot = r.contract_witnesses.get_mut(&self.token).ok_or(INTERNAL)?;
                slot.witness = Some(witness);
                slot.busy = false;
                Ok(())
            });
        }
    }
}

pub(super) fn contract_witness_error(error: crate::witness_execution::Error) -> i32 {
    match error {
        crate::witness_execution::Error::State => INVALID_STATE,
        crate::witness_execution::Error::ResourceLimit => LIMIT,
        _ => INVALID_RESPONSE,
    }
}

pub(super) fn contract_witness_status(value: &Json) -> Json {
    match value["status"].as_str().unwrap_or("ready") {
        "need_host" => {
            let request = &value["request"];
            json!({"abiVersion":1,"status":"need_host","request":{
                "requestId":request["requestId"],
                "attemptId":request["attemptId"],
                "operation":request["operation"],
                "capability":request["capability"],
                "schema":request["schema"]
            }})
        }
        "completed" => json!({"abiVersion":1,"status":"completed"}),
        "failed" => json!({"abiVersion":1,"status":"failed"}),
        "cancelled" => json!({"abiVersion":1,"status":"cancelled"}),
        _ => json!({"abiVersion":1,"status":"ready"}),
    }
}

fn contract_witness_private(
    owner: u64,
    value: crate::witness_execution::PrivateJson,
) -> Result<u64, i32> {
    let bytes = Zeroizing::new(serde_json::to_vec(value.as_json()).map_err(|_| INTERNAL)?);
    if bytes.len() > MAX_BYTES {
        return Err(LIMIT);
    }
    service_private_bytes(owner, bytes)
}

/// # Safety
/// All byte channels must remain readable and immutable until return. Source inputs are parsed
/// only after the selected authenticated operation and its SRS have been checked.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_begin(
    target: u64,
    state: u64,
    call_descriptor: *const u8,
    call_descriptor_len: usize,
    inputs: *const u8,
    inputs_len: usize,
    host_context: *const u8,
    host_context_len: usize,
    chain_parameters: *const u8,
    chain_parameters_len: usize,
    srs: *const u8,
    srs_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_witness: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_witness)? };
        let begin: ContractCallBegin = serde_json::from_slice(unsafe {
            input(call_descriptor, call_descriptor_len, MAX_DESCRIPTOR)?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1 || begin.operation.is_empty() || begin.ttl == 0 {
            return Err(INVALID_ARGUMENT);
        }
        let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
        let srs = unsafe { input(srs, srs_len, TrustedParameters::MAX_BYTES)? };
        let context: crate::host::Context =
            serde_json::from_slice(unsafe { input(host_context, host_context_len, MAX_BYTES)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        let _work = Work::reserve()?;
        let target_reservation = ContractTargetReservation::reserve(target)?;
        if !target_reservation.deployment_started {
            return Err(INVALID_STATE);
        }
        let parameters =
            TrustedParameters::from_bytes(srs, begin.k, &begin.proof_parameters_sha256)
                .map_err(|_| INVALID_ARGUMENT)?;
        let operation = target_reservation
            .target
            .operation(&begin.operation, &parameters, begin.ttl)
            .map_err(|_| INVALID_ARGUMENT)?;
        if !operation
            .bundle()
            .map_err(|_| INVALID_ARGUMENT)?
            .manifest()
            .entries
            .iter()
            .any(|entry| entry.role == artifacts::Role::WitnessControl)
        {
            return Err(INVALID_ARGUMENT);
        }
        let mut source_inputs = NativePrivateInputs(
            serde_json::from_slice(unsafe { input(inputs, inputs_len, MAX_BYTES)? })
                .map_err(|_| INVALID_ARGUMENT)?,
        );
        let mut current = ContractStateReservation::reserve(state)?;
        let registration = ContractWitnessRegistration::reserve(state, target)?;
        if coins_len != 32 {
            return Err(INVALID_ARGUMENT);
        }
        let _coins = unsafe { input(coins, coins_len, 32)? };
        let execution = WitnessExecution::begin_contract_operation(
            &operation,
            &mut current.current,
            std::mem::take(&mut source_inputs.0),
            context,
            &parameters,
            &chain_parameters,
        )
        .map_err(contract_witness_error)?;
        let mut witness = Some(ContractWitness {
            target_token: target,
            target: Arc::clone(&target_reservation.target),
            execution: Some(execution),
            proof: None,
            proved_call: None,
            parameters: Some(parameters),
        });
        let token = match registration.commit(&mut current, &mut witness) {
            Ok(token) => token,
            Err(code) => {
                if let Some(witness) = witness.as_mut()
                    && let Some(execution) = witness.execution.as_mut()
                    && let Ok((mut result, state)) = execution.cancel_contract_operation()
                {
                    crate::host::private_json::wipe_json(&mut result);
                    current.current = Some(state);
                }
                return Err(code);
            }
        };
        current.consume();
        unsafe { out_witness.write(token) };
        Ok(())
    })
}

/// # Safety
/// out_result must reference writable memory. The result contains only host scheduling status.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_advance(
    witness: u64,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        let status = {
            let owner = lease.witness()?;
            if let Some(execution) = owner.execution.as_mut() {
                let result = execution.advance().map_err(contract_witness_error)?;
                contract_witness_status(result.as_json())
            } else if let Some(proved) = &owner.proved_call {
                json!({"abiVersion":1,"status":"completed","intentSha256":proved.intent_sha256()})
            } else if owner.proof.is_some() {
                contract_witness_status(&json!({"status":"completed"}))
            } else {
                return Err(INVALID_STATE);
            }
        };
        let token = registry(|r| r.result(encoded(status)?))?;
        unsafe { out_result.write(token) };
        Ok(())
    })
}

/// # Safety
/// out_private must reference writable memory. Read it through the native private buffer API.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_private_request(
    witness: u64,
    out_private: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_private)? };
        let mut lease = ContractWitnessLease::reserve(witness)?;
        let request = lease
            .witness()?
            .execution
            .as_mut()
            .ok_or(INVALID_STATE)?
            .private_request()
            .map_err(contract_witness_error)?;
        let token = contract_witness_private(witness, request)?;
        unsafe { out_private.write(token) };
        Ok(())
    })
}

/// # Safety
/// The typed provider response must remain readable and immutable until return.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_resume(
    witness: u64,
    response: *const u8,
    response_len: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let response: crate::control::TypedResponse =
            serde_json::from_slice(unsafe { input(response, response_len, MAX_BYTES)? })
                .map_err(|_| INVALID_RESPONSE)?;
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        let ack = encoded(json!({"abiVersion":1,"status":"accepted"}))?;
        let result_registration = ResultRegistration::reserve()?;
        let execution = lease.witness()?.execution.as_mut().ok_or(INVALID_STATE)?;
        execution
            .resume_typed(response)
            .map_err(contract_witness_error)?;
        service_private_revoke(witness);
        let token = result_registration.commit(ack)?;
        unsafe { out_result.write(token) };
        Ok(())
    })
}

pub(super) fn prove_contract_witness(
    lease: &mut ContractWitnessLease,
    mut rng: StdRng,
) -> Result<(), i32> {
    if lease.witness()?.proved_call.is_none() {
        if lease.witness()?.proof.is_none() {
            let execution = lease.witness()?.execution.as_mut().ok_or(INVALID_STATE)?;
            let proof = execution
                .prepare_contract_proof(&mut rng)
                .map_err(contract_witness_error)?;
            let owner = lease.witness()?;
            owner.execution = None;
            owner.proof = Some(proof);
        }
        let owner = lease.witness()?;
        let proof = owner.proof.as_mut().ok_or(INVALID_STATE)?;
        let parameters = owner.parameters.as_ref().ok_or(INVALID_STATE)?;
        let proved_call = block_on(proof.prove(
            &LocalProver::new(rng),
            parameters,
            MAX_BYTES,
            futures::future::pending(),
        ))
        .map_err(contract_witness_error)?;
        let owner = lease.witness()?;
        owner.proof = None;
        owner.parameters = None;
        owner.proved_call = Some(proved_call);
    }
    Ok(())
}

/// # Safety
/// Fresh entropy bytes must remain readable until return. The returned private token is owned
/// by the witness and is revoked by client startup or witness free.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_prove_result(
    witness: u64,
    coins: *const u8,
    coins_len: usize,
    out_private: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_private)? };
        let rng = unsafe { entropy(coins, coins_len)? };
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        prove_contract_witness(&mut lease, rng)?;
        let bytes = lease
            .witness()?
            .proved_call
            .as_ref()
            .ok_or(INVALID_STATE)?
            .private_call_result()
            .map_err(contract_witness_error)?;
        let token = service_private_bytes(witness, bytes)?;
        unsafe { out_private.write(token) };
        Ok(())
    })
}

/// # Safety
/// out_state must reference writable memory. Cancellation returns the exact current state only
/// before proof preparation consumes it.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_contract_witness_cancel(
    witness: u64,
    out_state: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_state)? };
        let _work = Work::reserve()?;
        let mut lease = ContractWitnessLease::reserve(witness)?;
        let registration = ContractStateRegistration::reserve_replacing_witness(witness)?;
        let execution = lease.witness()?.execution.as_mut().ok_or(INVALID_STATE)?;
        let (mut result, state) = execution
            .cancel_contract_operation()
            .map_err(contract_witness_error)?;
        crate::host::private_json::wipe_json(&mut result);
        let state_token = registration.commit(state)?;
        lease.finish()?;
        unsafe { out_state.write(state_token) };
        Ok(())
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_contract_witness_free(witness: u64) -> i32 {
    guard(|| ContractWitnessLease::reserve(witness)?.finish())
}
