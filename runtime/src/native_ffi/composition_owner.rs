use super::buffers::{RawInput, chain_input, decode_tagged, entropy, input, output};
use super::registry::{Work, registry, release};
use super::slots::{CompositionOwner, CompositionOwnerSlot};
use super::status::{
    INTERNAL, INVALID_ARGUMENT, INVALID_HANDLE, INVALID_RESPONSE, INVALID_STATE, LIMIT, MAX_BYTES,
    MAX_CONTRACT_STATE_BYTES, MAX_DESCRIPTOR, MAX_SESSIONS, bundle_status,
};
use crate::{
    abi_guard::guard,
    artifacts,
    assembly::{CheckedNativeCall, CompositionOffer},
    proof::{CompositionDraft, CompositionMaterial, TrustedParameters},
};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::LedgerState;
use onchain_runtime::{
    context::QueryContext,
    state::{ContractState, EntryPointBuf},
};
use rand::Rng;
use serde::Deserialize;
use serde_json::Value as Json;
use std::{
    collections::BTreeMap,
    path::PathBuf,
    sync::{Arc, Mutex},
};
use storage::arena::Sp;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct CompositionOwnerBegin {
    abi_version: u32,
    profile: String,
    bundle_directory: PathBuf,
    trusted_manifest_sha256: String,
    proof_parameters_sha256: String,
    k: u8,
    ttl: u64,
    network_id: String,
    contract_address: String,
}

struct CompositionOwnerReservation(u64);

impl CompositionOwnerReservation {
    fn reserve(token: u64) -> Result<(Self, Arc<Mutex<CompositionOwner>>), i32> {
        let owner = registry(|r| {
            let slot = r.composition_owner_mut(token).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            slot.busy = true;
            Ok(Arc::clone(&slot.owner))
        })?;
        Ok((Self(token), owner))
    }
}

impl Drop for CompositionOwnerReservation {
    fn drop(&mut self) {
        let _ = release(|r| {
            let slot = r.composition_owner_mut(self.0).ok_or(INTERNAL)?;
            slot.busy = false;
            Ok(())
        });
    }
}

struct OwnerMaterial {
    bundle: artifacts::VerifiedBundle,
    parameters: TrustedParameters,
    entry_point: EntryPointBuf,
    circuit: crate::CheckedCircuit,
    plan: crate::Plan,
}

struct PreparedOwner {
    owner: CompositionOwner,
    offer: Vec<u8>,
}

fn load_owner_material(
    begin: &CompositionOwnerBegin,
    proof_parameters: *const u8,
    proof_parameters_len: usize,
) -> Result<OwnerMaterial, i32> {
    let bundle = artifacts::verify(
        &begin.bundle_directory,
        Some(&begin.trusted_manifest_sha256),
    )
    .map_err(bundle_status)?;
    if bundle.manifest().profile != begin.profile {
        return Err(INVALID_ARGUMENT);
    }
    let parameters = TrustedParameters::from_bytes(
        unsafe {
            input(
                proof_parameters,
                proof_parameters_len,
                TrustedParameters::MAX_BYTES,
            )?
        },
        begin.k,
        &begin.proof_parameters_sha256,
    )
    .map_err(|_| INVALID_ARGUMENT)?;
    let plan: crate::Plan = serde_json::from_slice(
        bundle
            .file(artifacts::Role::Plan)
            .map_err(|_| INVALID_ARGUMENT)?,
    )
    .map_err(|_| INVALID_ARGUMENT)?;
    let circuit = crate::load_circuit(
        bundle
            .file(artifacts::Role::Circuit)
            .map_err(|_| INVALID_ARGUMENT)?,
    )
    .map_err(|_| INVALID_ARGUMENT)?;
    let k = bundle.key_size().map_err(bundle_status)?.k;
    if parameters.k() != begin.k
        || k != begin.k
        || !circuit.do_communications_commitment
        || plan.entrypoint.is_empty()
        || !crate::profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref())
    {
        return Err(INVALID_ARGUMENT);
    }
    let entry_point = EntryPointBuf(plan.entrypoint.as_bytes().to_vec());
    bundle.check_keys(&parameters).map_err(bundle_status)?;
    Ok(OwnerMaterial {
        bundle,
        parameters,
        entry_point,
        circuit,
        plan,
    })
}

fn build_composition_owner(
    begin: CompositionOwnerBegin,
    material: OwnerMaterial,
    inputs: RawInput,
    contract_state: RawInput,
    chain_parameters: ledger::structure::LedgerParameters,
    coins: RawInput,
) -> Result<PreparedOwner, i32> {
    let address_bytes: [u8; 32] = hex::decode(&begin.contract_address)
        .map_err(|_| INVALID_ARGUMENT)?
        .try_into()
        .map_err(|_| INVALID_ARGUMENT)?;
    let address = ContractAddress(HashOutput(address_bytes));
    let state: ContractState<crate::Db> = decode_tagged(unsafe {
        input(
            contract_state.pointer,
            contract_state.length,
            MAX_CONTRACT_STATE_BYTES,
        )?
    })?;
    if !material
        .bundle
        .installed_in(&state, &material.entry_point)
        .map_err(|_| INVALID_ARGUMENT)?
    {
        return Err(INVALID_ARGUMENT);
    }
    let mut snapshot = LedgerState::<crate::Db>::new(begin.network_id);
    snapshot.parameters = Sp::new(chain_parameters);
    snapshot.contract = snapshot.contract.insert(address, state.clone());
    let mut rng = unsafe { entropy(coins.pointer, coins.length)? };
    let mut source_inputs: BTreeMap<String, Json> =
        serde_json::from_slice(unsafe { input(inputs.pointer, inputs.length, MAX_BYTES)? })
            .map_err(|_| INVALID_ARGUMENT)?;
    let execution = crate::prepare(
        &material.plan,
        &source_inputs,
        &state.data,
        &snapshot.parameters,
        address,
    );
    for value in source_inputs.values_mut() {
        crate::host::private_json::wipe_json(value);
    }
    drop(source_inputs);
    let execution = execution.map_err(|_| INVALID_ARGUMENT)?;
    let communication_commitment_rand = rng.r#gen();
    let checked = CheckedNativeCall {
        execution: &execution,
        circuit: &material.circuit,
        initial_context: QueryContext::new(state.data.clone(), address),
        entry_point: material.entry_point.clone(),
        communication_commitment_rand,
    };
    let offer = CompositionOffer::public_bytes(
        &checked
            .composition_offer(&snapshot.parameters)
            .map_err(|_| INVALID_ARGUMENT)?,
    )
    .map_err(|_| INVALID_ARGUMENT)?;
    if offer.len() > MAX_BYTES {
        return Err(LIMIT);
    }
    Ok(PreparedOwner {
        owner: CompositionOwner {
            bundle: material.bundle,
            parameters: material.parameters,
            entry_point: material.entry_point,
            circuit: material.circuit,
            execution,
            snapshot,
            address,
            communication_commitment_rand,
            ttl: begin.ttl,
            proved: false,
        },
        offer,
    })
}

fn register_composition_owner(
    prepared: PreparedOwner,
    out_owner: *mut u64,
    out_offer: *mut u64,
) -> Result<(), i32> {
    registry(|registry| {
        if registry.live_contexts() >= MAX_SESSIONS {
            return Err(LIMIT);
        }
        let owner_token = registry.token()?;
        let offer_token = registry.result(prepared.offer)?;
        registry.insert_composition_owner(
            owner_token,
            CompositionOwnerSlot {
                owner: Arc::new(Mutex::new(prepared.owner)),
                busy: false,
            },
        );
        unsafe {
            out_owner.write(owner_token);
            out_offer.write(offer_token);
        }
        Ok(())
    })
}

/// # Safety
/// Every input pointer must reference immutable bytes until return. The state and
/// parameter snapshots come from the host's authenticated chain observation.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_composition_owner_begin(
    descriptor: *const u8,
    descriptor_len: usize,
    inputs: *const u8,
    inputs_len: usize,
    contract_state: *const u8,
    contract_state_len: usize,
    chain_parameters: *const u8,
    chain_parameters_len: usize,
    proof_parameters: *const u8,
    proof_parameters_len: usize,
    coins: *const u8,
    coins_len: usize,
    out_owner: *mut u64,
    out_offer: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [descriptor, inputs, contract_state, chain_parameters, proof_parameters, coins, out_owner, out_offer] => {
        unsafe {
            output(out_owner)?;
            output(out_offer)?;
        }
        let begin: CompositionOwnerBegin =
            serde_json::from_slice(unsafe { input(descriptor, descriptor_len, MAX_DESCRIPTOR)? })
                .map_err(|_| INVALID_ARGUMENT)?;
        if begin.abi_version != 1
            || begin.profile != crate::profile::NAME
            || begin.bundle_directory.as_os_str().len() > 4096
            || begin.ttl == 0
            || begin.network_id.is_empty()
            || begin.network_id.len() > 128
            || begin.contract_address.len() != 64
            || !begin
                .contract_address
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
            || !(1..=crate::circuit_keys::MAX_K).contains(&begin.k)
        {
            return Err(INVALID_ARGUMENT);
        }
        let chain_parameters = unsafe { chain_input(chain_parameters, chain_parameters_len)? };
        let _work = Work::reserve()?;
        registry(|registry| {
            if registry.live_contexts() >= MAX_SESSIONS {
                Err(LIMIT)
            } else {
                Ok(())
            }
        })?;
        let material = load_owner_material(&begin, proof_parameters, proof_parameters_len)?;
        let prepared = build_composition_owner(
            begin,
            material,
            RawInput {
                pointer: inputs,
                length: inputs_len,
            },
            RawInput {
                pointer: contract_state,
                length: contract_state_len,
            },
            chain_parameters,
            RawInput {
                pointer: coins,
                length: coins_len,
            },
        )?;
        register_composition_owner(prepared, out_owner, out_offer)
    })
}

/// # Safety
/// Draft bytes and entropy must remain readable until return. A successful owner
/// proof consumes this context; a rejected draft or slot leaves it available to retry.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_native_composition_owner_prove(
    owner: u64,
    draft: *const u8,
    draft_len: usize,
    slot: usize,
    coins: *const u8,
    coins_len: usize,
    out_proof: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [draft, coins, out_proof] => {
        unsafe { output(out_proof)? };
        let draft = unsafe { input(draft, draft_len, crate::composition_wire::MAX_DRAFT_BYTES)? };
        let rng = unsafe { entropy(coins, coins_len)? };
        let _work = Work::reserve()?;
        let owner_token = owner;
        let (_reservation, owner_arc) = CompositionOwnerReservation::reserve(owner_token)?;
        let mut owner = owner_arc.lock().map_err(|_| INTERNAL)?;
        if owner.proved {
            return Err(INVALID_STATE);
        }
        let draft = CompositionDraft::from_public_bytes(draft, &owner.snapshot)
            .map_err(|_| INVALID_RESPONSE)?;
        if draft.ttl() != owner.ttl {
            return Err(INVALID_RESPONSE);
        }
        let state = owner
            .snapshot
            .contract
            .get(&owner.address)
            .ok_or(INTERNAL)?;
        let call = CheckedNativeCall {
            execution: &owner.execution,
            circuit: &owner.circuit,
            initial_context: QueryContext::new(state.data.clone(), owner.address),
            entry_point: owner.entry_point.clone(),
            communication_commitment_rand: owner.communication_commitment_rand,
        };
        let proof = block_on(draft.prove_call(
            slot,
            &call,
            &owner.snapshot,
            &CompositionMaterial {
                bundle: &owner.bundle,
                parameters: &owner.parameters,
            },
            rng,
        ))
        .map_err(|_| INVALID_RESPONSE)?;
        if proof.len() > MAX_BYTES {
            return Err(LIMIT);
        }
        let proof_token = registry(|r| {
            let slot = r.composition_owner(owner_token).ok_or(INVALID_HANDLE)?;
            if !slot.busy {
                return Err(INTERNAL);
            }
            r.result(proof)
        })?;
        owner.proved = true;
        unsafe { out_proof.write(proof_token) };
        Ok(())
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_native_composition_owner_free(owner: u64) -> i32 {
    guard(|| {
        release(|r| {
            let slot = r.composition_owner(owner).ok_or(INVALID_HANDLE)?;
            if slot.busy {
                return Err(INVALID_STATE);
            }
            r.remove_composition_owner(owner).ok_or(INVALID_HANDLE)?;
            Ok(())
        })
    })
}
