//! C ABI v1: opaque integer tokens and caller-owned copy buffers.
//!
//! Pointer arguments follow the C contract in include/noctium_runtime.h. The
//! runtime validates nulls/lengths, but a foreign caller must provide readable
//! input memory and writable output memory. Invalid raw addresses are not
//! recoverable by Rust panic handling.
use crate::zkir::IrSource;
use crate::{Plan, ScalarType, check, create_state, environment, input_value, prepare};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::LedgerParameters;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    panic::{AssertUnwindSafe, catch_unwind},
    ptr, slice,
    sync::{Mutex, OnceLock},
};
use zeroize::Zeroize;

pub const ABI_VERSION: u32 = 1;
pub const OK: i32 = 0;
pub const INVALID_ARGUMENT: i32 = 1;
pub const INVALID_HANDLE: i32 = 2;
pub const INVALID_STATE: i32 = 3;
pub const INVALID_RESPONSE: i32 = 4;
pub const LIMIT: i32 = 5;
pub const INTERNAL: i32 = 6;
pub const BUFFER_TOO_SMALL: i32 = 7;
pub const MAX_INPUT_BYTES: usize = 1_048_576;
pub const MAX_SESSIONS: usize = 64;
pub const MAX_RESULTS: usize = 256;
const MAX_OPERATIONS: usize = 4096;
pub const MAX_STAGED_JSON_BYTES: usize = 16 * 1024 * 1024;
pub const MAX_STAGED_TOTAL_BYTES: usize = 32 * 1024 * 1024;
pub const MAX_STAGED_UPLOADS: usize = 8;
pub const MAX_RETAINED_RESULT_BYTES: usize = 32 * 1024 * 1024;
pub const UPLOAD_BEGIN: u32 = 1;
pub const UPLOAD_RESUME: u32 = 2;
const MAX_CONTINUATION_INSTRUCTIONS: usize = 20_000;
const MAX_INPUTS: usize = 256;
const PROFILE: &str = crate::profile::ABI;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Begin {
    abi_version: u32,
    profile: String,
    plan: Plan,
    public_inputs: BTreeMap<String, Json>,
    state: BTreeMap<String, Json>,
    ledger_parameters_hex: String,
    address: String,
    circuit: Json,
    #[serde(default)]
    host_context: Option<crate::host::Context>,
}
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Response {
    abi_version: u32,
    request_id: u64,
    value: Json,
    #[serde(default)]
    operation: Option<String>,
    #[serde(default)]
    capability: Option<String>,
    #[serde(default)]
    schema: Option<String>,
}
#[derive(Clone)]
enum Phase {
    Ready,
    Waiting { index: usize, id: u64 },
    Running,
    Complete(Json),
    Failed,
    Cancelled,
}
struct Session {
    plan: Plan,
    inputs: BTreeMap<String, Json>,
    state: BTreeMap<String, Json>,
    parameters: Vec<u8>,
    address: [u8; 32],
    circuit: Vec<u8>,
    phase: Phase,
    next_request: u64,
    host: Option<crate::host::Runtime>,
}
struct Upload {
    purpose: u32,
    session: u64,
    expected_len: usize,
    expected_sha256: [u8; 32],
    bytes: Vec<u8>,
}
impl Drop for Upload {
    fn drop(&mut self) {
        self.bytes.zeroize();
    }
}
fn wipe_json(value: &mut Json) {
    match value {
        Json::String(s) => s.zeroize(),
        Json::Array(a) => a.iter_mut().for_each(wipe_json),
        Json::Object(o) => o.values_mut().for_each(wipe_json),
        Json::Number(_) | Json::Bool(_) => *value = Json::Null,
        Json::Null => {}
    }
}
impl Drop for Session {
    fn drop(&mut self) {
        self.inputs.values_mut().for_each(wipe_json);
        self.state.values_mut().for_each(wipe_json);
    }
}
#[derive(Default)]
struct Registry {
    next: u64,
    sessions: BTreeMap<u64, Session>,
    results: BTreeMap<u64, Vec<u8>>,
    private_results: BTreeMap<u64, Vec<u8>>,
    uploads: BTreeMap<u64, Upload>,
    reserved_upload_bytes: usize,
    retained_result_bytes: usize,
}
static REGISTRY: OnceLock<Mutex<Registry>> = OnceLock::new();
fn registry() -> std::sync::MutexGuard<'static, Registry> {
    REGISTRY
        .get_or_init(|| Mutex::new(Registry::default()))
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner())
}
impl Registry {
    fn token(&mut self) -> Result<u64, i32> {
        self.next = self.next.checked_add(1).ok_or(LIMIT)?;
        Ok(self.next)
    }
    fn result(&mut self, value: Json) -> Result<u64, i32> {
        let bytes = serde_json::to_vec(&value).map_err(|_| INTERNAL)?;
        self.preflight_result(bytes.len())?;
        let token = self.token()?;
        self.retained_result_bytes += bytes.len();
        self.results.insert(token, bytes);
        Ok(token)
    }
    fn preflight_result(&self, worst_case_bytes: usize) -> Result<(), i32> {
        if self.results.len() >= MAX_RESULTS
            || worst_case_bytes > max_result_bytes()
            || self.next == u64::MAX
        {
            return Err(LIMIT);
        }
        if cfg!(feature = "zkir-330")
            && self
                .retained_result_bytes
                .checked_add(worst_case_bytes)
                .is_none_or(|total| total > MAX_RETAINED_RESULT_BYTES)
        {
            return Err(LIMIT);
        }
        Ok(())
    }
    fn free_result(&mut self, result: u64) -> Result<(), i32> {
        let mut bytes = self.results.remove(&result).ok_or(INVALID_HANDLE)?;
        self.retained_result_bytes -= bytes.len();
        bytes.zeroize();
        Ok(())
    }
}
fn max_result_bytes() -> usize {
    if cfg!(feature = "zkir-330") {
        MAX_STAGED_JSON_BYTES
    } else {
        MAX_INPUT_BYTES
    }
}
fn status(name: &str) -> Json {
    json!({"abiVersion":ABI_VERSION,"status":name})
}
fn fixed_status_bytes(name: &str) -> usize {
    status(name).to_string().len()
}
fn guard(operation: impl FnOnce() -> Result<(), i32>) -> i32 {
    match catch_unwind(AssertUnwindSafe(operation)) {
        Ok(Ok(())) => OK,
        Ok(Err(code)) => code,
        Err(_) => INTERNAL,
    }
}
unsafe fn output(pointer: *mut u64) -> Result<(), i32> {
    if pointer.is_null() {
        return Err(INVALID_ARGUMENT);
    }
    unsafe { pointer.write(0) };
    Ok(())
}
unsafe fn input<'a>(pointer: *const u8, length: usize) -> Result<&'a [u8], i32> {
    if length == 0 || length > MAX_INPUT_BYTES || length > isize::MAX as usize || pointer.is_null()
    {
        return Err(INVALID_ARGUMENT);
    }
    Ok(unsafe { slice::from_raw_parts(pointer, length) })
}
fn validate_circuit(value: &Json) -> Result<(), i32> {
    let expected_minor = if cfg!(feature = "zkir-330") { 3 } else { 2 };
    if value.get("version") != Some(&json!({"major":3,"minor":expected_minor}))
        || value.get("do_communications_commitment") != Some(&Json::Bool(true))
    {
        return Err(INVALID_ARGUMENT);
    }
    if !value
        .get("inputs")
        .and_then(Json::as_array)
        .is_some_and(|a| a.is_empty())
        || !value
            .get("outputs")
            .and_then(Json::as_array)
            .is_some_and(|a| a.len() <= 256 && a.iter().all(|value| value == "Scalar<BLS12-381>"))
    {
        return Err(INVALID_ARGUMENT);
    }
    let instructions = value
        .get("instructions")
        .and_then(Json::as_array)
        .ok_or(INVALID_ARGUMENT)?;
    let max_instructions = if cfg!(feature = "zkir-330") {
        MAX_CONTINUATION_INSTRUCTIONS
    } else {
        MAX_OPERATIONS
    };
    if instructions.len() > max_instructions {
        return Err(LIMIT);
    }
    for instruction in instructions {
        let operation = instruction
            .get("op")
            .and_then(Json::as_str)
            .ok_or(INVALID_ARGUMENT)?;
        if !(matches!(
            operation,
            "public_input"
                | "private_input"
                | "constrain_to_boolean"
                | "add"
                | "mul"
                | "test_eq"
                | "cond_select"
                | "transient_hash"
                | "assert"
                | "impact"
                | "output"
                | "neg"
                | "not"
                | "constrain_eq"
                | "constrain_bits"
                | "less_than"
                | "persistent_hash"
                | "encode"
                | "jubjub_scalar_from_native"
                | "ec_mul_generator"
                | "ec_mul"
                | "from_coordinates"
                | "into_coordinates"
        ) || (cfg!(feature = "zkir-330") && operation == "poseidon_permutation_v1"))
        {
            return Err(INVALID_ARGUMENT);
        }
        if matches!(operation, "constrain_bits" | "less_than")
            && !instruction
                .get("bits")
                .and_then(Json::as_u64)
                .is_some_and(|bits| bits > 0 && bits <= crate::MAX_UINT_BITS as u64)
        {
            return Err(INVALID_ARGUMENT);
        }
        if let Some(inputs) = instruction.get("inputs").and_then(Json::as_array) {
            if inputs.len() > MAX_INPUTS {
                return Err(LIMIT);
            }
        }
    }
    Ok(())
}
fn validate_begin(begin: Begin) -> Result<Session, i32> {
    if begin.abi_version != ABI_VERSION
        || begin.profile != PROFILE
        || begin.plan.schema_version != 1
        || !crate::profile::validate_plan(
            begin.plan.target.as_deref(),
            begin.plan.target_profile.as_ref(),
        )
    {
        return Err(INVALID_ARGUMENT);
    }
    let plan = &begin.plan;
    if plan.circuit.inputs.len() > MAX_INPUTS
        || plan.circuit.outputs.len() > MAX_INPUTS
        || plan.operations.len() > MAX_OPERATIONS
        || plan.reads.len() > MAX_INPUTS
        || plan.returns.len() > 256
        || plan.state.len() > 16
    {
        return Err(LIMIT);
    }
    let mut names = std::collections::BTreeSet::new();
    for input in &plan.circuit.inputs {
        if input.name.len() > 128
            || !names.insert(input.name.clone())
            || ScalarType::parse(&input.ty).is_err()
            || !matches!(input.visibility.as_str(), "public" | "private")
        {
            return Err(INVALID_ARGUMENT);
        }
        if input.visibility == "public" {
            let value = begin
                .public_inputs
                .get(&input.name)
                .ok_or(INVALID_ARGUMENT)?;
            input_value(&input.ty, value).map_err(|_| INVALID_ARGUMENT)?;
        } else if begin.public_inputs.contains_key(&input.name) {
            return Err(INVALID_ARGUMENT);
        }
    }
    if begin.public_inputs.len()
        != plan
            .circuit
            .inputs
            .iter()
            .filter(|input| input.visibility == "public")
            .count()
    {
        return Err(INVALID_ARGUMENT);
    }
    for output in &plan.circuit.outputs {
        if output.visibility != "public"
            || output.name.len() > 128
            || !names.insert(output.name.clone())
            || ScalarType::parse(&output.ty).is_err()
        {
            return Err(INVALID_ARGUMENT);
        }
    }
    let parameters = hex::decode(&begin.ledger_parameters_hex).map_err(|_| INVALID_ARGUMENT)?;
    let _: LedgerParameters =
        serialize::tagged_deserialize(parameters.as_slice()).map_err(|_| INVALID_ARGUMENT)?;
    let address: [u8; 32] = hex::decode(&begin.address)
        .map_err(|_| INVALID_ARGUMENT)?
        .try_into()
        .map_err(|_| INVALID_ARGUMENT)?;
    create_state(plan, &begin.state).map_err(|_| INVALID_ARGUMENT)?;
    validate_circuit(&begin.circuit)?;
    let return_fields = begin
        .plan
        .returns
        .iter()
        .try_fold(0usize, |count, returned| {
            ScalarType::parse(&returned.ty)
                .map(|ty| count + ty.call_return_fields())
                .map_err(|_| INVALID_ARGUMENT)
        })?;
    if begin.circuit["outputs"].as_array().map(Vec::len) != Some(return_fields) {
        return Err(INVALID_ARGUMENT);
    }
    let circuit = serde_json::to_vec(&begin.circuit).map_err(|_| INVALID_ARGUMENT)?;
    IrSource::load(circuit.as_slice()).map_err(|_| INVALID_ARGUMENT)?;
    let private_inputs = plan
        .circuit
        .inputs
        .iter()
        .filter(|i| i.visibility == "private")
        .map(|i| (i.name.clone(), i.ty.clone()))
        .collect();
    let host = begin
        .host_context
        .map(|context| {
            crate::host::Runtime::new(
                context,
                &private_inputs,
                hex::encode(address),
                plan.entrypoint.clone(),
            )
            .map_err(host_error)
        })
        .transpose()?;
    Ok(Session {
        plan: begin.plan,
        inputs: begin.public_inputs,
        state: begin.state,
        parameters,
        address,
        circuit,
        phase: Phase::Ready,
        next_request: 0,
        host,
    })
}
fn complete(session: &Session) -> Result<Json, ()> {
    let parameters: LedgerParameters =
        serialize::tagged_deserialize(session.parameters.as_slice()).map_err(|_| ())?;
    let state = create_state(&session.plan, &session.state).map_err(|_| ())?;
    let execution = prepare(
        &session.plan,
        &session.inputs,
        &state,
        &parameters,
        ContractAddress(HashOutput(session.address)),
    )
    .map_err(|_| ())?;
    let circuit = IrSource::load(session.circuit.as_slice()).map_err(|_| ())?;
    let active = check(&execution, &circuit).map_err(|_| ())?;
    let env = environment(&session.plan, &session.inputs).map_err(|_| ())?;
    let outputs: serde_json::Map<String, Json> = session
        .plan
        .circuit
        .outputs
        .iter()
        .map(|out| {
            let value = env[&out.name].public_json();
            (out.name.clone(), value)
        })
        .collect();
    let mut result = json!({"abiVersion":ABI_VERSION,"status":"completed","result":{"publicOutputs":outputs,"operations":execution.program.len(),"activityGroups":active.len(),"officialCircuitChecked":true,"proofGenerated":false,"transactionSubmitted":false,"privateStateJournal":null}});
    if !execution.returns().is_empty() {
        result["result"]["returns"] =
            serde_json::to_value(execution.returns_json()).map_err(|_| ())?;
    }
    Ok(result)
}
fn host_error(error: crate::host::Error) -> i32 {
    match error {
        crate::host::Error::Descriptor => INVALID_ARGUMENT,
        crate::host::Error::Denied | crate::host::Error::Response => INVALID_RESPONSE,
        crate::host::Error::State => INVALID_STATE,
        crate::host::Error::Limit => LIMIT,
    }
}
fn advance(session: &mut Session) -> Result<Json, i32> {
    if let Some(request) = session.host.as_ref().and_then(|h| h.cas_metadata()) {
        return Ok(json!({"abiVersion":1,"status":"need_host","request":request}));
    }
    match &session.phase {
        Phase::Complete(result) => return Ok(result.clone()),
        Phase::Cancelled => return Ok(status("cancelled")),
        Phase::Failed => {
            return Ok(
                json!({"abiVersion":ABI_VERSION,"status":"failed","error":{"code":"execution_rejected"}}),
            );
        }
        Phase::Running => return Err(INVALID_STATE),
        Phase::Ready | Phase::Waiting { .. } => {}
    }
    let pending = match &session.phase {
        Phase::Waiting { index, id } => Some((*index, *id)),
        _ => session
            .plan
            .circuit
            .inputs
            .iter()
            .enumerate()
            .find(|(_, input)| {
                input.visibility == "private" && !session.inputs.contains_key(&input.name)
            })
            .map(|(index, _)| {
                session.next_request += 1;
                (index, session.next_request)
            }),
    };
    if let Some((index, id)) = pending {
        let input = &session.plan.circuit.inputs[index];
        if !matches!(session.phase, Phase::Waiting { .. }) {
            if let Some(host) = &mut session.host {
                host.begin_input(&input.name, id).map_err(host_error)?;
            }
        }
        session.phase = Phase::Waiting { index, id };
        if let Some(request) = session
            .host
            .as_ref()
            .map(|h| h.input_metadata())
            .transpose()
            .map_err(host_error)?
            .flatten()
        {
            return Ok(json!({"abiVersion":1,"status":"need_host","request":request}));
        }
        return Ok(
            json!({"abiVersion":ABI_VERSION,"status":"need_host","request":{"id":id,"operation":"witness.input","name":input.name,"type":input.ty,"visibility":"private"}}),
        );
    }
    session.phase = Phase::Running;
    match complete(session) {
        Ok(result) => {
            if cfg!(feature = "zkir-330") {
                let encoded = match serde_json::to_vec(&result) {
                    Ok(encoded) => encoded,
                    Err(_) => {
                        session.phase = Phase::Ready;
                        return Err(INTERNAL);
                    }
                };
                if encoded.len() > max_result_bytes() {
                    session.phase = Phase::Ready;
                    return Err(LIMIT);
                }
            }
            if let Some(host) = &mut session.host {
                host.execution_finished(true).map_err(host_error)?;
            }
            session.phase = Phase::Complete(result.clone());
            session.inputs.values_mut().for_each(wipe_json);
            Ok(result)
        }
        Err(()) => {
            if let Some(host) = &mut session.host {
                host.execution_finished(false).map_err(host_error)?;
            }
            session.phase = Phase::Failed;
            session.inputs.values_mut().for_each(wipe_json);
            Ok(
                json!({"abiVersion":ABI_VERSION,"status":"failed","error":{"code":"execution_rejected"}}),
            )
        }
    }
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_runtime_abi_version() -> u32 {
    ABI_VERSION
}

/// # Safety
/// Foreign pointers must satisfy the readable/writable memory contract in the C header.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_begin(
    bytes: *const u8,
    length: usize,
    out_session: *mut u64,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        let session_output = unsafe { output(out_session) };
        let result_output = unsafe { output(out_result) };
        session_output?;
        result_output?;
        let bytes = unsafe { input(bytes, length)? };
        let begin: Begin = serde_json::from_slice(bytes).map_err(|_| INVALID_ARGUMENT)?;
        let session = validate_begin(begin)?;
        let mut registry = registry();
        if registry.sessions.len() >= MAX_SESSIONS {
            return Err(LIMIT);
        }
        let result = registry.result(status("ready"))?;
        let token = registry.token()?;
        registry.sessions.insert(token, session);
        unsafe {
            out_session.write(token);
            out_result.write(result)
        };
        Ok(())
    })
}
/// # Safety
/// out_result must point to writable storage for one uint64_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_advance(session: u64, out_result: *mut u64) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let mut registry = registry();
        registry.preflight_result(max_result_bytes())?;
        let value = advance(registry.sessions.get_mut(&session).ok_or(INVALID_HANDLE)?)?;
        let result = registry.result(value)?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}
fn resume_response(registry: &mut Registry, session: u64, response: Response) -> Result<Json, i32> {
    let state = registry.sessions.get_mut(&session).ok_or(INVALID_HANDLE)?;
    if state
        .host
        .as_ref()
        .is_some_and(|h| h.cas_metadata().is_some())
    {
        if response.abi_version != ABI_VERSION {
            return Err(INVALID_RESPONSE);
        }
        let host = state.host.as_mut().ok_or(INVALID_STATE)?;
        host.finish_cas(
            response.request_id,
            response.operation.as_deref(),
            response.capability.as_deref(),
            response.schema.as_deref(),
            response.value,
        )
        .map_err(host_error)?;
        return Ok(host.public_status());
    }
    let Phase::Waiting { index, id } = state.phase else {
        return Err(INVALID_STATE);
    };
    if response.abi_version != ABI_VERSION || response.request_id != id {
        return Err(INVALID_RESPONSE);
    }
    let input = &state.plan.circuit.inputs[index];
    input_value(&input.ty, &response.value).map_err(|_| INVALID_RESPONSE)?;
    if let Some(host) = &mut state.host {
        host.finish_input(
            &input.name,
            id,
            response.operation.as_deref(),
            response.capability.as_deref(),
            response.schema.as_deref(),
            &response.value,
        )
        .map_err(host_error)?;
    } else if response.operation.is_some()
        || response.capability.is_some()
        || response.schema.is_some()
    {
        return Err(INVALID_RESPONSE);
    }
    state.inputs.insert(input.name.clone(), response.value);
    state.phase = Phase::Ready;
    Ok(status("ready"))
}
/// # Safety
/// bytes/length and out_result must satisfy the C header's memory contract.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_resume(
    session: u64,
    bytes: *const u8,
    length: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let response: Response = serde_json::from_slice(unsafe { input(bytes, length)? })
            .map_err(|_| INVALID_RESPONSE)?;
        let mut registry = registry();
        let state = registry.sessions.get(&session).ok_or(INVALID_HANDLE)?;
        let worst_case = if state
            .host
            .as_ref()
            .is_some_and(|h| h.cas_metadata().is_some())
        {
            MAX_INPUT_BYTES
        } else {
            fixed_status_bytes("ready")
        };
        registry.preflight_result(worst_case)?;
        let value = resume_response(&mut registry, session, response)?;
        let result = registry.result(value)?;
        discard_session_uploads(&mut registry, session);
        unsafe { out_result.write(result) };
        Ok(())
    })
}

fn verified_upload(upload: &Upload, purpose: u32, session: u64) -> Result<(), i32> {
    if upload.purpose != purpose || upload.session != session {
        return Err(INVALID_ARGUMENT);
    }
    if upload.bytes.len() != upload.expected_len {
        return Err(INVALID_STATE);
    }
    let digest: [u8; 32] = Sha256::digest(&upload.bytes).into();
    if digest != upload.expected_sha256 {
        return Err(INVALID_RESPONSE);
    }
    Ok(())
}

fn discard_session_uploads(registry: &mut Registry, session: u64) {
    let tokens: Vec<u64> = registry
        .uploads
        .iter()
        .filter_map(|(token, upload)| (upload.session == session).then_some(*token))
        .collect();
    for token in tokens {
        if let Some(upload) = registry.uploads.remove(&token) {
            registry.reserved_upload_bytes -= upload.expected_len;
        }
    }
}

/// Reserve one bounded JSON upload for the local continuation profile.
/// # Safety
/// expected_sha256 addresses 32 readable bytes; out_upload addresses one writable uint64_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_upload_begin(
    purpose: u32,
    session: u64,
    expected_len: usize,
    expected_sha256: *const u8,
    out_upload: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_upload)? };
        if !cfg!(feature = "zkir-330")
            || !matches!(purpose, UPLOAD_BEGIN | UPLOAD_RESUME)
            || expected_len == 0
            || expected_len > MAX_STAGED_JSON_BYTES
            || expected_sha256.is_null()
            || (purpose == UPLOAD_BEGIN && session != 0)
            || (purpose == UPLOAD_RESUME && session == 0)
        {
            return Err(INVALID_ARGUMENT);
        }
        let mut digest = [0u8; 32];
        digest.copy_from_slice(unsafe { slice::from_raw_parts(expected_sha256, 32) });
        let mut registry = registry();
        if registry.uploads.len() >= MAX_STAGED_UPLOADS
            || registry
                .reserved_upload_bytes
                .checked_add(expected_len)
                .is_none_or(|total| total > MAX_STAGED_TOTAL_BYTES)
        {
            return Err(LIMIT);
        }
        if purpose == UPLOAD_RESUME {
            let state = registry.sessions.get(&session).ok_or(INVALID_HANDLE)?;
            if !matches!(state.phase, Phase::Waiting { .. }) {
                return Err(INVALID_STATE);
            }
        }
        let token = registry.token()?;
        registry.uploads.insert(
            token,
            Upload {
                purpose,
                session,
                expected_len,
                expected_sha256: digest,
                bytes: Vec::new(),
            },
        );
        registry.reserved_upload_bytes += expected_len;
        unsafe { out_upload.write(token) };
        Ok(())
    })
}

/// Append the next exact byte range of a staged JSON upload.
/// # Safety
/// bytes/length satisfy the same readable-memory contract as ordinary JSON calls.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_upload_append(
    upload: u64,
    offset: usize,
    bytes: *const u8,
    length: usize,
) -> i32 {
    guard(|| {
        if !cfg!(feature = "zkir-330") {
            return Err(INVALID_ARGUMENT);
        }
        let chunk = unsafe { input(bytes, length)? };
        let mut registry = registry();
        let staged = registry.uploads.get_mut(&upload).ok_or(INVALID_HANDLE)?;
        if offset != staged.bytes.len() {
            return Err(INVALID_STATE);
        }
        if staged
            .bytes
            .len()
            .checked_add(chunk.len())
            .is_none_or(|length| length > staged.expected_len)
        {
            return Err(LIMIT);
        }
        staged.bytes.try_reserve(chunk.len()).map_err(|_| LIMIT)?;
        staged.bytes.extend_from_slice(chunk);
        Ok(())
    })
}

/// Consume a complete Begin upload after digest, profile and relation validation.
/// # Safety
/// out_session and out_result address distinct writable uint64_t values.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_begin_uploaded(
    upload: u64,
    out_session: *mut u64,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        let session_output = unsafe { output(out_session) };
        let result_output = unsafe { output(out_result) };
        session_output?;
        result_output?;
        if !cfg!(feature = "zkir-330") {
            return Err(INVALID_ARGUMENT);
        }
        let mut registry = registry();
        let staged = registry.uploads.get(&upload).ok_or(INVALID_HANDLE)?;
        verified_upload(staged, UPLOAD_BEGIN, 0)?;
        let begin: Begin = serde_json::from_slice(&staged.bytes).map_err(|_| INVALID_ARGUMENT)?;
        let session = validate_begin(begin)?;
        if registry.sessions.len() >= MAX_SESSIONS {
            return Err(LIMIT);
        }
        registry.preflight_result(fixed_status_bytes("ready"))?;
        registry.next.checked_add(2).ok_or(LIMIT)?;
        let result = registry.result(status("ready"))?;
        let token = registry.token()?;
        registry.sessions.insert(token, session);
        let removed = registry.uploads.remove(&upload).ok_or(INVALID_HANDLE)?;
        registry.reserved_upload_bytes -= removed.expected_len;
        unsafe {
            out_session.write(token);
            out_result.write(result);
        }
        Ok(())
    })
}

/// Consume a complete private-input Response upload for its original session.
/// # Safety
/// out_result addresses one writable uint64_t value.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_resume_uploaded(
    session: u64,
    upload: u64,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        if !cfg!(feature = "zkir-330") {
            return Err(INVALID_ARGUMENT);
        }
        let mut registry = registry();
        let staged = registry.uploads.get(&upload).ok_or(INVALID_HANDLE)?;
        verified_upload(staged, UPLOAD_RESUME, session)?;
        let response: Response =
            serde_json::from_slice(&staged.bytes).map_err(|_| INVALID_RESPONSE)?;
        let state = registry.sessions.get(&session).ok_or(INVALID_HANDLE)?;
        if !matches!(state.phase, Phase::Waiting { .. }) {
            return Err(INVALID_STATE);
        }
        registry.preflight_result(fixed_status_bytes("ready"))?;
        let value = resume_response(&mut registry, session, response)?;
        let result = registry.result(value)?;
        discard_session_uploads(&mut registry, session);
        unsafe { out_result.write(result) };
        Ok(())
    })
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_upload_free(upload: u64) -> i32 {
    guard(|| {
        if !cfg!(feature = "zkir-330") {
            return Err(INVALID_ARGUMENT);
        }
        let mut registry = registry();
        let removed = registry.uploads.remove(&upload).ok_or(INVALID_HANDLE)?;
        registry.reserved_upload_bytes -= removed.expected_len;
        Ok(())
    })
}
/// # Safety
/// out_result must point to writable storage for one uint64_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_cancel(session: u64, out_result: *mut u64) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let mut registry = registry();
        registry.preflight_result(fixed_status_bytes("cancelled"))?;
        let state = registry.sessions.get_mut(&session).ok_or(INVALID_HANDLE)?;
        if let Some(host) = &mut state.host {
            host.cancel().map_err(host_error)?;
        } else if matches!(state.phase, Phase::Complete(_) | Phase::Failed) {
            return Err(INVALID_STATE);
        }
        state.phase = Phase::Cancelled;
        state.inputs.values_mut().for_each(wipe_json);
        discard_session_uploads(&mut registry, session);
        let result = registry.result(status("cancelled"))?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_session_free(session: u64) -> i32 {
    guard(|| {
        let mut registry = registry();
        registry.sessions.remove(&session).ok_or(INVALID_HANDLE)?;
        discard_session_uploads(&mut registry, session);
        Ok(())
    })
}
/// # Safety
/// out_length must point to writable storage for one size_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_result_length(result: u64, out_length: *mut usize) -> i32 {
    guard(|| {
        if out_length.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe { out_length.write(0) };
        let registry = registry();
        let bytes = registry.results.get(&result).ok_or(INVALID_HANDLE)?;
        unsafe { out_length.write(bytes.len()) };
        Ok(())
    })
}
/// # Safety
/// destination must be writable for capacity bytes; out_written for one size_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_result_copy(
    result: u64,
    destination: *mut u8,
    capacity: usize,
    out_written: *mut usize,
) -> i32 {
    guard(|| {
        if out_written.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe { out_written.write(0) };
        let registry = registry();
        let bytes = registry.results.get(&result).ok_or(INVALID_HANDLE)?;
        if capacity < bytes.len() {
            return Err(BUFFER_TOO_SMALL);
        }
        if destination.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe {
            ptr::copy_nonoverlapping(bytes.as_ptr(), destination, bytes.len());
            out_written.write(bytes.len())
        };
        Ok(())
    })
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_result_free(result: u64) -> i32 {
    guard(|| registry().free_result(result))
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn unsigned_instruction_limits_are_explicit() {
        let minor = if cfg!(feature = "zkir-330") { 3 } else { 2 };
        let mut circuit = json!({"version":{"major":3,"minor":minor},"do_communications_commitment":true,"inputs":[],"outputs":[],"instructions":[]});
        for operation in ["neg", "not", "constrain_eq", "constrain_bits", "less_than"] {
            circuit["instructions"] = json!([{"op":operation,"bits":248}]);
            assert!(validate_circuit(&circuit).is_ok());
        }
        for bits in [json!(0), json!(249), json!("8"), json!(-1), Json::Null] {
            circuit["instructions"] = json!([{"op":"constrain_bits","bits":bits}]);
            assert_eq!(validate_circuit(&circuit), Err(INVALID_ARGUMENT));
        }
        for unsupported in ["sub", "assert_equal", "eval"] {
            circuit["instructions"] = json!([{"op":unsupported}]);
            assert_eq!(validate_circuit(&circuit), Err(INVALID_ARGUMENT));
        }
    }
    #[test]
    fn permutation_opcode_requires_the_local_continuation_profile() {
        let minor = if cfg!(feature = "zkir-330") { 3 } else { 2 };
        let mut circuit = json!({"version":{"major":3,"minor":minor},"do_communications_commitment":true,"inputs":[],"outputs":[],"instructions":[{"op":"poseidon_permutation_v1","inputs":["%a","%b","%c"],"outputs":["%x","%y","%z"]}]});
        assert_eq!(
            validate_circuit(&circuit).is_ok(),
            cfg!(feature = "zkir-330")
        );
        circuit["version"]["minor"] = json!(if cfg!(feature = "zkir-330") { 2 } else { 3 });
        assert_eq!(validate_circuit(&circuit), Err(INVALID_ARGUMENT));
    }
    #[test]
    fn null_inputs_and_forged_tokens_reject() {
        assert_eq!(noctium_runtime_abi_version(), 1);
        let mut session = 0;
        let mut result = 0;
        assert_eq!(
            unsafe { noctium_session_begin(ptr::null(), 1, &mut session, &mut result) },
            INVALID_ARGUMENT
        );
        let one_byte = 0u8;
        assert_eq!(
            unsafe {
                noctium_session_begin(&one_byte, MAX_INPUT_BYTES + 1, &mut session, &mut result)
            },
            INVALID_ARGUMENT
        );
        assert_eq!(
            unsafe { noctium_session_advance(u64::MAX, &mut result) },
            INVALID_HANDLE
        );
        assert_eq!(noctium_session_free(u64::MAX), INVALID_HANDLE);
        assert_eq!(noctium_result_free(u64::MAX), INVALID_HANDLE);
    }
    #[test]
    fn result_lifetime_and_copy_contract() {
        let result = registry().result(status("ready")).unwrap();
        let mut len = 0;
        assert_eq!(unsafe { noctium_result_length(result, &mut len) }, OK);
        assert!(len > 0);
        let mut written = 0;
        let mut bytes = vec![0; len];
        assert_eq!(
            unsafe { noctium_result_copy(result, bytes.as_mut_ptr(), len - 1, &mut written) },
            BUFFER_TOO_SMALL
        );
        assert_eq!(written, 0);
        assert_eq!(
            unsafe { noctium_result_copy(result, bytes.as_mut_ptr(), len, &mut written) },
            OK
        );
        assert_eq!(written, len);
        assert_eq!(noctium_result_free(result), OK);
        assert_eq!(noctium_result_free(result), INVALID_HANDLE);
        assert_eq!(
            unsafe { noctium_result_length(result, &mut len) },
            INVALID_HANDLE
        );
    }
    #[test]
    fn private_json_scalar_leaves_are_cleared_on_wipe() {
        let mut value = json!({"bytes":[0,255,true,"secret"],"flag":false});
        wipe_json(&mut value);
        assert_eq!(value["bytes"][0], Json::Null);
        assert_eq!(value["bytes"][1], Json::Null);
        assert_eq!(value["bytes"][2], Json::Null);
        assert_eq!(value["flag"], Json::Null);
        assert!(!value.to_string().contains("secret"));
    }
    #[test]
    fn circuit_instruction_budget_is_profile_scoped() {
        let minor = if cfg!(feature = "zkir-330") { 3 } else { 2 };
        let mut circuit = json!({"version":{"major":3,"minor":minor},"do_communications_commitment":true,"inputs":[],"outputs":[],"instructions":[]});
        let instruction = json!({"op":"poseidon_permutation_v1","inputs":["%a","%b","%c"],"outputs":["%x","%y","%z"]});
        circuit["instructions"] = Json::Array(vec![instruction.clone(); 16_914]);
        assert_eq!(
            validate_circuit(&circuit),
            if cfg!(feature = "zkir-330") {
                Ok(())
            } else {
                Err(LIMIT)
            }
        );
        circuit["instructions"] = Json::Array(vec![instruction; MAX_CONTINUATION_INSTRUCTIONS + 1]);
        assert_eq!(validate_circuit(&circuit), Err(LIMIT));
    }
    #[cfg(feature = "zkir-330")]
    #[test]
    fn retained_result_budget_is_shared_and_released() {
        let mut registry = Registry::default();
        let body = json!("x".repeat(10 * 1024 * 1024));
        let first = registry.result(body.clone()).unwrap();
        let second = registry.result(body.clone()).unwrap();
        let third = registry.result(body.clone()).unwrap();
        assert_eq!(registry.result(body.clone()), Err(LIMIT));
        let private = registry.private_result(json!("y".repeat(60_000))).unwrap();
        assert!(registry.retained_result_bytes > 30 * 1024 * 1024);
        registry.free_result(first).unwrap();
        let replacement = registry.result(body).unwrap();
        registry.free_private_result(private).unwrap();
        for token in [second, third, replacement] {
            registry.free_result(token).unwrap();
        }
        assert_eq!(registry.retained_result_bytes, 0);
    }
    #[cfg(feature = "zkir-330")]
    #[test]
    fn result_quota_preflight_preserves_pending_input_for_retry() {
        let plan: Plan = serde_json::from_value(json!({
            "schemaVersion":1,"entrypoint":"pending",
            "circuit":{"inputs":[{"name":"bit","type":"Bool","visibility":"private"}],"outputs":[]},
            "state":[],"reads":[],"operations":[]
        }))
        .unwrap();
        let mut registry = Registry::default();
        registry.sessions.insert(
            7,
            Session {
                plan,
                inputs: BTreeMap::new(),
                state: BTreeMap::new(),
                parameters: Vec::new(),
                address: [0; 32],
                circuit: Vec::new(),
                phase: Phase::Waiting { index: 0, id: 1 },
                next_request: 1,
                host: None,
            },
        );
        let full_result = json!("x".repeat(MAX_STAGED_JSON_BYTES - 2));
        let first = registry.result(full_result.clone()).unwrap();
        let second = registry.result(full_result).unwrap();
        assert_eq!(
            registry.preflight_result(fixed_status_bytes("ready")),
            Err(LIMIT)
        );
        assert!(matches!(
            &registry.sessions.get(&7).unwrap().phase,
            Phase::Waiting { id: 1, .. }
        ));
        registry.free_result(first).unwrap();
        registry
            .preflight_result(fixed_status_bytes("ready"))
            .unwrap();
        let response = Response {
            abi_version: ABI_VERSION,
            request_id: 1,
            value: Json::Bool(true),
            operation: None,
            capability: None,
            schema: None,
        };
        let ready = resume_response(&mut registry, 7, response).unwrap();
        let ready_token = registry.result(ready).unwrap();
        assert!(matches!(
            &registry.sessions.get(&7).unwrap().phase,
            Phase::Ready
        ));
        registry.free_result(second).unwrap();
        registry.free_result(ready_token).unwrap();
        assert_eq!(registry.retained_result_bytes, 0);
    }
}

pub const MAX_PRIVATE_RESULTS: usize = 64;
pub const PRIVATE_REQUEST: u32 = 1;
pub const PRIVATE_JOURNAL: u32 = 2;
impl Registry {
    fn private_result(&mut self, mut value: Json) -> Result<u64, i32> {
        if self.private_results.len() >= MAX_PRIVATE_RESULTS {
            wipe_json(&mut value);
            return Err(LIMIT);
        }
        let encoded = serde_json::to_vec(&value).map_err(|_| INTERNAL);
        wipe_json(&mut value);
        let mut encoded = encoded?;
        if encoded.len() > crate::host::MAX_PRIVATE_BYTES {
            encoded.zeroize();
            return Err(LIMIT);
        }
        if cfg!(feature = "zkir-330")
            && self
                .retained_result_bytes
                .checked_add(encoded.len())
                .is_none_or(|total| total > MAX_RETAINED_RESULT_BYTES)
        {
            encoded.zeroize();
            return Err(LIMIT);
        }
        let token = match self.token() {
            Ok(token) => token,
            Err(error) => {
                encoded.zeroize();
                return Err(error);
            }
        };
        self.retained_result_bytes += encoded.len();
        self.private_results.insert(token, encoded);
        Ok(token)
    }
    fn free_private_result(&mut self, token: u64) -> Result<(), i32> {
        let mut value = self.private_results.remove(&token).ok_or(INVALID_HANDLE)?;
        self.retained_result_bytes -= value.len();
        value.zeroize();
        Ok(())
    }
}
/// # Safety
/// bytes/length and out_result must satisfy the C header's memory contract.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_stage_private(
    session: u64,
    bytes: *const u8,
    length: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let stage: crate::host::Stage = serde_json::from_slice(unsafe { input(bytes, length)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        let mut registry = registry();
        registry.preflight_result(fixed_status_bytes("staged"))?;
        let state = registry.sessions.get_mut(&session).ok_or(INVALID_HANDLE)?;
        state
            .host
            .as_mut()
            .ok_or(INVALID_STATE)?
            .stage(stage)
            .map_err(host_error)?;
        let result = registry.result(status("staged"))?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}
/// # Safety
/// bytes/length and out_result must satisfy the C header's memory contract.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_notify(
    session: u64,
    bytes: *const u8,
    length: usize,
    out_result: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_result)? };
        let notice: crate::host::Notice = serde_json::from_slice(unsafe { input(bytes, length)? })
            .map_err(|_| INVALID_ARGUMENT)?;
        let mut registry = registry();
        registry.preflight_result(MAX_INPUT_BYTES)?;
        let state = registry.sessions.get_mut(&session).ok_or(INVALID_HANDLE)?;
        if !matches!(state.phase, Phase::Complete(_)) {
            return Err(INVALID_STATE);
        }
        let host = state.host.as_mut().ok_or(INVALID_STATE)?;
        if host.notify(notice).map_err(host_error)? && host.cas_metadata().is_none() {
            state.next_request = state.next_request.checked_add(1).ok_or(LIMIT)?;
            host.begin_cas(state.next_request).map_err(host_error)?;
        }
        let value = match host.cas_metadata() {
            Some(request) => json!({"abiVersion":1,"status":"need_host","request":request}),
            None => host.public_status(),
        };
        let result = registry.result(value)?;
        unsafe { out_result.write(result) };
        Ok(())
    })
}
/// Return a separately owned PRIVATE buffer token, never a normal result token.
/// # Safety
/// out_private must address writable storage for one uint64_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_session_private_data(
    session: u64,
    kind: u32,
    out_private: *mut u64,
) -> i32 {
    guard(|| {
        unsafe { output(out_private)? };
        let mut registry = registry();
        if registry.private_results.len() >= MAX_PRIVATE_RESULTS {
            return Err(LIMIT);
        }
        let host = registry
            .sessions
            .get(&session)
            .ok_or(INVALID_HANDLE)?
            .host
            .as_ref()
            .ok_or(INVALID_STATE)?;
        let value = match kind {
            PRIVATE_REQUEST => host.private_arguments(),
            PRIVATE_JOURNAL => host.private_journal(),
            _ => return Err(INVALID_ARGUMENT),
        }
        .map_err(host_error)?;
        let token = registry.private_result(value)?;
        unsafe { out_private.write(token) };
        Ok(())
    })
}
/// # Safety
/// out_length must address writable storage for one size_t.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_private_length(token: u64, out_length: *mut usize) -> i32 {
    guard(|| {
        if out_length.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe { out_length.write(0) };
        let registry = registry();
        let value = registry.private_results.get(&token).ok_or(INVALID_HANDLE)?;
        unsafe { out_length.write(value.len()) };
        Ok(())
    })
}
/// # Safety
/// destination and out_written follow the C header's writable-memory contract.
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub unsafe extern "C" fn noctium_private_copy(
    token: u64,
    destination: *mut u8,
    capacity: usize,
    out_written: *mut usize,
) -> i32 {
    guard(|| {
        if out_written.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe { out_written.write(0) };
        let registry = registry();
        let value = registry.private_results.get(&token).ok_or(INVALID_HANDLE)?;
        if capacity < value.len() {
            return Err(BUFFER_TOO_SMALL);
        }
        if destination.is_null() {
            return Err(INVALID_ARGUMENT);
        }
        unsafe {
            ptr::copy_nonoverlapping(value.as_ptr(), destination, value.len());
            out_written.write(value.len())
        };
        Ok(())
    })
}
#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
pub extern "C" fn noctium_private_free(token: u64) -> i32 {
    guard(|| registry().free_private_result(token))
}
