use js_sys::Uint8Array;
use noctium_runtime::{
    browser_transport::{decode_reply, transaction_request},
    collection_ffi, control_ffi as ffi, native_ffi,
    witness_execution::{WitnessClient, WitnessClientCommand},
};
use serde::Serialize;
use wasm_bindgen::prelude::*;
use zeroize::Zeroizing;

use crate::{MAX_BYTES, input};

pub(crate) const MAX_DESCRIPTOR: usize = 65_536;
pub(crate) const MAX_RECOVERY_CONTEXT: usize = 1_200_000;
const MAX_PRIVATE_REQUEST: usize = 32 * MAX_BYTES;
const MAX_WIRE_MESSAGE: usize = 70 * MAX_BYTES;
/// A receipt holds a complete contract state, which has its own limit.
const MAX_RECEIPT_STATE: usize = native_ffi::MAX_CONTRACT_STATE_BYTES;

fn check_intent(expected: Option<&str>, supplied: Option<&str>) -> Result<(), i32> {
    match (expected, supplied) {
        (Some(_), None) => Err(native_ffi::MISSING_INTENT_SHA256),
        (Some(a), Some(b)) if a != b => Err(native_ffi::INTENT_SHA256_MISMATCH),
        (None, Some(_)) => Err(ffi::INVALID_RESPONSE),
        _ => Ok(()),
    }
}

fn check_length(value: &[u8], limit: usize) -> Result<(), i32> {
    if value.len() > limit {
        return Err(ffi::LIMIT);
    }
    Ok(())
}

/// The browser clock in whole seconds.
pub(crate) fn host_time() -> u64 {
    (js_sys::Date::now() / 1000.0) as u64
}

fn bytes(value: &[u8], limit: usize) -> Result<Uint8Array, JsValue> {
    check_length(value, limit).map_err(JsValue::from)?;
    Ok(Uint8Array::from(value))
}

pub(crate) fn json(value: &impl Serialize, limit: usize) -> Result<Uint8Array, JsValue> {
    let encoded =
        Zeroizing::new(serde_json::to_vec(value).map_err(|_| JsValue::from(ffi::INTERNAL))?);
    bytes(&encoded, limit)
}

/// Drives one native ledger attempt through the application's host services.
#[wasm_bindgen]
pub struct BrowserClient(pub(crate) WitnessClient);

#[wasm_bindgen]
impl BrowserClient {
    /// Reload an attempt through the trusted journal service. `transaction_id` is the 64 lowercase
    /// hex digits that the caller saved outside the journal. A record with any other transaction
    /// ends the first step with `noctium_client_Identity`.
    pub fn recover(
        descriptor: &Uint8Array,
        context: &Uint8Array,
        transaction_id: &str,
    ) -> Result<BrowserClient, JsValue> {
        let descriptor = input(descriptor, MAX_DESCRIPTOR)?;
        let context = input(context, MAX_RECOVERY_CONTEXT)?;
        let mut client = WitnessClient::recover(&descriptor, &context, transaction_id)
            .map_err(|_| JsValue::from(ffi::INVALID_ARGUMENT))?;
        client
            .poll()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        Ok(Self(client))
    }

    pub fn status(&self) -> Result<Uint8Array, JsValue> {
        json(&self.0.status(), MAX_BYTES)
    }

    pub fn command(&mut self, command: &str) -> Result<Uint8Array, JsValue> {
        let command = match command {
            "prepare" => WitnessClientCommand::Prepare,
            "submit" => WitnessClientCommand::Submit,
            "observe" => WitnessClientCommand::Observe,
            "commit" => WitnessClientCommand::Commit,
            "cancel" => WitnessClientCommand::Cancel,
            "deadline" => WitnessClientCommand::Deadline,
            "reload" => WitnessClientCommand::Reload,
            _ => return Err(JsValue::from(ffi::INVALID_ARGUMENT)),
        };
        let value = self
            .0
            .command(command)
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        json(&value, MAX_BYTES)
    }

    pub fn poll(&mut self) -> Result<Uint8Array, JsValue> {
        let value = self
            .0
            .poll()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        json(&value, MAX_BYTES)
    }

    /// Metadata for the pending host request, or empty bytes.
    pub fn request(&self) -> Result<Uint8Array, JsValue> {
        let request = self
            .0
            .request_metadata()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        match request {
            Some(metadata) => json(&metadata, MAX_BYTES),
            None => bytes(&[], MAX_BYTES),
        }
    }

    /// Private service arguments. Send only to the configured trusted service.
    #[wasm_bindgen(js_name = privateRequest)]
    pub fn private_request(&self) -> Result<Uint8Array, JsValue> {
        let request = self
            .0
            .request()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        bytes(
            request
                .as_ref()
                .and_then(|value| value.private_payload())
                .unwrap_or_default(),
            MAX_PRIVATE_REQUEST,
        )
    }

    /// Exact public transaction binding for pending submit and observe requests, or empty bytes.
    #[wasm_bindgen(js_name = transactionRequest)]
    pub fn transaction_request(&self) -> Result<Uint8Array, JsValue> {
        let request = self
            .0
            .request()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        match request.as_ref().and_then(|value| value.transaction()) {
            Some(transaction) => json(&transaction_request(transaction), MAX_WIRE_MESSAGE),
            None => bytes(&[], MAX_WIRE_MESSAGE),
        }
    }

    pub fn complete(
        &mut self,
        request_id: &str,
        reply: &Uint8Array,
        intent_sha256: Option<String>,
    ) -> Result<Uint8Array, JsValue> {
        let id = request_id
            .parse::<u64>()
            .ok()
            .filter(|id| *id > 0 && id.to_string() == request_id)
            .ok_or_else(|| JsValue::from(ffi::INVALID_RESPONSE))?;
        let pending = self.0.status();
        if pending["requestId"].as_str() != Some(request_id) {
            return Err(JsValue::from(ffi::INVALID_RESPONSE));
        }
        check_intent(pending["intentSha256"].as_str(), intent_sha256.as_deref())
            .map_err(JsValue::from)?;
        let wire = input(reply, MAX_WIRE_MESSAGE)?;
        let reply =
            decode_reply(&wire, host_time()).map_err(|_| JsValue::from(ffi::INVALID_RESPONSE))?;
        let status = self
            .0
            .complete(id, reply)
            .map_err(|_| JsValue::from(ffi::INVALID_RESPONSE))?;
        json(&status, MAX_BYTES)
    }

    /// Private host context for reloading the attempt after a worker restart.
    #[wasm_bindgen(js_name = recoveryContext)]
    pub fn recovery_context(&self) -> Result<Uint8Array, JsValue> {
        let context = self
            .0
            .recovery_context()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        bytes(context, MAX_RECOVERY_CONTEXT)
    }

    /// The exact contract state from the verified finalized receipt.
    #[wasm_bindgen(js_name = receiptState)]
    pub fn receipt_state(&self) -> Result<Uint8Array, JsValue> {
        let state = self
            .0
            .receipt_state()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        bytes(&state, MAX_RECEIPT_STATE)
    }

    /// Decode one root cell from the Rust client's verified receipt snapshot.
    #[wasm_bindgen(js_name = receiptCell)]
    pub fn receipt_cell(
        &self,
        request: &Uint8Array,
        plan: &Uint8Array,
    ) -> Result<Uint8Array, JsValue> {
        self.receipt_read(request, plan, collection_ffi::noctium_ledger_cell_get)
    }

    /// Look up one map value in the Rust client's verified receipt snapshot.
    #[wasm_bindgen(js_name = receiptMapLookup)]
    pub fn receipt_map_lookup(
        &self,
        request: &Uint8Array,
        plan: &Uint8Array,
    ) -> Result<Uint8Array, JsValue> {
        self.receipt_read(request, plan, collection_ffi::noctium_ledger_map_lookup)
    }

    pub fn detachable(&self) -> bool {
        self.0.detachable()
    }
}

impl BrowserClient {
    fn receipt_read(
        &self,
        request: &Uint8Array,
        plan: &Uint8Array,
        read: unsafe extern "C" fn(
            *const u8,
            usize,
            *const u8,
            usize,
            *const u8,
            usize,
            *mut u64,
        ) -> i32,
    ) -> Result<Uint8Array, JsValue> {
        let request = input(request, MAX_DESCRIPTOR)?;
        let plan = input(plan, MAX_BYTES)?;
        let state = self
            .0
            .receipt_state()
            .map_err(|_| JsValue::from(ffi::INVALID_STATE))?;
        let mut token = 0;
        // All three slices stay alive through this synchronous call.
        crate::status(unsafe {
            read(
                request.as_ptr(),
                request.len(),
                plan.as_ptr(),
                plan.len(),
                state.as_ptr(),
                state.len(),
                &mut token,
            )
        })?;
        crate::ResultAccess {
            length: native_ffi::noctium_native_result_length,
            copy: native_ffi::noctium_native_result_copy,
            free: native_ffi::noctium_native_result_free,
        }
        .take(token)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wallet_replies_must_name_the_pending_intent() {
        let digest = "a".repeat(64);
        assert_eq!(
            check_intent(Some(&digest), None),
            Err(native_ffi::MISSING_INTENT_SHA256)
        );
        assert_eq!(
            check_intent(Some(&digest), Some(&"b".repeat(64))),
            Err(native_ffi::INTENT_SHA256_MISMATCH)
        );
        assert_eq!(check_intent(Some(&digest), Some(&digest)), Ok(()));
        assert_eq!(
            check_intent(None, Some(&digest)),
            Err(ffi::INVALID_RESPONSE)
        );
        assert_eq!(check_intent(None, None), Ok(()));
    }

    #[test]
    fn a_receipt_state_has_the_contract_state_limit() {
        let mut state = vec![0; MAX_BYTES + 1];
        assert_eq!(check_length(&state, MAX_RECEIPT_STATE), Ok(()));
        state.resize(native_ffi::MAX_CONTRACT_STATE_BYTES, 0);
        assert_eq!(check_length(&state, MAX_RECEIPT_STATE), Ok(()));
        state.push(0);
        assert_eq!(check_length(&state, MAX_RECEIPT_STATE), Err(ffi::LIMIT));
    }
}
