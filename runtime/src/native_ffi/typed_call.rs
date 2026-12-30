use super::buffers::output;
#[cfg(feature = "localnet")]
use super::buffers::{RawInput, encoded, input};
#[cfg(all(test, feature = "localnet"))]
use super::buffers::{copy, noctium_native_result_free};
#[cfg(feature = "localnet")]
use super::registry::Work;
use super::registry::registry;
#[cfg(all(test, feature = "localnet"))]
use super::session::{noctium_native_advance, noctium_native_free, noctium_native_private_request};
use super::slots::PendingCall;
#[cfg(all(test, feature = "localnet"))]
use super::status::OK;
#[cfg(feature = "localnet")]
use super::status::{INTERNAL, INVALID_ARGUMENT, LIMIT, MAX_BYTES, MAX_DESCRIPTOR, MAX_SESSIONS};
use super::status::{INVALID_HANDLE, INVALID_STATE};
use crate::abi_guard::guard;
#[cfg(feature = "localnet")]
use crate::{
    artifacts,
    assembly::continuation::{Material, prepare_and_prove},
    proof::{PrivateCallResult, SecretInputs, TrustedParameters},
};
#[cfg(feature = "localnet")]
use base_crypto::hash::HashOutput;
#[cfg(feature = "localnet")]
use coin_structure::contract::ContractAddress;
#[cfg(feature = "localnet")]
use futures::executor::block_on;
#[cfg(feature = "localnet")]
use serde::Deserialize;
#[cfg(feature = "localnet")]
use serde_json::json;
#[cfg(all(test, feature = "localnet"))]
use std::collections::BTreeMap;
#[cfg(feature = "localnet")]
use std::{path::PathBuf, time::Duration};

#[cfg(feature = "localnet")]
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Operation {
    address: String,
    bundle_directory: PathBuf,
    trusted_manifest_sha256: String,
    proof_parameters_sha256: String,
}

#[cfg(feature = "localnet")]
impl Operation {
    fn material(&self, bytes: &[u8]) -> anyhow::Result<Material> {
        let bundle =
            artifacts::verify(&self.bundle_directory, Some(&self.trusted_manifest_sha256))?;
        let parameters = TrustedParameters::from_bytes(
            bytes,
            bundle.key_size()?.k,
            &self.proof_parameters_sha256,
        )?;
        Ok(Material { bundle, parameters })
    }
}

#[cfg(feature = "localnet")]
#[derive(Deserialize)]
#[serde(rename_all = "camelCase", deny_unknown_fields)]
struct Request {
    abi_version: u32,
    endpoint: String,
    policy: crate::client::NetworkPolicy,
    ttl: u64,
    caller: Operation,
    callee: Option<Operation>,
}

#[cfg(feature = "localnet")]
impl PendingCall {
    fn new(
        proved: crate::proof::ProvedIntent,
        policy: crate::client::NetworkPolicy,
        height: u64,
        block: String,
        outputs: PrivateCallResult,
    ) -> Result<Self, i32> {
        let summary = encoded(json!({"abiVersion":1,"height":height,"block":block,
            "calls":proved.native().actions.len()}))?;
        let outputs = outputs.encode().map_err(|_| INTERNAL)?;
        if outputs.len() > MAX_BYTES {
            return Err(LIMIT);
        }
        Ok(Self {
            proved,
            policy,
            height,
            block,
            summary,
            outputs,
        })
    }

    fn register(self) -> Result<u64, i32> {
        registry(|r| {
            if r.live_contexts() >= MAX_SESSIONS {
                return Err(LIMIT);
            }
            let id = r.token()?;
            r.insert_typed_call(id, self);
            Ok(id)
        })
    }
}

pub fn take_prepared_call(token: u64) -> Result<PendingCall, i32> {
    registry(|r| {
        let call = r.remove_typed_call(token).ok_or(INVALID_HANDLE)?;
        r.revoke_private(token);
        Ok(call)
    })
}

#[cfg(feature = "localnet")]
fn prepare_call(
    descriptor: RawInput,
    arguments: RawInput,
    caller_srs: RawInput,
    callee_srs: RawInput,
) -> Result<PendingCall, i32> {
    let request: Request = serde_json::from_slice(unsafe {
        input(descriptor.pointer, descriptor.length, MAX_DESCRIPTOR)?
    })
    .map_err(|_| INVALID_ARGUMENT)?;
    if request.abi_version != 1 || !crate::client::canonical_hash(&request.caller.address) {
        return Err(INVALID_ARGUMENT);
    }
    let arguments = unsafe { input(arguments.pointer, arguments.length, MAX_BYTES)? };
    crate::aggregates::validate_call_arguments(arguments).map_err(|_| INVALID_ARGUMENT)?;
    let args = SecretInputs(serde_json::from_slice(arguments).map_err(|_| INVALID_ARGUMENT)?);
    let caller = ContractAddress(HashOutput(
        hex::decode(&request.caller.address)
            .map_err(|_| INVALID_ARGUMENT)?
            .try_into()
            .map_err(|_| INVALID_ARGUMENT)?,
    ));
    let child_parameters = if callee_srs.length == 0 {
        None
    } else {
        Some(unsafe {
            input(
                callee_srs.pointer,
                callee_srs.length,
                TrustedParameters::MAX_BYTES,
            )?
        })
    };
    let parent = request
        .caller
        .material(unsafe {
            input(
                caller_srs.pointer,
                caller_srs.length,
                TrustedParameters::MAX_BYTES,
            )?
        })
        .map_err(|_| INVALID_ARGUMENT)?;
    let node = crate::localnet::Node::connect(
        &request.endpoint,
        request.policy.clone(),
        Duration::from_secs(15),
        64 * 1024 * 1024,
        100_000,
    )
    .map_err(|_| INVALID_ARGUMENT)?;
    let snapshot = node.sync().map_err(|_| INVALID_STATE)?;
    let (proved, outputs) = block_on(prepare_and_prove(
        &snapshot,
        caller,
        &parent,
        &args.0,
        request.ttl,
        |target, method| {
            let operation = request
                .callee
                .as_ref()
                .ok_or_else(|| anyhow::anyhow!("missing callee"))?;
            anyhow::ensure!(
                operation.address == hex::encode(target.0.0),
                "untrusted target"
            );
            let material = operation.material(
                child_parameters.ok_or_else(|| anyhow::anyhow!("missing callee parameters"))?,
            )?;
            anyhow::ensure!(
                material.bundle.entry_name()?.rsplit('.').next() == Some(method),
                "wrong method"
            );
            Ok(material)
        },
    ))
    .map_err(|_| INVALID_STATE)?;
    PendingCall::new(
        proved,
        request.policy,
        snapshot.height,
        snapshot.finalized_hash,
        PrivateCallResult(SecretInputs(outputs)),
    )
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
#[doc = "# Safety\nInputs must stay readable for their stated lengths until return. For one `u64`, `out_session` must be writable, correctly aligned and non-overlapping with all inputs."]
pub unsafe extern "C" fn noctium_native_prepare_call(
    descriptor: *const u8,
    descriptor_len: usize,
    arguments: *const u8,
    arguments_len: usize,
    caller_srs: *const u8,
    caller_len: usize,
    callee_srs: *const u8,
    callee_len: usize,
    out_session: *mut u64,
) -> i32 {
    crate::abi_guard::ffi_guard!(guard; [descriptor, arguments, caller_srs, callee_srs, out_session] => {
        unsafe { output(out_session)? };
        #[cfg(not(feature = "localnet"))]
        {
            let _ = (
                descriptor,
                descriptor_len,
                arguments,
                arguments_len,
                caller_srs,
                caller_len,
                callee_srs,
                callee_len,
            );
            Err(INVALID_STATE)
        }
        #[cfg(feature = "localnet")]
        {
            let _work = Work::reserve()?;
            let call = prepare_call(
            RawInput {
                pointer: descriptor,
                length: descriptor_len,
            },
            RawInput {
                pointer: arguments,
                length: arguments_len,
            },
            RawInput {
                pointer: caller_srs,
                length: caller_len,
            },
            RawInput {
                pointer: callee_srs,
                length: callee_len,
            },
            )?;
            unsafe { out_session.write(call.register()?) };
            Ok(())
        }
    })
}

#[cfg(all(test, feature = "localnet"))]
#[test]
fn a_returned_value_reaches_only_the_private_handle() {
    let canary = "canary-5d1f";
    let fixture = crate::native_client::tests::proved_session();
    let policy = crate::client::NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: "0".repeat(64),
        spec_version: 1,
        transaction_version: 1,
        profile: crate::profile::NAME.into(),
        max_dust: 1,
    };
    let pending = || {
        PendingCall::new(
            crate::proof::ProvedIntent::test_unbound(fixture.call.clone()),
            policy.clone(),
            7,
            "b".repeat(64),
            PrivateCallResult(SecretInputs(BTreeMap::from([(
                "result".into(),
                json!(canary),
            )]))),
        )
        .unwrap()
        .register()
        .unwrap()
    };
    let read = |token: u64, private: bool| {
        let (mut bytes, mut written) = (vec![0; 4096], 0);
        let status = unsafe {
            copy(
                token,
                bytes.as_mut_ptr(),
                bytes.len(),
                &mut written,
                private,
            )
        };
        bytes.truncate(written);
        (status, String::from_utf8(bytes).unwrap())
    };
    let outputs = |session: u64| {
        let mut token = 0;
        assert_eq!(
            unsafe { noctium_native_private_request(session, &mut token) },
            OK
        );
        token
    };

    let session = pending();
    let mut public = 0;
    assert_eq!(unsafe { noctium_native_advance(session, &mut public) }, OK);
    let (status, summary) = read(public, false);
    assert_eq!(status, OK);
    assert!(!summary.contains(canary));
    assert_eq!(
        serde_json::from_str::<serde_json::Value>(&summary).unwrap(),
        json!({"abiVersion":1,"height":7,"block":"b".repeat(64),"calls":1})
    );
    assert_eq!(noctium_native_result_free(public), OK);

    let private = outputs(session);
    assert_eq!(read(private, false).0, INVALID_HANDLE);
    assert_eq!(
        read(private, true),
        (OK, format!(r#"{{"result":"{canary}"}}"#))
    );
    assert_eq!(noctium_native_free(session), OK);
    assert_eq!(read(private, true).0, INVALID_HANDLE);

    let session = pending();
    let private = outputs(session);
    assert!(take_prepared_call(session).is_ok());
    assert_eq!(read(private, true).0, INVALID_HANDLE);
}

#[cfg(all(test, feature = "localnet"))]
#[test]
fn call_buffers_reject_ambiguous_inputs_before_loading_material() {
    let _turn = super::tests::turn_with_the_work_slots();
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion":1, "endpoint":"", "ttl":1,
        "policy":{"networkId":"undeployed","genesis":"0".repeat(64),"specVersion":1,
                  "transactionVersion":1,"profile":crate::profile::NAME,"maxDust":1},
        "caller":{"address":"1".repeat(64),"bundleDirectory":"",
                  "trustedManifestSha256":"","proofParametersSha256":""}
    }))
    .unwrap();
    let invoke = |args: &[u8], caller_len: usize, child: *const u8, len: usize| {
        let mut token = 42;
        let status = unsafe {
            noctium_native_prepare_call(
                descriptor.as_ptr(),
                descriptor.len(),
                args.as_ptr(),
                args.len(),
                descriptor.as_ptr(),
                caller_len,
                child,
                len,
                &mut token,
            )
        };
        assert_eq!(token, 0);
        status
    };
    let absent = std::ptr::null();
    assert_eq!(invoke(br#"{"amount":"1"}"#, usize::MAX, absent, 0), LIMIT);
    assert_eq!(invoke(b"{}", usize::MAX, absent, 1), INVALID_ARGUMENT);
    assert_eq!(invoke(b"{}", 1, descriptor.as_ptr(), usize::MAX), LIMIT);
    for args in [
        br#"{"amount":"1","\u0061mount":"2"}"#.as_slice(),
        br#"{"target":{"values":[],"values":[1]}}"#,
    ] {
        assert_eq!(invoke(args, usize::MAX, absent, 0), INVALID_ARGUMENT);
    }
}
