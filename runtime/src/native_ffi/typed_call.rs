use super::*;

#[cfg(feature = "localnet")]
use crate::assembly::continuation::{Material, prepare_and_prove};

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

pub struct PendingCall {
    pub proved: crate::proof::ProvedIntent,
    pub policy: crate::client::NetworkPolicy,
    pub height: u64,
    pub block: String,
    pub(super) summary: Vec<u8>,
}

pub fn take_prepared_call(token: u64) -> Result<PendingCall, i32> {
    registry(|r| r.typed_calls.remove(&token).ok_or(INVALID_HANDLE))
}

#[cfg_attr(not(target_family = "wasm"), unsafe(no_mangle))]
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
    guard(|| {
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
            let request: Request = serde_json::from_slice(unsafe {
                input(descriptor, descriptor_len, MAX_DESCRIPTOR)?
            })
            .map_err(|_| INVALID_ARGUMENT)?;
            if request.abi_version != 1 || !crate::client::canonical_hash(&request.caller.address) {
                return Err(INVALID_ARGUMENT);
            }
            let arguments = unsafe { input(arguments, arguments_len, MAX_BYTES)? };
            crate::aggregates::validate_call_arguments(arguments).map_err(|_| INVALID_ARGUMENT)?;
            let args = serde_json::from_slice(arguments).map_err(|_| INVALID_ARGUMENT)?;
            let caller = ContractAddress(HashOutput(
                hex::decode(&request.caller.address)
                    .map_err(|_| INVALID_ARGUMENT)?
                    .try_into()
                    .map_err(|_| INVALID_ARGUMENT)?,
            ));
            let child_parameters = if callee_len == 0 {
                None
            } else {
                Some(unsafe { input(callee_srs, callee_len, TrustedParameters::MAX_BYTES)? })
            };
            let parent = request
                .caller
                .material(unsafe { input(caller_srs, caller_len, TrustedParameters::MAX_BYTES)? })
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
                &args,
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
                        child_parameters
                            .ok_or_else(|| anyhow::anyhow!("missing callee parameters"))?,
                    )?;
                    anyhow::ensure!(
                        material.bundle.entry_name()?.rsplit('.').next() == Some(method),
                        "wrong method"
                    );
                    Ok(material)
                },
            ))
            .map_err(|_| INVALID_STATE)?;
            let summary = encoded(
                json!({"abiVersion":1,"outputs":outputs,"height":snapshot.height,
                "block":snapshot.finalized_hash,"calls":proved.native().actions.len()}),
            )?;
            registry(|r| {
                if r.live_contexts() >= MAX_SESSIONS {
                    return Err(LIMIT);
                }
                let id = r.token()?;
                r.typed_calls.insert(
                    id,
                    PendingCall {
                        proved,
                        policy: request.policy,
                        height: snapshot.height,
                        block: snapshot.finalized_hash,
                        summary,
                    },
                );
                unsafe { out_session.write(id) };
                Ok(())
            })
        }
    })
}

#[cfg(all(test, feature = "localnet"))]
#[test]
fn call_buffers_reject_ambiguous_inputs_before_loading_material() {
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
