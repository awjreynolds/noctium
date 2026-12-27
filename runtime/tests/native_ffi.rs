//! Native proof ABI phase A. Real fixtures are supplied by the host, never embedded.
#[path = "common/parameters.rs"]
mod parameters;
use futures::executor::block_on;
use noctium_runtime::{
    artifacts::{self, Manifest, Role},
    native_ffi::*,
    profile,
    zkir::IrSource,
};
use parameters::TestParameters;
use rand::RngCore;
use serde_json::{Value, json};
use serialize::tagged_serialize;
use std::{
    fs,
    path::{Path, PathBuf},
    ptr,
};
use transient_crypto::proofs::Zkir;
fn coins() -> [u8; 32] {
    let mut bytes = [0; 32];
    rand::rngs::OsRng.fill_bytes(&mut bytes);
    bytes
}
unsafe fn bytes(token: u64, private: bool) -> Vec<u8> {
    let mut len = 0;
    assert_eq!(
        unsafe {
            if private {
                noctium_native_private_length(token, &mut len)
            } else {
                noctium_native_result_length(token, &mut len)
            }
        },
        OK
    );
    let mut out = vec![0; len];
    let mut written = 99;
    assert_eq!(
        unsafe {
            if private {
                noctium_native_private_copy(token, out.as_mut_ptr(), len, &mut written)
            } else {
                noctium_native_result_copy(token, out.as_mut_ptr(), len, &mut written)
            }
        },
        OK
    );
    assert_eq!(len, written);
    out
}
fn status(s: u64) -> Value {
    unsafe {
        let mut t = 0;
        assert_eq!(noctium_native_advance(s, &mut t), OK);
        let v = serde_json::from_slice(&bytes(t, false)).unwrap();
        assert_eq!(noctium_native_result_free(t), OK);
        v
    }
}
fn reply(request: &Value) -> Value {
    json!({"abiVersion":1,"requestId":request["requestId"],"operation":request["operation"],"capability":request["capability"],"profile":request["profile"]})
}
unsafe fn begin(
    desc: &Value,
    private: &[u8],
    chain_parameters: &[u8],
    parameters: &[u8],
) -> (i32, u64) {
    let d = serde_json::to_vec(desc).unwrap();
    let seed = coins();
    let mut out = 99;
    let code = unsafe {
        noctium_native_begin(
            d.as_ptr(),
            d.len(),
            private.as_ptr(),
            private.len(),
            chain_parameters.as_ptr(),
            chain_parameters.len(),
            parameters.as_ptr(),
            parameters.len(),
            seed.as_ptr(),
            32,
            &mut out,
        )
    };
    (code, out)
}
unsafe fn resume(session: u64, reply: &Value, response: &[u8]) -> (i32, u64) {
    let m = serde_json::to_vec(reply).unwrap();
    let mut t = 99;
    let code = unsafe {
        noctium_native_resume(
            session,
            m.as_ptr(),
            m.len(),
            response.as_ptr(),
            response.len(),
            &mut t,
        )
    };
    (code, t)
}
#[test]
fn forged_tokens_nulls_and_foreign_token_classes_reject() {
    unsafe {
        let mut token = 99;
        let mut size = 99;
        assert_eq!(
            noctium_native_begin(
                ptr::null(),
                0,
                ptr::null(),
                0,
                ptr::null(),
                0,
                ptr::null(),
                0,
                ptr::null(),
                0,
                &mut token
            ),
            INVALID_ARGUMENT
        );
        assert_eq!(token, 0);
        assert_eq!(noctium_native_advance(1, &mut token), INVALID_HANDLE);
        assert_eq!(token, 0);
        assert_eq!(noctium_native_advance(1, ptr::null_mut()), INVALID_ARGUMENT);
        assert_eq!(noctium_native_result_length(1, &mut size), INVALID_HANDLE);
        assert_eq!(size, 0);
        assert_eq!(noctium_native_private_length(1, &mut size), INVALID_HANDLE);
        assert_eq!(noctium_native_cancel(1), INVALID_HANDLE);
        assert_eq!(noctium_native_free(1), INVALID_HANDLE);
        assert_eq!(noctium_native_result_free(1), INVALID_HANDLE);
        assert_eq!(noctium_native_private_free(1), INVALID_HANDLE);
    }
}
fn descriptor(bundle: &Path, manifest_sha256: &str) -> Value {
    json!({
        "abiVersion": 1,
        "profile": profile::NAME,
        "bundleDirectory": bundle,
        "trustedManifestSha256": manifest_sha256,
        "proofParametersSha256": std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS_SHA256").unwrap(),
        "k": 9,
        "ttl": 2_000_000_000u64,
        "proofServiceCapability": "host.prover",
        "maxResponseBytes": MAX_BYTES
    })
}
struct BundleCopy {
    root: PathBuf,
    manifest: Manifest,
}
impl BundleCopy {
    fn new(source: &Path) -> Self {
        let manifest: Manifest =
            serde_json::from_slice(&fs::read(source.join("manifest.json")).unwrap()).unwrap();
        let root =
            std::env::temp_dir().join(format!("noctium-ffi-{}", rand::rngs::OsRng.next_u64()));
        fs::create_dir(&root).unwrap();
        let root = fs::canonicalize(root).unwrap();
        for entry in &manifest.entries {
            let path = root.join(&entry.path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::copy(source.join(&entry.path), path).unwrap();
        }
        Self { root, manifest }
    }
    fn read(&self, role: Role) -> Vec<u8> {
        let mut entries = self.manifest.entries.iter();
        let entry = entries.find(|entry| entry.role == role).unwrap();
        fs::read(self.root.join(&entry.path)).unwrap()
    }
    fn descriptor_with(&mut self, role: Role, key: &[u8]) -> Value {
        let mut entries = self.manifest.entries.iter_mut();
        let entry = entries.find(|entry| entry.role == role).unwrap();
        entry.size = key.len() as u64;
        entry.sha256 = artifacts::digest(key);
        fs::write(self.root.join(&entry.path), key).unwrap();
        let manifest = artifacts::manifest_bytes(&self.manifest).unwrap();
        fs::write(self.root.join("manifest.json"), &manifest).unwrap();
        descriptor(&self.root, &artifacts::digest(&manifest))
    }
}
impl Drop for BundleCopy {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.root).expect("remove the copied bundle");
    }
}
#[test]
#[ignore = "requires the PrivateClaim bundle, its private config and the K9 parameters"]
fn keys_made_with_other_parameters_are_refused_before_a_payload_exists() {
    let private = fs::read(std::env::var("NOCTIUM_TEST_PRIVATE_CONFIG").unwrap()).unwrap();
    let parameters = fs::read(std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS").unwrap()).unwrap();
    let chain = include_bytes!("fixtures/ledger-parameters/development.params");
    let source = std::env::var("NOCTIUM_TEST_BUNDLE").unwrap();
    let mut copy = BundleCopy::new(Path::new(&source));
    let circuit = IrSource::load(copy.read(Role::Circuit).as_slice()).unwrap();
    let (prover, verifier) = block_on(circuit.keygen(&TestParameters)).unwrap();
    let mut others = [
        (Role::ProverKey, Vec::new()),
        (Role::VerifierKey, Vec::new()),
    ];
    tagged_serialize(&prover, &mut others[0].1).unwrap();
    tagged_serialize(&verifier, &mut others[1].1).unwrap();
    let own = copy.read(Role::ProverKey);
    let mut accepted = copy.descriptor_with(Role::ProverKey, &own);
    unsafe {
        for (role, other) in others {
            let own = copy.read(role);
            assert_ne!(other, own);
            let refused = copy.descriptor_with(role, &other);
            assert_eq!(
                begin(&refused, &private, chain, &parameters),
                (INVALID_ARGUMENT, 0),
                "{role:?}"
            );
            accepted = copy.descriptor_with(role, &own);
        }
        let (code, session) = begin(&accepted, &private, chain, &parameters);
        assert_eq!(code, OK);
        let mut payload = 0;
        assert_eq!(noctium_native_private_request(session, &mut payload), OK);
        let payload = bytes(payload, true);
        assert!(payload.windows(own.len()).any(|part| part == own));
        assert_eq!(noctium_native_free(session), OK);
    }
}
#[test]
#[ignore = "requires independently authenticated retained claim bundle, private config and SRS"]
fn real_native_pull_resume_rejects_crossed_duplicate_corrupt_and_cancelled_replies() {
    let private = fs::read(std::env::var("NOCTIUM_TEST_PRIVATE_CONFIG").unwrap()).unwrap();
    let parameters = fs::read(std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS").unwrap()).unwrap();
    let chain = include_bytes!("fixtures/ledger-parameters/development.params");
    let desc = descriptor(
        Path::new(&std::env::var("NOCTIUM_TEST_BUNDLE").unwrap()),
        &std::env::var("NOCTIUM_TEST_MANIFEST_SHA256").unwrap(),
    );
    unsafe {
        for field in ["profile", "trustedManifestSha256", "proofParametersSha256"] {
            let mut bad = desc.clone();
            bad[field] = json!("0".repeat(64));
            assert_eq!(begin(&bad, &[], chain, &parameters), (INVALID_ARGUMENT, 0));
        }
        assert_eq!(
            begin(&desc, b"SENTINEL_PRIVATE_VALUE", chain, &parameters),
            (INVALID_ARGUMENT, 0)
        );
        let (code, a) = begin(&desc, &private, chain, &parameters);
        assert_eq!(code, OK);
        let (code, b) = begin(&desc, &private, chain, &parameters);
        assert_eq!(code, OK);
        let req = status(a);
        assert_eq!(status(a), req);
        let other = status(b);
        assert_ne!(req["requestId"], other["requestId"]);
        let mut payload = 0;
        assert_eq!(noctium_native_private_request(a, &mut payload), OK);
        let mut len = 0;
        assert_eq!(
            noctium_native_result_length(payload, &mut len),
            INVALID_HANDLE
        );
        let private_payload = bytes(payload, true);
        let bundle = std::env::var("NOCTIUM_TEST_BUNDLE").unwrap();
        let prover_key =
            fs::read(std::path::Path::new(&bundle).join("keys/entrypoint.prover")).unwrap();
        assert!(
            private_payload
                .windows(prover_key.len())
                .any(|part| part == prover_key)
        );
        assert!(private_payload.len() < MAX_BYTES);
        let mut extra_private = Vec::new();
        for _ in 0..15 {
            let mut token = 0;
            assert_eq!(noctium_native_private_request(a, &mut token), OK);
            extra_private.push(token);
        }
        let mut limited = 99;
        assert_eq!(noctium_native_private_request(a, &mut limited), LIMIT);
        assert_eq!(limited, 0);
        for token in extra_private {
            assert_eq!(noctium_native_private_free(token), OK);
        }
        let mut extra_results = Vec::new();
        for _ in 0..64 {
            let mut token = 0;
            assert_eq!(noctium_native_advance(a, &mut token), OK);
            extra_results.push(token);
        }
        assert_eq!(noctium_native_advance(a, &mut limited), LIMIT);
        assert_eq!(limited, 0);
        for token in extra_results {
            assert_eq!(noctium_native_result_free(token), OK);
        }
        assert_eq!(status(a), req);
        let mut written = 99;
        let mut small = [7; 1];
        assert_eq!(
            noctium_native_private_copy(payload, small.as_mut_ptr(), 1, &mut written),
            BUFFER_TOO_SMALL
        );
        assert_eq!(written, 0);
        assert_eq!(small, [7]);
        let seed = coins();
        let mut response_token = 99;
        assert_eq!(
            noctium_native_local_prove(payload, seed.as_ptr(), 32, &mut response_token),
            OK
        );
        let response = bytes(response_token, false);
        assert_eq!(
            noctium_native_private_length(response_token, &mut len),
            INVALID_HANDLE
        );
        assert_eq!(noctium_native_result_free(response_token), OK);
        let mut out = 99;
        assert_eq!(
            noctium_native_local_prove(payload, seed.as_ptr(), 32, &mut out),
            INVALID_STATE
        );
        assert_eq!(out, 0);
        let m = reply(&req);
        for field in [
            "requestId",
            "operation",
            "capability",
            "profile",
            "abiVersion",
            "unknown",
        ] {
            let mut wrong = m.clone();
            wrong[field] = if field == "requestId" {
                other[field].clone()
            } else if field == "abiVersion" {
                json!(2)
            } else {
                json!("wrong")
            };
            assert_eq!(resume(a, &wrong, &response), (INVALID_RESPONSE, 0));
            assert_eq!(status(a), req);
        }
        assert_eq!(resume(b, &m, &response), (INVALID_RESPONSE, 0));
        assert_eq!(resume(b, &reply(&other), &response), (INVALID_RESPONSE, 0));
        assert_eq!(resume(a, &m, b"malformed"), (INVALID_RESPONSE, 0));
        let mut damaged = response.clone();
        *damaged.last_mut().unwrap() ^= 1;
        assert_eq!(resume(a, &m, &damaged), (INVALID_RESPONSE, 0));
        assert_eq!(resume(a, &m, &vec![0; MAX_BYTES + 1]), (LIMIT, 0));
        assert_eq!(status(a), req);
        let gate = std::sync::Arc::new(std::sync::Barrier::new(3));
        let workers = (0..2)
            .map(|_| {
                let gate = gate.clone();
                let metadata = m.clone();
                let response = response.clone();
                std::thread::spawn(move || {
                    gate.wait();
                    resume(a, &metadata, &response)
                })
            })
            .collect::<Vec<_>>();
        gate.wait();
        let results = workers
            .into_iter()
            .map(|w| w.join().unwrap())
            .collect::<Vec<_>>();
        assert_eq!(results.iter().filter(|(code, _)| *code == OK).count(), 1);
        assert_eq!(
            results
                .iter()
                .filter(|(code, token)| *code == INVALID_STATE && *token == 0)
                .count(),
            1
        );
        let finished = results.into_iter().find(|(code, _)| *code == OK).unwrap().1;
        let complete: Value = serde_json::from_slice(&bytes(finished, false)).unwrap();
        assert_eq!(complete["status"], "proved");
        assert_eq!(complete["funded"], false);
        assert_eq!(complete["submitted"], false);
        let encoded = hex::decode(complete["publicIntentHex"].as_str().unwrap()).unwrap();
        let mut reader = encoded.as_slice();
        let _: noctium_runtime::proof::PublicProvedNativeIntent =
            serialize::tagged_deserialize(&mut reader).unwrap();
        assert!(reader.is_empty());
        assert_eq!(
            noctium_runtime::artifacts::digest(&encoded),
            complete["publicIntentSha256"]
        );
        assert_eq!(status(a), complete);
        assert_eq!(resume(a, &m, &response), (INVALID_STATE, 0));
        assert_eq!(noctium_native_cancel(a), INVALID_STATE);
        assert_eq!(
            noctium_native_private_length(payload, &mut len),
            INVALID_HANDLE
        );
        assert_eq!(noctium_native_private_free(payload), INVALID_HANDLE);
        assert_eq!(noctium_native_result_free(finished), OK);
        assert_eq!(noctium_native_result_free(finished), INVALID_HANDLE);
        let mut revoked = 0;
        assert_eq!(noctium_native_private_request(b, &mut revoked), OK);
        assert_eq!(noctium_native_cancel(b), OK);
        assert_eq!(
            noctium_native_private_length(revoked, &mut len),
            INVALID_HANDLE
        );
        assert_eq!(resume(b, &reply(&other), &response), (INVALID_STATE, 0));
        assert_eq!(noctium_native_cancel(b), INVALID_STATE);
        assert_eq!(noctium_native_free(a), OK);
        assert_eq!(noctium_native_free(a), INVALID_HANDLE);
        assert_eq!(noctium_native_free(b), OK);
        let (code, c) = begin(&desc, &private, chain, &parameters);
        assert_eq!(code, OK);
        assert_eq!(noctium_native_cancel(c), OK);
        assert_eq!(noctium_native_private_request(c, &mut out), INVALID_STATE);
        assert_eq!(noctium_native_free(c), OK);
        let (code, c) = begin(&desc, &private, chain, &parameters);
        assert_eq!(code, OK);
        assert_eq!(noctium_native_private_request(c, &mut out), OK);
        assert_eq!(noctium_native_private_free(out), OK);
        assert_eq!(noctium_native_private_free(out), INVALID_HANDLE);
        assert_eq!(noctium_native_free(c), OK);
        println!(
            "native_ffi_profile={} payload={} response={} attached={} positive_and_adversarial=true",
            profile::NAME,
            private_payload.len(),
            response.len(),
            encoded.len()
        );
    }
}
