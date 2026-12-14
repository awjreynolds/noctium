use noctium_runtime::ffi::*;

#[test]
fn old_profiles_reject_staged_upload_without_changing_the_abi() {
    assert_eq!(noctium_runtime_abi_version(), 1);
    if !cfg!(feature = "zkir-330") {
        let mut upload = 99;
        assert_eq!(
            unsafe { noctium_upload_begin(UPLOAD_BEGIN, 0, 1, [0u8; 32].as_ptr(), &mut upload) },
            INVALID_ARGUMENT
        );
        assert_eq!(upload, 0);
        assert_eq!(noctium_upload_free(1), INVALID_ARGUMENT);
    }
}

#[cfg(feature = "zkir-330")]
mod continuation {
    use super::*;
    use noctium_runtime::profile;
    use serde_json::{Value as Json, json};
    use sha2::{Digest, Sha256};

    fn envelope(private: bool) -> Json {
        let mut parameters = Vec::new();
        serialize::tagged_serialize(&ledger::structure::INITIAL_PARAMETERS, &mut parameters)
            .unwrap();
        let inputs = if private {
            json!([{"name":"payload","type":"OpaqueBytes","visibility":"private"}])
        } else {
            json!([])
        };
        let mut envelope = json!({
            "abiVersion":1,
            "profile":profile::ABI,
            "plan":{
                "schemaVersion":1,
                "target":profile::NAME,
                "targetProfile":profile::target_json(),
                "entrypoint":"stagedUpload",
                "circuit":{"inputs":inputs,"outputs":[]},
                "state":[],"reads":[],"operations":[]
            },
            "publicInputs":{},"state":{},
            "ledgerParametersHex":hex::encode(parameters),
            "address":"00".repeat(32),
            "circuit":{
                "version":{"major":3,"minor":3},
                "inputs":[],"outputs":[],"instructions":[],
                "do_communications_commitment":true
            }
        });
        if private {
            envelope["plan"]["opaqueBytesCodec"] = json!("suffix-01-v1");
        }
        envelope
    }

    fn digest(bytes: &[u8]) -> [u8; 32] {
        Sha256::digest(bytes).into()
    }

    fn open(purpose: u32, session: u64, bytes: &[u8]) -> u64 {
        let mut upload = 0;
        assert_eq!(
            unsafe {
                noctium_upload_begin(
                    purpose,
                    session,
                    bytes.len(),
                    digest(bytes).as_ptr(),
                    &mut upload,
                )
            },
            OK
        );
        assert_ne!(upload, 0);
        upload
    }

    fn append(upload: u64, bytes: &[u8]) {
        for (index, chunk) in bytes.chunks(700_000).enumerate() {
            assert_eq!(
                unsafe {
                    noctium_upload_append(upload, index * 700_000, chunk.as_ptr(), chunk.len())
                },
                OK
            );
        }
    }

    fn take_result(result: u64) -> Json {
        let mut length = 0;
        assert_eq!(unsafe { noctium_result_length(result, &mut length) }, OK);
        let mut bytes = vec![0; length];
        let mut written = 0;
        assert_eq!(
            unsafe { noctium_result_copy(result, bytes.as_mut_ptr(), length, &mut written) },
            OK
        );
        assert_eq!(written, length);
        assert_eq!(noctium_result_free(result), OK);
        serde_json::from_slice(&bytes).unwrap()
    }

    fn begin_waiting() -> u64 {
        let bytes = serde_json::to_vec(&envelope(true)).unwrap();
        let (mut session, mut result) = (0, 0);
        assert_eq!(
            unsafe {
                noctium_session_begin(bytes.as_ptr(), bytes.len(), &mut session, &mut result)
            },
            OK
        );
        assert_eq!(take_result(result)["status"], "ready");
        assert_eq!(unsafe { noctium_session_advance(session, &mut result) }, OK);
        assert_eq!(take_result(result)["request"]["name"], "payload");
        session
    }

    #[test]
    fn staged_begin_requires_order_digest_and_exact_local_profile() {
        let mut bytes = serde_json::to_vec(&envelope(false)).unwrap();
        bytes.resize(MAX_INPUT_BYTES + 17, b' ');
        let (mut session, mut result) = (99, 99);
        assert_eq!(
            unsafe {
                noctium_session_begin(bytes.as_ptr(), bytes.len(), &mut session, &mut result)
            },
            INVALID_ARGUMENT
        );
        assert_eq!((session, result), (0, 0));

        let upload = open(UPLOAD_BEGIN, 0, &bytes);
        result = 99;
        assert_eq!(
            unsafe { noctium_session_begin_uploaded(upload, std::ptr::null_mut(), &mut result) },
            INVALID_ARGUMENT
        );
        assert_eq!(result, 0);
        session = 99;
        assert_eq!(
            unsafe { noctium_session_begin_uploaded(upload, &mut session, std::ptr::null_mut()) },
            INVALID_ARGUMENT
        );
        assert_eq!(session, 0);
        assert_eq!(
            unsafe { noctium_session_begin_uploaded(upload, &mut session, &mut result) },
            INVALID_STATE
        );
        assert_eq!(
            unsafe { noctium_upload_append(upload, 1, bytes.as_ptr(), 1) },
            INVALID_STATE
        );
        let first = 700_000;
        assert_eq!(
            unsafe { noctium_upload_append(upload, 0, bytes.as_ptr(), first) },
            OK
        );
        assert_eq!(
            unsafe { noctium_upload_append(upload, 0, bytes.as_ptr(), 1) },
            INVALID_STATE
        );
        assert_eq!(
            unsafe { noctium_upload_append(upload, first + 1, bytes.as_ptr(), 1) },
            INVALID_STATE
        );
        assert_eq!(
            unsafe {
                noctium_upload_append(upload, first, bytes[first..].as_ptr(), bytes.len() - first)
            },
            OK
        );
        assert_eq!(
            unsafe { noctium_session_begin_uploaded(upload, &mut session, &mut result) },
            OK
        );
        assert_eq!(take_result(result)["status"], "ready");
        assert_eq!(noctium_upload_free(upload), INVALID_HANDLE);
        assert_eq!(noctium_session_free(session), OK);

        let mut wrong_digest = [0u8; 32];
        if wrong_digest == digest(&bytes) {
            wrong_digest[0] = 1;
        }
        let mut bad_upload = 0;
        assert_eq!(
            unsafe {
                noctium_upload_begin(
                    UPLOAD_BEGIN,
                    0,
                    bytes.len(),
                    wrong_digest.as_ptr(),
                    &mut bad_upload,
                )
            },
            OK
        );
        append(bad_upload, &bytes);
        assert_eq!(
            unsafe { noctium_session_begin_uploaded(bad_upload, &mut session, &mut result) },
            INVALID_RESPONSE
        );
        assert_eq!(noctium_upload_free(bad_upload), OK);

        for change in ["profile", "minor"] {
            let mut invalid = envelope(false);
            if change == "profile" {
                invalid["profile"] = json!("midnight-ledger-9-zkir-3.2.1");
            } else {
                invalid["circuit"]["version"]["minor"] = json!(2);
            }
            let bytes = serde_json::to_vec(&invalid).unwrap();
            let upload = open(UPLOAD_BEGIN, 0, &bytes);
            append(upload, &bytes);
            assert_eq!(
                unsafe { noctium_session_begin_uploaded(upload, &mut session, &mut result) },
                INVALID_ARGUMENT
            );
            assert_eq!(noctium_upload_free(upload), OK);
        }
    }

    #[test]
    fn staged_private_resume_binds_session_and_cancellation_releases_quota() {
        let session = begin_waiting();
        let response = json!({
            "abiVersion":1,
            "requestId":1,
            "value":{"kind":"opaqueBytes","values":vec![0u8; 1_048_576]}
        });
        let bytes = serde_json::to_vec(&response).unwrap();
        assert!(bytes.len() > MAX_INPUT_BYTES);
        let mut result = 99;
        assert_eq!(
            unsafe { noctium_session_resume(session, bytes.as_ptr(), bytes.len(), &mut result) },
            INVALID_ARGUMENT
        );
        assert_eq!(result, 0);
        let upload = open(UPLOAD_RESUME, session, &bytes);
        append(upload, &bytes);
        assert_eq!(
            unsafe { noctium_session_begin_uploaded(upload, &mut 0, &mut result) },
            INVALID_ARGUMENT
        );
        assert_eq!(
            unsafe { noctium_session_resume_uploaded(u64::MAX, upload, &mut result) },
            INVALID_ARGUMENT
        );
        assert_eq!(
            unsafe { noctium_session_resume_uploaded(session, upload, &mut result) },
            OK
        );
        assert_eq!(take_result(result)["status"], "ready");
        assert_eq!(noctium_upload_free(upload), INVALID_HANDLE);
        assert_eq!(unsafe { noctium_session_cancel(session, &mut result) }, OK);
        assert_eq!(take_result(result)["status"], "cancelled");
        assert_eq!(noctium_session_free(session), OK);

        let waiting = begin_waiting();
        let mut partial = 0;
        assert_eq!(
            unsafe {
                noctium_upload_begin(
                    UPLOAD_RESUME,
                    waiting,
                    MAX_STAGED_JSON_BYTES,
                    [0u8; 32].as_ptr(),
                    &mut partial,
                )
            },
            OK
        );
        assert_eq!(
            unsafe { noctium_upload_append(partial, 0, b"{".as_ptr(), 1) },
            OK
        );
        assert_eq!(unsafe { noctium_session_cancel(waiting, &mut result) }, OK);
        take_result(result);
        assert_eq!(noctium_upload_free(partial), INVALID_HANDLE);
        assert_eq!(noctium_session_free(waiting), OK);

        let mut first = 0;
        let mut second = 0;
        let mut denied = 99;
        for output in [&mut first, &mut second] {
            assert_eq!(
                unsafe {
                    noctium_upload_begin(
                        UPLOAD_BEGIN,
                        0,
                        MAX_STAGED_JSON_BYTES,
                        [0u8; 32].as_ptr(),
                        output,
                    )
                },
                OK
            );
        }
        assert_eq!(
            unsafe { noctium_upload_begin(UPLOAD_BEGIN, 0, 1, [0u8; 32].as_ptr(), &mut denied,) },
            LIMIT
        );
        assert_eq!(denied, 0);
        assert_eq!(noctium_upload_free(first), OK);
        assert_eq!(
            unsafe { noctium_upload_begin(UPLOAD_BEGIN, 0, 1, [0u8; 32].as_ptr(), &mut denied) },
            OK
        );
        assert_eq!(noctium_upload_free(denied), OK);
        assert_eq!(noctium_upload_free(second), OK);
    }
}
