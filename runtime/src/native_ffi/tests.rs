use super::buffers::{input, noctium_native_result_free};
use super::client::{
    ReplySlot, client_revoke, noctium_client_advance, noctium_client_command,
    noctium_client_detach, noctium_client_request, noctium_client_request_or_reply,
    noctium_client_resume, noctium_client_service_failure, noctium_client_service_free,
    noctium_client_start, noctium_client_start_from_witness, service_reply,
};
use super::contract_maintenance::{
    noctium_client_contract_maintenance_start, noctium_native_contract_maintenance_propose,
    noctium_native_contract_maintenance_submit_prepared_checked,
};
#[cfg(feature = "localnet")]
use super::contract_target::decode_bootstrap_verifier;
use super::registry::{REGISTRY, Registry, Work, registry};
use super::session::{noctium_native_cancel, noctium_native_free, proof_result};
use super::slots::{Phase, Session};
use super::status::{
    INTENT_SHA256_MISMATCH, INTERNAL, INVALID_ARGUMENT, INVALID_HANDLE, INVALID_STATE, LIMIT,
    MAX_BYTES, MAX_CONTRACT_STATE_BYTES, MAX_RESULTS, MAX_WORK, MISSING_INTENT_SHA256, OK,
    bundle_status, guard_open, noctium_native_bundle_reason,
};
use super::witness_target::noctium_native_witness_target_begin;
use crate::{abi_guard::guard, artifacts};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::sync::{Mutex, MutexGuard, PoisonError};
use zeroize::Zeroizing;

#[test]
fn bundle_reason_is_thread_local_and_cleared_before_parsing_the_next_descriptor() {
    let _turn = turn_with_the_work_slots();
    let reason = || {
        let mut bytes = [0; 64];
        let length = unsafe { noctium_native_bundle_reason(bytes.as_mut_ptr(), bytes.len()) };
        bytes[..length].to_vec()
    };
    let error = artifacts::BundleError {
        code: "invalid_abi",
        message: "internal details".into(),
    };
    assert_eq!(guard_open(|| Err(bundle_status(error))), INVALID_ARGUMENT);
    assert_eq!(reason(), b"invalid_abi");
    assert!(std::thread::spawn(reason).join().unwrap().is_empty());
    let mut byte = 42;
    assert_eq!(unsafe { noctium_native_bundle_reason(&mut byte, 1) }, 0);
    assert_eq!(byte, 42);
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion": 1, "profile": crate::profile::NAME,
        "bundleDirectory": "absent-noctium-test-bundle",
        "trustedManifestSha256": "0".repeat(64), "proofParametersSha256": "0".repeat(64),
        "k": 9, "ttl": 1,
    }))
    .unwrap();
    let mut target = 0;
    let mut result = 0;
    let open = |data: &[u8], target: &mut u64, result: &mut u64| unsafe {
        noctium_native_witness_target_begin(
            data.as_ptr(),
            data.len(),
            data.as_ptr(),
            data.len(),
            data.as_ptr(),
            data.len(),
            data.as_ptr(),
            data.len(),
            target,
            result,
        )
    };
    assert_eq!(
        open(&descriptor, &mut target, &mut result),
        INVALID_ARGUMENT
    );
    assert_eq!(reason(), b"io_error");
    assert_eq!(open(b"{}", &mut target, &mut result), INVALID_ARGUMENT);
    assert!(reason().is_empty());
}

#[test]
fn maintenance_submit_prepared_checked_clears_output_on_error() {
    let attempt = b"test-maintenance-attempt";
    let transaction = [b'0'; 63];
    let descriptor = b"{}";
    let context = b"{}";
    let mut client = u64::MAX;
    let result = unsafe {
        noctium_native_contract_maintenance_submit_prepared_checked(
            0,
            attempt.as_ptr(),
            attempt.len(),
            transaction.as_ptr(),
            transaction.len(),
            descriptor.as_ptr(),
            descriptor.len(),
            context.as_ptr(),
            context.len(),
            &mut client,
        )
    };

    #[cfg(feature = "localnet")]
    assert_eq!(result, INVALID_ARGUMENT);
    #[cfg(not(feature = "localnet"))]
    assert_eq!(result, INVALID_STATE);
    assert_eq!(client, 0);
}

#[test]
fn maintenance_proposal_abi_checks_the_request_before_any_handle() {
    let ready = br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"lock"}}"#;
    let cases: [(&[u8], i32); 7] = [
        (ready, INVALID_HANDLE),
        (
            br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"replaceVerifier","operation":"a"}}"#,
            INVALID_HANDLE,
        ),
        (
            br#"{"abiVersion":2,"ttl":1800,"action":{"kind":"lock"}}"#,
            INVALID_ARGUMENT,
        ),
        (
            br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"rotate"}}"#,
            INVALID_ARGUMENT,
        ),
        (
            br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"replaceVerifier"}}"#,
            INVALID_ARGUMENT,
        ),
        (
            br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"lock","operation":"a"}}"#,
            INVALID_ARGUMENT,
        ),
        (
            br#"{"abiVersion":1,"ttl":1800,"action":{"kind":"lock"},"key":"a"}"#,
            INVALID_ARGUMENT,
        ),
    ];
    let empty = b"{}";
    let entropy = [7u8; 32];
    for (request, status) in cases {
        let (mut proposal, mut client) = (u64::MAX, u64::MAX);
        // Tests share the runtime's two work slots, so wait while others hold them.
        let settled = |call: &mut dyn FnMut() -> i32| {
            loop {
                match call() {
                    LIMIT => std::thread::yield_now(),
                    status => break status,
                }
            }
        };
        let proposed = settled(&mut || unsafe {
            noctium_native_contract_maintenance_propose(
                0,
                0,
                request.as_ptr(),
                request.len(),
                &mut proposal,
            )
        });
        let started = settled(&mut || unsafe {
            noctium_client_contract_maintenance_start(
                0,
                0,
                request.as_ptr(),
                request.len(),
                empty.as_ptr(),
                empty.len(),
                empty.as_ptr(),
                empty.len(),
                empty.as_ptr(),
                empty.len(),
                entropy.as_ptr(),
                entropy.len(),
                &mut client,
            )
        });
        assert_eq!((proposed, started), (status, status));
        assert_eq!((proposal, client), (0, 0));
    }
}

#[cfg(feature = "localnet")]
#[test]
fn staged_restore_requires_a_canonical_tagged_bootstrap_key() {
    let key = base_crypto::schnorr::VerifyingKey::default();
    let mut tagged = Vec::new();
    tagged_serialize(&key, &mut tagged).unwrap();
    let encoded = hex::encode(&tagged);
    assert_eq!(decode_bootstrap_verifier(&encoded), Ok(key));
    assert_eq!(
        decode_bootstrap_verifier(&encoded.to_ascii_uppercase()),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        decode_bootstrap_verifier(&format!("{encoded}00")),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(
        decode_bootstrap_verifier(&hex::encode(&tagged[tagged.len() - 32..])),
        Err(INVALID_ARGUMENT)
    );
}

#[test]
fn contract_state_limit_is_separate_from_generic_byte_limit() {
    assert_eq!(MAX_BYTES, 1_048_576);
    assert_eq!(MAX_CONTRACT_STATE_BYTES, 2_097_152);

    let accepted_state = vec![0; MAX_BYTES + 1];
    assert!(unsafe { input(accepted_state.as_ptr(), MAX_BYTES, MAX_BYTES) }.is_ok());
    assert!(matches!(
        unsafe { input(accepted_state.as_ptr(), accepted_state.len(), MAX_BYTES) },
        Err(LIMIT)
    ));
    assert!(
        unsafe {
            input(
                accepted_state.as_ptr(),
                accepted_state.len(),
                MAX_CONTRACT_STATE_BYTES,
            )
        }
        .is_ok()
    );

    let oversized_state = vec![0; MAX_CONTRACT_STATE_BYTES + 1];
    assert!(matches!(
        unsafe {
            input(
                oversized_state.as_ptr(),
                oversized_state.len(),
                MAX_CONTRACT_STATE_BYTES,
            )
        },
        Err(LIMIT)
    ));
}

pub(crate) fn turn_with_the_work_slots() -> MutexGuard<'static, ()> {
    static TURN: Mutex<()> = Mutex::new(());
    TURN.lock().unwrap_or_else(PoisonError::into_inner)
}

fn hold_every_work_slot() -> [Work; MAX_WORK] {
    std::array::from_fn(|_| Work::reserve().unwrap())
}

#[test]
fn a_busy_runtime_changes_no_client_state() {
    let _turn = turn_with_the_work_slots();
    let driver = crate::native_client::tests::prepared_driver();
    let client = registry(|r| {
        let token = r.token()?;
        r.insert_client(token, Some(driver));
        Ok(token)
    })
    .unwrap();
    let current = || {
        registry(|r| {
            let driver = r.client(client).unwrap().as_ref().ok_or(INVALID_STATE)?;
            Ok((driver.status(), driver.request()))
        })
        .unwrap()
    };
    let submit =
        |out: &mut u64| unsafe { noctium_client_command(client, b"submit".as_ptr(), 6, out) };
    let (before, _) = current();
    assert_eq!(before["status"], "ready");
    let mut result = u64::MAX;
    let held = hold_every_work_slot();
    assert_eq!(
        unsafe { noctium_client_advance(client, &mut result) },
        LIMIT
    );
    assert_eq!(result, 0);
    assert_eq!(current().0, before);
    result = u64::MAX;
    assert_eq!(submit(&mut result), LIMIT);
    assert_eq!(result, 0);
    assert_eq!(current().0, before);
    drop(held);
    assert_eq!(submit(&mut result), OK);
    assert_eq!(noctium_native_result_free(result), OK);

    let pending = current().1.unwrap();
    assert_eq!(pending.operation, "chain.snapshot.v1");
    let mut request = 0;
    assert_eq!(unsafe { noctium_client_request(client, &mut request) }, OK);
    let (slot, dispatch) = ReplySlot::reserve(request).unwrap();
    assert!(dispatch.is_some());
    let mut duplicate = 0;
    assert_eq!(
        unsafe { noctium_client_service_failure(request, &mut duplicate) },
        INVALID_STATE
    );
    drop(slot);
    let snapshot = crate::native_client::tests::test_snapshot(pending.policy.clone());
    let reply = service_reply(
        request,
        crate::native_client::ServiceReply::Snapshot(snapshot),
    )
    .unwrap();
    let metadata = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "requestId": pending.id.to_string(),
        "operation": pending.operation,
        "capability": pending.capability,
        "schema": pending.schema,
        "profile": crate::profile::NAME,
    }))
    .unwrap();
    let resume = |out: &mut u64| unsafe {
        noctium_client_resume(client, metadata.as_ptr(), metadata.len(), reply, out)
    };
    let held = hold_every_work_slot();
    assert_eq!(resume(&mut result), LIMIT);
    assert_eq!(result, 0);
    assert_eq!(current().1.unwrap().id, pending.id);
    drop(held);
    assert_eq!(noctium_client_service_free(request), OK);
    assert_eq!(noctium_client_service_free(reply), OK);
    let mut retry = 0;
    assert_eq!(
        unsafe { noctium_client_request_or_reply(client, &mut request, &mut retry) },
        OK
    );
    assert_eq!((request, retry), (0, reply));
    assert_eq!(resume(&mut result), OK);
    assert_eq!(noctium_native_result_free(result), OK);
    assert_eq!(current().1.unwrap().operation, "journal.persist.v1");
    assert_eq!(noctium_client_service_free(reply), INVALID_HANDLE);
    assert_eq!(
        unsafe { noctium_client_request_or_reply(client, &mut request, &mut retry) },
        OK
    );
    assert_ne!(request, 0);
    assert_eq!(retry, 0);
    let mut journal_reply = 0;
    assert_eq!(
        unsafe { noctium_client_service_failure(request, &mut journal_reply) },
        OK
    );
    let pending = current().1.unwrap();
    let metadata = serde_json::to_vec(&json!({
        "abiVersion": 1, "requestId": pending.id.to_string(), "operation": pending.operation,
        "capability": pending.capability, "schema": pending.schema, "profile": crate::profile::NAME,
    }))
    .unwrap();
    let resume = |reply, out: &mut u64| unsafe {
        noctium_client_resume(client, metadata.as_ptr(), metadata.len(), reply, out)
    };
    let mut held = Vec::new();
    for _ in 0..MAX_RESULTS {
        assert_eq!(unsafe { noctium_client_advance(client, &mut result) }, OK);
        held.push(result);
    }
    assert_eq!(resume(journal_reply, &mut result), LIMIT);
    assert_eq!(result, 0);
    assert_eq!(noctium_client_service_free(request), OK);
    assert_eq!(noctium_client_service_free(journal_reply), OK);
    assert_eq!(noctium_native_result_free(held.pop().unwrap()), OK);
    assert_eq!(unsafe { noctium_client_request(client, &mut request) }, OK);
    #[cfg(feature = "localnet")]
    {
        assert_eq!(
            unsafe {
                crate::localnet_ffi::noctium_localnet_resolve(
                    0,
                    request,
                    0,
                    std::ptr::null(),
                    0,
                    &mut retry,
                )
            },
            OK
        );
        assert_eq!(retry, journal_reply);
    }
    assert_eq!(
        unsafe { noctium_client_service_failure(request, &mut retry) },
        OK
    );
    assert_eq!(retry, journal_reply);
    assert_eq!(resume(retry, &mut result), OK);
    assert_eq!(noctium_native_result_free(result), OK);
    assert_eq!(noctium_client_service_free(retry), INVALID_HANDLE);
    for token in held {
        assert_eq!(noctium_native_result_free(token), OK);
    }
    registry(|r| {
        r.remove_client(client);
        client_revoke(r, client);
        Ok(())
    })
    .unwrap();
}

/// Run one test of this binary in a child process, so a poisoned registry stays there.
pub(crate) fn in_child(name: &str) -> bool {
    const CHILD: &str = "NOCTIUM_POISONED_REGISTRY_CHILD";
    if std::env::var_os(CHILD).is_some() {
        return true;
    }
    let status = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", name])
        .env(CHILD, "1")
        .status()
        .unwrap();
    assert!(status.success());
    false
}

pub(crate) fn poison() {
    assert_eq!(guard(|| registry(|_| panic!("poison"))), INTERNAL);
    assert_eq!(registry(|_| Ok(())), Err(INTERNAL));
}

#[test]
fn a_poisoned_registry_still_releases_handles() {
    if !in_child("native_ffi::tests::a_poisoned_registry_still_releases_handles") {
        return;
    }
    let (result, idle, submitting) = registry(|r| {
        let result = r.result(vec![1])?;
        let idle = r.token()?;
        r.insert_client(idle, Some(crate::native_client::tests::settled_driver()));
        let submitting = r.token()?;
        let mut driver = crate::native_client::tests::prepared_driver();
        driver
            .command(crate::native_client::Command::Submit)
            .map_err(|_| INTERNAL)?;
        r.insert_client(submitting, Some(driver));
        Ok((result, idle, submitting))
    })
    .unwrap();
    let lease = Work::reserve().unwrap();
    poison();
    assert_eq!(noctium_native_result_free(result), OK);
    assert_eq!(noctium_native_result_free(result), INVALID_HANDLE);
    // Release never skips the durable-record check.
    assert_eq!(noctium_client_detach(submitting), INVALID_STATE);
    assert_eq!(noctium_client_detach(idle), OK);
    assert_eq!(noctium_client_service_free(1), INVALID_HANDLE);
    drop(lease);
    let Err(poisoned) = REGISTRY.get().unwrap().lock() else {
        panic!("expected a poisoned registry")
    };
    assert_eq!(poisoned.into_inner().active_work(), 0);
}

#[test]
fn a_result_over_the_size_limit_or_the_free_places_is_refused() {
    let mut registry = Registry::default();
    let largest = registry.result(vec![1; MAX_BYTES]).unwrap();
    assert_eq!(registry.result(vec![1; MAX_BYTES + 1]), Err(LIMIT));
    assert_eq!(registry.result_buffer_count(), 1);
    for _ in 1..MAX_RESULTS {
        registry.result(vec![1]).unwrap();
    }
    assert_eq!(registry.result(vec![1]), Err(LIMIT));
    registry.remove_result_buffer(largest).unwrap();
    assert!(registry.result(vec![1]).is_ok());
}

struct CompletedSession {
    source: u64,
    from_witness: bool,
    deployment: crate::proof::ProvedNativeIntent,
    descriptor: Vec<u8>,
    setup: Vec<u8>,
}

impl CompletedSession {
    fn start_client(&self, descriptor: &[u8], client: &mut u64) -> i32 {
        let (bytes, length) = (descriptor.as_ptr(), descriptor.len());
        let (setup, setup_length) = (self.setup.as_ptr(), self.setup.len());
        unsafe {
            if self.from_witness {
                noctium_client_start_from_witness(self.source, bytes, length, client)
            } else {
                noctium_client_start(self.source, 1, bytes, length, setup, setup_length, client)
            }
        }
    }

    fn remove(self) {
        registry(|r| {
            r.remove_session(self.source);
            Ok(())
        })
        .unwrap();
    }
}

fn completed_session(from_witness: bool) -> CompletedSession {
    let proved = crate::native_client::tests::proved_session();
    let source = registry(|r| {
        let source = r.token()?;
        r.insert_session(
            source,
            Session {
                prepared: None,
                parameters: None,
                payload: Zeroizing::new(Vec::new()),
                request_id: source,
                capability: "test".into(),
                manifest: "0".repeat(64),
                max_response: MAX_BYTES,
                phase: Phase::Complete(Vec::new()),
                local_started: true,
                proved: Some(crate::proof::ProvedIntent::test_unbound(proved.call)),
                deployment: Some(proved.deployment.clone()),
                client_started: [false; 2],
                source_runtime: from_witness.then_some(proved.runtime),
                witness_context: from_witness.then_some(1),
            },
        );
        Ok(source)
    })
    .unwrap();
    CompletedSession {
        source,
        from_witness,
        deployment: proved.deployment,
        descriptor: proved.descriptor,
        setup: proved.setup,
    }
}

fn start_call(from_witness: bool) -> (u64, crate::proof::ProvedNativeIntent) {
    let session = completed_session(from_witness);
    let deployment = session.deployment.clone();
    let mut client = 0;
    assert_eq!(session.start_client(&session.descriptor, &mut client), OK);
    session.remove();
    (client, deployment)
}

#[test]
fn a_client_start_needs_the_profile_of_the_library() {
    let _turn = turn_with_the_work_slots();
    for (from_witness, profile, expected) in [
        (false, crate::profile::NAME, OK),
        (false, "other-profile", INVALID_ARGUMENT),
        (true, crate::profile::NAME, OK),
        (true, "other-profile", INVALID_ARGUMENT),
    ] {
        let session = completed_session(from_witness);
        let mut descriptor: serde_json::Value =
            serde_json::from_slice(&session.descriptor).unwrap();
        assert_eq!(descriptor["policy"]["profile"], crate::profile::NAME);
        descriptor["policy"]["profile"] = json!(profile);
        let mut client = 99;
        let status = session.start_client(descriptor.to_string().as_bytes(), &mut client);
        session.remove();
        let started = registry(|r| Ok(r.remove_client(client).is_some())).unwrap();
        assert_eq!(
            (status, client != 0, started),
            (expected, expected == OK, expected == OK),
            "{profile}, from a witness: {from_witness}"
        );
    }
}

#[test]
fn wallet_requests_bind_the_proof_result_and_refuse_crossed_replies_before_consumption() {
    let _turn = turn_with_the_work_slots();
    let session = completed_session(false);
    let proof: Json = registry(|r| {
        let s = r.session(session.source).unwrap();
        let bytes = proof_result(s.proved.as_ref().unwrap(), s.deployment.as_ref())?;
        Ok(serde_json::from_slice(&bytes).unwrap())
    })
    .unwrap();
    let mut deployment = Vec::new();
    tagged_serialize(&session.deployment, &mut deployment).unwrap();
    assert_eq!(
        proof["deploymentIntentSha256"],
        artifacts::digest(&deployment)
    );
    assert_ne!(proof["intentSha256"], proof["deploymentIntentSha256"]);
    assert_ne!(proof["intentSha256"], proof["publicIntentSha256"]);
    let mut client = 0;
    assert_eq!(session.start_client(&session.descriptor, &mut client), OK);
    let mut result = 0;
    assert_eq!(
        unsafe { noctium_client_command(client, b"prepare".as_ptr(), 7, &mut result) },
        OK
    );
    assert_eq!(noctium_native_result_free(result), OK);
    let mut metadata = registry(|r| {
        let driver = r.client_mut(client).unwrap().as_mut().unwrap();
        assert_eq!(
            driver.answer_snapshot(&session.deployment, false),
            Some("funding.native.v1")
        );
        Ok(driver.status())
    })
    .unwrap();
    session.remove();
    assert_eq!(metadata["intentSha256"], proof["intentSha256"]);
    metadata.as_object_mut().unwrap().retain(|key, _| {
        matches!(
            key.as_str(),
            "abiVersion" | "requestId" | "operation" | "capability" | "schema" | "profile"
        )
    });
    let mut request = 0;
    assert_eq!(unsafe { noctium_client_request(client, &mut request) }, OK);
    let mut reply = 0;
    assert_eq!(
        unsafe { noctium_client_service_failure(request, &mut reply) },
        OK
    );
    for expected in [MISSING_INTENT_SHA256, INTENT_SHA256_MISMATCH, OK] {
        if expected == INTENT_SHA256_MISMATCH {
            metadata["intentSha256"] = proof["deploymentIntentSha256"].clone();
        } else if expected == OK {
            metadata["intentSha256"] = proof["intentSha256"].clone();
        }
        let bytes = serde_json::to_vec(&metadata).unwrap();
        assert_eq!(
            unsafe {
                noctium_client_resume(client, bytes.as_ptr(), bytes.len(), reply, &mut result)
            },
            expected
        );
        assert_eq!(result != 0, expected == OK);
    }
    assert_eq!(noctium_native_result_free(result), OK);
    assert_eq!(noctium_client_detach(client), OK);
}

#[test]
fn a_session_call_on_a_replaced_state_never_asks_the_wallet() {
    let _turn = turn_with_the_work_slots();
    for (from_witness, changed) in [(false, true), (false, false), (true, true), (true, false)] {
        let (client, deployment) = start_call(from_witness);
        let mut result = 0;
        let prepare =
            |out: &mut u64| unsafe { noctium_client_command(client, b"prepare".as_ptr(), 7, out) };
        assert_eq!(prepare(&mut result), OK);
        assert_eq!(noctium_native_result_free(result), OK);
        let (asked, status) = registry(|r| {
            let driver = r.client_mut(client).ok_or(INVALID_HANDLE)?;
            let driver = driver.as_mut().ok_or(INVALID_STATE)?;
            let asked = driver.answer_snapshot(&deployment, changed);
            let status = driver.status();
            r.remove_client(client);
            Ok((asked, status))
        })
        .unwrap();
        if changed {
            assert_eq!(asked, None);
            assert_eq!(status["error"], "noctium_client_StaleState");
        } else {
            assert_eq!(asked, Some("funding.native.v1"), "{status}");
        }
    }
}

#[test]
fn live_work_slots_survive_cancellation_and_free_until_owned_work_returns() {
    let _turn = turn_with_the_work_slots();
    let first = Work::reserve().unwrap();
    let second = Work::reserve().unwrap();
    let (a, b) = registry(|r| {
        let a = r.token()?;
        let b = r.token()?;
        for id in [a, b] {
            r.insert_session(
                id,
                Session {
                    prepared: None,
                    parameters: None,
                    payload: Zeroizing::new(vec![7; 32]),
                    request_id: id,
                    capability: "test".into(),
                    manifest: "0".repeat(64),
                    max_response: MAX_BYTES,
                    phase: Phase::Pending,
                    local_started: true,
                    proved: None,
                    deployment: None,
                    client_started: [false; 2],
                    source_runtime: None,
                    witness_context: None,
                },
            );
        }
        Ok((a, b))
    })
    .unwrap();
    assert_eq!(noctium_native_cancel(a), OK);
    assert_eq!(noctium_native_free(a), OK);
    assert_eq!(noctium_native_free(b), OK);
    assert!(matches!(Work::reserve(), Err(LIMIT)));
    drop(first);
    let replacement = Work::reserve().unwrap();
    assert!(matches!(Work::reserve(), Err(LIMIT)));
    drop(second);
    drop(replacement);
    assert_eq!(registry(|r| Ok(r.active_work())), Ok(0));
}

#[test]
fn witness_proof_begin_validates_chain_before_looking_up_handles() {
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "profile": crate::profile::NAME,
        "trustedManifestSha256": "a".repeat(64),
        "proofParametersSha256": "b".repeat(64),
        "k": 1,
        "ttl": 1,
        "proofServiceCapability": "proof",
        "maxResponseBytes": 1
    }))
    .unwrap();
    let mut session = u64::MAX;
    let status = unsafe {
        super::noctium_native_begin_from_witness(
            descriptor.as_ptr(),
            descriptor.len(),
            0,
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            &mut session,
        )
    };
    assert_eq!(status, super::INVALID_CHAIN_PARAMETERS);
    assert_eq!(session, 0);
}

#[test]
fn proof_begin_validates_chain_before_bundle_and_private_inputs() {
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "profile": crate::profile::NAME,
        "bundleDirectory": "/missing-noctium-bundle",
        "trustedManifestSha256": "a".repeat(64),
        "proofParametersSha256": "b".repeat(64),
        "k": 1,
        "ttl": 1,
        "proofServiceCapability": "proof",
        "maxResponseBytes": 1
    }))
    .unwrap();
    let mut session = u64::MAX;
    let status = unsafe {
        super::noctium_native_begin(
            descriptor.as_ptr(),
            descriptor.len(),
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            &mut session,
        )
    };
    assert_eq!(status, super::INVALID_CHAIN_PARAMETERS);
    assert_eq!(session, 0);
}

#[test]
fn composition_owner_begin_validates_chain_before_bundle_reads() {
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "profile": crate::profile::NAME,
        "bundleDirectory": "/missing-noctium-bundle",
        "trustedManifestSha256": "a".repeat(64),
        "proofParametersSha256": "b".repeat(64),
        "k": 1,
        "ttl": 1,
        "networkId": "undeployed",
        "contractAddress": "0".repeat(64)
    }))
    .unwrap();
    let (mut owner, mut offer) = (u64::MAX, u64::MAX);
    let status = unsafe {
        super::noctium_native_composition_owner_begin(
            descriptor.as_ptr(),
            descriptor.len(),
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            &mut owner,
            &mut offer,
        )
    };
    assert_eq!(status, super::INVALID_CHAIN_PARAMETERS);
    assert_eq!((owner, offer), (0, 0));
}

#[cfg(feature = "localnet")]
#[test]
fn contract_target_restore_checks_target_before_attempt_bytes() {
    let descriptor = serde_json::to_vec(&json!({
        "target": {
            "abiVersion": 1,
            "profile": crate::profile::NAME,
            "ttl": 1,
            "journalDirectory": "/tmp/noctium-232",
            "operations": []
        },
        "client": {
            "abiVersion": 1,
            "policy": {
                "networkId": "undeployed",
                "genesis": "8".repeat(64),
                "specVersion": 1,
                "transactionVersion": 4,
                "profile": crate::profile::NAME,
                "maxDust": "1"
            },
            "capabilities": {
                "chain": "chain",
                "funding": "wallet",
                "signing": "signer",
                "journal": "store"
            }
        },
        "transactionId": "a".repeat(64),
        "contractAddress": "b".repeat(64),
        "stagedVerifier": null
    }))
    .unwrap();
    let mut target = u64::MAX;
    let mut metadata = u64::MAX;
    let status = unsafe {
        super::noctium_native_contract_target_restore(
            descriptor.as_ptr(),
            descriptor.len(),
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            &mut target,
            &mut metadata,
        )
    };
    assert_eq!(status, super::INVALID_ARGUMENT);
    assert_eq!((target, metadata), (0, 0));
}

#[cfg(feature = "localnet")]
#[test]
fn typed_call_argument_rejection_precedes_srs_and_network_work() {
    let _turn = super::tests::turn_with_the_work_slots();
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "endpoint": "http://127.0.0.1:1",
        "policy": {
            "networkId": "undeployed",
            "genesis": "8".repeat(64),
            "specVersion": 1,
            "transactionVersion": 4,
            "profile": crate::profile::NAME,
            "maxDust": "1"
        },
        "ttl": 1,
        "caller": {
            "address": "a".repeat(64),
            "bundleDirectory": "/missing-noctium-bundle",
            "trustedManifestSha256": "b".repeat(64),
            "proofParametersSha256": "c".repeat(64)
        },
        "callee": null
    }))
    .unwrap();
    let mut session = u64::MAX;
    let status = unsafe {
        super::noctium_native_prepare_call(
            descriptor.as_ptr(),
            descriptor.len(),
            b"{".as_ptr(),
            1,
            std::ptr::null(),
            0,
            std::ptr::null(),
            0,
            &mut session,
        )
    };
    assert_eq!(status, super::INVALID_ARGUMENT);
    assert_eq!(session, 0);
}
