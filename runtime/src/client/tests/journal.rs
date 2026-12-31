#[test]
fn uncertain_restart_retries_exact_bytes_and_deduplicates_private_cas() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let chain = FakeChain::new();
        let store = MemoryStore::default();
        assert_eq!(
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap(),
            Submission::Uncertain
        );
        assert_eq!(attempt.phase().unwrap(), Phase::Uncertain);
        assert_eq!(
            attempt.cancel(&mut runtime, &store).await,
            Err(Error::CancellationAfterBroadcast)
        );
        assert_eq!(
            attempt.deadline(&mut runtime, &store).await,
            Err(Error::Deadline)
        );
        drop(attempt);
        drop(runtime);
        let mut recovered = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        let mut restored = self::runtime('a', &address, "42");
        recovered.restore_runtime(&mut restored).unwrap();
        chain.submission.set(Submission::Broadcast);
        recovered
            .submit_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        assert_eq!(chain.sent.borrow().len(), 2);
        assert_eq!(chain.sent.borrow()[0], chain.sent.borrow()[1]);
        assert!(
            recovered
                .observe_once(&mut restored, &chain, &store)
                .await
                .unwrap()
                .is_some()
        );
        assert_eq!(store.applies.get(), 0);
        assert!(
            recovered
                .commit_private(&mut restored, &store, 8)
                .await
                .unwrap()
                .committed
        );
        assert!(
            recovered
                .commit_private(&mut restored, &store, 8)
                .await
                .unwrap()
                .committed
        );
        assert_eq!(store.cas_calls.get(), 1);
        assert_eq!(store.applies.get(), 1);
        let mut recovered = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        let mut restored = self::runtime('a', &address, "42");
        recovered.restore_runtime(&mut restored).unwrap();
        assert_eq!(restored.public_status()["phase"], "awaiting_cas");
        recovered
            .observe_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        recovered
            .commit_private(&mut restored, &store, 9)
            .await
            .unwrap();
        assert_eq!(restored.public_status()["phase"], "committed");
    });
}
#[test]
fn chain_acceptance_and_private_storage_conflict_stay_distinct() {
    block_on(async {
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        chain.submission.set(Submission::Broadcast);
        let first = bound();
        let address = first.contract_address().to_owned();
        let mut r1 = runtime('a', &address, "42");
        let mut a = SubmissionAttempt::new(first, &"a".repeat(64), &mut r1).unwrap();
        let mut r2 = runtime('b', &address, "43");
        let mut b = SubmissionAttempt::new(bound(), &"b".repeat(64), &mut r2).unwrap();
        for (attempt, runtime) in [(&mut a, &mut r1), (&mut b, &mut r2)] {
            attempt.submit_once(runtime, &chain, &store).await.unwrap();
            attempt.observe_once(runtime, &chain, &store).await.unwrap();
        }
        assert!(
            a.commit_private(&mut r1, &store, 1)
                .await
                .unwrap()
                .committed
        );
        assert!(
            !b.commit_private(&mut r2, &store, 1)
                .await
                .unwrap()
                .committed
        );
        assert_eq!(b.phase().unwrap(), Phase::Conflicted);
        assert_eq!(r2.public_status()["acceptedHostEvidence"], true);
        assert_eq!(store.applies.get(), 1);
    });
}
#[test]
fn changed_journal_or_transaction_cannot_reuse_a_durable_attempt() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let chain = FakeChain::new();
        let store = MemoryStore::default();
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        let saved = attempt.record.private_bytes().unwrap();
        let mut value: serde_json::Value = serde_json::from_slice(&saved).unwrap();
        let mut journal: serde_json::Value =
            serde_json::from_slice(&attempt.record.journal).unwrap();
        journal["writes"]["claims/used"]["value"] = "43".into();
        value["journal"] = serde_json::to_value(serde_json::to_vec(&journal).unwrap()).unwrap();
        assert_eq!(
            SubmissionAttempt::decode_record(
                &serde_json::to_vec(&value).unwrap(),
                1,
                RecoveryKind::Single
            )
            .err(),
            Some(Error::Identity)
        );
        let mut value: serde_json::Value = serde_json::from_slice(&saved).unwrap();
        value["bound"]["transaction"][10] = 255.into();
        refused(
            SubmissionAttempt::decode_record(
                &serde_json::to_vec(&value).unwrap(),
                1,
                RecoveryKind::Single,
            ),
            "Persistence",
        );
        let mut other_runtime = self::runtime('a', &address, "43");
        let changed = SubmissionAttempt::new(bound(), &"a".repeat(64), &mut other_runtime).unwrap();
        assert!(store.persist(changed.record(), None).await.is_err());
        let mut restored = self::runtime('a', &address, "43");
        assert_eq!(attempt.restore_runtime(&mut restored), Err(Error::Identity));
    });
}
#[test]
fn recovery_authenticates_complete_current_record_and_requires_new_finality() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        let saved = store.saved.borrow()[&"a".repeat(64)].clone();
        for field in ["phase", "expectedState", "afterHeight", "cas"] {
            let mut value: serde_json::Value = serde_json::from_slice(&saved).unwrap();
            match field {
                "phase" => value["phase"] = "Accepted".into(),
                "expectedState" => value["bound"]["expectedState"] = serde_json::json!([9]),
                "afterHeight" => value["bound"]["afterHeight"] = 0.into(),
                _ => {
                    value["phase"] = "Committed".into();
                    value["cas"] = serde_json::to_value(CasReceipt {
                        identity: attempt.record.identity.clone(),
                        revision: "r1".into(),
                        committed: true,
                    })
                    .unwrap();
                }
            }
            store
                .saved
                .borrow_mut()
                .insert("a".repeat(64), serde_json::to_vec(&value).unwrap());
            assert_eq!(
                SubmissionAttempt::recover(&store, &"a".repeat(64))
                    .await
                    .err(),
                Some(Error::Persistence)
            );
        }
        store
            .saved
            .borrow_mut()
            .insert("a".repeat(64), saved.clone());
        attempt
            .observe_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        let accepted = store.saved.borrow()[&"a".repeat(64)].clone();
        store.saved.borrow_mut().insert("a".repeat(64), saved);
        assert_eq!(
            SubmissionAttempt::recover(&store, &"a".repeat(64))
                .await
                .err(),
            Some(Error::Persistence)
        );
        store.saved.borrow_mut().insert("a".repeat(64), accepted);
        let mut recovered = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        let mut restored = self::runtime('a', &address, "42");
        recovered.restore_runtime(&mut restored).unwrap();
        assert_eq!(
            recovered
                .commit_private(&mut restored, &store, 1)
                .await
                .err(),
            Some(Error::Receipt)
        );
        assert_eq!(store.cas_calls.get(), 0);
        recovered
            .observe_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        recovered
            .commit_private(&mut restored, &store, 1)
            .await
            .unwrap();
        assert_eq!(store.applies.get(), 1);
    });
}
#[test]
fn accepted_revision_must_advance_once_and_stay_fixed_before_private_cas() {
    block_on(async {
        let (mut attempt, mut host) = prepared_driver_fixture();
        let id = attempt.record.identity.attempt_id.clone();
        let chain = FakeChain::new();
        chain.submission.set(Submission::Broadcast);
        let store = MemoryStore::default();
        attempt
            .submit_once(&mut host, &chain, &store)
            .await
            .unwrap();
        let submitted = store.load(&id).await.unwrap().revision;

        // The store retained Accepted but replied with the old Submitted token.
        store.next_ack_revision.set(Some(submitted));
        assert_eq!(
            attempt.observe_once(&mut host, &chain, &store).await.err(),
            Some(Error::Identity)
        );
        assert_eq!(store.cas_calls.get(), 0);
        assert_eq!(attempt.last_persisted.as_ref().unwrap().revision, submitted);
        drop((attempt, host));

        let mut recovered = SubmissionAttempt::recover(&store, &id).await.unwrap();
        let mut restored = runtime('a', recovered.transaction().contract_address(), "11");
        recovered.restore_runtime(&mut restored).unwrap();
        let accepted = store.load(&id).await.unwrap().revision;
        assert_eq!(accepted, submitted + 1);
        // Re-observation and the pre-CAS check both repeat the loaded Accepted bytes.
        store.next_ack_revision.set(Some(accepted + 1));
        assert_eq!(
            recovered
                .observe_once(&mut restored, &chain, &store)
                .await
                .err(),
            Some(Error::Identity)
        );
        recovered
            .observe_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        store.next_ack_revision.set(Some(accepted + 1));
        assert_eq!(
            recovered
                .commit_private(&mut restored, &store, 1)
                .await
                .err(),
            Some(Error::Identity)
        );
        assert_eq!(store.cas_calls.get(), 0);
        assert_eq!(store.applies.get(), 0);
        recovered
            .commit_private(&mut restored, &store, 1)
            .await
            .unwrap();
        assert_eq!(store.cas_calls.get(), 1);
        assert_eq!(store.applies.get(), 1);
        assert_eq!(chain.sent.borrow().len(), 1);
    });
}

#[test]
fn a_changed_record_cannot_skip_a_revision() {
    block_on(async {
        let (mut attempt, _) = prepared_driver_fixture();
        let store = MemoryStore::default();
        attempt.persist(&store).await.unwrap();
        attempt.record.phase = DurablePhase::Submitted;
        store.next_ack_revision.set(Some(3));
        assert_eq!(attempt.persist(&store).await, Err(Error::Identity));
    });
}

#[test]
fn zero_is_neither_a_persisted_nor_a_recoverable_revision() {
    block_on(async {
        let (mut attempt, _) = prepared_driver_fixture();
        let id = attempt.record.identity.attempt_id.clone();
        let store = MemoryStore::default();
        store.next_ack_revision.set(Some(0));
        assert_eq!(attempt.persist(&store).await, Err(Error::Identity));
        assert!(attempt.last_persisted.is_none());
        store.versions.borrow_mut().insert(id.clone(), 0);
        assert_eq!(
            SubmissionAttempt::recover(&store, &id).await.err(),
            Some(Error::Persistence)
        );
    });
}

#[test]
fn recovery_checks_the_record_version_and_bound_transaction_id() {
    let (mut attempt, _) = prepared_driver_fixture();
    let decode = |record: &RecoveryRecord| {
        SubmissionAttempt::decode_record(&record.private_bytes().unwrap(), 1, RecoveryKind::Single)
            .err()
    };
    assert_eq!(decode(attempt.record()), None);
    attempt.record.version = RecoveryKind::ComposedCallee.version();
    assert_eq!(decode(attempt.record()), Some(Error::Persistence));
    attempt.record.version = RecoveryKind::Single.version();
    attempt.record.bound.transaction_id = "f".repeat(64);
    assert_eq!(decode(attempt.record()), Some(Error::Identity));
}

#[test]
fn recovery_compares_against_exact_loaded_bytes_before_reserializing() {
    block_on(async {
        let (mut attempt, _) = prepared_driver_fixture();
        let id = attempt.record.identity.attempt_id.clone();
        let store = MemoryStore::default();
        attempt.persist(&store).await.unwrap();
        let mut bytes = store.saved.borrow()[&id].clone();
        bytes.push(b'\n');
        store.hashes.borrow_mut().insert(id.clone(), hash(&bytes));
        store.saved.borrow_mut().insert(id.clone(), bytes);
        let mut loaded = SubmissionAttempt::recover(&store, &id).await.unwrap();
        loaded.persist(&store).await.unwrap();
        assert_eq!(store.load(&id).await.unwrap().revision, 2);
        loaded.persist(&store).await.unwrap();
        assert_eq!(store.load(&id).await.unwrap().revision, 2);
    });
}

#[test]
fn private_cas_preflights_runtime_journal_and_pending_request() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        attempt
            .observe_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        for (letter, value) in [('b', "42"), ('a', "43")] {
            let mut wrong = self::runtime(letter, &address, value);
            for event in ["bind", "persisted", "submitted", "accepted"] {
                wrong
                    .notify(host::Notice {
                        abi_version: 1,
                        event: event.into(),
                        attempt_id: letter.to_string().repeat(64),
                        transaction_id: attempt.record.identity.transaction_id.clone(),
                    })
                    .unwrap();
            }
            assert_eq!(
                attempt.commit_private(&mut wrong, &store, 1).await.err(),
                Some(Error::Identity)
            );
        }
        let mut prepared = self::runtime('a', &address, "42");
        prepared
            .notify(host::Notice {
                abi_version: 1,
                event: "bind".into(),
                attempt_id: "a".repeat(64),
                transaction_id: attempt.record.identity.transaction_id.clone(),
            })
            .unwrap();
        assert_eq!(
            attempt.commit_private(&mut prepared, &store, 1).await.err(),
            Some(Error::State)
        );
        runtime.begin_cas(77).unwrap();
        assert_eq!(
            attempt.commit_private(&mut runtime, &store, 78).await.err(),
            Some(Error::Identity)
        );
        assert_eq!(store.cas_calls.get(), 0);
        assert_eq!(store.applies.get(), 0);
        attempt
            .commit_private(&mut runtime, &store, 77)
            .await
            .unwrap();
        assert_eq!(store.applies.get(), 1);
    });
}
#[test]
fn stale_recovery_cannot_overwrite_terminal_record_or_rebroadcast() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        let mut a = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        let mut b = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        let mut ra = self::runtime('a', &address, "42");
        let mut rb = self::runtime('a', &address, "42");
        a.restore_runtime(&mut ra).unwrap();
        b.restore_runtime(&mut rb).unwrap();
        a.observe_once(&mut ra, &chain, &store).await.unwrap();
        a.commit_private(&mut ra, &store, 1).await.unwrap();
        let sent = chain.sent.borrow().len();
        assert_eq!(
            b.submit_once(&mut rb, &chain, &store).await.err(),
            Some(Error::Persistence)
        );
        assert_eq!(chain.sent.borrow().len(), sent);
        let latest = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        assert_eq!(latest.phase().unwrap(), Phase::Committed);
        assert_eq!(store.applies.get(), 1);
    });
}
#[test]
fn restart_reconciles_private_cas_before_runtime_ack_without_second_apply() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        attempt
            .observe_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        store.fail_committed_persist.set(true);
        assert_eq!(
            attempt.commit_private(&mut runtime, &store, 1).await.err(),
            Some(Error::Persistence)
        );
        assert_eq!(runtime.public_status()["phase"], "awaiting_cas");
        assert_eq!(store.applies.get(), 1);
        let mut recovered = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        let mut restored = self::runtime('a', &address, "42");
        recovered.restore_runtime(&mut restored).unwrap();
        recovered
            .observe_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        recovered
            .commit_private(&mut restored, &store, 1)
            .await
            .unwrap();
        assert_eq!(store.applies.get(), 1);
        assert_eq!(restored.public_status()["phase"], "committed");
    });
}
#[test]
fn live_retry_persists_terminal_cas_receipt_before_runtime_ack() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        attempt
            .observe_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        store.fail_committed_persist.set(true);
        assert_eq!(
            attempt.commit_private(&mut runtime, &store, 1).await.err(),
            Some(Error::Persistence)
        );
        assert_eq!(runtime.public_status()["phase"], "awaiting_cas");
        assert_eq!(store.applies.get(), 1);
        attempt
            .commit_private(&mut runtime, &store, 1)
            .await
            .unwrap();
        let stored = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        assert_eq!(stored.phase().unwrap(), Phase::Committed);
        assert_eq!(runtime.public_status()["phase"], "committed");
        assert_eq!(store.applies.get(), 1);
        assert_eq!(store.cas_calls.get(), 1);
    });
}

#[test]
fn an_attempt_that_cannot_be_read_back_is_neither_saved_nor_sent() {
    use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value, ValueAtom};
    use onchain_runtime::state::{ChargedState, StateValue};

    let attempt = |length: usize| {
        let text = AlignedValue {
            value: Value(vec![ValueAtom(vec![b'a'; length])]),
            alignment: Alignment::singleton(AlignmentAtom::Compress),
        };
        let (mut attempt, mut runtime) = prepared_deployment_fixture(ContractDeploy {
            initial_state: ContractState::<Db> {
                data: ChargedState::new(StateValue::Cell(Sp::new(text))),
                ..Default::default()
            },
            nonce: HashOutput([3; 32]),
        });
        let chain = FakeChain::new();
        let store = MemoryStore::default();
        block_on(async {
            let sent = attempt.submit_once(&mut runtime, &chain, &store).await;
            let saved = SubmissionAttempt::recover(&store, &"a".repeat(64)).await;
            let revisions: Vec<_> = store.versions.borrow().values().copied().collect();
            let writes = (store.saved.borrow().len(), revisions);
            (sent, chain.sent.borrow().len(), saved.is_ok(), writes)
        })
    };
    let (sent, broadcasts, recovered, (records, revisions)) = attempt(32_764);
    assert_eq!(sent, Ok(Submission::Uncertain));
    assert_eq!((broadcasts, recovered, records), (1, true, 1));
    assert!(revisions.len() == 1 && revisions[0] > 0);
    assert_eq!(
        attempt(32_765),
        (Err(Error::InvalidTransaction), 0, false, (0, vec![]))
    );
}

#[test]
fn prepared_private_reads_restore_without_requesting_values_again() {
    use crate::witness::{Registry, WitnessSignature};
    use serde_json::json;

    let id = "a".repeat(64);
    let tx = synthetic_public_call_reference().bound_view();
    let registry = Registry::default();
    let plan = json!({"functions":[], "witnesses":[
        {"name":"first","operation":host::READ,"capability":"wallet",
         "privateKey":"noctium/Wallet/first","parameters":[],"resultType":"Bool"},
        {"name":"second","operation":host::READ,"capability":"wallet",
         "privateKey":"noctium/Wallet/second","parameters":[],"resultType":"Native"}
    ]});
    let context = host::Context::for_control_plan(&plan, "test", "r0", &id).unwrap();
    let mut runtime = host::Runtime::new_typed(
        context,
        &["first".into(), "second".into()],
        tx.contract_address().into(),
        "claim".into(),
        &registry,
    )
    .unwrap();
    for (request, name, ty, value) in [
        (1, "first", "Bool", json!(true)),
        (2, "second", "Native", json!("7")),
    ] {
        let signature = WitnessSignature {
            name: name.into(),
            operation: host::READ.into(),
            capability: "wallet".into(),
            private_key: Some(format!("noctium/Wallet/{name}")),
            result_type: ty.into(),
            parameters: vec![],
        };
        runtime
            .begin_typed_input(name, request, &signature, &json!({}), &registry)
            .unwrap()
            .unwrap();
        let mut finish = |input, reply_id, result| {
            runtime.finish_typed_input(
                input,
                reply_id,
                Some(&id),
                Some(host::READ),
                Some("wallet"),
                Some(ty),
                result,
                &registry,
            )
        };
        let other = if request == 1 { "second" } else { "first" };
        refused(finish(other, request, &value), "invalid host response");
        refused(finish(name, 3 - request, &value), "invalid host response");
        refused(finish(name, request, &json!(null)), "invalid host response");
        finish(name, request, &value).unwrap();
        refused(
            finish(name, request, &value),
            "invalid host lifecycle state",
        );
    }
    runtime.execution_finished(true).unwrap();
    let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
    let mut attempt = SubmissionAttempt::new(tx, &id, &mut runtime).unwrap();
    let store = MemoryStore::default();
    block_on(attempt.persist(&store)).unwrap();
    drop(attempt);
    drop(runtime);
    let recovered = block_on(SubmissionAttempt::recover(&store, &id)).unwrap();
    let restored = crate::native_client::restored_runtime(&context, &recovered).unwrap();
    assert_eq!(recovered.phase().unwrap(), Phase::Prepared);
    assert_eq!(
        serde_json::to_vec(&restored.private_journal().unwrap()).unwrap(),
        recovered.record().journal_bytes()
    );
}
