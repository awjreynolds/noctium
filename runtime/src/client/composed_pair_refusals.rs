mod paired_refusals {
    use super::*;

    fn caller_role() -> (&'static str, &'static str) {
        (caller_address(), "claim")
    }

    fn callee_role() -> (&'static str, &'static str) {
        (callee_address(), "advance")
    }

    #[test]
    fn paired_refusal_rejects_wrong_roles() {
        let [caller_id, callee_id] = paired_ids();
        let [caller_space, callee_space] = PAIRED_NAMESPACES;
        for (caller, callee) in [
            (callee_role(), caller_role()),
            (callee_role(), callee_role()),
            (caller_role(), caller_role()),
            ((caller_address(), "advance"), callee_role()),
            (caller_role(), (callee_address(), "claim")),
        ] {
            let caller_runtime = pair_runtime(caller.0, caller.1, 'a', caller_space, Some("11"));
            let callee_runtime = pair_runtime(callee.0, callee.1, 'b', callee_space, Some("42"));
            assert_eq!(
                ComposedPair::new(
                    composed_bound(),
                    &caller_id,
                    caller_runtime,
                    &callee_id,
                    callee_runtime,
                )
                .err(),
                Some(Error::Identity),
                "caller {caller:?}, callee {callee:?}"
            );
        }
    }

    #[test]
    fn paired_refusal_rejects_either_empty_journal() {
        let [caller_id, callee_id] = paired_ids();
        let [caller_space, callee_space] = PAIRED_NAMESPACES;
        for (caller_value, callee_value) in [(None, Some("42")), (Some("11"), None)] {
            assert_eq!(
                ComposedPair::new(
                    composed_bound(),
                    &caller_id,
                    pair_runtime(caller_address(), "claim", 'a', caller_space, caller_value),
                    &callee_id,
                    pair_runtime(callee_address(), "advance", 'b', callee_space, callee_value),
                )
                .err(),
                Some(Error::State),
                "caller value {caller_value:?}, callee value {callee_value:?}"
            );
        }
    }

    #[test]
    fn paired_refusal_rejects_repeated_id_or_namespace() {
        let [caller_id, _] = paired_ids();
        let [caller_space, callee_space] = PAIRED_NAMESPACES;
        for (callee_attempt, callee_space) in [('a', callee_space), ('b', caller_space)] {
            let caller = pair_runtime(caller_address(), "claim", 'a', caller_space, Some("11"));
            let callee = pair_runtime(callee_address(), "advance", callee_attempt, callee_space, Some("42"));
            assert_eq!(
                ComposedPair::new(
                    composed_bound(),
                    &caller_id,
                    caller,
                    &callee_attempt.to_string().repeat(64),
                    callee,
                )
                .err(),
                Some(Error::Identity),
                "callee attempt {callee_attempt}, callee namespace {callee_space}"
            );
        }
    }

    #[test]
    fn paired_refusal_rejects_bad_digest_and_single_journal_loaders() {
        let directory = PairedDirectory::new();
        block_on(async {
            let [caller_id, callee_id] = paired_ids();
            let mut pair = paired_attempt(composed_bound());
            let digest = pair.immutable_digest().unwrap();
            let store = directory.open();
            pair.submit_once(&paired_chain(), &store).await.unwrap();
            drop((pair, store));

            let store = directory.open();
            let mut wrong_digest = digest.clone();
            wrong_digest.replace_range(..1, if digest.starts_with('0') { "1" } else { "0" });
            let [caller, callee] = paired_runtimes();
            assert_eq!(
                ComposedPair::recover(
                    &store,
                    &caller_id,
                    caller,
                    &callee_id,
                    callee,
                    &wrong_digest,
                )
                .await
                .err(),
                Some(Error::Identity)
            );
            for id in [&caller_id, &callee_id] {
                let stored = store.load(id).await.unwrap();
                let record: RecoveryRecord = serde_json::from_slice(&stored.private_bytes).unwrap();
                let record_digest = record.immutable_digest().unwrap();
                assert_eq!(
                    SubmissionAttempt::recover(&store, id).await.err(),
                    Some(Error::Persistence)
                );
                assert_eq!(
                    SubmissionAttempt::recover_composed_callee(&store, id, &record_digest)
                        .await
                        .err(),
                    Some(Error::Persistence)
                );
            }
            let recovered = paired_recover(&store, &digest).await;
            assert_eq!(recovered.immutable_digest().unwrap(), digest);
            paired_check_private(&store, [None, None]);
        });
    }

    #[test]
    fn paired_refusal_rejects_incomplete_finality_without_private_writes() {
        let directory = PairedDirectory::new();
        block_on(async {
            let store = directory.open();
            let bound = composed_bound();
            let finalized = receipt(&bound);
            let mut pair = paired_attempt(bound);
            let chain = paired_chain();
            pair.submit_once(&chain, &store).await.unwrap();

            let mut missing_caller = finalized.clone();
            missing_caller.contract_state.clear();
            let mut wrong_caller = finalized.clone();
            wrong_caller.contract_state[0] ^= 1;
            let mut missing_callee = finalized.clone();
            missing_callee.secondary_states.remove(callee_address()).unwrap();
            let mut wrong_callee = finalized.clone();
            wrong_callee.secondary_states.get_mut(callee_address()).unwrap()[0] ^= 1;
            let partial = PartialReceipt {
                receipt: finalized,
                segments: [(CONTRACT_SEGMENT, false)].into(),
                entrypoint: b"advance".to_vec(),
            };
            for (case, observation) in [
                (
                    "missing caller state",
                    Observation::Finalized(missing_caller),
                ),
                ("wrong caller state", Observation::Finalized(wrong_caller)),
                (
                    "missing callee state",
                    Observation::Finalized(missing_callee),
                ),
                ("wrong callee state", Observation::Finalized(wrong_callee)),
                ("partial finality", Observation::Partial(partial)),
            ] {
                chain.observation.replace(Some(observation));
                let result = pair.observe_and_commit(&chain, &store).await;
                paired_check_private(&store, [None, None]);
                assert_eq!(result.err(), Some(Error::Receipt), "{case}");
            }
            assert_eq!(chain.inner.sent.borrow().len(), 1);
        });
    }
}

// A different callee batch changes the pair pin even when both attempt IDs,
// the sealed transaction, and the caller journal are identical.
#[test]
fn paired_rejects_crossed_peers_and_runtime_replacements() {
    block_on(async {
        let [a, b] = paired_ids();
        let build = |value: &str| {
            ComposedPair::new(
                composed_bound(),
                &a,
                pair_runtime(caller_address(), "claim", 'a', "caller", Some("11")),
                &b,
                pair_runtime(callee_address(), "advance", 'b', "callee", Some(value)),
            )
            .unwrap()
        };
        let mut first = build("42");
        let mut other = build("99");
        let pin = first.immutable_digest().unwrap();
        assert_ne!(pin, other.immutable_digest().unwrap());
        let store = MemoryStore::default();
        let alternate = MemoryStore::default();
        first.submit_once(&paired_chain(), &store).await.unwrap();
        other
            .submit_once(&paired_chain(), &alternate)
            .await
            .unwrap();
        for id in [&a, &b] {
            let original = store.saved.borrow()[id].clone();
            let crossed = alternate.saved.borrow()[id].clone();
            store.hashes.borrow_mut().insert(id.clone(), hash(&crossed));
            store.saved.borrow_mut().insert(id.clone(), crossed);
            let [left, right] = paired_runtimes();
            assert_eq!(
                ComposedPair::recover(&store, &a, left, &b, right, &pin)
                    .await
                    .err(),
                Some(Error::Identity)
            );
            store
                .hashes
                .borrow_mut()
                .insert(id.clone(), hash(&original));
            store.saved.borrow_mut().insert(id.clone(), original);
        }
        for side in [0, 1] {
            let [mut left, mut right] = paired_runtimes();
            if side == 0 {
                left = pair_runtime(caller_address(), "claim", 'a', "caller", Some("22"));
            } else {
                right = pair_runtime(callee_address(), "advance", 'b', "callee", Some("22"));
            }
            assert_eq!(
                ComposedPair::recover(&store, &a, left, &b, right, &pin)
                    .await
                    .err(),
                Some(Error::Identity)
            );
        }
        assert_eq!(store.cas_calls.get(), 0);
    });
}
