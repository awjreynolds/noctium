use super::{recorded_composition::COMPOSITION, *};

fn caller_address() -> &'static str {
    &COMPOSITION.caller
}

fn callee_address() -> &'static str {
    &COMPOSITION.callee
}

fn composed_bound() -> BoundTransaction {
    COMPOSITION.reference(policy(), 20).unwrap().bound_view()
}

fn prepared_runtime(address: &str, entrypoint: &str, value: Option<&str>) -> host::Runtime {
    pair_runtime(address, entrypoint, 'a', "test", value)
}

fn pair_runtime(
    address: &str,
    entrypoint: &str,
    attempt: char,
    space: &str,
    value: Option<&str>,
) -> host::Runtime {
    let context = serde_json::from_value(serde_json::json!({
        "protocolVersion": 1,
        "namespace": space,
        "baseRevision": "r0",
        "attemptId": attempt.to_string().repeat(64),
        "capabilities": [{
            "id": "store",
            "namespace": space,
            "keyPrefix": "claims/",
            "operations": [host::STAGE, host::CAS],
        }],
        "operations": [],
        "providers": [],
        "commitCapability": "store"
    }))
    .unwrap();
    let mut runtime =
        host::Runtime::new(context, &BTreeMap::new(), address.into(), entrypoint.into()).unwrap();
    if let Some(value) = value {
        runtime
            .stage(host::Stage {
                abi_version: 1,
                operation: host::STAGE.into(),
                capability: "store".into(),
                key: "claims/used".into(),
                ty: "Native".into(),
                value: serde_json::json!(value),
            })
            .unwrap();
    }
    runtime.execution_finished(true).unwrap();
    runtime
}

fn edited_native_calls(
    edit: impl FnOnce(&mut Vec<ContractAction<ProofMarker, Db>>),
) -> BoundTransaction {
    let mut bound = composed_bound();
    let mut native: SealedTransaction = tagged_deserialize(bound.bytes()).unwrap();
    let Transaction::Standard(standard) = &mut native else {
        unreachable!()
    };
    let mut intent = (*standard.intents.get(&CONTRACT_SEGMENT).unwrap()).clone();
    let mut actions = intent.actions.iter_deref().cloned().collect();
    edit(&mut actions);
    intent.actions = actions.into();
    bound.data.intent_id = hex::encode(
        intent
            .erase_proofs()
            .erase_signatures()
            .intent_hash(CONTRACT_SEGMENT)
            .0
            .0,
    );
    standard.intents = standard.intents.insert(CONTRACT_SEGMENT, intent);
    bound.data.transaction_id = hex::encode(native.transaction_hash().0.0);
    bound.data.transaction = encode(&native).unwrap();
    bound
}

#[test]
fn constructor_requires_ordered_link_and_matching_staged_callee() {
    let id = "a".repeat(64);
    let mut callee = prepared_runtime(callee_address(), "advance", Some("42"));
    assert_eq!(
        SubmissionAttempt::new(composed_bound(), &id, &mut callee).err(),
        Some(Error::InvalidTransaction),
    );
    let mut caller = prepared_runtime(caller_address(), "claim", Some("42"));
    let mut wrong_entry = prepared_runtime(callee_address(), "claim", Some("42"));
    let mut empty_callee = prepared_runtime(callee_address(), "advance", None);
    for (runtime, expected) in [
        (&mut caller, Error::Identity),
        (&mut wrong_entry, Error::Identity),
        (&mut empty_callee, Error::State),
    ] {
        assert_eq!(
            SubmissionAttempt::new_composed_callee(composed_bound(), &id, runtime).err(),
            Some(expected),
        );
        crate::refusal::refused(runtime.private_journal(), "invalid host lifecycle state");
    }

    let unlinked = edited_native_calls(|actions| {
        let ContractAction::Call(caller) = &actions[0] else {
            unreachable!()
        };
        let mut caller = (**caller).clone();
        for transcript in [
            &mut caller.guaranteed_transcript,
            &mut caller.fallible_transcript,
        ]
        .into_iter()
        .flatten()
        {
            let mut edited = (**transcript).clone();
            edited.effects.claimed_contract_calls = Default::default();
            *transcript = Sp::new(edited);
        }
        actions[0] = ContractAction::Call(Sp::new(caller));
    });
    let reversed = edited_native_calls(|actions| actions.swap(0, 1));
    let third = edited_native_calls(|actions| actions.push(actions[1].clone()));
    let mut wrong_state_slot = composed_bound();
    let expected = wrong_state_slot
        .data
        .secondary_states
        .remove(callee_address())
        .unwrap();
    wrong_state_slot
        .data
        .secondary_states
        .insert(caller_address().into(), expected);
    for refused in [unlinked, reversed, third, wrong_state_slot, bound()] {
        assert_eq!(
            SubmissionAttempt::new_composed_callee(refused, &id, &mut callee).err(),
            Some(Error::InvalidTransaction),
        );
        crate::refusal::refused(callee.private_journal(), "invalid host lifecycle state");
    }
    SubmissionAttempt::new_composed_callee(composed_bound(), &id, &mut callee).unwrap();
}

struct ComposedChain {
    inner: FakeChain,
    observation: RefCell<Option<Observation>>,
}
impl ChainAdapter for ComposedChain {
    async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
        self.inner.snapshot().await
    }

    async fn submit(&self, tx: &BoundTransaction) -> std::result::Result<Submission, HostFailure> {
        self.inner.submit(tx).await
    }

    async fn observe(
        &self,
        tx: &BoundTransaction,
    ) -> std::result::Result<Observation, HostFailure> {
        match self.observation.take() {
            Some(observation) => Ok(observation),
            None => self.inner.observe(tx).await,
        }
    }
}

#[test]
fn cold_recovery_requires_both_finalized_states_and_commits_only_callee_journal() {
    block_on(async {
        let id = "a".repeat(64);
        let tx = composed_bound();
        let finalized = receipt(&tx);
        let mut callee = prepared_runtime(callee_address(), "advance", Some("42"));
        let mut attempt = SubmissionAttempt::new_composed_callee(tx, &id, &mut callee).unwrap();
        let journal = callee.private_journal().unwrap();
        assert_eq!(journal["contractAddress"], callee_address());
        assert_eq!(journal["entrypoint"], "advance");
        assert_eq!(journal["writes"]["claims/used"]["value"], "42");
        assert_eq!(attempt.transaction().contract_address(), caller_address());

        let digest = attempt.record().immutable_digest().unwrap();
        let chain = ComposedChain {
            inner: FakeChain::new(),
            observation: RefCell::new(None),
        };
        let store = MemoryStore::default();
        attempt
            .submit_once(&mut callee, &chain, &store)
            .await
            .unwrap();
        drop((attempt, callee));
        assert_eq!(
            SubmissionAttempt::recover(&store, &id).await.err(),
            Some(Error::Persistence)
        );
        assert_eq!(
            SubmissionAttempt::recover_composed_callee(&store, &id, &"0".repeat(64))
                .await
                .err(),
            Some(Error::Identity),
        );
        let mut recovered = SubmissionAttempt::recover_composed_callee(&store, &id, &digest)
            .await
            .unwrap();
        let mut wrong_runtime = prepared_runtime(caller_address(), "claim", Some("42"));
        assert_eq!(
            recovered.restore_runtime(&mut wrong_runtime),
            Err(Error::Identity)
        );
        crate::refusal::refused(wrong_runtime.private_journal(), "invalid host lifecycle state");
        let mut restored = prepared_runtime(callee_address(), "advance", Some("42"));
        recovered.restore_runtime(&mut restored).unwrap();

        let partial = PartialReceipt {
            receipt: finalized.clone(),
            segments: [(CONTRACT_SEGMENT, false)].into(),
            entrypoint: b"advance".to_vec(),
        };
        let mut wrong_primary = finalized.clone();
        wrong_primary.contract_state[0] ^= 1;
        let mut wrong_callee = finalized.clone();
        wrong_callee.secondary_states.get_mut(callee_address()).unwrap()[0] ^= 1;
        let mut missing_callee = finalized.clone();
        missing_callee.secondary_states.clear();
        for rejected in [
            Observation::Partial(partial),
            Observation::Finalized(wrong_primary),
            Observation::Finalized(wrong_callee),
            Observation::Finalized(missing_callee),
        ] {
            chain.observation.replace(Some(rejected));
            assert_eq!(
                recovered
                    .observe_once(&mut restored, &chain, &store)
                    .await
                    .err(),
                Some(Error::Receipt),
            );
            assert_eq!(
                recovered
                    .commit_private(&mut restored, &store, 1)
                    .await
                    .err(),
                Some(Error::State)
            );
            assert_eq!(store.cas_calls.get(), 0);
            assert_eq!(restored.public_status()["phase"], "uncertain");
        }
        assert!(matches!(
            recovered
                .observe_once(&mut restored, &chain, &store)
                .await
                .unwrap(),
            Some(ObservedReceipt::Full(_)),
        ));
        let result = recovered
            .commit_private(&mut restored, &store, 1)
            .await
            .unwrap();
        assert!(result.committed);
        assert!(restored.matches_cas(true, &result.revision));
        assert_eq!(result.identity.journal_digest, journal["journalDigest"]);
        assert_eq!(store.applies.get(), 1);

        let mut recovered = SubmissionAttempt::recover_composed_callee(&store, &id, &digest)
            .await
            .unwrap();
        let mut restored = prepared_runtime(callee_address(), "advance", Some("42"));
        recovered.restore_runtime(&mut restored).unwrap();
        assert_eq!(
            recovered
                .commit_private(&mut restored, &store, 2)
                .await
                .err(),
            Some(Error::Receipt),
        );
        recovered
            .observe_once(&mut restored, &chain, &store)
            .await
            .unwrap();
        assert!(
            recovered
                .commit_private(&mut restored, &store, 2)
                .await
                .unwrap()
                .committed
        );
        assert_eq!(restored.public_status()["phase"], "committed");
        assert_eq!(store.cas_calls.get(), 1);
        assert_eq!(chain.inner.sent.borrow().len(), 1);
    });
}

#[test]
fn durable_decode_requires_callee_owner_entrypoint_and_staged_writes() {
    let id = "a".repeat(64);
    let tx = composed_bound();
    let mut callee = prepared_runtime(callee_address(), "advance", Some("42"));
    let attempt = SubmissionAttempt::new_composed_callee(tx, &id, &mut callee).unwrap();
    let saved = attempt.record().private_bytes().unwrap();
    for mut wrong in [
        prepared_runtime(caller_address(), "advance", Some("42")),
        prepared_runtime(callee_address(), "claim", Some("42")),
        prepared_runtime(callee_address(), "advance", None),
    ] {
        attempt.notify(&mut wrong, "bind").unwrap();
        let journal = wrong.private_journal().unwrap();
        let mut record: RecoveryRecord = serde_json::from_slice(&saved).unwrap();
        record.identity.journal_digest = journal["journalDigest"].as_str().unwrap().to_owned();
        record.journal = serde_json::to_vec(&journal).unwrap();
        assert!(journal_valid(&journal, record.identity()).is_ok());
        assert_eq!(
            SubmissionAttempt::decode_record(
                &record.private_bytes().unwrap(),
                1,
                RecoveryKind::ComposedCallee,
            )
            .err(),
            Some(Error::Identity),
        );
    }
}

#[cfg(all(feature = "localnet", unix))]
include!("composed_pair_tests.rs");

#[cfg(all(feature = "localnet", unix))]
include!("composed_pair_refusals.rs");

#[cfg(all(feature = "localnet", unix))]
include!("composed_pair_dispatch.rs");

#[test]
fn public_pair_crash_boundaries_and_exact_recovery() {
    use std::fs;
    block_on(async {
        let chain = FakeChain::new();
        let mut tx = composed_bound();
        tx.finalized_hash = Some("2".repeat(64));
        let id = tx.transaction_id();
        let hosts = || {
            [
                prepared_runtime(caller_address(), "claim", None),
                prepared_runtime(callee_address(), "advance", None),
            ]
        };
        for stage in 0..=3 {
            let folder = crate::bundles::Fixture::new();
            let records = folder.path("records");
            let pins = folder.path("pins");
            fs::create_dir(&records).unwrap();
            fs::create_dir(&pins).unwrap();
            let restart = || PublicPairStore::new(&records, &pins).unwrap();
            let store = restart();
            chain.unaccepted.set(Some(|| Observation::Pending));
            let marker = pins.join(format!("{id}.dispatched"));
            if stage == 0 {
                for index in 0..2 {
                    let mut writers = hosts();
                    writers[index] = if index == 0 {
                        prepared_runtime(caller_address(), "claim", Some("1"))
                    } else {
                        prepared_runtime(callee_address(), "advance", Some("1"))
                    };
                    assert_eq!(
                        store.submit_once(&chain, tx.clone(), writers).await,
                        Err(Error::State)
                    );
                }
                assert_eq!(
                    restart().observe(&chain, id).await.err(),
                    Some(Error::NoRecord)
                );
                assert_eq!(fs::read_dir(&records).unwrap().count(), 0);
                store.mark(id).unwrap();
                assert_eq!(
                    store.submit_once(&chain, tx.clone(), hosts()).await,
                    Err(Error::StorageConflict)
                );
                assert!(chain.sent.borrow().is_empty());
                continue;
            }
            if stage < 3 {
                store.persist(&tx, hosts().each_ref()).unwrap();
                if stage == 2 {
                    store.mark(id).unwrap();
                }
            } else {
                assert_eq!(
                    store.submit_once(&chain, tx.clone(), hosts()).await,
                    Ok(Submission::Uncertain)
                );
            }
            assert_eq!(fs::read_dir(&records).unwrap().count(), 1);
            assert_eq!(
                fs::read_to_string(pins.join(id)).unwrap(),
                hash(&fs::read(records.join(id)).unwrap())
            );
            assert_eq!(marker.try_exists().unwrap(), stage >= 2);
            if stage >= 2 {
                assert_eq!(restart().mark(id), Err(Error::StorageConflict));
            }
            assert!(restart().observe(&chain, id).await.unwrap().is_none());
            assert_eq!(
                restart().submit_once(&chain, tx.clone(), hosts()).await,
                Err(Error::StorageConflict)
            );
            chain.unaccepted.set(Some(|| Observation::Rejected));
            assert_eq!(
                restart().observe(&chain, id).await.err(),
                Some(Error::Rejected)
            );
            assert_eq!(chain.sent.borrow().len(), usize::from(stage == 3));
            if stage == 3 {
                chain.unaccepted.set(Some(|| {
                    let mut wrong = receipt(&composed_bound());
                    wrong.secondary_states.get_mut(callee_address()).unwrap()[0] ^= 1;
                    Observation::Finalized(wrong)
                }));
                assert_eq!(
                    restart().observe(&chain, id).await.err(),
                    Some(Error::Receipt)
                );
                chain.unaccepted.set(None);
                assert_eq!(
                    restart()
                        .observe(&chain, id)
                        .await
                        .unwrap()
                        .unwrap()
                        .transaction_id,
                    id
                );
                let mut bytes = fs::read(records.join(id)).unwrap();
                bytes.push(b' ');
                fs::write(records.join(id), bytes).unwrap();
                assert_eq!(
                    restart().observe(&chain, id).await.err(),
                    Some(Error::Identity)
                );
                assert_eq!(chain.sent.borrow().as_slice(), &[tx.bytes()]);
            }
        }
    });
}
