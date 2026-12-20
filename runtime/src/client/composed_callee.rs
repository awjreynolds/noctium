use super::*;

const CALLER: &str = "a0cc5e863a975944bf82548438bf527cdeb95c33eba83a7af1230f31e1025695";
const CALLEE: &str = "50896ca2fa4858b4d0119751331d464e7f44960980b78f24fd4c1575d9d6b41a";

fn composed_bound() -> BoundTransaction {
    let caller = hex::decode(CALLER).unwrap();
    let callee = hex::decode(CALLEE).unwrap();
    PublicTransactionReference::from_composed_calls(
        policy(),
        include_bytes!("../../tests/fixtures/public-composition-30432/transaction.bin"),
        20,
        [
            (
                &caller,
                b"claim",
                include_bytes!("../../tests/fixtures/public-composition-30432/caller.state"),
            ),
            (
                &callee,
                b"advance",
                include_bytes!("../../tests/fixtures/public-composition-30432/callee.state"),
            ),
        ],
    )
    .unwrap()
    .bound_view()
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
    let mut callee = prepared_runtime(CALLEE, "advance", Some("42"));
    assert_eq!(
        SubmissionAttempt::new(composed_bound(), &id, &mut callee).err(),
        Some(Error::InvalidTransaction),
    );
    let mut caller = prepared_runtime(CALLER, "claim", Some("42"));
    let mut wrong_entry = prepared_runtime(CALLEE, "claim", Some("42"));
    let mut empty_callee = prepared_runtime(CALLEE, "advance", None);
    for (runtime, expected) in [
        (&mut caller, Error::Identity),
        (&mut wrong_entry, Error::Identity),
        (&mut empty_callee, Error::State),
    ] {
        assert_eq!(
            SubmissionAttempt::new_composed_callee(composed_bound(), &id, runtime).err(),
            Some(expected),
        );
        assert!(runtime.private_journal().is_err());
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
        .remove(CALLEE)
        .unwrap();
    wrong_state_slot
        .data
        .secondary_states
        .insert(CALLER.into(), expected);
    for refused in [unlinked, reversed, third, wrong_state_slot, bound()] {
        assert_eq!(
            SubmissionAttempt::new_composed_callee(refused, &id, &mut callee).err(),
            Some(Error::InvalidTransaction),
        );
        assert!(callee.private_journal().is_err());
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
        let mut callee = prepared_runtime(CALLEE, "advance", Some("42"));
        let mut attempt = SubmissionAttempt::new_composed_callee(tx, &id, &mut callee).unwrap();
        let journal = callee.private_journal().unwrap();
        assert_eq!(journal["contractAddress"], CALLEE);
        assert_eq!(journal["entrypoint"], "advance");
        assert_eq!(journal["writes"]["claims/used"]["value"], "42");
        assert_eq!(attempt.transaction().contract_address(), CALLER);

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
        let mut wrong_runtime = prepared_runtime(CALLER, "claim", Some("42"));
        assert_eq!(
            recovered.restore_runtime(&mut wrong_runtime),
            Err(Error::Identity)
        );
        assert!(wrong_runtime.private_journal().is_err());
        let mut restored = prepared_runtime(CALLEE, "advance", Some("42"));
        recovered.restore_runtime(&mut restored).unwrap();

        let partial = PartialReceipt {
            receipt: finalized.clone(),
            segments: [(CONTRACT_SEGMENT, false)].into(),
            entrypoint: b"advance".to_vec(),
        };
        let mut wrong_primary = finalized.clone();
        wrong_primary.contract_state[0] ^= 1;
        let mut wrong_callee = finalized.clone();
        wrong_callee.secondary_states.get_mut(CALLEE).unwrap()[0] ^= 1;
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
        let mut restored = prepared_runtime(CALLEE, "advance", Some("42"));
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
    let mut callee = prepared_runtime(CALLEE, "advance", Some("42"));
    let attempt = SubmissionAttempt::new_composed_callee(tx, &id, &mut callee).unwrap();
    let saved = attempt.record().private_bytes().unwrap();
    for mut wrong in [
        prepared_runtime(CALLER, "advance", Some("42")),
        prepared_runtime(CALLEE, "claim", Some("42")),
        prepared_runtime(CALLEE, "advance", None),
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
