#[test]
fn a_refused_first_broadcast_is_terminal() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        chain.submission.set(Submission::Rejected);
        assert_eq!(
            attempt.submit_once(&mut runtime, &chain, &store).await,
            Ok(Submission::Rejected)
        );
        assert_eq!(attempt.phase(), Ok(Phase::Rejected));
        assert_eq!(
            attempt.submit_once(&mut runtime, &chain, &store).await,
            Err(Error::State)
        );
        assert_eq!(chain.sent.borrow().len(), 1);
    });
}
#[test]
fn a_landed_attempt_without_an_exact_receipt_keeps_its_submitted_record_and_is_never_committed() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        chain.submission.set(Submission::Broadcast);
        attempt
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        let submitted = store.saved.borrow().clone();
        type Landed = (fn() -> Observation, &'static str);
        let landed: [Landed; 3] = [
            (|| Observation::Superseded, "noctium_client_StateSuperseded"),
            (|| Observation::FailedInPart, "noctium_client_FailedInPart"),
            (|| Observation::Merged, "noctium_client_IncludedElsewhere"),
        ];
        for (observation, code) in landed {
            chain.unaccepted.set(Some(observation));
            let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
            let error = observed.err().map(|error| error.to_string());
            assert_eq!(error.as_deref(), Some(code));
            assert_eq!(attempt.phase(), Ok(Phase::Submitted));
            let commit = attempt.commit_private(&mut runtime, &store, 1).await;
            assert_eq!(commit.err(), Some(Error::State), "{code}");
            assert_eq!(*store.saved.borrow(), submitted);
            let resent = attempt.submit_once(&mut runtime, &chain, &store).await;
            assert_eq!(resent, Err(Error::State), "{code}");
            assert_eq!(*store.saved.borrow(), submitted);
            attempt.landed = false;
        }
        assert_eq!((store.applies.get(), chain.sent.borrow().len()), (0, 1));
    });
}
#[test]
fn a_reported_expiry_changes_no_record_and_a_later_receipt_is_accepted() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        chain.submission.set(Submission::Broadcast);
        let submitted = attempt.submit_once(&mut runtime, &chain, &store).await;
        assert_eq!(submitted, Ok(Submission::Broadcast));
        let saved = store.saved.borrow().clone();
        chain.unaccepted.set(Some(|| Observation::ReportedExpired));
        for _ in 0..2 {
            let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
            assert_eq!(observed.err(), Some(Error::ReportedExpired));
            assert_eq!(attempt.phase(), Ok(Phase::Submitted));
            assert_eq!(*store.saved.borrow(), saved);
        }
        let commit = attempt.commit_private(&mut runtime, &store, 1).await;
        assert_eq!(commit.err(), Some(Error::State));
        // The bytes may still land, so sending them again stays possible.
        let resent = attempt.submit_once(&mut runtime, &chain, &store).await;
        assert_eq!(resent, Ok(Submission::Broadcast));
        chain.unaccepted.set(None);
        let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
        assert!(matches!(observed, Ok(Some(ObservedReceipt::Full(_)))));
        // An accepted attempt has a receipt, which a report cannot contradict.
        chain.unaccepted.set(Some(|| Observation::ReportedExpired));
        let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
        assert_eq!(observed.err(), Some(Error::Receipt));
        let commit = attempt.commit_private(&mut runtime, &store, 1).await;
        assert!(commit.unwrap().committed);
        assert_eq!(store.applies.get(), 1);
    });
}
#[test]
fn a_guaranteed_part_is_a_call_prefix_or_a_token_movement() {
    use coin_structure::coin::{UnshieldedTokenType, UserAddress};
    use ledger::structure::{UnshieldedOffer, UtxoOutput};

    let mut bound = synthetic_public_call_reference().bound_view();
    let Transaction::Standard(call) =
        tagged_deserialize::<SealedTransaction>(bound.bytes()).unwrap()
    else {
        panic!("expected a standard transaction")
    };
    let intent = (*call.intents.get(&CONTRACT_SEGMENT).unwrap()).clone();
    let with = |intent: Intent<_, _, _, _>| {
        let mut transaction = call.clone();
        transaction.intents = transaction.intents.insert(CONTRACT_SEGMENT, intent);
        transaction
    };
    let mut has_guaranteed_part = |transaction| {
        let sealed: SealedTransaction = Transaction::Standard(transaction);
        bound.data.transaction = encode(&sealed).unwrap();
        bound.has_guaranteed_part().unwrap()
    };
    assert!(has_guaranteed_part(with(intent.clone())));

    let Some(ContractAction::Call(action)) = intent.actions.iter_deref().next().cloned() else {
        panic!("expected a call")
    };
    let mut bare = intent.clone();
    for prefix in [None, Some(Vec::new())] {
        let mut action = (*action).clone();
        action.guaranteed_transcript = prefix.map(|program| {
            let mut transcript = (**action.guaranteed_transcript.as_ref().unwrap()).clone();
            transcript.program = program.into();
            Sp::new(transcript)
        });
        bare.actions = vec![ContractAction::Call(Sp::new(action))].into();
        assert!(!has_guaranteed_part(with(bare.clone())));
        let mut pair = bare.clone();
        pair.actions = bare
            .actions
            .iter_deref()
            .chain(intent.actions.iter_deref())
            .cloned()
            .collect::<Vec<_>>()
            .into();
        assert!(has_guaranteed_part(with(pair)));
    }
    // Only the localnet feature links the crate that names a shielded offer.
    #[cfg(feature = "localnet")]
    {
        let mut shielded = with(bare.clone());
        shielded.guaranteed_coins = Some(Sp::new(zswap::Offer {
            inputs: Default::default(),
            outputs: Default::default(),
            transient: Default::default(),
            deltas: Default::default(),
        }));
        assert!(has_guaranteed_part(shielded));
    }
    let offer = || {
        Some(Sp::new(UnshieldedOffer {
            inputs: Default::default(),
            outputs: vec![UtxoOutput {
                owner: UserAddress(HashOutput([1; 32])),
                type_: UnshieldedTokenType(HashOutput([2; 32])),
                value: 3,
            }]
            .into(),
            signatures: Default::default(),
        }))
    };
    let mut fallible = bare.clone();
    fallible.fallible_unshielded_offer = offer();
    assert!(!has_guaranteed_part(with(fallible)));
    bare.guaranteed_unshielded_offer = offer();
    assert!(has_guaranteed_part(with(bare)));
    // A deployment takes effect in the fallible part.
    assert!(!super::tests::bound().has_guaranteed_part().unwrap());
}
#[test]
fn a_deadline_cancels_a_prepared_attempt_durably() {
    block_on(async {
        let (mut attempt, mut runtime) = prepared_driver_fixture_for(bound());
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        let deadline = attempt.deadline(&mut runtime, &store).await;
        assert_eq!(deadline, Err(Error::Deadline));
        assert_eq!(attempt.phase(), Ok(Phase::Cancelled));
        assert_eq!(runtime.public_status()["phase"], "cancelled");
        let recovered = SubmissionAttempt::recover(&store, &"a".repeat(64)).await;
        assert_eq!(recovered.unwrap().phase(), Ok(Phase::Cancelled));
        let submitted = attempt.submit_once(&mut runtime, &chain, &store).await;
        assert_eq!(submitted, Err(Error::State));
        assert!(chain.sent.borrow().is_empty());
    });
}
#[test]
fn a_partial_result_is_saved_again_until_the_store_acknowledges_it() {
    block_on(async {
        let mut tx = synthetic_public_call_reference().bound_view();
        let sealed: SealedTransaction = tagged_deserialize(tx.bytes()).unwrap();
        let (_, entrypoint, segments) = checkpoint_call(&sealed).unwrap();
        let mut partial = PartialReceipt {
            receipt: receipt(&tx),
            entrypoint,
            segments,
        };
        partial.receipt.contract_state = vec![1, 2];
        tx.data.checkpoint = Some(CheckpointPrefix {
            entrypoint: partial.entrypoint.clone(),
            segments: partial.segments.clone(),
            state: partial.receipt.contract_state.clone(),
        });
        let (mut attempt, mut runtime) = prepared_driver_fixture_for(tx);
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        chain.submission.set(Submission::Broadcast);
        let submitted = attempt.submit_once(&mut runtime, &chain, &store).await;
        assert_eq!(submitted, Ok(Submission::Broadcast));
        chain.partial.replace(Some(partial));
        store.refuse_persist.set(true);
        for _ in 0..2 {
            let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
            assert_eq!(observed.err(), Some(Error::Persistence));
            let saved = SubmissionAttempt::recover(&store, &"a".repeat(64)).await;
            assert_eq!(saved.unwrap().phase(), Ok(Phase::Submitted));
        }
        store.refuse_persist.set(false);
        let observed = attempt.observe_once(&mut runtime, &chain, &store).await;
        assert!(matches!(observed, Ok(Some(ObservedReceipt::Partial(_)))));
        let saved = SubmissionAttempt::recover(&store, &"a".repeat(64)).await;
        assert_eq!(saved.unwrap().phase(), Ok(Phase::PartiallyAccepted));
    });
}
#[test]
fn an_attempt_that_was_never_sent_or_has_ended_cannot_be_observed() {
    block_on(async {
        let chain = FakeChain::new();
        // The chain holds the transaction, so only the phase can refuse these.
        let (mut prepared, mut runtime) = prepared_driver_fixture_for(bound());
        let store = MemoryStore::default();
        let observed = prepared.observe_once(&mut runtime, &chain, &store).await;
        assert_eq!(observed.err(), Some(Error::State));
        assert_eq!(prepared.phase(), Ok(Phase::Prepared));
        assert!(store.saved.borrow().is_empty());

        prepared.cancel(&mut runtime, &store).await.unwrap();
        let observed = prepared.observe_once(&mut runtime, &chain, &store).await;
        assert_eq!(observed.err(), Some(Error::State));
        assert_eq!(prepared.phase(), Ok(Phase::Cancelled));

        let (mut rejected, mut runtime) = prepared_driver_fixture_for(bound());
        let store = MemoryStore::default();
        let submitted = rejected.submit_once(&mut runtime, &chain, &store).await;
        assert!(submitted.is_ok());
        chain.unaccepted.set(Some(|| Observation::Rejected));
        let observed = rejected.observe_once(&mut runtime, &chain, &store).await;
        assert_eq!(observed.err(), Some(Error::Rejected));
        chain.unaccepted.set(None);
        let observed = rejected.observe_once(&mut runtime, &chain, &store).await;
        assert_eq!(observed.err(), Some(Error::State));
        assert_eq!(rejected.phase(), Ok(Phase::Rejected));
    });
}
#[test]
fn unrelated_runtime_never_loses_writes_or_broadcasts_on_cancel_or_deadline() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut ra = runtime('a', &address, "42");
        let mut a = SubmissionAttempt::new(tx, &"a".repeat(64), &mut ra).unwrap();
        let mut rb = runtime('b', &address, "43");
        let _b = SubmissionAttempt::new(bound(), &"b".repeat(64), &mut rb).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        assert_eq!(a.cancel(&mut rb, &store).await, Err(Error::Identity));
        assert_eq!(a.deadline(&mut rb, &store).await, Err(Error::Identity));
        assert_eq!(
            a.submit_once(&mut rb, &chain, &store).await.err(),
            Some(Error::Identity)
        );
        assert_eq!(
            a.observe_once(&mut rb, &chain, &store).await.err(),
            Some(Error::Identity)
        );
        assert_eq!(
            rb.private_journal().unwrap()["writes"]["claims/used"]["value"],
            "43"
        );
        assert_eq!(rb.public_status()["phase"], "prepared");
        assert!(store.saved.borrow().is_empty());
        assert!(chain.sent.borrow().is_empty());
        a.cancel(&mut ra, &store).await.unwrap();
        assert_eq!(ra.public_status()["phase"], "cancelled");
        assert_eq!(rb.public_status()["phase"], "prepared");
    });
}
