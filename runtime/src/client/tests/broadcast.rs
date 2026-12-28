#[test]
fn lost_acknowledgement_then_unfinalized_pool_refusal_retains_journal() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let mut runtime = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &"a".repeat(64), &mut runtime).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        assert_eq!(
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap(),
            Submission::Uncertain
        );
        // The first transaction may already be included at an unfinalized best head.
        // A subsequent stale/banned/replaced pool response is still uncertain.
        chain.submission.set(Submission::Rejected);
        assert_eq!(
            attempt
                .submit_once(&mut runtime, &chain, &store)
                .await
                .unwrap(),
            Submission::Uncertain
        );
        assert_eq!(attempt.phase().unwrap(), Phase::Uncertain);
        assert_eq!(
            runtime.private_journal().unwrap()["writes"]["claims/used"]["value"],
            "42"
        );
        refused(
            attempt.commit_private(&mut runtime, &store, 1).await,
            "State",
        );
        assert_eq!(store.cas_calls.get(), 0);
        assert_eq!(store.applies.get(), 0);
        assert_eq!(
            attempt.cancel(&mut runtime, &store).await,
            Err(Error::CancellationAfterBroadcast)
        );
        attempt
            .observe_once(&mut runtime, &chain, &store)
            .await
            .unwrap()
            .unwrap();
        assert!(
            attempt
                .commit_private(&mut runtime, &store, 1)
                .await
                .unwrap()
                .committed
        );
        assert_eq!(store.applies.get(), 1);
    });
}
#[test]
fn a_pool_refusal_after_a_crash_during_broadcast_still_commits_the_finalized_call() {
    block_on(async {
        let tx = bound();
        let address = tx.contract_address().to_owned();
        let id = "a".repeat(64);
        let mut first = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &id, &mut first).unwrap();
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        chain.submission.set(Submission::Broadcast);
        attempt
            .submit_once(&mut first, &chain, &store)
            .await
            .unwrap();
        assert_eq!(attempt.phase(), Ok(Phase::Submitted));
        drop((attempt, first));
        // The durable record says Submitted, so the crash may have followed the broadcast.
        let mut attempt = SubmissionAttempt::recover(&store, &id).await.unwrap();
        let mut restored = runtime('a', &address, "42");
        attempt.restore_runtime(&mut restored).unwrap();
        chain.submission.set(Submission::Rejected);
        assert_eq!(
            attempt.submit_once(&mut restored, &chain, &store).await,
            Ok(Submission::Uncertain)
        );
        assert_eq!(attempt.phase(), Ok(Phase::Uncertain));
        assert!(
            attempt
                .observe_once(&mut restored, &chain, &store)
                .await
                .unwrap()
                .is_some()
        );
        assert!(
            attempt
                .commit_private(&mut restored, &store, 1)
                .await
                .unwrap()
                .committed
        );
        assert_eq!(store.applies.get(), 1);
    });
}
