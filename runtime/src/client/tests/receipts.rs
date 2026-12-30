#[test]
fn receipt_identity_network_finality_and_exact_state_are_required() {
    let tx = bound();
    let good = receipt(&tx);
    tx.check_receipt(&good).unwrap();
    let mut wrong = good.clone();
    wrong.chain.genesis = "f".repeat(64);
    assert_eq!(tx.check_receipt(&wrong), Err(Error::Network));
    assert_eq!(
        tx.check_receipt_detailed(&wrong),
        Err(ReceiptCheckReason::ChainIdentity)
    );
    let mut wrong = good.clone();
    wrong.chain.profile = "other-profile".into();
    assert_eq!(tx.check_receipt(&wrong), Err(Error::Network));
    for mutate in [
        |r: &mut FinalizedReceipt| r.transaction_id = "f".repeat(64),
        |r: &mut FinalizedReceipt| r.intent_id = "f".repeat(64),
        |r: &mut FinalizedReceipt| r.contract_address = "f".repeat(64),
        |r: &mut FinalizedReceipt| r.event = ContractEvent::Call,
        |r: &mut FinalizedReceipt| r.contract_state.push(0),
        |r: &mut FinalizedReceipt| r.extrinsic_hash.clear(),
    ] {
        let mut wrong = good.clone();
        mutate(&mut wrong);
        assert_eq!(tx.check_receipt(&wrong), Err(Error::Receipt));
    }
    let mut wrong = good.clone();
    wrong.height = 20;
    assert_eq!(tx.check_receipt(&wrong), Err(Error::StaleReceipt));
    let mut wrong = good;
    wrong.finalized_height = 20;
    assert_eq!(tx.check_receipt(&wrong), Err(Error::StaleReceipt));

    let mut wrong = receipt(&tx);
    wrong.finalized_hash.clone_from(&wrong.block_hash);
    assert_eq!(tx.check_receipt(&wrong), Err(Error::Receipt));
    assert_eq!(
        tx.check_receipt_detailed(&wrong),
        Err(ReceiptCheckReason::FinalityIdentity)
    );

    let mut wrong = receipt(&tx);
    wrong.contract_state.push(0);
    assert_eq!(tx.check_receipt(&wrong), Err(Error::Receipt));
    assert_eq!(
        tx.check_receipt_detailed(&wrong),
        Err(ReceiptCheckReason::PrimaryState)
    );

    let mut wrong = receipt(&tx);
    wrong.secondary_states.insert("e".repeat(64), vec![9]);
    assert_eq!(tx.check_receipt(&wrong), Err(Error::Receipt));
    assert_eq!(
        tx.check_receipt_detailed(&wrong),
        Err(ReceiptCheckReason::SecondaryState)
    );

    let mut multi = tx;
    multi.data.event = ContractEvent::Call;
    let callee = "e".repeat(64);
    multi.data.call_counts = [(multi.contract_address().into(), 1), (callee.clone(), 1)].into();
    multi
        .data
        .secondary_states
        .insert(callee.clone(), vec![4, 5]);
    let mut composed = receipt(&multi);
    multi.check_receipt(&composed).unwrap();
    composed.secondary_states.remove(&callee);
    assert_eq!(multi.check_receipt(&composed), Err(Error::Receipt));
}

#[test]
fn receipt_inclusion_and_finalization_hashes_match_their_heights() {
    let tx = bound();
    let mut receipt = receipt(&tx);

    // Inclusion at the finalized height identifies the finalized block.
    receipt.finalized_height = receipt.height;
    receipt.finalized_hash.clone_from(&receipt.block_hash);
    tx.check_receipt(&receipt).unwrap();

    // A later finalized head has a distinct block identity. The archived
    // composition fixture exercises this historical-receipt shape too.
    receipt.finalized_height += 1;
    receipt.finalized_hash = "3".repeat(64);
    tx.check_receipt(&receipt).unwrap();

    // Reject both inconsistent combinations.
    receipt.finalized_hash.clone_from(&receipt.block_hash);
    assert_eq!(tx.check_receipt(&receipt), Err(Error::Receipt));
    receipt.finalized_height = receipt.height;
    receipt.finalized_hash = "3".repeat(64);
    assert_eq!(tx.check_receipt(&receipt), Err(Error::Receipt));
}

#[test]
fn archived_single_call_reference_checks_receipt_before_accepting_observation() {
    // Retained PrivateClaim evidence contains receipt summaries, not public transaction bytes.
    // Use a synthetic single Call to exercise the same read-only verifier boundary.
    let reference = synthetic_public_call_reference();
    let bound = reference.bound_view();
    let mut archived = receipt(&bound);
    archived.finalized_height = archived.height + 5;
    archived.finalized_hash = "5".repeat(64);

    // The archived receipt keeps its own historical finality identity.
    reference.check_receipt(&archived).unwrap();

    // Reject an unexpected second contract state before trusting the independent observation.
    let mut observation = archived;
    observation.secondary_states.insert("f".repeat(64), vec![9]);
    assert_eq!(reference.check_receipt(&observation), Err(Error::Receipt));
}

fn checkpoint_fixture() -> (BoundTransaction, PartialReceipt) {
    use ledger::structure::{ContractCall, ProofVersioned};
    use onchain_runtime::{state::EntryPointBuf, transcript::Transcript};
    use transient_crypto::{curve::Fr, proofs::Proof};

    let mut rng = StdRng::from_seed([7; 32]);
    let transcript = |program: Vec<_>| {
        Sp::new(Transcript {
            gas: Default::default(),
            effects: Default::default(),
            program: program.into(),
            version: None,
        })
    };
    let call = ContractCall {
        address: Default::default(),
        entry_point: EntryPointBuf(b"claim".to_vec()),
        guaranteed_transcript: Some(transcript(vec![Op::Ckpt])),
        fallible_transcript: Some(transcript(vec![Op::Ckpt])),
        communication_commitment: Fr::from(0u64),
        proof: ProofVersioned::V4(Proof::from_bytes(Vec::new())),
    };
    let contract = Intent {
        actions: vec![ContractAction::Call(Sp::new(call))].into(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rng.r#gen(),
        ttl: Timestamp::from_secs(2_000_000_000),
    };
    let sealed = crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, contract).seal(rng);
    let mut tx =
        PublicTransactionReference::from_bytes(policy(), &encode(&sealed).unwrap(), 20, &[1, 2, 3])
            .unwrap()
            .bound_view();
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
    (tx, partial)
}

#[test]
fn recovery_refuses_a_checkpoint_with_other_segments() {
    block_on(async {
        let (tx, _) = checkpoint_fixture();
        let id = "a".repeat(64);
        let mut staged = runtime('a', tx.contract_address(), "42");
        let mut attempt = SubmissionAttempt::new(tx, &id, &mut staged).unwrap();
        let store = MemoryStore::default();
        attempt
            .submit_once(&mut staged, &FakeChain::new(), &store)
            .await
            .unwrap();
        let saved = store.saved.borrow()[&id].clone();
        let recover =
            |bytes: &[u8]| SubmissionAttempt::decode_record(bytes, 2, RecoveryKind::Single);
        recover(&saved).unwrap();
        let contract = CONTRACT_SEGMENT.to_string();
        for (removed, added, value) in [
            (&contract, contract.clone(), true),
            (&contract, (CONTRACT_SEGMENT + 1).to_string(), false),
        ] {
            let mut record: serde_json::Value = serde_json::from_slice(&saved).unwrap();
            let segments = record["bound"]["checkpoint"]["segments"]
                .as_object_mut()
                .unwrap();
            let count = segments.len();
            assert_eq!(segments.remove(removed), Some(serde_json::json!(false)));
            segments.insert(added, serde_json::json!(value));
            assert_eq!(segments.len(), count);
            assert_eq!(
                recover(&serde_json::to_vec(&record).unwrap()).err(),
                Some(Error::Identity)
            );
        }
    });
}

#[test]
fn partial_checkpoint_restores_receipt_and_staged_writes_without_resubmission_or_cas() {
    block_on(async {
        let (tx, partial) = checkpoint_fixture();
        assert_eq!(tx.check_receipt(&partial.receipt), Err(Error::Receipt));
        tx.check_partial_receipt(&partial).unwrap();
        let mut extra = partial.clone();
        extra
            .receipt
            .secondary_states
            .insert("f".repeat(64), vec![9]);
        assert_eq!(tx.check_partial_receipt(&extra), Err(Error::Receipt));
        assert_eq!(
            tx.classify_partial(extra, &partial.receipt.contract_state)
                .err(),
            Some(Error::Receipt)
        );
        for alter in [
            |p: &mut PartialReceipt| p.receipt.transaction_id = "f".repeat(64),
            |p: &mut PartialReceipt| p.receipt.contract_state.push(3),
            |p: &mut PartialReceipt| p.entrypoint.push(0),
            |p: &mut PartialReceipt| {
                p.segments.insert(CONTRACT_SEGMENT, true);
            },
        ] {
            let mut wrong = partial.clone();
            alter(&mut wrong);
            assert_eq!(tx.check_partial_receipt(&wrong), Err(Error::Receipt));
        }
        // A competing change before or after this transaction moves one of the two states.
        let predicted = partial.receipt.contract_state.clone();
        let mut changed = partial.clone();
        changed.receipt.contract_state.push(3);
        for (observed, after, diverged) in [
            (&partial, &predicted, false),
            (&changed, &predicted, true),
            (&partial, &changed.receipt.contract_state, true),
            (&changed, &changed.receipt.contract_state, true),
        ] {
            let observation = tx.classify_partial(observed.clone(), after).unwrap();
            assert_eq!(matches!(observation, Observation::FailedInPart), diverged);
            assert_eq!(matches!(observation, Observation::Partial(_)), !diverged);
            let evidence = |checkpoint| OutcomeEvidence::FailedInPart {
                receipt: observed.receipt.clone(),
                checkpoint,
            };
            let replayed = evidence(Some(CheckpointEvidence {
                segments: observed.segments.clone(),
                entrypoint: observed.entrypoint.clone(),
                after_transaction: after.clone(),
            }));
            if diverged {
                tx.check_outcome(&replayed).unwrap();
            } else {
                assert_eq!(tx.check_outcome(&replayed).err(), Some(Error::Receipt));
            }
            // The receipt alone cannot tell a failure from an accepted checkpoint.
            assert_eq!(
                tx.check_outcome(&evidence(None)).err(),
                Some(Error::Receipt)
            );
        }
        for alter in [
            |p: &mut PartialReceipt| p.receipt.transaction_id = "f".repeat(64),
            |p: &mut PartialReceipt| p.entrypoint.push(0),
            |p: &mut PartialReceipt| {
                p.segments.insert(CONTRACT_SEGMENT, true);
            },
        ] {
            let mut wrong = changed.clone();
            alter(&mut wrong);
            assert_eq!(
                tx.classify_partial(wrong, &predicted).err(),
                Some(Error::Receipt)
            );
        }
        let mut stale = changed.clone();
        stale.receipt.height = 20;
        assert_eq!(
            tx.classify_partial(stale, &predicted).err(),
            Some(Error::StaleReceipt)
        );
        let address = tx.contract_address().to_owned();
        let id = "a".repeat(64);
        let mut staged = runtime('a', &address, "42");
        let mut attempt = SubmissionAttempt::new(tx, &id, &mut staged).unwrap();
        let chain = FakeChain::new();
        let store = MemoryStore::default();
        attempt
            .submit_once(&mut staged, &chain, &store)
            .await
            .unwrap();
        chain.partial.replace(Some(partial));
        assert!(matches!(
            attempt
                .observe_once(&mut staged, &chain, &store)
                .await
                .unwrap(),
            Some(ObservedReceipt::Partial(_))
        ));
        assert_eq!(staged.public_status()["phase"], "partially_accepted");
        drop(attempt);
        let mut recovered = SubmissionAttempt::recover(&store, &id).await.unwrap();
        let mut restored = runtime('a', &address, "42");
        recovered.restore_runtime(&mut restored).unwrap();
        assert_eq!(recovered.phase().unwrap(), Phase::PartiallyAccepted);
        assert_eq!(
            restored.private_journal().unwrap()["writes"]["claims/used"]["value"],
            "42"
        );
        chain.partial.replace(None);
        assert!(matches!(
            recovered
                .observe_once(&mut restored, &chain, &store)
                .await
                .unwrap(),
            Some(ObservedReceipt::Partial(_))
        ));
        assert_eq!(
            recovered.submit_once(&mut restored, &chain, &store).await,
            Err(Error::State)
        );
        assert_eq!(
            recovered
                .commit_private(&mut restored, &store, 1)
                .await
                .err(),
            Some(Error::State)
        );
        assert_eq!(chain.sent.borrow().len(), 1);
        assert_eq!(store.cas_calls.get(), 0);
    });
}
#[test]
fn single_call_binds_only_the_signed_target() {
    block_on(async {
        let transaction = synthetic_public_call_reference().bound_view();
        let address = transaction.contract_address();
        let attempt_id = "a".repeat(64);
        let wrong_address = "f".repeat(64);
        for (target, entrypoint) in [(address, "inspect"), (wrong_address.as_str(), "claim")] {
            let mut runtime = runtime_for_entrypoint('a', target, entrypoint, "11", "r0");
            assert_eq!(
                SubmissionAttempt::new(transaction.clone(), &attempt_id, &mut runtime).err(),
                Some(Error::Identity)
            );
            refused(runtime.private_journal(), "invalid host lifecycle state");
        }

        let mut runtime = runtime('a', address, "11");
        let mut attempt =
            SubmissionAttempt::new(transaction.clone(), &attempt_id, &mut runtime).unwrap();
        let store = MemoryStore::default();
        attempt.persist(&store).await.unwrap();
        let recovered = SubmissionAttempt::recover(&store, &attempt_id)
            .await
            .unwrap();
        assert_eq!(
            recovered.transaction().transaction_id(),
            transaction.transaction_id()
        );
    });
}
