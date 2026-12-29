#[test]
fn public_reference_derives_native_identity_and_checks_deployment_state() {
    let bound = bound();
    let native: SealedTransaction = tagged_deserialize(bound.bytes()).unwrap();
    let Transaction::Standard(stx) = &native else {
        panic!("standard")
    };
    let intent = stx.intents.get(&CONTRACT_SEGMENT).unwrap();
    let Some(ContractAction::Deploy(deploy)) = intent.actions.iter_deref().next() else {
        panic!("deploy")
    };
    let state = encode(&deploy.initial_state).unwrap();
    let reference =
        PublicTransactionReference::from_bytes(policy(), bound.bytes(), 20, &state).unwrap();
    assert_eq!(reference.transaction_id(), bound.transaction_id());
    assert_eq!(reference.contract_address(), bound.contract_address());
    assert_eq!(reference.event(), ContractEvent::Deploy);
    let mut receipt = receipt(&bound);
    receipt.height = 21;
    receipt.finalized_height = 21;
    receipt.finalized_hash.clone_from(&receipt.block_hash);
    receipt.contract_state.clone_from(&state);
    reference.check_receipt(&receipt).unwrap();
    receipt.secondary_states.insert("f".repeat(64), vec![9]);
    assert_eq!(reference.check_receipt(&receipt), Err(Error::Receipt));
    #[cfg(feature = "localnet")]
    assert!(reference.development_submission_view().is_ok());
    refused(
        PublicTransactionReference::from_bytes(policy(), bound.bytes(), 20, &[1, 2, 3]),
        "Receipt",
    );
    let mut trailing = bound.bytes().to_vec();
    trailing.push(0);
    refused(
        PublicTransactionReference::from_bytes(policy(), &trailing, 20, &state),
        "InvalidTransaction",
    );
    refused(
        PublicTransactionReference::from_bytes(policy(), bound.bytes(), u64::MAX, &state),
        "InvalidTransaction",
    );
    let mut wrong = policy();
    wrong.network_id = "other".into();
    refused(
        PublicTransactionReference::from_bytes(wrong, bound.bytes(), 20, &state),
        "Network",
    );
}

#[test]
fn public_reference_from_bytes_enforces_unplanned_state_cap_for_calls() {
    let transaction = synthetic_public_call_transaction();
    assert!(PublicTransactionReference::from_bytes(policy(), &transaction, 20, &[1, 2, 3]).is_ok());

    let oversized_state = vec![0; MAX_REFERENCE_STATE + 1];
    assert!(matches!(
        PublicTransactionReference::from_bytes(policy(), &transaction, 20, &oversized_state),
        Err(Error::InvalidTransaction)
    ));
}

#[test]
fn public_composed_reference_checks_two_ordered_calls_and_exact_receipt_state() {
    let recorded = &recorded_composition::COMPOSITION;
    let transaction = recorded.transaction.as_slice();
    let receipt = &recorded.receipt;
    let after = receipt.height - 1;
    let [caller, callee] =
        [&recorded.caller, &recorded.callee].map(|address| hex::decode(address).unwrap());
    let expected = [
        (
            caller.as_slice(),
            &b"claim"[..],
            receipt.contract_state.as_slice(),
        ),
        (
            callee.as_slice(),
            &b"advance"[..],
            receipt.secondary_states[&recorded.callee].as_slice(),
        ),
    ];
    let reference = recorded.reference(recorded.policy(), after).unwrap();
    assert_eq!(reference.transaction_id(), receipt.transaction_id);
    assert_eq!(reference.contract_address(), recorded.caller);
    assert_eq!(
        reference.bound_view().contract_event_counts(),
        [(recorded.caller.clone(), 1), (recorded.callee.clone(), 1)].into()
    );
    reference.check_receipt(receipt).unwrap();
    #[cfg(feature = "localnet")]
    assert!(reference.development_submission_view().is_err());

    let mut wrong_state = receipt.clone();
    wrong_state.contract_state[0] ^= 1;
    assert_eq!(reference.check_receipt(&wrong_state), Err(Error::Receipt));
    let mut crossed_state = receipt.clone();
    crossed_state
        .secondary_states
        .insert(hex::encode(&callee), receipt.contract_state.clone());
    assert_eq!(reference.check_receipt(&crossed_state), Err(Error::Receipt));
    let refusal = |bytes: &[u8], after_height, expected_calls| {
        PublicTransactionReference::from_composed_calls(
            recorded.policy(),
            bytes,
            after_height,
            expected_calls,
        )
        .err()
    };
    assert_eq!(
        refusal(transaction, after, [expected[1], expected[0]]),
        Some(Error::Identity)
    );
    let wrong_address = [0; 32];
    assert_eq!(
        refusal(
            transaction,
            after,
            [
                (wrong_address.as_slice(), expected[0].1, expected[0].2),
                expected[1],
            ]
        ),
        Some(Error::Identity)
    );
    assert_eq!(
        refusal(
            transaction,
            after,
            [(expected[0].0, &b"wrong"[..], expected[0].2), expected[1]]
        ),
        Some(Error::Identity)
    );
    assert_eq!(
        refusal(
            transaction,
            after,
            [expected[0], (expected[1].0, &b"wrong"[..], expected[1].2)]
        ),
        Some(Error::Identity)
    );
    assert_eq!(
        refusal(
            transaction,
            after,
            [
                expected[0],
                (wrong_address.as_slice(), expected[1].1, expected[1].2)
            ]
        ),
        Some(Error::Identity)
    );
    let mut wrong_action: SealedTransaction = tagged_deserialize(transaction).unwrap();
    let Transaction::Standard(stx) = &mut wrong_action else {
        panic!("standard transaction")
    };
    let mut intent = (*stx.intents.get(&CONTRACT_SEGMENT).unwrap()).clone();
    let mut actions: Vec<_> = intent.actions.iter_deref().cloned().collect();
    actions[0] = ContractAction::Deploy(Sp::new(ContractDeploy {
        initial_state: ContractState::<Db>::default(),
        nonce: HashOutput([9; 32]),
    }));
    intent.actions = actions.into();
    stx.intents = stx.intents.insert(CONTRACT_SEGMENT, intent);
    assert_eq!(
        refusal(&encode(&wrong_action).unwrap(), after, expected),
        Some(Error::InvalidTransaction)
    );
    assert_eq!(
        refusal(
            transaction,
            after,
            [expected[0], (expected[0].0, expected[1].1, expected[1].2),]
        ),
        Some(Error::Identity)
    );
    assert_eq!(
        refusal(
            transaction,
            after,
            [(&caller[..31], expected[0].1, expected[0].2), expected[1]]
        ),
        Some(Error::Identity)
    );
    let state_above_generic_limit = vec![0; crate::primitives::MAX_BYTES + 1];
    let expanded_calls = [
        (
            expected[0].0,
            expected[0].1,
            state_above_generic_limit.as_slice(),
        ),
        expected[1],
    ];
    refused(
        PublicTransactionReference::from_composed_calls(
            recorded.policy(),
            transaction,
            after,
            expanded_calls,
        ),
        "InvalidTransaction",
    );
    assert_eq!(
        refusal(bound().bytes(), 20, expected),
        Some(Error::InvalidTransaction)
    );
    let oversized_state = vec![0; MAX_STATE + 1];
    assert_eq!(
        refusal(
            transaction,
            after,
            [
                (expected[0].0, expected[0].1, &oversized_state),
                expected[1],
            ]
        ),
        Some(Error::InvalidTransaction)
    );
    refused(
        PublicTransactionReference::from_bytes(
            recorded.policy(),
            transaction,
            after,
            &receipt.contract_state,
        ),
        "InvalidTransaction",
    );
}
