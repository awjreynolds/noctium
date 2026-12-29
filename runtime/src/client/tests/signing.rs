#[test]
fn rust_calls_compare_the_proof_origin_before_funding() {
    struct Funding(Cell<usize>);
    impl FundingAdapter for Funding {
        async fn fund(
            &self,
            _: &ProvedNativeIntent,
            _: &Snapshot,
            _: &NetworkPolicy,
        ) -> std::result::Result<UnsealedTransaction, HostFailure> {
            self.0.set(self.0.get() + 1);
            Err(HostFailure)
        }
    }
    let mut chain = FakeChain::new();
    let intent = unbound(&synthetic_public_call_transaction());
    let address = intent.calls().next().unwrap().address;
    let mut state = ContractState::<Db>::default();
    chain.state.contract = chain.state.contract.insert(address, state.clone());
    let original = chain.state.clone();
    let funding = Funding(Cell::new(0));
    let signer = CountingSigner::default();
    let prepare = |chain: &FakeChain| {
        funding.0.set(0);
        let origin = CallOrigin::from_snapshot(&intent, &original).unwrap();
        let result = block_on(BoundTransaction::prepare_proved_call(
            &intent,
            origin,
            policy(),
            chain,
            &funding,
            &signer,
        ));
        (result.err(), funding.0.get())
    };
    assert_eq!(prepare(&chain), (Some(Error::Funding), 1));
    funding.0.set(0);
    assert_eq!(
        block_on(BoundTransaction::prepare(
            &intent,
            policy(),
            &chain,
            &funding,
            &signer
        ))
        .err(),
        Some(Error::InvalidTransaction)
    );
    assert_eq!(funding.0.get(), 0);
    let mut changed = (*original.parameters).clone();
    changed.cost_model.validation_factor = base_crypto::cost_model::FixedPoint::ZERO;
    chain.state.parameters = Sp::new(changed);
    assert_eq!(prepare(&chain), (Some(Error::ChainParametersChanged), 0));
    chain.state.parameters = original.parameters.clone();
    state.maintenance_authority.counter += 1;
    chain.state.contract = chain.state.contract.insert(address, state);
    assert_eq!(prepare(&chain), (Some(Error::StaleState), 0));
    let origin = CallOrigin::from_snapshot(&intent, &original).unwrap();
    assert_eq!(
        block_on(BoundTransaction::prepare_unshielded_caller(
            &intent,
            origin,
            policy(),
            &chain,
            &funding,
            &signer
        ))
        .err(),
        Some(Error::StaleState)
    );
    assert_eq!(funding.0.get(), 0);
    assert_eq!(signer.0.get(), 0);
}

struct FixedFee<'a>(&'a [u128]);
impl FundingAdapter for FixedFee<'_> {
    async fn fund(
        &self,
        contract: &ProvedNativeIntent,
        _: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<UnsealedTransaction, HostFailure> {
        use transient_crypto::{curve::Fr, proofs::Proof};

        let mut funded =
            crate::funding::one_intent(&policy.network_id, CONTRACT_SEGMENT, contract.clone());
        if self.0.is_empty() {
            return Ok(funded);
        }
        let Transaction::Standard(standard) = &mut funded else {
            return Err(HostFailure);
        };
        let spends = self
            .0
            .iter()
            .enumerate()
            .map(|(index, &v_fee)| ledger::dust::DustSpend {
                v_fee,
                old_nullifier: ledger::dust::DustNullifier(Fr::from(2 * index as u64 + 1)),
                new_commitment: ledger::dust::DustCommitment(Fr::from(2 * index as u64 + 2)),
                proof: Proof::from_bytes(Vec::new()),
            })
            .collect::<Vec<_>>();
        let fee: ProvedNativeIntent = Intent {
            actions: vec![].into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: Some(Sp::new(ledger::dust::DustActions {
                spends: spends.into(),
                registrations: vec![].into(),
                ctime: signing_time(),
            })),
            binding_commitment: StdRng::from_seed([10; 32]).r#gen(),
            ttl: contract.ttl,
        };
        standard.binding_randomness = standard.binding_randomness + fee.binding_commitment;
        standard.intents = standard
            .intents
            .insert(crate::funding::FUNDING_SEGMENT, fee);
        Ok(funded)
    }
}
#[derive(Default)]
struct CountingSigner(Cell<usize>);
impl SigningAdapter for CountingSigner {
    async fn approve_and_sign(
        &self,
        _: &UnsealedTransaction,
        _: &Snapshot,
        _: &NetworkPolicy,
    ) -> std::result::Result<SealedTransaction, HostFailure> {
        self.0.set(self.0.get() + 1);
        Err(HostFailure)
    }
}
/// One second before the fixture intents expire.
fn signing_time() -> Timestamp {
    Timestamp::from_secs(1_999_999_999)
}
fn prepare_until_signing(
    intent: &ProvedNativeIntent,
    chain: &FakeChain,
    fee: &[u128],
) -> (Option<Error>, usize) {
    let signer = CountingSigner::default();
    let result = block_on(BoundTransaction::prepare(
        intent,
        policy(),
        chain,
        &FixedFee(fee),
        &signer,
    ));
    (result.err(), signer.0.get())
}
fn unbound(transaction: &[u8]) -> ProvedNativeIntent {
    let sealed: SealedTransaction = tagged_deserialize(&mut &transaction[..]).unwrap();
    let Transaction::Standard(sealed) = sealed else {
        unreachable!()
    };
    let intent = sealed.intents.get(&CONTRACT_SEGMENT).unwrap();
    Intent {
        actions: intent.actions.clone(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: StdRng::from_seed([9; 32]).r#gen(),
        ttl: intent.ttl,
    }
}
#[test]
fn dust_paid_reads_the_sealed_funding_intent() {
    let mut transaction = bound();
    assert_eq!(transaction.dust_paid(), Ok(0));
    let snapshot = block_on(FakeChain::new().snapshot()).unwrap();
    let funded = block_on(FixedFee(&[policy().max_dust, 1]).fund(
        &unbound(transaction.bytes()),
        &snapshot,
        &policy(),
    ))
    .unwrap();
    transaction.data.transaction = encode(&funded.seal(StdRng::from_seed([7; 32]))).unwrap();
    assert_eq!(transaction.dust_paid(), Ok(policy().max_dust + 1));
    transaction.data.transaction.clear();
    assert_eq!(transaction.dust_paid(), Err(Error::InvalidTransaction));
}
#[test]
fn the_in_memory_ledger_time_limit_is_checked_before_signing() {
    let mut chain = FakeChain::new();
    chain.block.tblock = signing_time();
    let mut snapshot = block_on(chain.snapshot()).unwrap();
    let intent = unbound(bound().bytes());
    let funded = crate::funding::one_intent("undeployed", CONTRACT_SEGMENT, intent);
    assert_eq!(check_before_signing(&funded, &snapshot, &policy()), Ok(()));
    let mut parameters = (*snapshot.state.parameters).clone();
    parameters.limits.min_time_to_dismiss = base_crypto::cost_model::CostDuration::ZERO;
    parameters.limits.time_to_dismiss_per_byte = base_crypto::cost_model::CostDuration::ZERO;
    snapshot.state.parameters = Sp::new(parameters);
    assert_eq!(
        check_before_signing(&funded, &snapshot, &policy()),
        Err(Error::OutsideTimeToDismiss)
    );
}
#[test]
fn a_fee_above_the_budget_never_reaches_the_signer() {
    let deployment = unbound(bound().bytes());
    let mut chain = FakeChain::new();
    chain.block.tblock = signing_time();
    let budget = policy().max_dust;
    assert_eq!(
        prepare_until_signing(&deployment, &chain, &[budget + 1]),
        (Some(Error::Funding), 0)
    );
    assert_eq!(
        prepare_until_signing(&deployment, &chain, &[budget, 1]),
        (Some(Error::Funding), 0)
    );
    // The budget itself is allowed, so the signer decides.
    assert_eq!(
        prepare_until_signing(&deployment, &chain, &[budget]),
        (Some(Error::Approval), 1)
    );
}
#[test]
fn a_transaction_that_the_ledger_refuses_never_reaches_the_signer() {
    let mut chain = FakeChain::new();
    chain.block.tblock = signing_time();
    let deployment = unbound(bound().bytes());
    assert_eq!(
        prepare_until_signing(&deployment, &chain, &[]),
        (Some(Error::Approval), 1)
    );
    let absent = unbound(&synthetic_public_call_transaction());
    assert_eq!(
        prepare_until_signing(&absent, &chain, &[]),
        (Some(Error::InvalidTransaction), 0)
    );
    chain.block.tblock = Timestamp::from_secs(2_000_000_001);
    assert_eq!(
        prepare_until_signing(&deployment, &chain, &[]),
        (Some(Error::InvalidTransaction), 0)
    );
}

#[test]
fn prepare_inner_preflight_errors_and_effect_order_are_pinned() {
    struct TraceChain<'a> {
        events: &'a RefCell<Vec<&'static str>>,
        identity: ChainIdentity,
        fail: bool,
    }
    impl ChainAdapter for TraceChain<'_> {
        async fn snapshot(&self) -> std::result::Result<Snapshot, HostFailure> {
            self.events.borrow_mut().push("snapshot");
            if self.fail {
                return Err(HostFailure);
            }
            Ok(Snapshot {
                chain: self.identity.clone(),
                finalized_hash: "2".repeat(64),
                height: 20,
                state: LedgerState::new("undeployed"),
                block: BlockContext::default(),
            })
        }
        async fn submit(
            &self,
            _: &BoundTransaction,
        ) -> std::result::Result<Submission, HostFailure> {
            unreachable!()
        }
        async fn observe(
            &self,
            _: &BoundTransaction,
        ) -> std::result::Result<Observation, HostFailure> {
            unreachable!()
        }
    }
    struct TraceFunding<'a> {
        events: &'a RefCell<Vec<&'static str>>,
        fail: bool,
    }
    impl FundingAdapter for TraceFunding<'_> {
        async fn fund(
            &self,
            contract: &ProvedNativeIntent,
            _: &Snapshot,
            policy: &NetworkPolicy,
        ) -> std::result::Result<UnsealedTransaction, HostFailure> {
            self.events.borrow_mut().push("fund");
            if self.fail {
                return Err(HostFailure);
            }
            Ok(crate::funding::one_intent(
                &policy.network_id,
                CONTRACT_SEGMENT,
                contract.clone(),
            ))
        }
    }
    struct TraceSigner<'a> {
        events: &'a RefCell<Vec<&'static str>>,
    }
    impl SigningAdapter for TraceSigner<'_> {
        async fn approve_and_sign(
            &self,
            _: &UnsealedTransaction,
            _: &Snapshot,
            _: &NetworkPolicy,
        ) -> std::result::Result<SealedTransaction, HostFailure> {
            self.events.borrow_mut().push("sign");
            Err(HostFailure)
        }
    }
    let run = |policy: NetworkPolicy,
               identity: ChainIdentity,
               contract: ProvedNativeIntent,
               snapshot_fail: bool,
               funding_fail: bool| {
        let events = RefCell::new(Vec::new());
        let chain = TraceChain {
            events: &events,
            identity,
            fail: snapshot_fail,
        };
        let funding = TraceFunding {
            events: &events,
            fail: funding_fail,
        };
        let signer = TraceSigner { events: &events };
        let error = block_on(BoundTransaction::prepare(
            &contract, policy, &chain, &funding, &signer,
        ))
        .err()
        .map(|error| error.to_string());
        (error, events.into_inner())
    };
    let bound = bound();
    let intent = unbound(bound.bytes());
    let p = policy();
    let id = chain_identity();
    let mut invalid_policy = p.clone();
    invalid_policy.network_id.clear();
    assert_eq!(
        run(invalid_policy, id.clone(), intent.clone(), false, false),
        (Some("noctium_client_Policy".into()), vec![])
    );
    let mut wrong_chain = id.clone();
    wrong_chain.network_id = "other".into();
    assert_eq!(
        run(p.clone(), wrong_chain, intent.clone(), false, false),
        (Some("noctium_client_Network".into()), vec!["snapshot"])
    );
    let mut no_action = intent.clone();
    no_action.actions = vec![].into();
    assert_eq!(
        run(p.clone(), id.clone(), no_action, false, false),
        (
            Some("noctium_client_InvalidTransaction".into()),
            vec!["snapshot"]
        )
    );
    assert_eq!(
        run(p.clone(), id.clone(), intent.clone(), true, false),
        (Some("noctium_client_Network".into()), vec!["snapshot"])
    );
    assert_eq!(
        run(p.clone(), id.clone(), intent.clone(), false, true),
        (
            Some("noctium_client_Funding".into()),
            vec!["snapshot", "fund"]
        )
    );
}

#[test]
fn recovery_decode_and_prepared_model_results_are_pinned() {
    let (attempt, _) = prepared_driver_fixture();
    let bytes = attempt.record.private_bytes().unwrap();
    let decoded = SubmissionAttempt::decode_record(&bytes, 1, RecoveryKind::Single).unwrap();
    assert_eq!(decoded.phase(), Ok(Phase::Prepared));
    let mut cancelled = attempt;
    cancelled.record.phase = DurablePhase::Cancelled;
    assert_eq!(cancelled.phase(), Ok(Phase::Cancelled));
    assert_eq!(
        SubmissionAttempt::decode_record(b"{", 1, RecoveryKind::Single)
            .err()
            .unwrap()
            .to_string(),
        "noctium_client_Persistence"
    );
    let mut changed: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    changed["identity"]["attemptId"] = serde_json::Value::String("b".repeat(64));
    let changed = serde_json::to_vec(&changed).unwrap();
    assert_eq!(
        SubmissionAttempt::decode_record(&changed, 1, RecoveryKind::Single)
            .err()
            .unwrap()
            .to_string(),
        "noctium_client_Identity"
    );
}
