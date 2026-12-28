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

/// Adds one fee spend of a chosen amount to the approved contract intent.
struct FixedFee(Option<u128>);
impl FundingAdapter for FixedFee {
    async fn fund(
        &self,
        contract: &ProvedNativeIntent,
        _: &Snapshot,
        policy: &NetworkPolicy,
    ) -> std::result::Result<UnsealedTransaction, HostFailure> {
        use transient_crypto::{curve::Fr, proofs::Proof};

        let mut funded =
            crate::funding::one_intent(&policy.network_id, CONTRACT_SEGMENT, contract.clone());
        let Some(v_fee) = self.0 else {
            return Ok(funded);
        };
        let Transaction::Standard(standard) = &mut funded else {
            return Err(HostFailure);
        };
        let spend = ledger::dust::DustSpend {
            v_fee,
            old_nullifier: ledger::dust::DustNullifier(Fr::from(1u64)),
            new_commitment: ledger::dust::DustCommitment(Fr::from(2u64)),
            proof: Proof::from_bytes(Vec::new()),
        };
        let fee: ProvedNativeIntent = Intent {
            actions: vec![].into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: Some(Sp::new(ledger::dust::DustActions {
                spends: vec![spend].into(),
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
    fee: Option<u128>,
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
    let funded =
        block_on(FixedFee(Some(129)).fund(&unbound(transaction.bytes()), &snapshot, &policy()))
            .unwrap();
    transaction.data.transaction = encode(&funded.seal(StdRng::from_seed([7; 32]))).unwrap();
    assert_eq!(transaction.dust_paid(), Ok(129));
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
        prepare_until_signing(&deployment, &chain, Some(budget + 1)),
        (Some(Error::Funding), 0)
    );
    // The budget itself is allowed, so the signer decides.
    assert_eq!(
        prepare_until_signing(&deployment, &chain, Some(budget)),
        (Some(Error::Approval), 1)
    );
}
#[test]
fn a_transaction_that_the_ledger_refuses_never_reaches_the_signer() {
    let mut chain = FakeChain::new();
    chain.block.tblock = signing_time();
    let deployment = unbound(bound().bytes());
    assert_eq!(
        prepare_until_signing(&deployment, &chain, None),
        (Some(Error::Approval), 1)
    );
    let absent = unbound(&synthetic_public_call_transaction());
    assert_eq!(
        prepare_until_signing(&absent, &chain, None),
        (Some(Error::InvalidTransaction), 0)
    );
    chain.block.tblock = Timestamp::from_secs(2_000_000_001);
    assert_eq!(
        prepare_until_signing(&deployment, &chain, None),
        (Some(Error::InvalidTransaction), 0)
    );
}
