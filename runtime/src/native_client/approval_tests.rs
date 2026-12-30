fn test_address(byte: u8) -> coin_structure::contract::ContractAddress {
    coin_structure::contract::ContractAddress(HashOutput([byte; 32]))
}

/// A chain that holds the fixture contracts, one second before the fixture intents expire.
fn signing_snapshot(policy: NetworkPolicy) -> Snapshot {
    let mut snapshot = test_snapshot(policy);
    snapshot.block.tblock = Timestamp::from_secs(1_999_999_999);
    for byte in [0x33, 0x42] {
        let deployed = onchain_runtime::state::ContractState::<crate::Db> {
            maintenance_authority: onchain_runtime::state::ContractMaintenanceAuthority {
                committee: Vec::new(),
                threshold: 0,
                counter: 0,
            },
            ..Default::default()
        };
        snapshot.state.contract = snapshot.state.contract.insert(test_address(byte), deployed);
    }
    snapshot
}

/// The fixture descriptor with a fee limit that a JSON number cannot hold exactly.
fn approval_descriptor() -> Descriptor {
    let mut descriptor = witness_test_descriptor();
    descriptor.policy.max_dust = 10u128.pow(22);
    descriptor
}

fn begin_funding(driver: &mut Driver) -> Arc<Request> {
    driver.command(Command::Prepare).unwrap();
    driver.poll().unwrap();
    let snapshot = driver.request().unwrap();
    assert!(matches!(snapshot.data, RequestData::Snapshot));
    for key in [
        "attemptId",
        "contractAddress",
        "event",
        "entrypoint",
        "networkId",
        "intentSha256",
        "maxDust",
    ] {
        assert!(snapshot.metadata().get(key).is_none());
    }
    driver
        .complete(
            snapshot.id,
            ServiceReply::Snapshot(signing_snapshot(driver.adapter.policy.clone())),
        )
        .unwrap();
    driver.poll().unwrap();
    driver.request().expect("funding request")
}

#[test]
fn both_wallet_requests_carry_the_finalized_snapshot() {
    let (contract, address) = witness_test_contract();
    let mut runtime = Some(witness_test_runtime(&address));
    let mut driver =
        Driver::start_with_runtime(approval_descriptor(), &mut runtime, contract).unwrap();
    let expected = signing_snapshot(driver.adapter.policy.clone());
    assert_ne!(expected.finalized_hash, expected.chain.genesis);
    let check = |snapshot: &Snapshot| {
        assert_eq!(snapshot.chain, expected.chain);
        assert_eq!(snapshot.finalized_hash, expected.finalized_hash);
        assert_eq!(snapshot.height, expected.height);
        assert_eq!(snapshot.block.tblock, expected.block.tblock);
    };
    let fund = begin_funding(&mut driver);
    let RequestData::Fund { contract, snapshot } = &fund.data else {
        panic!("expected funding request");
    };
    check(snapshot);
    let funded = crate::funding::one_intent(
        "undeployed",
        crate::funding::CONTRACT_SEGMENT,
        contract.clone(),
    );
    driver
        .complete(fund.id, ServiceReply::Funded(funded))
        .unwrap();
    driver.poll().unwrap();
    let sign = driver.request().expect("signing request");
    let RequestData::Sign { snapshot, .. } = &sign.data else {
        panic!("expected signing request");
    };
    check(snapshot);
}

fn check_wallet_requests(
    mut driver: Driver,
    attempt: &str,
    address: &str,
    event: &str,
    entrypoint: Json,
) {
    let initial = driver.status();
    let fund = begin_funding(&mut driver);
    let digest = crate::artifacts::digest(&fund.private_bytes().unwrap());
    assert_eq!(initial["intentSha256"], digest);
    let expected = |request: &Request, operation: &str, capability: &str, schema: &str| {
        json!({
            "abiVersion": 1,
            "status": "need_host",
            "profile": crate::profile::NAME,
            "requestId": request.id.to_string(),
            "operation": operation,
            "capability": capability,
            "schema": schema,
            "hasPrivateArguments": true,
            "intentSha256": digest,
            "attemptId": attempt,
            "contractAddress": address,
            "event": event,
            "entrypoint": entrypoint,
            "networkId": "undeployed",
            "maxDust": "10000000000000000000000",
        })
    };
    let funding = expected(
        &fund,
        "funding.native.v1",
        "wallet",
        "native.unsealed-transaction.v1",
    );
    let mut detached = fund.metadata();
    assert_eq!(detached, funding);
    detached["attemptId"] = json!("c".repeat(64));
    detached["contractAddress"] = json!("d".repeat(64));
    detached["event"] = json!("unrelated");
    assert_eq!(driver.status(), funding);

    let RequestData::Fund { contract, .. } = &fund.data else {
        panic!("expected funding request");
    };
    let funded = crate::funding::one_intent(
        "undeployed",
        crate::funding::CONTRACT_SEGMENT,
        contract.clone(),
    );
    driver
        .complete(fund.id, ServiceReply::Funded(funded))
        .unwrap();
    driver.poll().unwrap();
    let sign = driver.request().expect("signing request");
    assert_ne!(fund.id, sign.id);
    let signing = expected(
        &sign,
        "approval.sign.v1",
        "signer",
        "native.sealed-transaction.v1",
    );
    assert_eq!(sign.metadata(), signing);
    // The Node, browser, Swift and Kotlin drivers read these exact bytes.
    let text = serde_json::to_string(&driver.status()).unwrap();
    for field in [
        format!("\"entrypoint\":{entrypoint}"),
        "\"networkId\":\"undeployed\"".into(),
        "\"maxDust\":\"10000000000000000000000\"".into(),
    ] {
        assert!(text.contains(&field), "{field}");
    }
    assert_eq!(
        driver.complete(fund.id, ServiceReply::Failure).err(),
        Some(client::Error::Identity)
    );
    assert_eq!(driver.status(), signing);
    driver.complete(sign.id, ServiceReply::Failure).unwrap();
    driver.poll().unwrap();
    assert_eq!(
        driver.status()["error"],
        client::Error::Approval.to_string()
    );
    assert!(driver.request().is_none());
}

#[test]
fn wallet_requests_share_the_typed_runtime_deployment_identity() {
    let (contract, address) = witness_test_contract();
    let mut runtime = Some(witness_test_runtime(&address));
    let driver = Driver::start_with_runtime(approval_descriptor(), &mut runtime, contract).unwrap();
    check_wallet_requests(driver, &"a".repeat(64), &address, "Deploy", Json::Null);
}

#[test]
fn wallet_requests_share_the_maintenance_event() {
    use ledger::structure::{ContractAction, MaintenanceUpdate};
    let Contract::Deployment { mut intent, .. } = witness_test_contract().0 else {
        unreachable!()
    };
    let update = MaintenanceUpdate::<crate::Db> {
        address: test_address(0x33),
        updates: vec![].into(),
        counter: 0,
        signatures: vec![].into(),
    };
    intent.actions = vec![ContractAction::Maintain(update)].into();
    let contract = Contract::Maintenance {
        intent,
        entrypoint: "claim".into(),
    };
    let address = "33".repeat(32);
    let mut runtime = Some(witness_test_runtime(&address));
    let driver = Driver::start_with_runtime(approval_descriptor(), &mut runtime, contract).unwrap();
    check_wallet_requests(driver, &"a".repeat(64), &address, "Maintain", Json::Null);
}

#[test]
fn unbound_adapter_refuses_to_request_wallet_service() {
    let (contract, address) = witness_test_contract();
    let mut runtime = Some(witness_test_runtime(&address));
    let driver =
        Driver::start_with_runtime(witness_test_descriptor(), &mut runtime, contract).unwrap();
    let adapter = &driver.adapter;
    let policy = &adapter.policy;
    let snapshot = test_snapshot(policy.clone());
    let Contract::Deployment { intent, .. } = witness_test_contract().0 else {
        unreachable!()
    };
    assert!(matches!(
        adapter.fund(&intent, &snapshot, policy).now_or_never(),
        Some(Err(HostFailure))
    ));
    let funded = crate::funding::one_intent("undeployed", crate::funding::CONTRACT_SEGMENT, intent);
    assert!(matches!(
        adapter
            .approve_and_sign(&funded, &snapshot, policy)
            .now_or_never(),
        Some(Err(HostFailure))
    ));
    assert!(driver.request().is_none());
}

fn require_plain_state(driver: &mut Driver) {
    let state = signing_snapshot(approval_descriptor().policy).state;
    driver
        .require_deployed_state(encode(state.contract.get(&test_address(0x42)).unwrap()).unwrap())
        .unwrap();
}

/// A call to the fixture contract `42..42` with an empty program, and its private host setup.
fn plain_call() -> (Contract, Vec<u8>) {
    plain_call_at(test_address(0x42))
}

fn plain_call_at(address: coin_structure::contract::ContractAddress) -> (Contract, Vec<u8>) {
    use ledger::structure::{ContractAction, ContractCall, ProofVersioned};
    let Contract::Deployment { mut intent, .. } = witness_test_contract().0 else {
        unreachable!()
    };
    let deployed = signing_snapshot(witness_test_descriptor().policy)
        .state
        .contract;
    let data = deployed.get(&test_address(0x42)).unwrap().data.clone();
    let costs = &ledger::structure::INITIAL_PARAMETERS
        .cost_model
        .runtime_cost_model;
    let gas = onchain_runtime::context::QueryContext::new(data, address)
        .query::<onchain_runtime::result_mode::ResultModeVerify>(&[], None, costs)
        .unwrap()
        .gas_cost;
    let transcript = onchain_runtime::transcript::Transcript::<crate::Db> {
        gas,
        effects: Default::default(),
        program: vec![].into(),
        version: None,
    };
    let call = ContractCall {
        address,
        entry_point: onchain_runtime::state::EntryPointBuf(b"claim".to_vec()),
        guaranteed_transcript: Some(Sp::new(transcript)),
        fallible_transcript: None,
        communication_commitment: transient_crypto::curve::Fr::from(0u64),
        proof: ProofVersioned::V4(transient_crypto::proofs::Proof::from_bytes(Vec::new())),
    };
    intent.actions = vec![ContractAction::Call(Sp::new(call))].into();
    let mut context: host::Context = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/private-state/context.json"
    ))
    .unwrap();
    context.providers.clear();
    context.operations.clear();
    context.attempt_id = "b".repeat(64);
    let setup = serde_json::to_vec(&json!({"hostContext": context, "stages": []})).unwrap();
    let chain_parameters = Box::new(ledger::structure::INITIAL_PARAMETERS.clone());
    (
        Contract::Call {
            intent,
            chain_parameters,
        },
        setup,
    )
}

/// Both intents of one completed proof session, and what its host needs to start the call.
pub(crate) struct ProvedSession {
    pub(crate) call: ProvedNativeIntent,
    pub(crate) deployment: ProvedNativeIntent,
    pub(crate) runtime: host::Runtime,
    pub(crate) descriptor: Vec<u8>,
    pub(crate) setup: Vec<u8>,
}

pub(crate) fn proved_session() -> ProvedSession {
    use ledger::structure::ContractAction;
    let (contract, address) = witness_test_contract();
    let Contract::Deployment {
        intent: deployment, ..
    } = contract
    else {
        unreachable!()
    };
    let Some(ContractAction::Deploy(deploy)) = deployment.actions.iter_deref().next() else {
        unreachable!()
    };
    let (Contract::Call { intent: call, .. }, setup) = plain_call_at(deploy.address()) else {
        unreachable!()
    };
    let policy = witness_test_descriptor().policy;
    let descriptor = json!({
        "abiVersion": 1,
        "policy": {"networkId": policy.network_id, "genesis": policy.genesis,
            "specVersion": policy.spec_version, "transactionVersion": policy.transaction_version,
            "profile": policy.profile, "maxDust": policy.max_dust.to_string()},
        "capabilities": {"chain": "chain", "funding": "wallet", "signing": "signer",
            "journal": "store"},
    });
    ProvedSession {
        call,
        runtime: witness_test_runtime(&address),
        deployment,
        descriptor: serde_json::to_vec(&descriptor).unwrap(),
        setup,
    }
}

impl Driver {
    /// Answer the snapshot of a `prepare` step on a chain where the contract holds the deployed
    /// state, or another one. Return the operation that the client then asks for.
    pub(crate) fn answer_snapshot(
        &mut self,
        deployment: &ProvedNativeIntent,
        changed: bool,
    ) -> Option<&'static str> {
        use ledger::structure::ContractAction;
        let Some(ContractAction::Deploy(deploy)) = deployment.actions.iter_deref().next() else {
            unreachable!()
        };
        let mut live = deploy.initial_state.clone();
        if changed {
            live.maintenance_authority.counter += 1;
        }
        let mut snapshot = signing_snapshot(self.adapter.policy.clone());
        snapshot.state.contract = snapshot.state.contract.insert(deploy.address(), live);
        let request = self.request().unwrap();
        self.complete(request.id, ServiceReply::Snapshot(snapshot))
            .unwrap();
        self.poll().unwrap();
        self.request().map(|request| request.operation)
    }
}

#[test]
fn a_call_priced_for_other_chain_parameters_never_asks_the_wallet() {
    let priced = ledger::structure::INITIAL_PARAMETERS.clone();
    let mut other_cost_model = priced.clone();
    other_cost_model.cost_model.validation_factor = base_crypto::cost_model::FixedPoint::ZERO;
    let mut other_fee_prices = priced.clone();
    other_fee_prices.fee_prices.overall_price =
        base_crypto::cost_model::FixedPoint::from_u64_div(11, 1);
    let cases = [
        (&priced, &other_cost_model, false),
        (&other_cost_model, &priced, false),
        (&other_cost_model, &other_cost_model, true),
        (&priced, &other_fee_prices, true),
    ];
    for (call, chain, accepted) in cases {
        let (Contract::Call { intent, .. }, setup) = plain_call() else {
            unreachable!()
        };
        let contract = Contract::Call {
            intent,
            chain_parameters: Box::new(call.clone()),
        };
        let mut driver = Driver::start(approval_descriptor(), &setup, contract).unwrap();
        require_plain_state(&mut driver);
        driver.command(Command::Prepare).unwrap();
        driver.poll().unwrap();
        let mut snapshot = signing_snapshot(driver.adapter.policy.clone());
        snapshot.state.parameters = Sp::new(chain.clone());
        let request = driver.request().unwrap();
        driver
            .complete(request.id, ServiceReply::Snapshot(snapshot))
            .unwrap();
        driver.poll().unwrap();
        let asked = driver.request().map(|request| request.operation);
        if accepted {
            assert_eq!(asked, Some("funding.native.v1"), "{}", driver.status());
        } else {
            assert_eq!(asked, None);
            let status = driver.status();
            assert_eq!(status["error"], "noctium_client_ChainParametersChanged");
        }
    }
}

#[test]
fn a_proved_state_comes_only_from_the_deployment_of_the_same_contract() {
    let session = proved_session();
    let call = Contract::Call {
        intent: session.call,
        chain_parameters: Box::new(ledger::structure::INITIAL_PARAMETERS.clone()),
    };
    let state = proved_deployment_state(&call, &session.deployment).unwrap();
    let empty = onchain_runtime::state::ContractState::<crate::Db>::default();
    assert_eq!(state, encode(&empty).unwrap());
    let refused = |contract: &Contract, deployment: &ProvedNativeIntent| {
        proved_deployment_state(contract, deployment) == Err(client::Error::Identity)
    };
    assert!(refused(&plain_call().0, &session.deployment));
    assert!(refused(&witness_test_contract().0, &session.deployment));
    let Contract::Call { intent, .. } = &call else {
        unreachable!()
    };
    assert!(refused(&call, intent));
}

#[test]
fn wallet_requests_share_the_plain_host_call_identity() {
    let (contract, setup) = plain_call();
    let mut driver = Driver::start(approval_descriptor(), &setup, contract).unwrap();
    require_plain_state(&mut driver);
    check_wallet_requests(
        driver,
        &"b".repeat(64),
        &"42".repeat(32),
        "Call",
        json!("claim"),
    );
}

#[test]
fn wallet_requests_distinguish_call_commitments_at_the_same_entrypoint() {
    use ledger::structure::ContractAction;
    let (mut contract, setup) = plain_call();
    let Contract::Call {
        intent,
        chain_parameters,
    } = &mut contract
    else {
        unreachable!()
    };
    let original = Contract::Call {
        intent: intent.clone(),
        chain_parameters: chain_parameters.clone(),
    };
    let mut first = Driver::start(approval_descriptor(), &setup, original).unwrap();
    require_plain_state(&mut first);
    let before = begin_funding(&mut first).metadata();
    let mut call = match intent.actions.iter_deref().next().unwrap() {
        ContractAction::Call(call) => (**call).clone(),
        _ => unreachable!(),
    };
    call.communication_commitment = transient_crypto::curve::Fr::from(1u64);
    intent.actions = vec![ContractAction::Call(Sp::new(call))].into();
    let mut driver = Driver::start(approval_descriptor(), &setup, contract).unwrap();
    require_plain_state(&mut driver);
    let fund = begin_funding(&mut driver);
    assert_eq!(fund.metadata()["entrypoint"], "claim");
    assert_eq!(
        fund.metadata()["contractAddress"],
        before["contractAddress"]
    );
    assert_eq!(
        fund.metadata()["intentSha256"],
        crate::artifacts::digest(&fund.private_bytes().unwrap())
    );
    assert_ne!(fund.metadata()["intentSha256"], before["intentSha256"]);
}

#[test]
fn changed_funded_intent_never_reaches_signing() {
    let (contract, address) = witness_test_contract();
    let mut runtime = Some(witness_test_runtime(&address));
    let mut driver =
        Driver::start_with_runtime(witness_test_descriptor(), &mut runtime, contract).unwrap();
    let fund = begin_funding(&mut driver);
    let RequestData::Fund { contract, .. } = &fund.data else {
        panic!("expected funding request");
    };
    let mut changed = contract.clone();
    changed.ttl = Timestamp::from_secs(2_000_000_001);
    let funded =
        crate::funding::one_intent("undeployed", crate::funding::CONTRACT_SEGMENT, changed);
    driver
        .complete(fund.id, ServiceReply::Funded(funded))
        .unwrap();
    driver.poll().unwrap();
    assert_eq!(
        driver.status()["error"],
        client::Error::AlteredTransaction.to_string()
    );
    assert!(driver.request().is_none());
}
