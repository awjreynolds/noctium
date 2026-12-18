fn begin_funding(driver: &mut Driver) -> Arc<Request> {
    driver.command(Command::Prepare).unwrap();
    driver.poll().unwrap();
    let snapshot = driver.request().unwrap();
    assert!(matches!(snapshot.data, RequestData::Snapshot));
    for key in ["attemptId", "contractAddress", "event"] {
        assert!(snapshot.metadata().get(key).is_none());
    }
    driver
        .complete(
            snapshot.id,
            ServiceReply::Snapshot(test_snapshot(driver.adapter.policy.clone())),
        )
        .unwrap();
    driver.poll().unwrap();
    driver.request().expect("funding request")
}

fn check_wallet_requests(mut driver: Driver, attempt: &str, address: &str, event: &str) {
    let fund = begin_funding(&mut driver);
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
            "attemptId": attempt,
            "contractAddress": address,
            "event": event,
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
    assert!(driver.complete(fund.id, ServiceReply::Failure).is_err());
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
    let driver =
        Driver::start_with_runtime(witness_test_descriptor(), &mut runtime, contract).unwrap();
    check_wallet_requests(driver, &"a".repeat(64), &address, "Deploy");
}

#[test]
fn wallet_requests_share_the_maintenance_event() {
    use ledger::structure::{ContractAction, MaintenanceUpdate};
    let Contract::Deployment { mut intent, .. } = witness_test_contract().0 else {
        unreachable!()
    };
    let update = MaintenanceUpdate::<crate::Db> {
        address: coin_structure::contract::ContractAddress(HashOutput([0x33; 32])),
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
    let driver =
        Driver::start_with_runtime(witness_test_descriptor(), &mut runtime, contract).unwrap();
    check_wallet_requests(driver, &"a".repeat(64), &address, "Maintain");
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

#[test]
fn wallet_requests_share_the_plain_host_call_identity() {
    use ledger::structure::{ContractAction, ContractCall, ProofVersioned};
    let Contract::Deployment { mut intent, .. } = witness_test_contract().0 else {
        unreachable!()
    };
    let call = ContractCall {
        address: coin_structure::contract::ContractAddress(HashOutput([0x42; 32])),
        entry_point: onchain_runtime::state::EntryPointBuf(b"claim".to_vec()),
        guaranteed_transcript: None,
        fallible_transcript: None,
        communication_commitment: transient_crypto::curve::Fr::from(0u64),
        proof: ProofVersioned::V3(transient_crypto::proofs::Proof(Vec::new())),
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
    let driver =
        Driver::start(witness_test_descriptor(), &setup, Contract::Proved(intent)).unwrap();
    check_wallet_requests(driver, &"b".repeat(64), &"42".repeat(32), "Call");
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
