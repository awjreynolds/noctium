// Request budgets, detachment, contract drift and browser replies through the actual driver.
fn begin_command(driver: &mut Driver, command: Command) -> Arc<Request> {
    driver.command(command).unwrap();
    driver.poll().unwrap();
    driver.request().expect("host request")
}

fn reply(driver: &mut Driver, value: ServiceReply) {
    let request = driver.request().expect("host request");
    driver.complete(request.id, value).unwrap();
    driver.poll().unwrap();
}

/// Broadcast one attempt and acknowledge every journal write.
fn submitted_driver() -> Driver {
    submit(begin_submission())
}

fn submit(driver: Driver) -> Driver {
    submit_with_reply(driver, Submission::Broadcast, Phase::Submitted, 2)
}

pub(crate) fn submit_with_reply(
    mut driver: Driver,
    submission: Submission,
    expected: Phase,
    revision: u64,
) -> Driver {
    for (phase, previous, revision) in [(Phase::Prepared, None, 1), (Phase::Submitted, Some(1), 2)]
    {
        let ack = persist_ack(&driver.request().unwrap(), phase, previous, revision);
        reply(&mut driver, ServiceReply::Persisted(ack));
    }
    assert_eq!(driver.request().unwrap().operation, "chain.submit.v1");
    reply(&mut driver, ServiceReply::Submitted(submission));
    let ack = persist_ack(&driver.request().unwrap(), expected, Some(2), revision);
    reply(&mut driver, ServiceReply::Persisted(ack));
    assert_eq!(driver.status()["durableAcknowledged"], true);
    driver
}

/// A client whose only attempt has an acknowledged journal record.
pub(crate) fn settled_driver() -> Driver {
    submitted_driver()
}

fn finalized(transaction: &BoundTransaction, chain: client::ChainIdentity) -> FinalizedReceipt {
    let height = transaction.after_height() + 1;
    FinalizedReceipt {
        chain,
        block_hash: "2".repeat(64),
        height,
        finalized_hash: "3".repeat(64),
        finalized_height: height + 1,
        extrinsic_hash: "4".repeat(64),
        extrinsic_index: 2,
        transaction_id: transaction.transaction_id().into(),
        intent_id: transaction.intent_id().into(),
        contract_address: transaction.contract_address().into(),
        event: transaction.event(),
        contract_state: transaction.expected_state().to_vec(),
        secondary_states: transaction.secondary_states().clone(),
    }
}

#[test]
fn a_long_wait_for_finality_can_still_be_detached_and_continued() {
    let mut driver = submitted_driver();
    for poll in 0..1_100 {
        begin_command(&mut driver, Command::Observe);
        reply(&mut driver, ServiceReply::Observed(Observation::Pending));
        assert_eq!(driver.status()["status"], "step_done", "poll {poll}");
    }
    assert!(driver.detachable());
    assert_eq!(driver.status()["durableAcknowledged"], true);
    begin_command(&mut driver, Command::Observe);
}

#[test]
fn a_failed_observation_leaves_an_acknowledged_record_detachable() {
    let mut driver = submitted_driver();
    begin_command(&mut driver, Command::Observe);
    reply(&mut driver, ServiceReply::Failure);
    let status = driver.status();
    assert_eq!(status["error"], client::Error::Uncertain.to_string());
    assert_eq!(status["durableAcknowledged"], true);
    assert!(driver.detachable());
}

#[test]
fn an_unacknowledged_journal_write_blocks_detachment_until_it_is_acknowledged() {
    let mut driver = submitted_driver();
    begin_command(&mut driver, Command::Deadline);
    let written = driver.request().unwrap();
    assert!(matches!(written.data, RequestData::Persist { .. }));
    reply(&mut driver, ServiceReply::Failure);
    assert_eq!(driver.status()["durableAcknowledged"], false);
    assert!(!driver.detachable());

    // A later failure that writes nothing cannot settle the earlier write.
    begin_command(&mut driver, Command::Observe);
    reply(&mut driver, ServiceReply::Failure);
    assert_eq!(driver.status()["durableAcknowledged"], false);
    assert!(!driver.detachable());
    begin_command(&mut driver, Command::Observe);
    reply(&mut driver, ServiceReply::Observed(Observation::Pending));
    assert!(!driver.detachable());

    begin_command(&mut driver, Command::Deadline);
    let ack = persist_ack(&driver.request().unwrap(), Phase::Uncertain, Some(2), 3);
    reply(&mut driver, ServiceReply::Persisted(ack));
    assert_eq!(driver.status()["durableAcknowledged"], true);
    assert!(driver.detachable());
}

#[test]
fn each_landed_attempt_without_a_receipt_has_its_own_code() {
    for (observation, code) in [
        (Observation::Merged, "noctium_client_IncludedElsewhere"),
        (Observation::Superseded, "noctium_client_StateSuperseded"),
        (Observation::FailedInPart, "noctium_client_FailedInPart"),
    ] {
        let mut driver = submitted_driver();
        begin_command(&mut driver, Command::Observe);
        reply(&mut driver, ServiceReply::Observed(observation));
        let status = driver.status();
        assert_eq!(status["status"], "step_error");
        assert_eq!(status["error"], code);
        assert_eq!(status["phase"], "Submitted");
        // The fixture is a deployment, which has no guaranteed part besides its fee.
        let applied = (code == "noctium_client_FailedInPart").then_some(json!(false));
        assert_eq!(status.get("guaranteedPartApplied"), applied.as_ref());
        assert!(status.get("receipt").is_none());
        assert!(status.get("privateCommitted").is_none());
        assert!(driver.request().is_none());
        assert!(matches!(
            driver.command(Command::Commit),
            Err(client::Error::State)
        ));
        assert!(driver.detachable());

        // Neither this handle nor a reload of the same record sends the spent bytes again.
        refuse_submission(&mut driver);
        let record = driver.state.as_ref().unwrap().attempt.as_ref().unwrap();
        let private_bytes = record.record().private_bytes().unwrap();
        let runtime = crate::client::tests::prepared_driver_fixture().1;
        let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
        driver.state.as_mut().unwrap().context = Zeroizing::new(context);
        begin_command(&mut driver, Command::Reload);
        reply(
            &mut driver,
            ServiceReply::Loaded(StoredRecord {
                private_bytes,
                revision: 2,
            }),
        );
        assert_eq!(
            driver.status()["status"],
            "step_done",
            "{}",
            driver.status()
        );
        refuse_submission(&mut driver);
        // Observation stays available and repeats the outcome.
        begin_command(&mut driver, Command::Observe);
    }
}

#[test]
fn a_partly_failed_call_reports_its_applied_prefix() {
    let (attempt, runtime) = crate::client::tests::prepared_call_driver_fixture();
    let mut driver = submit(begin_submission_for(prepared_driver_for(attempt, runtime)));
    begin_command(&mut driver, Command::Observe);
    reply(
        &mut driver,
        ServiceReply::Observed(Observation::FailedInPart),
    );
    let status = driver.status();
    assert_eq!(status["error"], "noctium_client_FailedInPart");
    assert_eq!(status["guaranteedPartApplied"], true);
}

fn refuse_submission(driver: &mut Driver) {
    driver.command(Command::Submit).unwrap();
    driver.poll().unwrap();
    assert!(driver.request().is_none());
    assert_eq!(driver.status()["error"], "noctium_client_State");
}

#[test]
fn a_reload_of_a_pending_attempt_can_still_be_submitted_again() {
    let mut driver = submitted_driver();
    begin_command(&mut driver, Command::Observe);
    reply(&mut driver, ServiceReply::Observed(Observation::Pending));
    let request = begin_command(&mut driver, Command::Submit);
    assert!(matches!(request.data, RequestData::Snapshot));
}

/// The first head time, in seconds, that proves that the fixture attempt expired.
const EXPIRED: u64 = 2_000_000_031;

/// Send one wire reply to the pending observation of a browser attempt.
fn observe_wire(client: &mut crate::witness_execution::WitnessClient, observed: &Json) -> Json {
    observe_wire_at(client, observed, EXPIRED)
}

fn observe_wire_at(
    client: &mut crate::witness_execution::WitnessClient,
    observed: &Json,
    host_time: u64,
) -> Json {
    use crate::witness_execution::WitnessClientCommand;
    client.command(WitnessClientCommand::Observe).unwrap();
    let id = client.request().unwrap().unwrap().id;
    let mut reply = observed.clone();
    reply["kind"] = json!("observed");
    let reply = serde_json::to_vec(&reply).unwrap();
    let reply = crate::browser_transport::decode_reply(&reply, host_time).unwrap();
    client.complete(id, reply).unwrap()
}

/// Evidence that matches the fixture deployment, for each final outcome of a relay.
fn relay_evidence(transaction: &BoundTransaction) -> [(&'static str, Json); 4] {
    let policy = transaction.policy();
    let chain = json!({"networkId": policy.network_id, "genesis": policy.genesis,
        "specVersion": policy.spec_version, "transactionVersion": policy.transaction_version,
        "profile": policy.profile});
    let receipt = finalized(transaction, serde_json::from_value(chain.clone()).unwrap());
    let mut superseded = receipt.clone();
    superseded.contract_state = {
        let mut state = onchain_runtime::state::ContractState::<crate::Db>::default();
        state.maintenance_authority.counter += 7;
        encode(&state).unwrap()
    };
    let absence = json!({"chain": chain, "afterHeight": transaction.after_height(),
        "finalizedHash": "3".repeat(64), "finalizedHeight": transaction.after_height() + 2,
        "blockTime": EXPIRED});
    let inclusion = json!({"chain": chain, "blockHash": receipt.block_hash,
        "height": receipt.height, "finalizedHash": receipt.finalized_hash,
        "finalizedHeight": receipt.finalized_height});
    let merged = hex::encode(crate::client::tests::merged_copy(transaction));
    [
        (
            "noctium_client_IncludedElsewhere",
            json!({"status": "merged", "transaction": merged, "inclusion": inclusion}),
        ),
        (
            "noctium_client_StateSuperseded",
            json!({"status": "superseded", "receipt": superseded.clone()}),
        ),
        (
            "noctium_client_FailedInPart",
            json!({"status": "failedInPart", "receipt": superseded}),
        ),
        (
            "noctium_client_ReportedExpired",
            json!({"status": "expired", "absence": absence}),
        ),
    ]
}

#[test]
fn a_relay_reports_an_outcome_only_with_evidence_for_its_transaction() {
    use crate::witness_execution::WitnessClient;
    let mut client = WitnessClient::from_driver(submitted_driver());
    let bound = submitted_transaction(&mut client);
    let evidence = relay_evidence(&bound);
    let own = hex::encode(bound.bytes());
    let zero = json!("0".repeat(64));
    let unrelated = encode(&crate::client::tests::unrelated_transaction()).unwrap();
    let altered: [(usize, &str, Json); 23] = [
        (0, "/transaction", json!(hex::encode(unrelated))),
        (0, "/transaction", json!(own)),
        (0, "/transaction", json!(format!("{own}00"))),
        (0, "/transaction", json!("00")),
        (0, "/inclusion/chain/genesis", zero.clone()),
        (0, "/inclusion/height", json!(bound.after_height())),
        (
            0,
            "/inclusion/finalizedHeight",
            json!(bound.after_height() + 1),
        ),
        (0, "/inclusion/blockHash", json!("x")),
        (1, "/receipt/contractState", json!(bound.expected_state())),
        (1, "/receipt/contractState", json!([1, 2, 3])),
        (1, "/receipt/transactionId", zero.clone()),
        (1, "/receipt/chain/genesis", zero.clone()),
        (1, "/receipt/height", json!(bound.after_height())),
        // A full success that the relay claims as a failure.
        (2, "/receipt/contractState", json!(bound.expected_state())),
        (2, "/receipt/transactionId", zero.clone()),
        (2, "/receipt/intentId", zero.clone()),
        (2, "/receipt/chain/genesis", zero.clone()),
        (2, "/receipt/height", json!(bound.after_height())),
        (3, "/absence/afterHeight", json!(bound.after_height() + 1)),
        (3, "/absence/finalizedHeight", json!(bound.after_height())),
        (3, "/absence/blockTime", json!(2_000_000_030u64)),
        (3, "/absence/chain/genesis", zero.clone()),
        (3, "/absence/finalizedHash", json!("x")),
    ];
    for (index, pointer, value) in altered {
        let mut reply = evidence[index].1.clone();
        *reply.pointer_mut(pointer).unwrap() = value;
        let status = observe_wire(&mut client, &reply);
        assert_eq!(
            status["error"], "noctium_client_Uncertain",
            "{index} {pointer}"
        );
        assert_eq!(status["phase"], "Submitted", "{index} {pointer}");
        assert!(client.request().unwrap().is_none());
    }
    for (code, reply) in &evidence {
        let mut client = WitnessClient::from_driver(submitted_driver());
        let status = observe_wire(&mut client, reply);
        assert_eq!(status["error"], *code);
        assert_eq!(status["phase"], "Submitted");
        assert!(client.request().unwrap().is_none());
    }
}

fn submitted_transaction(client: &mut crate::witness_execution::WitnessClient) -> BoundTransaction {
    let state = client.driver_for_test().state.as_ref().unwrap();
    state.attempt.as_ref().unwrap().transaction()
}

#[test]
fn a_relayed_expiry_is_never_journaled_and_a_later_receipt_corrects_it() {
    use crate::witness_execution::{WitnessClient, WitnessClientCommand};
    let mut client = WitnessClient::from_driver(submitted_driver());
    let bound = submitted_transaction(&mut client);
    let evidence = relay_evidence(&bound);
    for _ in 0..2 {
        let status = observe_wire(&mut client, &evidence[3].1);
        assert_eq!(status["status"], "step_error");
        assert_eq!(status["error"], "noctium_client_ReportedExpired");
        assert_eq!(status["phase"], "Submitted");
        assert_eq!(status["durableAcknowledged"], true);
        assert!(client.request().unwrap().is_none());
    }
    assert_eq!(
        client.command(WitnessClientCommand::Commit).err(),
        Some(crate::witness_execution::Error::Client(
            client::Error::State
        ))
    );

    let mut landed = evidence[2].1.clone();
    landed["status"] = json!("finalized");
    landed["receipt"]["contractState"] = json!(bound.expected_state());
    let status = observe_wire(&mut client, &landed);
    assert_eq!(status["operation"], "journal.persist.v1");
    let driver = client.driver_for_test();
    let ack = persist_ack(&driver.request().unwrap(), Phase::AwaitingCas, Some(2), 3);
    reply(driver, ServiceReply::Persisted(ack));
    let status = client.status();
    assert_eq!(status["status"], "step_done", "{status}");
    assert_eq!(status["phase"], "AwaitingCas");
    client.command(WitnessClientCommand::Commit).unwrap();
    let request = client.request().unwrap().unwrap();
    assert_eq!(request.metadata["operation"], "journal.persist.v1");
}

#[test]
fn a_relayed_block_time_must_be_plausible_seconds_near_the_host_clock() {
    use crate::witness_execution::WitnessClient;
    let mut client = WitnessClient::from_driver(submitted_driver());
    let bound = submitted_transaction(&mut client);
    let expired = relay_evidence(&bound)[3].1.clone();
    // The host clock is well before the time to live in the first rows.
    let now = 1_800_000_000;
    for (block_time, host_time, error) in [
        (now * 1000, now, "Uncertain"),
        (EXPIRED, now, "Uncertain"),
        (EXPIRED, EXPIRED - 61, "Uncertain"),
        (EXPIRED, EXPIRED - 60, "ReportedExpired"),
        (EXPIRED, EXPIRED + 1_000_000, "ReportedExpired"),
        (EXPIRED * 1000, EXPIRED, "Uncertain"),
        // The host clock itself runs in milliseconds or is wrong.
        (now * 1000, now * 1000, "Uncertain"),
        (100_000_000_000, u64::MAX, "ReportedExpired"),
        (100_000_000_001, u64::MAX, "Uncertain"),
        (EXPIRED, 0, "Uncertain"),
    ] {
        let mut reply = expired.clone();
        reply["absence"]["blockTime"] = json!(block_time);
        let status = observe_wire_at(&mut client, &reply, host_time);
        let case = format!("{block_time} at {host_time}");
        let error = format!("noctium_client_{error}");
        assert_eq!(status["error"], error, "{case}");
        assert_eq!(status["phase"], "Submitted", "{case}");
        assert!(client.request().unwrap().is_none(), "{case}");
    }
}

#[test]
fn superseded_evidence_needs_a_decodable_state_other_than_the_predicted_one() {
    let (attempt, _) = crate::client::tests::prepared_native_state_driver_fixture();
    let transaction = attempt.transaction();
    let chain = json!({"networkId": "undeployed", "genesis": "1".repeat(64),
        "specVersion": 3_000_000, "transactionVersion": 4, "profile": crate::profile::NAME});
    let receipt = finalized(&transaction, serde_json::from_value(chain).unwrap());
    transaction.check_receipt(&receipt).unwrap();
    let superseded = |contract_state| {
        transaction.check_outcome(&client::OutcomeEvidence::Superseded {
            receipt: FinalizedReceipt {
                contract_state,
                ..receipt.clone()
            },
        })
    };
    let mut other = onchain_runtime::state::ContractState::<crate::Db>::default();
    other.maintenance_authority.counter += 1;
    assert!(superseded(encode(&other).unwrap()).is_ok());
    assert_eq!(
        superseded(receipt.contract_state.clone()).err(),
        Some(client::Error::Receipt)
    );
    assert_eq!(
        superseded(vec![1, 2, 3]).err(),
        Some(client::Error::Receipt)
    );
}

#[test]
fn relay_evidence_answers_only_an_observation() {
    use crate::witness_execution::{WitnessClient, WitnessClientCommand};
    let driver = submitted_driver();
    let bound = driver
        .state
        .as_ref()
        .unwrap()
        .attempt
        .as_ref()
        .unwrap()
        .transaction();
    let mut reply = relay_evidence(&bound)[0].1.clone();
    reply["kind"] = json!("observed");
    let reply = serde_json::to_vec(&reply).unwrap();
    let mut client = WitnessClient::from_driver(driver);
    client.command(WitnessClientCommand::Submit).unwrap();
    let id = client.request().unwrap().unwrap().id;
    let reply = crate::browser_transport::decode_reply(&reply, EXPIRED).unwrap();
    assert_eq!(
        client.complete(id, reply).err(),
        Some(crate::witness_execution::Error::Client(
            client::Error::Identity
        ))
    );
    assert_eq!(client.request().unwrap().unwrap().id, id);
}

/// Prepare a call that was proved against `proved`, on a chain that holds `live`.
fn prepare_call_against(
    proved: &onchain_runtime::state::ContractState<crate::Db>,
    live: &onchain_runtime::state::ContractState<crate::Db>,
) -> Driver {
    let address = "42".repeat(32);
    let (contract, setup) = plain_call();
    let binding =
        ContractStateBinding::test_call(address, encode(proved).unwrap(), encode(proved).unwrap());
    let mut driver =
        Driver::start_with_state_binding(witness_test_descriptor(), &setup, contract, binding)
            .unwrap();
    begin_command(&mut driver, Command::Prepare);
    let mut snapshot = signing_snapshot(driver.adapter.policy.clone());
    snapshot.state.contract = snapshot
        .state
        .contract
        .insert(test_address(0x42), live.clone());
    reply(&mut driver, ServiceReply::Snapshot(snapshot));
    driver
}

#[test]
fn a_call_proved_on_a_replaced_state_never_asks_the_wallet() {
    use onchain_runtime::state::{ContractState, StateValue};
    let slots = |unrelated: u64| {
        let slot = |value: u64| StateValue::from(base_crypto::fab::AlignedValue::from(value));
        ContractState::<crate::Db> {
            data: onchain_runtime::state::ChargedState::new(StateValue::Array(
                vec![slot(7), slot(unrelated)].into(),
            )),
            ..Default::default()
        }
    };
    let proved = slots(1);
    let mut driver = prepare_call_against(&proved, &slots(2));
    let status = driver.status();
    assert_eq!(status["status"], "step_error");
    assert_eq!(status["error"], "noctium_client_StaleState");
    assert!(driver.request().is_none());
    assert!(driver.detachable());
    // Nothing was bound, so the host can retry when the chain state matches again.
    assert!(driver.command(Command::Prepare).is_ok());

    let unchanged = prepare_call_against(&proved, &proved);
    assert!(matches!(
        unchanged.request().unwrap().data,
        RequestData::Fund { .. }
    ));
}

#[test]
fn a_browser_submission_refusal_stays_uncertain_until_finality() {
    use crate::{
        browser_transport::decode_reply,
        witness_execution::{WitnessClient, WitnessClientCommand, WitnessClientReply},
    };
    fn wire(client: &mut WitnessClient, value: Json) -> Json {
        let id = client.request().unwrap().unwrap().id;
        let reply = decode_reply(&serde_json::to_vec(&value).unwrap(), 0).unwrap();
        client.complete(id, reply).unwrap()
    }
    fn acknowledge(client: &mut WitnessClient, revision: u64) -> Json {
        let bytes = client.request().unwrap().unwrap();
        let bytes = bytes.private_payload().unwrap();
        let record: Json = serde_json::from_slice(bytes).unwrap();
        wire(
            client,
            json!({"kind": "persisted", "identity": record["identity"],
                "recordSha256": crate::artifacts::digest(bytes),
                "revision": revision.to_string()}),
        )
    }
    let driver = prepared_driver();
    let snapshot = test_snapshot(driver.adapter.policy.clone());
    let chain = snapshot.chain.clone();
    let mut client = WitnessClient::from_driver(driver);
    client.command(WitnessClientCommand::Submit).unwrap();
    let id = client.request().unwrap().unwrap().id;
    client
        .complete(id, WitnessClientReply::Snapshot(snapshot))
        .unwrap();
    acknowledge(&mut client, 1);
    acknowledge(&mut client, 2);
    // The relay may have broadcast these bytes before it reported the refusal.
    wire(
        &mut client,
        json!({"kind": "submitted", "status": "rejected"}),
    );
    let status = acknowledge(&mut client, 3);
    assert_eq!(status["status"], "step_done");
    assert_eq!(status["phase"], "Uncertain");

    client.command(WitnessClientCommand::Observe).unwrap();
    let receipt = {
        let request = client.request().unwrap().unwrap();
        finalized(request.transaction().unwrap(), chain)
    };
    wire(
        &mut client,
        json!({"kind": "observed", "status": "finalized", "receipt": receipt}),
    );
    assert_eq!(acknowledge(&mut client, 4)["phase"], "AwaitingCas");
    client.command(WitnessClientCommand::Commit).unwrap();
    acknowledge(&mut client, 4);
    let request = client.request().unwrap().unwrap();
    assert_eq!(
        request.metadata["operation"],
        "private_state.compare_exchange.v1"
    );
    let record: Json = serde_json::from_slice(request.private_payload().unwrap()).unwrap();
    wire(
        &mut client,
        json!({"kind": "cas", "identity": record["identity"], "revision": "r1", "committed": true}),
    );
    let status = acknowledge(&mut client, 5);
    assert_eq!(status["phase"], "Committed");
    assert_eq!(status["privateCommitted"], true);
    assert!(client.request().unwrap().is_none());
}

fn recovering_driver() -> Driver {
    let (attempt, runtime) = crate::client::tests::prepared_driver_fixture();
    let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
    let descriptor = Descriptor {
        policy: attempt.transaction().policy().clone(),
        ..witness_test_descriptor()
    };
    let id = attempt.transaction().transaction_id().to_owned();
    let mut driver = Driver::recover_checked(descriptor, &context, &id).unwrap();
    driver.poll().unwrap();
    assert!(matches!(
        driver.request().unwrap().data,
        RequestData::Load(_)
    ));
    driver
}

#[test]
fn a_host_recovery_needs_the_saved_transaction_id() {
    use crate::witness_execution::{WitnessClient, WitnessClientReply};
    let (attempt, runtime) = crate::client::tests::prepared_driver_fixture();
    let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
    let policy = attempt.transaction().policy().clone();
    let descriptor = serde_json::to_vec(&json!({
        "abiVersion": 1,
        "policy": {"networkId": policy.network_id, "genesis": policy.genesis,
            "specVersion": policy.spec_version, "transactionVersion": policy.transaction_version,
            "profile": policy.profile, "maxDust": policy.max_dust.to_string()},
        "capabilities": {"chain": "chain", "funding": "wallet", "signing": "signer",
            "journal": "store"},
    }))
    .unwrap();
    let saved = attempt.transaction().transaction_id().to_owned();
    for malformed in ["", &saved[1..], &"F".repeat(64)] {
        assert_eq!(
            WitnessClient::recover(&descriptor, &context, malformed).err(),
            Some(crate::witness_execution::Error::Client(
                client::Error::Identity
            ))
        );
    }
    for (id, error) in [
        (saved, Json::Null),
        ("0".repeat(64), json!("noctium_client_Identity")),
    ] {
        let mut client = WitnessClient::recover(&descriptor, &context, &id).unwrap();
        client.poll().unwrap();
        let request = client.request().unwrap().unwrap().id;
        let loaded = WitnessClientReply::Loaded(StoredRecord {
            private_bytes: attempt.record().private_bytes().unwrap(),
            revision: 1,
        });
        let status = client.complete(request, loaded).unwrap();
        assert_eq!(status["error"], error);
        if error.is_null() {
            assert_eq!(client.transaction().unwrap(), attempt.transaction().bytes());
        } else {
            assert_eq!(
                client.transaction().err(),
                Some(crate::witness_execution::Error::Client(
                    client::Error::State
                ))
            );
        }
    }
}

#[test]
fn recovery_reports_an_absent_record_apart_from_a_failed_journal() {
    let absent = crate::browser_transport::decode_reply(br#"{"kind":"absent"}"#, 0).unwrap();
    let mut client = crate::witness_execution::WitnessClient::from_driver(recovering_driver());
    let id = client.request().unwrap().unwrap().id;
    let status = client.complete(id, absent).unwrap();
    assert_eq!(status["error"], "noctium_client_NoRecord");
    assert!(client.detachable());

    let mut driver = recovering_driver();
    reply(&mut driver, ServiceReply::Failure);
    assert_eq!(driver.status()["error"], "noctium_client_Persistence");
}

#[test]
fn checked_recovery_refuses_another_transaction_before_any_action() {
    for (attempt, runtime) in [
        crate::client::tests::prepared_call_driver_fixture(),
        crate::client::tests::prepared_driver_fixture(),
    ] {
        let descriptor = || Descriptor {
            policy: attempt.transaction().policy().clone(),
            ..witness_test_descriptor()
        };
        let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
        let saved = attempt.record().identity().transaction_id.clone();
        for id in ["", "f", &saved.to_uppercase(), &format!("{saved}0")] {
            let refused = Driver::recover_checked(descriptor(), &context, id);
            assert_eq!(refused.err(), Some(client::Error::Identity), "{id}");
        }
        for (id, accepted) in [(saved.as_str(), true), (&"f".repeat(64), false)] {
            let mut driver = Driver::recover_checked(descriptor(), &context, id).unwrap();
            driver.poll().unwrap();
            let load = driver.request().unwrap();
            assert_eq!(load.operation, "journal.load.v1");
            let stored = StoredRecord {
                private_bytes: attempt.record().private_bytes().unwrap(),
                revision: 1,
            };
            driver
                .complete(load.id, ServiceReply::Loaded(stored))
                .unwrap();
            driver.poll().unwrap();
            assert!(driver.request().is_none());
            let status = driver.status();
            assert_eq!(status["transactionId"] == json!(saved), accepted);
            assert_eq!(
                status["error"] == json!("noctium_client_Identity"),
                !accepted
            );
            if accepted {
                assert_eq!(driver.transaction().unwrap(), attempt.transaction().bytes());
                driver.command(Command::Submit).unwrap();
            } else {
                assert_eq!(driver.transaction().err(), Some(client::Error::State));
                assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
            }
        }
    }
}

#[test]
fn a_failed_read_never_vouches_for_a_record_that_no_journal_acknowledged() {
    let mut driver = prepared_driver();
    // A wrong flag must not survive the check against the acknowledged digest.
    driver.state.as_mut().unwrap().durable = true;
    driver.command(Command::Submit).unwrap();
    driver.poll().unwrap();
    let read = driver.request().unwrap();
    assert_eq!(read.operation, "chain.snapshot.v1");
    driver.complete(read.id, ServiceReply::Failure).unwrap();
    driver.poll().unwrap();
    assert_eq!(driver.status()["status"], "step_error");
    assert!(!driver.detachable());
}

/// The text for one phase in the C header, or nothing unless exactly one entry describes it.
fn phase_in_c_header(name: &str) -> Option<String> {
    let header = include_str!("../../include/noctium_native.h");
    let (_, entries) = header.split_once("\n   Phases in a step:\n")?;
    let (entries, _) = entries.split_once("\n\n")?;
    let start = format!("     {name}: ");
    let mut found = entries.split(&start).skip(1);
    let (entry, None) = (found.next()?, found.next()) else {
        return None;
    };
    let mut lines = entry.lines();
    let mut text = lines.next()?.to_owned();
    // The further lines of an entry are indented more than its phase.
    for line in lines.take_while(|line| line.starts_with("       ")) {
        text.push(' ');
        text.push_str(line.trim());
    }
    Some(text)
}

#[test]
fn native_pointer_contracts_match_the_c_header() {
    let header = include_str!("../../include/noctium_native.h");
    let collection = include_str!("../collection_ffi.rs");
    let typed = include_str!("../native_ffi/typed_call.rs");
    let requirements = "writable, correctly aligned and non-overlapping";
    assert!(header.contains(requirements));
    for (source, name, output) in [
        (collection, "noctium_ledger_collection_page", "out_result"),
        (typed, "noctium_native_prepare_call", "out_session"),
    ] {
        let declaration = format!("pub unsafe extern \"C\" fn {name}(");
        let (before, _) = source.split_once(&declaration).unwrap();
        let docs = before.rsplit("\n\n").next().unwrap();
        assert!(docs.contains("# Safety"), "{name}");
        assert!(
            docs.contains(&format!(
                "`{output}` must be {requirements} with all inputs"
            )),
            "{name}: {docs}"
        );
    }
    let mut getters = Vec::new();
    for item in collection.split("\n\n") {
        if let Some((docs, signature)) =
            item.split_once("pub unsafe extern \"C\" fn noctium_ledger_")
        {
            let (name, _) = signature.split_once('(').unwrap();
            if name != "collection_page" {
                assert!(
                    docs.contains(r"# Safety\nSee [`noctium_ledger_collection_page`]."),
                    "{name}: {docs}"
                );
                getters.push(name);
            }
        }
    }
    getters.sort_unstable();
    assert_eq!(
        getters,
        [
            "cell_get",
            "collection_size",
            "counter_get",
            "list_head",
            "map_lookup",
            "set_member"
        ]
    );
}

#[test]
fn the_c_header_describes_every_phase() {
    let (_, phases) = include_str!("../lifecycle.rs")
        .split_once("pub enum Phase {\n")
        .unwrap();
    let (phases, _) = phases.split_once("\n}").unwrap();
    for line in phases.lines() {
        let name = line.trim().strip_suffix(',').unwrap();
        assert!(name.chars().all(|c| c.is_ascii_alphabetic()), "{name}");
        let text = phase_in_c_header(name);
        assert!(text.is_some(), "noctium_native.h does not describe {name}");
    }
    for (phase, advice) in [
        (Phase::Conflicted, "took effect"),
        (Phase::Conflicted, "Never repeat the call"),
        (Phase::Conflicted, "reconcile the private state"),
        (
            Phase::PartiallyAccepted,
            "before the checkpoint took effect",
        ),
        (Phase::PartiallyAccepted, "Do not repeat the call blindly"),
    ] {
        let text = phase_in_c_header(&format!("{phase:?}")).unwrap();
        assert!(text.contains(advice), "{phase:?}: {text}");
    }
}

fn reload_for_close(driver: &mut Driver, result: ServiceReply) {
    let state = driver.state.as_mut().unwrap();
    let context = crate::client::tests::prepared_driver_fixture()
        .1
        .recovery_context()
        .unwrap();
    state.context = Zeroizing::new(serde_json::to_vec(&context).unwrap());
    assert_eq!(
        begin_command(driver, Command::Reload).operation,
        "journal.load.v1"
    );
    reply(driver, result);
}

#[test]
fn close_after_first_snapshot_failure_and_missing_record() {
    let mut driver = prepared_driver();
    assert_eq!(
        begin_command(&mut driver, Command::Submit).operation,
        "chain.snapshot.v1"
    );
    reply(&mut driver, ServiceReply::Failure);
    assert!(!driver.detachable());
    reload_for_close(&mut driver, ServiceReply::Absent);
    assert_eq!(driver.status()["error"], "noctium_client_NoRecord");
    assert!(!driver.detachable());
    driver.command(Command::parse("discard").unwrap()).unwrap();
    driver.poll().unwrap();
    assert_eq!(driver.transaction(), Err(client::Error::State));
    assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
    assert!(driver.detachable());
}

#[test]
fn discard_requires_confirmed_absence_and_no_prior_write() {
    let mut fresh = prepared_driver();
    assert_eq!(fresh.command(Command::Discard), Err(client::Error::State));
    reload_for_close(&mut fresh, ServiceReply::Failure);
    assert_eq!(fresh.command(Command::Discard), Err(client::Error::State));
    assert!(!fresh.detachable());

    let mut lost = begin_submission();
    assert_eq!(lost.command(Command::Discard), Err(client::Error::State));
    reply(&mut lost, ServiceReply::Failure);
    reply(&mut lost, ServiceReply::Failure);
    let mut restored = recovering_driver();
    let (attempt, _) = crate::client::tests::prepared_driver_fixture();
    reply(
        &mut restored,
        ServiceReply::Loaded(StoredRecord {
            private_bytes: attempt.record().private_bytes().unwrap(),
            revision: 1,
        }),
    );
    assert_eq!(restored.status()["durableAcknowledged"], true);
    for mut driver in [lost, submitted_driver(), restored] {
        reload_for_close(&mut driver, ServiceReply::Absent);
        assert_eq!(driver.status()["error"], "noctium_client_NoRecord");
        assert_eq!(driver.command(Command::Discard), Err(client::Error::State));
        assert!(!driver.detachable());
    }
}

#[test]
fn native_step_characterizes_pending_and_failed_observation() {
    let mut driver = submitted_driver();
    let before = driver.status();
    assert_eq!(driver.command(Command::Prepare), Err(client::Error::State));
    assert_eq!(driver.status(), before);
    assert!(driver.request().is_none());

    driver.state.as_mut().unwrap().contract = Some(witness_test_contract().0);
    assert_eq!(driver.command(Command::Prepare), Err(client::Error::State));
    assert_eq!(driver.status(), before);
    assert!(driver.request().is_none());
    driver.state.as_mut().unwrap().contract = None;

    begin_command(&mut driver, Command::Observe);
    reply(&mut driver, ServiceReply::Observed(Observation::Pending));
    let pending = driver.status();
    assert_eq!(pending["status"], "step_done");
    assert_eq!(pending["durableAcknowledged"], true);
    assert!(driver.detachable());

    begin_command(&mut driver, Command::Observe);
    reply(&mut driver, ServiceReply::Failure);
    let failed = driver.status();
    assert_eq!(failed["status"], "step_error");
    assert_eq!(failed["error"], client::Error::Uncertain.to_string());
    assert_eq!(failed["durableAcknowledged"], true);
    assert!(driver.request().is_none());
    assert!(driver.detachable());
}
