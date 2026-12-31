use super::*;
use crate::refusal::refused;
include!("approval_tests.rs");
include!("lifecycle_tests.rs");
include!("persistence_tests.rs");
use base_crypto::{hash::HashOutput, time::Timestamp};
use futures::FutureExt;
use rand::{Rng, SeedableRng, rngs::StdRng};
use storage::arena::Sp;

#[test]
fn maintenance_preparation_requires_the_frozen_successor() {
    let expected = [1, 2, 3];
    assert!(check_maintenance_successor(Some(&expected), &expected).is_ok());
    assert!(matches!(
        check_maintenance_successor(Some(&expected), &[1, 2, 4]),
        Err(client::Error::Identity)
    ));
    assert!(matches!(
        check_maintenance_successor(None, &expected),
        Err(client::Error::State)
    ));
}

#[test]
fn deployment_conversion_is_ready_inside_an_executor() {
    use ledger::structure::{ContractAction, ContractDeploy, Intent};
    let mut rng = StdRng::from_seed([23; 32]);
    let deployment = ContractDeploy {
        initial_state: onchain_runtime::state::ContractState::<crate::Db>::default(),
        nonce: HashOutput([4; 32]),
    };
    let address = deployment.address();
    let intent: NativeIntent = Intent {
        actions: vec![ContractAction::Deploy(Sp::new(deployment))].into(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rng.r#gen(),
        ttl: Timestamp::from_secs(2_000_000_000),
    };
    let converted = futures::executor::block_on(async { proofless_deployment(&intent) }).unwrap();
    let Some(ContractAction::Deploy(actual)) = converted.actions.iter_deref().next() else {
        panic!("expected native deployment")
    };
    assert_eq!(actual.address(), address);
    assert_eq!(converted.ttl, intent.ttl);
    assert_eq!(converted.binding_commitment, intent.binding_commitment);
}

#[test]
fn a_second_action_is_refused_before_it_can_be_dropped() {
    use ledger::structure::{ContractAction, ContractDeploy, Intent, MaintenanceUpdate};
    let deploy = |byte| {
        ContractAction::Deploy(Sp::new(ContractDeploy {
            initial_state: onchain_runtime::state::ContractState::<crate::Db>::default(),
            nonce: HashOutput([byte; 32]),
        }))
    };
    let maintain = |byte| {
        ContractAction::Maintain(MaintenanceUpdate::<crate::Db> {
            address: test_address(byte),
            updates: vec![].into(),
            counter: 0,
            signatures: vec![].into(),
        })
    };
    let intent = |actions: Vec<_>| -> NativeIntent {
        Intent {
            actions: actions.into(),
            guaranteed_unshielded_offer: None,
            fallible_unshielded_offer: None,
            dust_actions: None,
            binding_commitment: StdRng::from_seed([23; 32]).r#gen(),
            ttl: Timestamp::from_secs(2_000_000_000),
        }
    };
    proofless_deployment(&intent(vec![deploy(4)])).unwrap();
    proofless_maintenance(&intent(vec![maintain(4)])).unwrap();
    for converted in [
        proofless_deployment(&intent(vec![deploy(4), deploy(5)])),
        proofless_deployment(&intent(vec![deploy(4), maintain(5)])),
        proofless_maintenance(&intent(vec![maintain(4), maintain(5)])),
    ] {
        assert_eq!(converted.err(), Some(client::Error::InvalidTransaction));
    }
}

fn witness_test_contract() -> (Contract, String) {
    use ledger::structure::{ContractAction, ContractDeploy, Intent};
    let mut rng = StdRng::from_seed([19; 32]);
    let deployment = ContractDeploy {
        initial_state: onchain_runtime::state::ContractState::<crate::Db>::default(),
        nonce: HashOutput([3; 32]),
    };
    let address = hex::encode(deployment.address().0.0);
    let intent: ProvedNativeIntent = Intent {
        actions: vec![ContractAction::Deploy(Sp::new(deployment))].into(),
        guaranteed_unshielded_offer: None,
        fallible_unshielded_offer: None,
        dust_actions: None,
        binding_commitment: rng.r#gen(),
        ttl: Timestamp::from_secs(2_000_000_000),
    };
    (
        Contract::Deployment {
            intent,
            entrypoint: "claim".into(),
        },
        address,
    )
}

fn witness_test_runtime(target: &str) -> host::Runtime {
    let context: host::Context = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/private-state/context.json"
    ))
    .unwrap();
    let private_inputs = BTreeMap::from([("left".into(), "UIntRange<256>".into())]);
    let mut runtime =
        host::Runtime::new(context, &private_inputs, target.into(), "claim".into()).unwrap();
    runtime
        .stage(host::Stage {
            abi_version: 1,
            operation: host::STAGE.into(),
            capability: "store".into(),
            key: "claims/receipt".into(),
            ty: "UIntRange<256>".into(),
            value: json!("5"),
        })
        .unwrap();
    runtime.execution_finished(true).unwrap();
    runtime
}

fn witness_test_descriptor() -> Descriptor {
    Descriptor {
        abi_version: 1,
        policy: NetworkPolicy {
            network_id: "undeployed".into(),
            genesis: "8".repeat(64),
            spec_version: 1,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
            max_dust: 1,
        },
        capabilities: Capabilities {
            chain: "chain".into(),
            funding: "wallet".into(),
            signing: "signer".into(),
            journal: "store".into(),
        },
    }
}

#[test]
fn witness_driver_rejects_target_mismatch_without_consuming_source_runtime() {
    let (contract, address) = witness_test_contract();
    let mut source = Some(witness_test_runtime(&"b".repeat(64)));
    assert_eq!(
        Driver::start_with_runtime(witness_test_descriptor(), &mut source, contract,).err(),
        Some(client::Error::Identity)
    );
    assert!(source.is_some());

    let (contract, _) = witness_test_contract();
    let mut source = Some(witness_test_runtime(&address));
    let mut invalid_descriptor = witness_test_descriptor();
    invalid_descriptor.abi_version = 2;
    assert_eq!(
        Driver::start_with_runtime(invalid_descriptor, &mut source, contract).err(),
        Some(client::Error::Policy)
    );
    assert!(source.is_some());

    let (contract, _) = witness_test_contract();
    let mut driver =
        Driver::start_with_runtime(witness_test_descriptor(), &mut source, contract).unwrap();
    assert!(source.is_none());
    let recovery: Json = serde_json::from_slice(&driver.state.as_ref().unwrap().context).unwrap();
    assert_eq!(recovery["recoveryVersion"], 1);
    assert_eq!(recovery["target"], address);
    assert_eq!(recovery["entrypoint"], "claim");
    let attempt_id = recovery["context"]["attemptId"]
        .as_str()
        .unwrap()
        .to_owned();
    let runtime = driver.state.as_mut().unwrap().runtime.as_mut().unwrap();
    runtime
        .notify(host::Notice {
            abi_version: 1,
            event: "bind".into(),
            attempt_id: attempt_id.clone(),
            transaction_id: "c".repeat(64),
        })
        .unwrap();
    let journal = runtime.private_journal().unwrap();
    assert_eq!(journal["transactionId"], "c".repeat(64));
    assert_eq!(journal["contractAddress"], address);
    assert_eq!(journal["writes"]["claims/receipt"]["value"], "5");
    refused(
        runtime.notify(host::Notice {
            abi_version: 1,
            event: "bind".into(),
            attempt_id: attempt_id.clone(),
            transaction_id: "d".repeat(64),
        }),
        "invalid host lifecycle state",
    );
    assert_eq!(runtime.private_journal().unwrap(), journal);

    for event in ["persisted", "submitted", "accepted"] {
        let request_cas = runtime
            .notify(host::Notice {
                abi_version: 1,
                event: event.into(),
                attempt_id: attempt_id.clone(),
                transaction_id: "c".repeat(64),
            })
            .unwrap();
        assert_eq!(request_cas, event == "accepted");
    }
    runtime.begin_cas(17).unwrap();
    let cas_request = runtime.private_arguments().unwrap();
    assert_eq!(cas_request["journal"]["transactionId"], "c".repeat(64));
    assert_eq!(
        cas_request["journal"]["writes"]["claims/receipt"]["value"],
        "5"
    );
    runtime
        .finish_cas(
            17,
            Some(host::CAS),
            Some("store"),
            Some(host::CAS_SCHEMA),
            json!({
                "attemptId": attempt_id,
                "transactionId": "c".repeat(64),
                "journalDigest": journal["journalDigest"],
                "outcome": "committed",
                "baseRevision": journal["baseRevision"],
                "revision": "r1"
            }),
        )
        .unwrap();
    refused(runtime.private_journal(), "invalid host lifecycle state");
}

#[test]
fn typed_recovery_envelope_keeps_the_original_host_attempt_identity() {
    let context: Json = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/private-state/context.json"
    ))
    .unwrap();
    let envelope = json!({
        "recoveryVersion": 1,
        "context": context,
        "typed": true,
        "typedInputs": ["lookup"],
        "typedSchemas": [],
        "target": "a".repeat(64),
        "entrypoint": "claim"
    });
    let bytes = serde_json::to_vec(&envelope).unwrap();
    let restored = recovery_host_context(&bytes).unwrap();
    assert_eq!(restored.attempt_id, "a".repeat(64));
    assert_eq!(restored.namespace, "wallet_A");
    assert_eq!(restored.base_revision, "r0");
}

#[test]
fn recover_accepts_typed_witness_context_envelope() {
    let context: Json = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/private-state/context.json"
    ))
    .unwrap();
    let envelope = json!({
        "recoveryVersion": 1,
        "context": context,
        "typed": true,
        "typedInputs": ["lookup"],
        "typedSchemas": [],
        "target": "a".repeat(64),
        "entrypoint": "claim"
    });
    let bytes = serde_json::to_vec(&envelope).unwrap();
    let id = "c".repeat(64);
    let driver = Driver::recover_checked(witness_test_descriptor(), &bytes, &id).unwrap();
    assert!(driver.task.is_some());
}

#[test]
fn new_wire_identities_and_budgets_are_lossless_decimal_strings() {
    let policy = NetworkPolicy {
        network_id: "undeployed".into(),
        genesis: "8".repeat(64),
        spec_version: 1,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 1,
    };
    let request = Request {
        approval: None,
        id: 9_007_199_254_740_993,
        operation: "chain.snapshot.v1",
        capability: "chain".into(),
        schema: "native.snapshot.v1",
        policy,
        data: RequestData::Snapshot,
    };
    assert_eq!(request.metadata()["requestId"], "9007199254740993");
    let wire = json!({"abiVersion":1,"policy":{"networkId":"undeployed","genesis":"8".repeat(64),"specVersion":1,"transactionVersion":4,"profile":crate::profile::NAME,"maxDust":"340282366920938463463374607431768211455"},"capabilities":{"chain":"chain","funding":"wallet","signing":"signer","journal":"store"}});
    let descriptor: Descriptor = serde_json::from_value(wire.clone()).unwrap();
    assert_eq!(descriptor.policy.max_dust, u128::MAX);
    for value in [
        json!(1),
        json!("01"),
        json!("-1"),
        json!("340282366920938463463374607431768211456"),
    ] {
        let mut bad = wire.clone();
        bad["policy"]["maxDust"] = value;
        let reason = if bad["policy"]["maxDust"].is_number() {
            "invalid type: integer `1`, expected a string"
        } else {
            "invalid_native_budget"
        };
        crate::refusal::refused(serde_json::from_value::<Descriptor>(bad), reason);
    }
}
#[test]
fn maintenance_recovery_requires_a_canonical_id_and_maintenance_event() {
    for id in [
        String::new(),
        "A".repeat(64),
        "a".repeat(63),
        "z".repeat(64),
    ] {
        assert!(matches!(
            RecoveryScope::maintenance(&id),
            Err(client::Error::Identity)
        ));
        assert!(matches!(
            RecoveryScope::prepared_maintenance(&id),
            Err(client::Error::Identity)
        ));
    }
    for (attempt, _) in [
        crate::client::tests::prepared_call_driver_fixture(),
        crate::client::tests::prepared_driver_fixture(),
    ] {
        let bound = attempt.transaction();
        for scope in [
            RecoveryScope::maintenance(bound.transaction_id()).unwrap(),
            RecoveryScope::prepared_maintenance(bound.transaction_id()).unwrap(),
        ] {
            assert_eq!(
                scope.validate_transaction(&bound),
                Err(client::Error::Identity)
            );
        }
    }
}

#[test]
fn checked_reload_requires_a_signed_call_and_the_expected_transaction() {
    fn reload(
        attempt: &SubmissionAttempt,
        runtime: &host::Runtime,
        expected_transaction: &str,
        record: Zeroizing<Vec<u8>>,
    ) -> Driver {
        let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
        let mut driver = Driver::recover_from_journal(
            Descriptor {
                policy: attempt.transaction().policy().clone(),
                ..witness_test_descriptor()
            },
            &context,
            Recovery {
                target: None,
                scope: RecoveryScope::call(expected_transaction).unwrap(),
                trusted_immutable_digest: None,
            },
        )
        .unwrap();
        driver.poll().unwrap();
        let request = driver.request().unwrap();
        assert!(matches!(&request.data, RequestData::Load(id)
            if id == &attempt.record().identity().attempt_id));
        driver
            .complete(
                request.id,
                ServiceReply::Loaded(StoredRecord {
                    private_bytes: record,
                    revision: 1,
                }),
            )
            .unwrap();
        driver.poll().unwrap();
        assert!(driver.request().is_none());
        driver
    }

    fn check_refused(mut driver: Driver) {
        let status = driver.status();
        assert_eq!(status["error"], client::Error::Identity.to_string());
        assert!(status.get("phase").is_none());
        assert_eq!(driver.transaction().err(), Some(client::Error::State));
        assert_eq!(
            driver.current_state_context().err(),
            Some(client::Error::State)
        );
        for command in [Command::Submit, Command::Observe, Command::Commit] {
            assert_eq!(driver.command(command), Err(client::Error::State));
        }
    }

    let (call, runtime) = crate::client::tests::prepared_call_driver_fixture();
    let tx = &call.record().identity().transaction_id;
    let record = || call.record().private_bytes().unwrap();
    let recovered = reload(&call, &runtime, tx, record()).status();
    assert_eq!(recovered["transactionId"], *tx);
    assert_eq!(recovered["event"], "Call");
    assert_eq!(recovered["phase"], "Prepared");
    check_refused(reload(&call, &runtime, &"f".repeat(64), record()));

    let (deployment, runtime) = crate::client::tests::prepared_driver_fixture();
    let tx = &deployment.record().identity().transaction_id;
    let record = deployment.record().private_bytes().unwrap();
    let mut mislabelled: Json = serde_json::from_slice(&record).unwrap();
    check_refused(reload(&deployment, &runtime, tx, record));

    // The event label must agree with the actual signed action.
    mislabelled["bound"]["event"] = json!("Call");
    check_refused(reload(
        &deployment,
        &runtime,
        tx,
        Zeroizing::new(serde_json::to_vec(&mislabelled).unwrap()),
    ));
}

#[test]
fn reload_rejects_crossed_policy_context_and_immutable_attempt() {
    let (attempt, runtime) = crate::client::tests::prepared_driver_fixture();
    let context = runtime.recovery_context().unwrap();
    let identity = attempt.record().identity();
    let record =
        || serde_json::from_slice::<Json>(&attempt.record().private_bytes().unwrap()).unwrap();
    let new_driver = |context: &Json| {
        Driver::recover_checked(
            Descriptor {
                policy: attempt.transaction().policy().clone(),
                ..witness_test_descriptor()
            },
            &serde_json::to_vec(context).unwrap(),
            attempt.transaction().transaction_id(),
        )
        .unwrap()
    };
    let load = |driver: &mut Driver, record: Json, revision| {
        driver.poll().unwrap();
        let request = driver.request().unwrap();
        assert!(matches!(&request.data, RequestData::Load(id) if id == &identity.attempt_id));
        driver
            .complete(
                request.id,
                ServiceReply::Loaded(StoredRecord {
                    private_bytes: Zeroizing::new(serde_json::to_vec(&record).unwrap()),
                    revision,
                }),
            )
            .unwrap();
        driver.poll().unwrap();
        assert!(driver.request().is_none());
        driver.status()
    };

    let mut wrong_policy = record();
    wrong_policy["bound"]["policy"]["genesis"] = json!("b".repeat(64));
    let mut driver = new_driver(&context);
    let status = load(&mut driver, wrong_policy, 1);
    assert_eq!(status["error"], client::Error::Network.to_string());
    assert_eq!(driver.transaction().err(), Some(client::Error::State));

    let mut wrong_context = context.clone();
    wrong_context["context"]["namespace"] = json!("crossed");
    let mut driver = new_driver(&wrong_context);
    let status = load(&mut driver, record(), 1);
    assert_eq!(status["error"], client::Error::Identity.to_string());
    assert_eq!(driver.transaction().err(), Some(client::Error::State));

    let mut driver = new_driver(&context);
    assert_eq!(load(&mut driver, record(), 1)["phase"], "Prepared");
    let mut submitted = record();
    submitted["phase"] = json!("Submitted");
    driver.command(Command::Reload).unwrap();
    assert_eq!(
        load(&mut driver, submitted.clone(), 2)["phase"],
        "Submitted"
    );

    let pinned_driver = || {
        Driver::recover_from_journal(
            Descriptor {
                policy: attempt.transaction().policy().clone(),
                ..witness_test_descriptor()
            },
            &serde_json::to_vec(&context).unwrap(),
            Recovery {
                target: None,
                scope: RecoveryScope::Contract,
                trusted_immutable_digest: Some(attempt.record().immutable_digest().unwrap()),
            },
        )
        .unwrap()
    };
    let mut pinned = pinned_driver();
    assert_eq!(
        load(&mut pinned, submitted.clone(), 2)["phase"],
        "Submitted"
    );

    // A different attempt body can have the same attempt ID and signed transaction.
    submitted["bound"]["afterHeight"] = json!(21);
    let mut pinned = pinned_driver();
    let status = load(&mut pinned, submitted.clone(), 3);
    assert_eq!(status["error"], client::Error::Identity.to_string());
    assert_eq!(pinned.transaction().err(), Some(client::Error::State));

    driver.command(Command::Reload).unwrap();
    let status = load(&mut driver, submitted, 3);
    assert_eq!(status["error"], client::Error::Identity.to_string());
    assert_eq!(status["durableAcknowledged"], false);
}

#[test]
fn observed_rejection_requires_a_correlated_durable_acknowledgement() {
    let (attempt, runtime) = crate::client::tests::prepared_driver_fixture();
    let context = serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap();
    let descriptor = || Descriptor {
        policy: attempt.transaction().policy().clone(),
        ..witness_test_descriptor()
    };
    let identity = attempt.record().identity();
    let reload = |private_bytes, revision| {
        let id = attempt.transaction().transaction_id().to_owned();
        let mut driver = Driver::recover_checked(descriptor(), &context, &id).unwrap();
        driver.poll().unwrap();
        let request = driver.request().unwrap();
        assert!(matches!(&request.data, RequestData::Load(id) if id == &identity.attempt_id));
        driver
            .complete(
                request.id,
                ServiceReply::Loaded(StoredRecord {
                    private_bytes,
                    revision,
                }),
            )
            .unwrap();
        driver.poll().unwrap();
        driver
    };
    let check_rejected = |driver: &Driver| {
        let status = driver.status();
        assert_eq!(status["status"], "step_done");
        assert_eq!(status["phase"], "Rejected");
        assert_eq!(status["attemptId"], identity.attempt_id);
        assert_eq!(status["transactionId"], identity.transaction_id);
        assert_eq!(status["durableAcknowledged"], true);
        assert!(status.get("receipt").is_none());
        assert!(status.get("privateCommitted").is_none());
        assert!(driver.detachable());
    };

    for phase in ["Submitted", "Uncertain"] {
        // Start from an already broadcast fixture. Exercise the native request
        // and journal protocol without signing or submitting another transaction.
        let mut record: Json =
            serde_json::from_slice(&attempt.record().private_bytes().unwrap()).unwrap();
        record["phase"] = json!(phase);
        for outcome in ["acknowledged", "missing", "crossed", "wrong_digest"] {
            let mut driver = reload(Zeroizing::new(serde_json::to_vec(&record).unwrap()), 3);
            assert_eq!(driver.status()["phase"], phase);
            driver.command(Command::Observe).unwrap();
            driver.poll().unwrap();
            let observe = driver.request().unwrap();
            assert!(matches!(&observe.data, RequestData::Observe(tx)
                if tx.transaction_id() == identity.transaction_id));
            driver
                .complete(observe.id, ServiceReply::Observed(Observation::Rejected))
                .unwrap();
            driver.poll().unwrap();
            let persist = driver.request().unwrap();
            let RequestData::Persist {
                record,
                expected_revision,
            } = &persist.data
            else {
                panic!("expected durable rejection");
            };
            assert_eq!(*expected_revision, Some(3));
            assert_eq!(record.phase(), Phase::Rejected);
            assert!(!driver.detachable());
            let bytes = record.private_bytes().unwrap();
            let mut ack = StoreAcknowledgement {
                identity: identity.clone(),
                record_sha256: crate::artifacts::digest(&bytes),
                revision: 4,
            };
            match outcome {
                "crossed" => ack.identity.transaction_id = "0".repeat(64),
                "wrong_digest" => ack.record_sha256 = "0".repeat(64),
                _ => {}
            }
            let reply = if outcome == "missing" {
                ServiceReply::Failure
            } else {
                ServiceReply::Persisted(ack)
            };
            driver.complete(persist.id, reply).unwrap();
            driver.poll().unwrap();
            if outcome == "acknowledged" {
                check_rejected(&driver);
                check_rejected(&reload(bytes, 4));
            } else {
                let status = driver.status();
                assert_eq!(status["status"], "step_error");
                assert_eq!(status["durableAcknowledged"], false);
                assert!(!driver.detachable());
            }
        }
    }
}

#[test]
fn maintenance_recovery_forbids_fresh_commands_before_dispatch() {
    for command in [
        Command::Prepare,
        Command::Submit,
        Command::Cancel,
        Command::Deadline,
    ] {
        let mut driver = prepared_driver();
        driver.recovery = Some(Arc::new(Recovery {
            target: None,
            scope: RecoveryScope::maintenance(&"a".repeat(64)).unwrap(),
            trusted_immutable_digest: None,
        }));
        assert_eq!(driver.command(command), Err(client::Error::State));
        assert!(driver.request().is_none());
        assert_eq!(driver.status()["phase"], "Prepared");
    }
}

fn prepared_maintenance_fixture() -> (SubmissionAttempt, host::Runtime) {
    use ledger::structure::{ContractDeploy, MaintenanceUpdate, Signature, SingleUpdate};
    use onchain_runtime::state::{
        ContractMaintenanceAuthority, ContractMaintenanceVerifyingKey, ContractState,
    };

    let mut rng = StdRng::seed_from_u64(23);
    let signer = base_crypto::schnorr::SigningKey::sample(&mut rng);
    let successor = base_crypto::schnorr::SigningKey::sample(&mut rng);
    let mut state = ContractState::<crate::Db> {
        maintenance_authority: ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
                signer.verifying_key(),
            )],
            threshold: 1,
            counter: 0,
        },
        ..Default::default()
    };
    let address = ContractDeploy::new(&mut rng, state.clone()).address();
    state.maintenance_authority.committee = vec![ContractMaintenanceVerifyingKey::Schnorr(
        successor.verifying_key(),
    )];
    state.maintenance_authority.counter = 1;
    let update = MaintenanceUpdate::<crate::Db>::new(
        address,
        vec![SingleUpdate::ReplaceAuthority(
            state.maintenance_authority.clone(),
        )],
        0,
    );
    let signature = Signature::Schnorr(signer.sign(&mut rng, &update.data_to_sign()));
    let intent = NativeIntent::empty(&mut rng, Timestamp::from_secs(2_000_000_000))
        .add_maintenance_update(update.add_signature(0, signature));
    let proved = proofless_maintenance(&intent).unwrap();
    let policy = witness_test_descriptor().policy;
    let sealed =
        crate::funding::one_intent(&policy.network_id, crate::funding::CONTRACT_SEGMENT, proved)
            .seal(rng);
    let mut transaction = Vec::new();
    serialize::tagged_serialize(&sealed, &mut transaction).unwrap();
    let mut expected_state = Vec::new();
    serialize::tagged_serialize(&state, &mut expected_state).unwrap();
    let bound =
        client::PublicTransactionReference::from_bytes(policy, &transaction, 20, &expected_state)
            .unwrap()
            .bound_view();
    let context: host::Context = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/private-state/context.json"
    ))
    .unwrap();
    let attempt_id = context.attempt_id.clone();
    let private_inputs = BTreeMap::from([("left".into(), "UIntRange<256>".into())]);
    let mut runtime = host::Runtime::new(
        context,
        &private_inputs,
        bound.contract_address().into(),
        "__noctium_maintenance".into(),
    )
    .unwrap();
    runtime.execution_finished(true).unwrap();
    let attempt = SubmissionAttempt::new(bound, &attempt_id, &mut runtime).unwrap();
    (attempt, runtime)
}

fn prepared_maintenance_driver(
    attempt: &SubmissionAttempt,
    runtime: &host::Runtime,
    transaction_id: &str,
) -> Driver {
    Driver::recover_from_journal(
        witness_test_descriptor(),
        &serde_json::to_vec(&runtime.recovery_context().unwrap()).unwrap(),
        Recovery {
            target: None,
            scope: RecoveryScope::prepared_maintenance(transaction_id).unwrap(),
            trusted_immutable_digest: Some(attempt.record().immutable_digest().unwrap()),
        },
    )
    .unwrap()
}

fn load_prepared_maintenance(
    driver: &mut Driver,
    private_bytes: Zeroizing<Vec<u8>>,
    revision: u64,
) {
    driver.poll().unwrap();
    let request = driver.request().unwrap();
    assert!(matches!(&request.data, RequestData::Load(id) if id == &"a".repeat(64)));
    driver
        .complete(
            request.id,
            ServiceReply::Loaded(StoredRecord {
                private_bytes,
                revision,
            }),
        )
        .unwrap();
    driver.poll().unwrap();
    assert!(driver.request().is_none());
}

#[test]
fn prepared_maintenance_reload_checks_the_pinned_identity_and_prebroadcast_phase() {
    let (attempt, runtime) = prepared_maintenance_fixture();
    let bytes = || attempt.record().private_bytes().unwrap();
    let transaction_id = attempt.transaction().transaction_id().to_owned();
    let mut crossed = prepared_maintenance_driver(&attempt, &runtime, &"0".repeat(64));
    load_prepared_maintenance(&mut crossed, bytes(), 1);
    assert_eq!(
        crossed.status()["error"],
        client::Error::Identity.to_string()
    );
    assert_eq!(crossed.command(Command::Submit), Err(client::Error::State));
    assert!(crossed.request().is_none());

    let mut driver = prepared_maintenance_driver(&attempt, &runtime, &transaction_id);
    load_prepared_maintenance(&mut driver, bytes(), 1);
    assert_eq!(driver.status()["phase"], "Prepared");
    assert_eq!(driver.status()["durableAcknowledged"], true);

    for phase in [
        "Submitted",
        "Uncertain",
        "Accepted",
        "Rejected",
        "Cancelled",
    ] {
        let mut record: Json = serde_json::from_slice(&bytes()).unwrap();
        record["phase"] = json!(phase);
        driver.command(Command::Reload).unwrap();
        load_prepared_maintenance(
            &mut driver,
            Zeroizing::new(serde_json::to_vec(&record).unwrap()),
            2,
        );
        assert_eq!(driver.status()["error"], client::Error::State.to_string());
        assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
        assert!(driver.request().is_none());
    }
}

#[test]
fn prepared_maintenance_driver_dispatches_at_most_one_broadcast() {
    let (attempt, runtime) = prepared_maintenance_fixture();
    let transaction = attempt.transaction();
    let bytes = || attempt.record().private_bytes().unwrap();
    let mut driver = prepared_maintenance_driver(&attempt, &runtime, transaction.transaction_id());
    assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
    load_prepared_maintenance(&mut driver, bytes(), 1);
    for command in [
        Command::Prepare,
        Command::Observe,
        Command::Commit,
        Command::Cancel,
        Command::Deadline,
    ] {
        assert_eq!(driver.command(command), Err(client::Error::State));
        assert!(driver.request().is_none());
    }

    let mut driver = begin_submission_for(driver);
    for (phase, previous, next) in [(Phase::Prepared, 1, 2), (Phase::Submitted, 2, 3)] {
        let write = driver.request().unwrap();
        let ack = persist_ack(&write, phase, Some(previous), next);
        driver
            .complete(write.id, ServiceReply::Persisted(ack))
            .unwrap();
        driver.poll().unwrap();
    }
    let submit = driver.request().unwrap();
    assert!(matches!(&submit.data, RequestData::Submit(bound)
        if bound.transaction_id() == transaction.transaction_id()
            && bound.bytes() == transaction.bytes()));
    driver
        .complete(submit.id, ServiceReply::Submitted(Submission::Broadcast))
        .unwrap();
    driver.poll().unwrap();
    let write = driver.request().unwrap();
    let ack = persist_ack(&write, Phase::Submitted, Some(3), 3);
    driver
        .complete(write.id, ServiceReply::Persisted(ack))
        .unwrap();
    driver.poll().unwrap();
    assert_eq!(driver.status()["status"], "step_done");
    assert_eq!(driver.status()["phase"], "Submitted");
    assert_eq!(driver.status()["durableAcknowledged"], true);
    assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
    assert!(driver.request().is_none());

    // Even an obsolete journal response cannot restore this handle's dispatch authority.
    driver.command(Command::Reload).unwrap();
    load_prepared_maintenance(&mut driver, bytes(), 1);
    assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
    assert!(driver.request().is_none());
}

pub(crate) fn prepared_driver() -> Driver {
    let (attempt, runtime) = crate::client::tests::prepared_driver_fixture();
    prepared_driver_for(attempt, runtime)
}

fn prepared_driver_for(attempt: SubmissionAttempt, runtime: host::Runtime) -> Driver {
    let policy = attempt.transaction().policy().clone();
    let descriptor = Descriptor {
        abi_version: 1,
        policy: policy.clone(),
        capabilities: Capabilities {
            chain: "chain".into(),
            funding: "wallet".into(),
            signing: "signer".into(),
            journal: "store".into(),
        },
    };
    let state = State {
        policy,
        contract: None,
        runtime: Some(runtime),
        attempt: Some(attempt),
        context: Zeroizing::new(Vec::new()),
        receipt: None,
        state_binding: None,
        proved_state: None,
        context_issued: false,
        durable: false,
        cancelled: false,
    };
    Driver::new(descriptor, state)
}

pub(crate) fn test_snapshot(policy: NetworkPolicy) -> Snapshot {
    Snapshot {
        chain: client::ChainIdentity {
            network_id: policy.network_id,
            genesis: policy.genesis,
            spec_version: policy.spec_version,
            transaction_version: policy.transaction_version,
            profile: policy.profile,
        },
        finalized_hash: "2".repeat(64),
        height: 20,
        state: ledger::structure::LedgerState::new("undeployed"),
        block: Default::default(),
    }
}

pub(crate) fn begin_submission() -> Driver {
    begin_submission_for(prepared_driver())
}

fn begin_submission_for(mut driver: Driver) -> Driver {
    let snapshot = test_snapshot(driver.adapter.policy.clone());
    driver.command(Command::Submit).unwrap();
    driver.poll().unwrap();
    let request = driver.request().unwrap();
    assert!(matches!(request.data, RequestData::Snapshot));
    driver
        .complete(request.id, ServiceReply::Snapshot(snapshot))
        .unwrap();
    driver.poll().unwrap();
    driver
}

fn persist_ack(
    request: &Request,
    phase: Phase,
    expected: Option<u64>,
    revision: u64,
) -> StoreAcknowledgement {
    let RequestData::Persist {
        record,
        expected_revision,
    } = &request.data
    else {
        panic!("expected journal persist")
    };
    assert_eq!(record.phase(), phase);
    assert_eq!(*expected_revision, expected);
    StoreAcknowledgement {
        identity: record.identity().clone(),
        record_sha256: crate::artifacts::digest(&record.private_bytes().unwrap()),
        revision,
    }
}

#[test]
fn initial_persist_retry_reuses_record_before_one_broadcast() {
    let mut driver = begin_submission();
    let first = driver.request().unwrap();
    let ack = persist_ack(&first, Phase::Prepared, None, 1);
    driver.complete(first.id, ServiceReply::Failure).unwrap();
    driver.poll().unwrap();
    let retry = driver.request().unwrap();
    assert_ne!(retry.id, first.id);
    assert!(first.private_bytes().unwrap() == retry.private_bytes().unwrap());
    assert!(!driver.detachable());
    assert_eq!(
        driver
            .complete(first.id, ServiceReply::Persisted(ack))
            .err(),
        Some(client::Error::Identity)
    );
    let ack = persist_ack(&retry, Phase::Prepared, None, 1);
    driver
        .complete(retry.id, ServiceReply::Persisted(ack))
        .unwrap();
    driver.poll().unwrap();
    let pre = driver.request().unwrap();
    let ack = persist_ack(&pre, Phase::Submitted, Some(1), 2);
    let transaction_id = ack.identity.transaction_id.clone();
    driver
        .complete(pre.id, ServiceReply::Persisted(ack))
        .unwrap();
    driver.poll().unwrap();
    let submit = driver.request().unwrap();
    assert!(
        matches!(&submit.data, RequestData::Submit(tx) if tx.transaction_id() == transaction_id)
    );
    driver
        .complete(submit.id, ServiceReply::Submitted(Submission::Broadcast))
        .unwrap();
    driver.poll().unwrap();
    let post = driver.request().unwrap();
    let ack = persist_ack(&post, Phase::Submitted, Some(2), 2);
    assert!(pre.private_bytes().unwrap() == post.private_bytes().unwrap());
    driver
        .complete(post.id, ServiceReply::Persisted(ack))
        .unwrap();
    driver.poll().unwrap();
    assert!(driver.request().is_none());
    assert!(driver.detachable());
    assert_eq!(driver.status()["status"], "step_done");
    assert_eq!(driver.status()["phase"], "Submitted");
    assert_eq!(driver.status()["durableAcknowledged"], true);
}

#[test]
fn initial_persist_retry_stops_on_mismatched_ack_repeat_failure_or_later_write() {
    for outcome in [
        "crossed",
        "wrong_digest",
        "wrong_revision",
        "twice",
        "later",
    ] {
        let mut driver = begin_submission();
        let first = driver.request().unwrap();
        let mut ack = persist_ack(&first, Phase::Prepared, None, 1);
        match outcome {
            "crossed" => ack.identity.transaction_id = "0".repeat(64),
            "wrong_digest" => ack.record_sha256 = "0".repeat(64),
            "wrong_revision" => ack.revision = 2,
            _ => {}
        }
        let reply = if outcome == "twice" {
            ServiceReply::Failure
        } else {
            ServiceReply::Persisted(ack)
        };
        driver.complete(first.id, reply).unwrap();
        driver.poll().unwrap();
        if outcome == "twice" || outcome == "later" {
            let next = driver.request().unwrap();
            if outcome == "twice" {
                persist_ack(&next, Phase::Prepared, None, 1);
            } else {
                persist_ack(&next, Phase::Submitted, Some(1), 2);
            }
            driver.complete(next.id, ServiceReply::Failure).unwrap();
            driver.poll().unwrap();
        }
        assert!(driver.request().is_none(), "{outcome}");
        assert_eq!(driver.status()["status"], "step_error");
        assert_eq!(driver.status()["durableAcknowledged"], false);
        assert!(!driver.detachable());
    }
}

#[test]
fn fresh_cancellation_requires_revision_one_and_explicit_retry() {
    let mut driver = prepared_driver();
    driver.command(Command::Cancel).unwrap();
    driver.poll().unwrap();
    let first = driver.request().unwrap();
    let ack = persist_ack(&first, Phase::Cancelled, None, 2);
    driver
        .complete(first.id, ServiceReply::Persisted(ack))
        .unwrap();
    driver.poll().unwrap();
    assert!(driver.request().is_none());
    assert_eq!(driver.status()["status"], "step_error");
    assert_eq!(driver.status()["phase"], "Cancelled");
    assert_eq!(driver.status()["durableAcknowledged"], false);
    assert!(!driver.detachable());
    assert_eq!(
        driver.command(Command::Submit).err(),
        Some(client::Error::State)
    );

    driver.command(Command::Cancel).unwrap();
    driver.poll().unwrap();
    let retry = driver.request().unwrap();
    assert_ne!(retry.id, first.id);
    assert!(first.private_bytes().unwrap() == retry.private_bytes().unwrap());
    let ack = persist_ack(&retry, Phase::Cancelled, None, 1);
    driver
        .complete(retry.id, ServiceReply::Persisted(ack))
        .unwrap();
    driver.poll().unwrap();
    assert!(driver.request().is_none());
    assert_eq!(driver.status()["phase"], "Cancelled");
    assert_eq!(driver.status()["durableAcknowledged"], true);
    assert!(driver.detachable());
}

#[test]
fn cancellation_racing_completed_preparation_retries_undurable_terminal_record() {
    let mut driver = prepared_driver();
    let state = driver.state.take().unwrap();
    driver.task = Some(Box::pin(futures::future::ready((
        state,
        Ok(json!({"status":"step_done"})),
    ))));
    driver.mode = Some(Command::Prepare);
    driver.command(Command::Cancel).unwrap();
    driver.poll().unwrap();
    let request = driver.request().unwrap();
    assert!(matches!(request.data, RequestData::Persist { .. }));
    assert!(!driver.detachable());
    driver.complete(request.id, ServiceReply::Failure).unwrap();
    driver.poll().unwrap();
    assert_eq!(driver.status()["phase"], "Cancelled");
    assert_eq!(driver.status()["durableAcknowledged"], false);
    assert!(!driver.detachable());
    assert_eq!(
        driver.command(Command::Submit).err(),
        Some(client::Error::State)
    );
    driver.command(Command::Cancel).unwrap();
    driver.poll().unwrap();
    let request = driver.request().unwrap();
    let RequestData::Persist { record, .. } = &request.data else {
        panic!("cancellation must only persist")
    };
    let ack = StoreAcknowledgement {
        identity: record.identity().clone(),
        record_sha256: crate::artifacts::digest(&record.private_bytes().unwrap()),
        revision: 1,
    };
    driver
        .complete(request.id, ServiceReply::Persisted(ack))
        .unwrap();
    driver.poll().unwrap();
    assert_eq!(driver.status()["phase"], "Cancelled");
    assert_eq!(driver.status()["durableAcknowledged"], true);
    assert!(driver.detachable());
    assert!(driver.request().is_none());
}
