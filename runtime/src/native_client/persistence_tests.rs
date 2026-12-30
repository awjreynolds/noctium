// Compare the actual driver with the redacted projections emitted by
// scripts/proofs/SDKPersistenceDriver.lean. No network request is sent.
mod persistence_tests {
    use super::*;
    use std::collections::BTreeSet;

    fn committed_driver() -> (Driver, Vec<u8>) {
        let (attempt, runtime, context, receipt) = crate::client::tests::committed_driver_fixture();
        let policy = attempt.transaction().policy().clone();
        let expected = receipt.contract_state.clone();
        let binding = ContractStateBinding::test_deployment(
            receipt.contract_address.clone(),
            expected.clone(),
        );
        let descriptor = Descriptor {
            policy: policy.clone(),
            ..witness_test_descriptor()
        };
        let state = State {
            policy,
            contract: None,
            runtime: Some(runtime),
            attempt: Some(attempt),
            context: Zeroizing::new(context),
            receipt: Some(receipt),
            state_binding: Some(binding),
            proved_state: None,
            context_issued: false,
            durable: true,
            cancelled: false,
        };
        (Driver::new(descriptor, state), expected)
    }

    #[test]
    fn a_current_state_context_is_issued_once() {
        let (mut driver, _) = committed_driver();
        driver.current_state_context().unwrap();
        for _ in 0..2 {
            assert!(matches!(
                driver.current_state_context(),
                Err(client::Error::State)
            ));
        }
    }

    #[test]
    fn failed_reload_preserves_receipt_bytes_but_refuses_current_state() {
        // Confirm the equivalent durable state qualifies for first-time admission.
        let (mut durable, _) = committed_driver();
        assert!(durable.current_state_context().is_ok());

        let (mut driver, expected) = committed_driver();
        assert_eq!(driver.receipt_state().unwrap(), expected);
        driver.command(Command::Reload).unwrap();
        driver.poll().unwrap();
        let load = driver.request().unwrap();
        assert!(matches!(&load.data, RequestData::Load(id) if id == &"a".repeat(64)));
        assert!(matches!(driver.receipt_state(), Err(client::Error::State)));
        driver.complete(load.id, ServiceReply::Failure).unwrap();
        driver.poll().unwrap();

        let status = driver.status();
        assert_eq!(status["status"], "step_error");
        assert_eq!(status["phase"], "Committed");
        assert_eq!(status["privateAcknowledged"], true);
        assert_eq!(status["durableAcknowledged"], false);
        assert_eq!(driver.receipt_state().unwrap(), expected);
        assert!(matches!(
            driver.current_state_context(),
            Err(client::Error::State)
        ));
    }

    fn acknowledge_persist(
        driver: &mut Driver,
        phase: Phase,
        previous: Option<u64>,
        revision: u64,
    ) {
        let request = driver.request().unwrap();
        let reply = persist_ack(&request, phase, previous, revision);
        driver
            .complete(request.id, ServiceReply::Persisted(reply))
            .unwrap();
        driver.poll().unwrap();
    }

    fn begin_private_cas(
        persist: impl FnMut(&mut Driver, Phase, Option<u64>, u64),
    ) -> (Driver, Json) {
        begin_private_cas_for(begin_submission(), persist)
    }

    fn begin_private_cas_for(
        mut driver: Driver,
        mut persist: impl FnMut(&mut Driver, Phase, Option<u64>, u64),
    ) -> (Driver, Json) {
        persist(&mut driver, Phase::Prepared, None, 1);
        persist(&mut driver, Phase::Submitted, Some(1), 2);
        let submitting = driver.request().unwrap();
        assert!(matches!(submitting.data, RequestData::Submit(_)));
        driver
            .complete(
                submitting.id,
                ServiceReply::Submitted(Submission::Broadcast),
            )
            .unwrap();
        driver.poll().unwrap();
        persist(&mut driver, Phase::Submitted, Some(2), 2);

        driver.command(Command::Observe).unwrap();
        driver.poll().unwrap();
        let observing = driver.request().unwrap();
        let RequestData::Observe(transaction) = &observing.data else {
            panic!("expected finality observation");
        };
        let height = transaction.after_height() + 1;
        let receipt = FinalizedReceipt {
            chain: test_snapshot(driver.adapter.policy.clone()).chain,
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
        };
        driver
            .complete(
                observing.id,
                ServiceReply::Observed(Observation::Finalized(receipt)),
            )
            .unwrap();
        driver.poll().unwrap();
        persist(&mut driver, Phase::AwaitingCas, Some(2), 3);
        let observed = driver.status();
        assert_eq!(observed["phase"], "AwaitingCas");
        assert_eq!(observed["durableAcknowledged"], true);
        assert_eq!(
            observed["receipt"]["transactionId"],
            transaction.transaction_id()
        );
        assert_eq!(observed["receipt"]["height"], height.to_string());
        assert!(observed.get("privateCommitted").is_none());

        driver.command(Command::Commit).unwrap();
        driver.poll().unwrap();
        persist(&mut driver, Phase::AwaitingCas, Some(3), 3);
        (driver, observed)
    }

    #[test]
    fn rejected_cancel_keeps_the_outstanding_private_cas() {
        let (mut driver, observed) = begin_private_cas(acknowledge_persist);
        let cas = driver.request().unwrap();
        let RequestData::Cas(record) = &cas.data else {
            panic!("expected outstanding private CAS");
        };
        assert_eq!(record.phase(), Phase::AwaitingCas);
        assert!(record.cas_receipt().is_none());
        let payload = cas.private_bytes().unwrap();
        let pending_status = driver.status();
        assert!(matches!(
            driver.command(Command::Cancel),
            Err(client::Error::State)
        ));
        driver.poll().unwrap();
        let pending = driver.request().unwrap();
        assert!(Arc::ptr_eq(&pending, &cas));
        assert!(pending.private_bytes().unwrap() == payload);
        assert_eq!(driver.status(), pending_status);
        assert!(!driver.detachable());

        let reply = CasReceipt {
            identity: record.identity().clone(),
            committed: true,
            revision: "r1".into(),
        };
        driver
            .complete(cas.id, ServiceReply::Cas(reply.clone()))
            .unwrap();
        driver.poll().unwrap();
        let terminal = driver.request().unwrap();
        assert_ne!(terminal.id, cas.id);
        assert!(matches!(
            driver.complete(cas.id, ServiceReply::Cas(reply)),
            Err(client::Error::Identity)
        ));
        assert!(Arc::ptr_eq(&driver.request().unwrap(), &terminal));
        acknowledge_persist(&mut driver, Phase::Committed, Some(3), 4);

        let committed = driver.status();
        assert_eq!(committed["status"], "step_done");
        assert_eq!(committed["phase"], "Committed");
        assert_eq!(committed["durableAcknowledged"], true);
        assert_eq!(committed["privateCommitted"], true);
        assert_eq!(committed["privateAcknowledged"], true);
        assert_eq!(committed["privateRevision"], "r1");
        assert_eq!(committed["receipt"], observed["receipt"]);
        assert!(driver.request().is_none());
        assert!(driver.detachable());
    }

    #[test]
    fn the_public_receipt_names_the_digest_of_the_finalized_state() {
        let (mut driver, observed) = begin_private_cas(acknowledge_persist);
        let cas = driver.request().unwrap();
        driver.complete(cas.id, ServiceReply::Failure).unwrap();
        driver.poll().unwrap();
        let state = driver.receipt_state().unwrap();
        assert!(!state.is_empty());
        assert_eq!(observed["receipt"]["contractStateBytes"], state.len());
        assert_eq!(
            observed["receipt"]["contractStateSha256"],
            crate::artifacts::digest(&state)
        );
    }

    #[test]
    fn a_lost_private_write_ends_commit_without_an_error() {
        let (mut driver, observed) = begin_private_cas(acknowledge_persist);
        let cas = driver.request().unwrap();
        let RequestData::Cas(record) = &cas.data else {
            panic!("expected outstanding private CAS");
        };
        let lost = CasReceipt {
            identity: record.identity().clone(),
            committed: false,
            revision: "r1".into(),
        };
        driver.complete(cas.id, ServiceReply::Cas(lost)).unwrap();
        driver.poll().unwrap();
        acknowledge_persist(&mut driver, Phase::Conflicted, Some(3), 4);

        let conflicted = driver.status();
        assert_eq!(conflicted["status"], "step_done");
        assert_eq!(conflicted["phase"], "Conflicted");
        assert_eq!(conflicted["durableAcknowledged"], true);
        assert_eq!(conflicted["privateCommitted"], false);
        assert_eq!(conflicted["receipt"], observed["receipt"]);
        assert!(conflicted.get("error").is_none());
        // The host can commit again, but it cannot send the call again.
        assert!(matches!(
            driver.command(Command::Submit),
            Err(client::Error::State)
        ));
    }

    #[test]
    fn crossed_digest_reply_refuses_terminal_cas_and_retries_frozen_record() {
        let (mut driver, observed) = begin_private_cas(acknowledge_persist);
        let first = driver.request().unwrap();
        let RequestData::Cas(record) = &first.data else {
            panic!("expected outstanding private CAS");
        };
        let original = first.private_bytes().unwrap();
        let receipt = CasReceipt {
            identity: record.identity().clone(),
            revision: "r1".into(),
            committed: true,
        };
        let mut crossed = receipt.clone();
        // Keep the mailbox correlation and every other receipt field valid.
        crossed.identity.journal_digest = if receipt.identity.journal_digest == "0".repeat(64) {
            "1".repeat(64)
        } else {
            "0".repeat(64)
        };
        driver
            .complete(first.id, ServiceReply::Cas(crossed))
            .unwrap();
        driver.poll().unwrap();

        let refused = driver.status();
        assert_eq!(refused["status"], "step_error");
        assert_eq!(refused["error"], client::Error::Identity.to_string());
        assert_eq!(refused["phase"], "AwaitingCas");
        assert_eq!(refused["durableAcknowledged"], false);
        assert_eq!(refused["receipt"], observed["receipt"]);
        assert!(refused.get("privateCommitted").is_none());
        assert!(refused.get("privateAcknowledged").is_none());
        assert!(driver.request().is_none());
        assert!(!driver.detachable());

        driver.command(Command::Commit).unwrap();
        driver.poll().unwrap();
        acknowledge_persist(&mut driver, Phase::AwaitingCas, Some(3), 3);
        let retry = driver.request().unwrap();
        assert!(matches!(retry.data, RequestData::Cas(_)));
        assert_ne!(retry.id, first.id);
        assert!(retry.private_bytes().unwrap() == original);
        driver
            .complete(retry.id, ServiceReply::Cas(receipt))
            .unwrap();
        driver.poll().unwrap();
        acknowledge_persist(&mut driver, Phase::Committed, Some(3), 4);

        let committed = driver.status();
        assert_eq!(committed["status"], "step_done");
        assert_eq!(committed["phase"], "Committed");
        assert_eq!(committed["privateRevision"], "r1");
        assert_eq!(committed["privateAcknowledged"], true);
        assert_eq!(committed["durableAcknowledged"], true);
        assert_eq!(committed["receipt"], observed["receipt"]);
        assert!(driver.request().is_none());
        assert!(driver.detachable());
    }

    #[cfg(all(feature = "localnet", unix))]
    fn terminal_persistence_row(
        store: &crate::localnet::journal::DirectoryJournal,
        scenario: &str,
    ) -> String {
        use futures::executor::block_on;

        let write_first = scenario != "before-write";

        let persist = |request: &Request| {
            let RequestData::Persist {
                record,
                expected_revision,
            } = &request.data
            else {
                panic!("expected only a journal persist");
            };
            block_on(store.persist(record, *expected_revision)).unwrap()
        };
        let (attempt, runtime) = crate::client::tests::prepared_native_state_driver_fixture();
        let binding = ContractStateBinding::test_deployment(
            attempt.transaction().contract_address().into(),
            attempt.transaction().expected_state().to_vec(),
        );
        let mut driver = prepared_driver_for(attempt, runtime);
        driver.state.as_mut().unwrap().state_binding = Some(binding);
        let (mut driver, observed) =
            begin_private_cas_for(begin_submission_for(driver), |driver, phase, expected, revision| {
                let request = driver.request().unwrap();
                let expected = persist_ack(&request, phase, expected, revision);
                let reply = persist(&request);
                assert!(reply.identity == expected.identity);
                assert_eq!(reply.record_sha256, expected.record_sha256);
                assert_eq!(reply.revision, expected.revision);
                driver
                    .complete(request.id, ServiceReply::Persisted(reply))
                    .unwrap();
                driver.poll().unwrap();
            });
        let cas = driver.request().unwrap();
        let RequestData::Cas(accepted) = &cas.data else {
            panic!("expected one private CAS");
        };
        let attempt = accepted.identity().attempt_id.clone();
        let load = || block_on(store.load(&attempt)).unwrap();
        let accepted_record = load();
        let receipt = block_on(store.compare_exchange(accepted)).unwrap();
        assert!(receipt.committed);
        assert_eq!(receipt.revision, "r1");
        driver.complete(cas.id, ServiceReply::Cas(receipt)).unwrap();
        driver.poll().unwrap();

        let terminal = driver.request().unwrap();
        let mut ack = persist_ack(&terminal, Phase::Committed, Some(3), 4);
        let terminal_bytes = terminal.private_bytes().unwrap();
        let lost_reply = write_first.then(|| persist(&terminal));
        let (reply, error) = match scenario {
            "before-write" | "after-write" | "crossed-runtime-id" => {
                (ServiceReply::Failure, client::Error::Persistence)
            }
            "wrong-digest" => {
                let different = if ack.record_sha256.starts_with('0') { "1" } else { "0" };
                ack.record_sha256.replace_range(..1, different);
                (ServiceReply::Persisted(ack), client::Error::Identity)
            }
            "stale-revision" => {
                ack.revision = 3;
                (ServiceReply::Persisted(ack), client::Error::Identity)
            }
            _ => panic!("unexpected terminal persistence scenario"),
        };
        driver.complete(terminal.id, reply).unwrap();
        driver.poll().unwrap();
        assert!(driver.request().is_none());
        let failed = driver.status();
        assert_eq!(failed["error"], error.to_string());
        assert_eq!(failed["receipt"], observed["receipt"]);
        assert_eq!(failed["privateRevision"], "r1");
        let row_status = |driver: &Driver, status: &Json, released: bool| {
            format!(
                "{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}",
                status["status"].as_str().unwrap(),
                status["phase"].as_str().unwrap(),
                status["privateCommitted"],
                status["privateAcknowledged"],
                status["durableAcknowledged"],
                driver.detachable(),
                status["receipt"].is_object(),
                released,
            )
        };
        let failed_release = match driver.current_state_context() {
            Ok(_) => true,
            Err(client::Error::State) => false,
            Err(_) => panic!("unexpected current-state admission error"),
        };
        let failed_status = row_status(&driver, &failed, failed_release);
        let stored = load();
        let expected_bytes = if write_first {
            &terminal_bytes
        } else {
            &accepted_record.private_bytes
        };
        assert!(&stored.private_bytes == expected_bytes);

        let original_runtime = if scenario == "crossed-runtime-id" {
            // Preserve the valid staged journal, but cross the runtime's pending CAS
            // ID. The driver still receives an exact terminal journal acknowledgement.
            let (_, mut crossed) = crate::client::tests::prepared_native_state_driver_fixture();
            let state = driver.state.as_mut().unwrap();
            state
                .attempt
                .as_ref()
                .unwrap()
                .restore_runtime(&mut crossed)
                .unwrap();
            crossed.begin_cas(2).unwrap();
            Some(state.runtime.replace(crossed).unwrap())
        } else {
            None
        };

        driver.command(Command::Commit).unwrap();
        driver.poll().unwrap();
        let retry = driver.request().unwrap();
        assert_ne!(retry.id, terminal.id);
        let _ = persist_ack(&retry, Phase::Committed, Some(3), 4);
        assert!(retry.private_bytes().unwrap() == terminal_bytes);
        if let Some(late) = lost_reply {
            assert!(matches!(
                driver.complete(terminal.id, ServiceReply::Persisted(late)),
                Err(client::Error::Identity)
            ));
            assert!(Arc::ptr_eq(&retry, &driver.request().unwrap()));
        }
        let reply = persist(&retry);
        let revision = reply.revision;
        let kind = if revision == stored.revision {
            "retained"
        } else {
            "written"
        };
        driver
            .complete(retry.id, ServiceReply::Persisted(reply))
            .unwrap();
        driver.poll().unwrap();
        assert!(
            driver.request().is_none(),
            "terminal retry issued another service request"
        );
        let resumed = driver.status();
        assert_eq!(resumed["receipt"], observed["receipt"]);
        assert_eq!(resumed["privateRevision"], "r1");
        let after = load();
        assert_eq!(after.revision, revision);
        assert!(after.private_bytes == terminal_bytes);
        assert_eq!(store.revision("test").unwrap(), "r1");
        let row = if let Some(runtime) = original_runtime {
            assert_eq!(resumed["error"], client::Error::Identity.to_string());
            let refused = match driver.current_state_context() {
                Ok(_) => true,
                Err(client::Error::State) => false,
                Err(_) => panic!("unexpected current-state admission error"),
            };
            let refused_row = row_status(&driver, &resumed, refused);
            driver.state.as_mut().unwrap().runtime = Some(runtime);
            driver.command(Command::Commit).unwrap();
            driver.poll().unwrap();
            let runtime_retry = driver.request().unwrap();
            assert_ne!(runtime_retry.id, retry.id);
            let _ = persist_ack(&runtime_retry, Phase::Committed, Some(revision), revision);
            assert!(runtime_retry.private_bytes().unwrap() == terminal_bytes);
            let accepted = persist(&runtime_retry);
            assert_eq!(accepted.revision, revision);
            driver
                .complete(runtime_retry.id, ServiceReply::Persisted(accepted))
                .unwrap();
            driver.poll().unwrap();
            assert!(driver.request().is_none());
            let recovered = driver.status();
            assert_eq!(recovered["receipt"], observed["receipt"]);
            assert_eq!(recovered["privateRevision"], "r1");
            assert_eq!(store.revision("test").unwrap(), "r1");
            let final_record = load();
            assert_eq!(final_record.revision, revision);
            assert!(final_record.private_bytes == terminal_bytes);
            let released = driver.current_state_context().is_ok();
            format!(
                "{refused_row}\tretained\t{revision}\t{}",
                row_status(&driver, &recovered, released)
            )
        } else {
            let resumed_release = driver.current_state_context().is_ok();
            row_status(&driver, &resumed, resumed_release)
        };
        format!(
            "{}\t{failed_status}\t{kind}\t{revision}\t{row}",
            stored.revision
        )
    }

    #[cfg(all(feature = "localnet", unix))]
    #[test]
    #[ignore = "requires Lean-generated terminal persistence traces"]
    fn lean_terminal_persistence() {
        use crate::localnet::journal::DirectoryJournal;
        use std::{fs, os::unix::fs::DirBuilderExt, path::PathBuf, time::Duration};

        struct Scratch(PathBuf);
        impl Drop for Scratch {
            fn drop(&mut self) {
                let _ = fs::remove_dir_all(&self.0);
            }
        }

        let path = std::env::var_os("NOCTIUM_TERMINAL_PERSISTENCE_TRACES")
            .expect("missing terminal trace file");
        let path = fs::canonicalize(path).unwrap();
        let traces = fs::read_to_string(&path).unwrap();
        let mut rows = traces.lines();
        let directory = path.parent().unwrap().join(format!(
            "terminal-journal-{}-{}",
            std::process::id(),
            rand::random::<u64>()
        ));
        fs::DirBuilder::new()
            .mode(0o700)
            .create(&directory)
            .unwrap();
        let scratch = Scratch(directory);
        for label in [
            "before-write",
            "after-write",
            "wrong-digest",
            "stale-revision",
            "crossed-runtime-id",
        ] {
            let (scenario, expected) = rows.next().unwrap().split_once('\t').unwrap();
            assert!(
                scenario == label,
                "unexpected terminal schedule for {label}"
            );
            let store =
                DirectoryJournal::new(&scratch.0.join(label), Duration::from_secs(1)).unwrap();
            assert!(
                terminal_persistence_row(&store, label) == expected,
                "terminal persistence mismatch for {label}"
            );
        }
        assert!(rows.next().is_none(), "extra terminal persistence schedule");
    }

    fn respond(driver: &mut Driver, fault: &str, phase: Phase, previous: Option<u64>) {
        assert!(!driver.detachable());
        let request = driver.request().expect("missing persist");
        let mut ack = persist_ack(&request, phase, previous, previous.unwrap_or(0) + 1);
        let reply = match fault {
            "missing" => ServiceReply::Failure,
            _ => {
                match fault {
                    "ok" => {}
                    "crossed" => ack.identity.transaction_id = "0".repeat(64),
                    "digest" => ack.record_sha256 = "0".repeat(64),
                    "zero" => ack.revision = 0,
                    "future" => ack.revision += 1,
                    "stale" => ack.revision = previous.expect("stale revision on first write"),
                    _ => panic!("unexpected persist or invalid reply class"),
                }
                ServiceReply::Persisted(ack)
            }
        };
        driver.complete(request.id, reply).unwrap();
        driver.poll().unwrap();
    }

    fn replay(action: &str, first: &str, repeated: &str, barrier: &str) -> String {
        let (mut driver, phase) = match action {
            "submit" => (begin_submission(), Phase::Prepared),
            "cancel" => {
                let mut driver = prepared_driver();
                driver.command(Command::Cancel).unwrap();
                driver.poll().unwrap();
                (driver, Phase::Cancelled)
            }
            _ => panic!("unknown trace action"),
        };
        let initial = driver.request().expect("missing initial write");
        let ack = persist_ack(&initial, phase, None, 1);
        let identity = ack.identity.clone();
        respond(&mut driver, first, phase, None);

        let retry = if action == "cancel" && driver.status()["status"] == "step_error" {
            assert!(driver.request().is_none());
            assert!(!driver.detachable());
            assert_eq!(driver.status()["durableAcknowledged"], false);
            assert_eq!(driver.status()["phase"], "Cancelled");
            assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
            driver.command(Command::Cancel).unwrap();
            driver.poll().unwrap();
            "explicit"
        } else if driver.request().is_some_and(|request| {
            matches!(
                &request.data,
                RequestData::Persist {
                    expected_revision: None,
                    ..
                }
            )
        }) {
            "automatic"
        } else {
            "none"
        };
        if retry == "none" {
            assert_eq!(repeated, "-");
        } else {
            let next = driver.request().expect("missing repeat");
            assert_ne!(initial.id, next.id);
            assert!(initial.private_bytes().unwrap() == next.private_bytes().unwrap());
            // Late delivery must leave the new request intact.
            assert_eq!(
                driver.complete(initial.id, ServiceReply::Persisted(ack)),
                Err(client::Error::Identity)
            );
            assert_eq!(driver.request().unwrap().id, next.id);
            respond(&mut driver, repeated, phase, None);
        }

        if let Some(request) = driver.request() {
            assert_eq!(action, "submit");
            let pre = persist_ack(&request, Phase::Submitted, Some(1), 2);
            assert!(pre.identity == identity);
            assert!(initial.private_bytes().unwrap() != request.private_bytes().unwrap());
            respond(&mut driver, barrier, Phase::Submitted, Some(1));
        } else {
            assert_eq!(barrier, "-");
        }

        if let Some(request) = driver.request() {
            assert!(matches!(&request.data, RequestData::Submit(tx)
                if tx.transaction_id() == identity.transaction_id));
        }
        if action == "cancel" {
            assert_eq!(driver.command(Command::Submit), Err(client::Error::State));
        }
        let status = driver.status();
        let stage = status["status"].as_str().unwrap();
        let visible = status["phase"].as_str().unwrap_or("-");
        let durable = match status["durableAcknowledged"].as_bool() {
            Some(true) => "true",
            Some(false) => "false",
            None => "-",
        };
        format!(
            "{retry}\t{stage}\t{visible}\t{durable}\t{}",
            driver.detachable()
        )
    }

    #[test]
    #[ignore = "requires Lean-generated pre-broadcast traces"]
    fn lean_prebroadcast() {
        let path = std::env::var_os("NOCTIUM_PERSISTENCE_TRACES").expect("missing trace file");
        let traces = std::fs::read_to_string(path).unwrap();
        let mut seen = BTreeSet::new();
        for (index, line) in traces.lines().enumerate() {
            let mut fields = line.splitn(5, '\t');
            let [action, first, repeated, barrier, expected] =
                std::array::from_fn(|_| fields.next().expect("short trace"));
            assert!(
                seen.insert((action, first, repeated, barrier)),
                "duplicate trace"
            );
            assert!(
                replay(action, first, repeated, barrier) == expected,
                "driver disagreed with Lean on row {}",
                index + 1
            );
        }
        assert_eq!(seen.len(), 54);
    }
}
