// Compare the actual driver with the redacted projections emitted by
// scripts/proofs/SDKPersistenceDriver.lean. No network request is sent.
mod persistence_tests {
    use super::*;
    use std::collections::BTreeSet;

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
            assert!(driver.command(Command::Submit).is_err());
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
            assert!(
                driver
                    .complete(initial.id, ServiceReply::Persisted(ack))
                    .is_err()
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
            assert!(driver.command(Command::Submit).is_err());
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
