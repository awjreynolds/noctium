//! DirectoryJournal admission only. The host constructs the real private journal.
//! Transaction bytes and observed phases are inputs. No network or ledger runs.
#![cfg(all(feature = "localnet", unix))]

use futures::executor::block_on;
use noctium_runtime::{
    client::{CasReceipt, HostFailure, JournalStore, RecoveryRecord},
    host,
    lifecycle::Phase,
    localnet::journal::DirectoryJournal,
    profile,
};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{fs, os::unix::fs::DirBuilderExt, path::PathBuf, time::Duration};

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn transition(old: &RecoveryRecord, phase: &str, cas: Option<&CasReceipt>) -> RecoveryRecord {
    let mut encoded = serde_json::to_value(old).unwrap();
    encoded["phase"] = json!(phase);
    encoded["cas"] = json!(cas);
    let next: RecoveryRecord = serde_json::from_value(encoded).unwrap();
    assert_eq!(
        next.immutable_digest().unwrap(),
        old.immutable_digest().unwrap()
    );
    assert!(next.identity() == old.identity());
    assert!(next.private_bytes().unwrap() != old.private_bytes().unwrap());
    next
}

async fn submitted(store: &DirectoryJournal, tag: &str, value: &str) -> RecoveryRecord {
    let id = tag.repeat(64);
    let tx = hex::encode(Sha256::digest(value.as_bytes()));
    let address = "c".repeat(64);
    let context = serde_json::from_value(json!({
        "protocolVersion":1, "namespace":"test", "baseRevision":"r0", "attemptId":id,
        "capabilities":[{"id":"store", "namespace":"test", "keyPrefix":"cache/",
                         "operations":[host::STAGE,host::CAS]}],
        "operations":[], "providers":[], "commitCapability":"store"
    }))
    .unwrap();
    let mut runtime = host::Runtime::new(
        context,
        &Default::default(),
        address.clone(),
        "claim".into(),
    )
    .unwrap();
    runtime
        .stage(host::Stage {
            abi_version: 1,
            operation: host::STAGE.into(),
            capability: "store".into(),
            key: "cache/last".into(),
            ty: "Native".into(),
            value: json!(value),
        })
        .unwrap();
    runtime.execution_finished(true).unwrap();
    runtime
        .notify(host::Notice {
            abi_version: 1,
            event: "bind".into(),
            attempt_id: id.clone(),
            transaction_id: tx.clone(),
        })
        .unwrap();
    let journal = runtime.private_journal().unwrap();
    let prepared: RecoveryRecord = serde_json::from_value(json!({
        "version":1, "phase":"Persisted", "cas":null,
        "bound":{"policy":{"networkId":"test", "genesis":"0".repeat(64), "specVersion":1,
                "transactionVersion":1, "profile":profile::NAME, "maxDust":1},
            "transaction":value.as_bytes(), "transactionId":tx, "intentId":"1".repeat(64),
            "contractAddress":address, "event":"Call", "expectedState":[0], "afterHeight":1},
        "identity":{"attemptId":id, "transactionId":tx, "baseRevision":"r0",
                    "journalDigest":journal["journalDigest"]},
        "journal":serde_json::to_vec(&journal).unwrap()
    }))
    .unwrap();
    let submitted = transition(&prepared, "Submitted", None);
    assert_eq!(store.persist(&prepared, None).await.unwrap().revision, 1);
    assert_eq!(
        store.persist(&submitted, Some(1)).await.unwrap().revision,
        2
    );
    submitted
}

#[test]
fn delayed_acceptance_distinguishes_stale_revision_from_terminal_phase() {
    let path = std::env::temp_dir().join(format!(
        "noctium-delayed-{}-{}",
        std::process::id(),
        rand::random::<u64>()
    ));
    fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
    let root = Scratch(path);
    let open = || DirectoryJournal::new(&root.0, Duration::from_secs(2)).unwrap();
    block_on(async {
        let writer = open();
        let observer = open();
        let sent = submitted(&writer, "a", "14").await;
        let id = &sent.identity().attempt_id;
        let previous = observer.load(id).await.unwrap();
        assert_eq!(previous.revision, 2);
        assert!(previous.private_bytes == sent.private_bytes().unwrap());
        let pending = transition(&sent, "Uncertain", None);
        let accepted = transition(&sent, "Accepted", None);
        assert_eq!(accepted.phase(), Phase::AwaitingCas);
        let current = writer.persist(&pending, Some(2)).await.unwrap();
        assert_eq!(current.revision, 3);
        let snapshot = || fs::read(root.0.join("state.json")).unwrap();
        let before = snapshot();

        // Identical predecessor retries succeed. Changed bytes at the same token fail.
        for _ in 0..2 {
            assert_eq!(
                observer
                    .persist(&pending, Some(previous.revision))
                    .await
                    .unwrap()
                    .revision,
                3
            );
            assert!(matches!(
                observer.persist(&accepted, Some(previous.revision)).await,
                Err(HostFailure)
            ));
            assert!(snapshot() == before);
        }
        // Change only the expected revision, keeping the same decoded Accepted record.
        let ack = observer
            .persist(&accepted, Some(current.revision))
            .await
            .unwrap();
        assert_eq!(ack.revision, 4);
        assert!(ack.identity == current.identity);
        assert_ne!(ack.record_sha256, current.record_sha256);
        for expected in [3, 4] {
            let retry = open().persist(&accepted, Some(expected)).await.unwrap();
            assert_eq!(retry.revision, 4);
            assert_eq!(retry.record_sha256, ack.record_sha256);
        }

        // A different attempt wins private revision r1. Persist the real conflict receipt.
        let other = transition(&submitted(&writer, "b", "23").await, "Accepted", None);
        writer.persist(&other, Some(2)).await.unwrap();
        assert!(writer.compare_exchange(&other).await.unwrap().committed);
        let conflict = observer.compare_exchange(&accepted).await.unwrap();
        assert!(!conflict.committed && conflict.identity == *accepted.identity());
        assert_eq!(conflict.revision, "r1");
        let terminal = transition(&accepted, "Conflicted", Some(&conflict));
        assert_eq!(
            observer.persist(&terminal, Some(4)).await.unwrap().revision,
            5
        );
        let after = snapshot();
        for expected in [2, 3, 4, 5] {
            assert!(matches!(
                open().persist(&accepted, Some(expected)).await,
                Err(HostFailure)
            ));
            assert!(snapshot() == after);
        }
        assert_eq!(
            open().persist(&terminal, Some(5)).await.unwrap().revision,
            5
        );
        assert_eq!(open().revision("test").unwrap(), "r1");
        assert_eq!(
            open().private_value("test", "cache/last").unwrap().unwrap()["value"],
            "23"
        );
    });
}
