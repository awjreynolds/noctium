#[test]
fn delayed_cas_retry_preserves_a_later_commit_and_rejects_its_reply() {
    let _lock = TEST_LOCK.lock().unwrap();
    let mut store = Store::default();

    // The host applied the first journal, but its acknowledgement was lost.
    let first = begin(envelope('a'));
    prepare(first);
    accepted(first, 'a', 'b');
    let original = private(first, PRIVATE_REQUEST).unwrap();
    let receipt = store.cas(&original["journal"]);
    assert_eq!(receipt["outcome"], "committed");
    assert_eq!(receipt["revision"], "r1");
    assert_eq!(store.applies, 1);
    assert_eq!(noctium_session_free(first), OK);

    // An independent transaction now overwrites the same key at the fresh base.
    let mut next = envelope('c');
    next["hostContext"]["baseRevision"] = json!("r1");
    let second = begin(next);
    prepare_with_value(second, "8675310");
    accepted(second, 'c', 'd');
    let later = private(second, PRIVATE_REQUEST).unwrap();
    let later_receipt = store.cas(&later["journal"]);
    assert_eq!(later_receipt["revision"], "r2");
    assert_eq!(
        commit(second, later_receipt.clone()).unwrap()["phase"],
        "committed"
    );
    assert_eq!(noctium_session_free(second), OK);
    assert_eq!(store.applies, 2);
    assert!(store.values["claims/used"]["value"] == "8675310");

    // Request IDs repeat across sessions. A crossed reply must leave the
    // original private journal and public request available for retry.
    let retry = begin(envelope('a'));
    prepare(retry);
    let pending = accepted(retry, 'a', 'b');
    assert_eq!(pending["request"]["id"], later["requestId"]);
    assert!(private(retry, PRIVATE_REQUEST).unwrap() == original);
    assert_eq!(commit(retry, later_receipt), Err(INVALID_RESPONSE));
    assert_eq!(advance(retry), pending);
    let retained = private(retry, PRIVATE_REQUEST).unwrap();
    assert!(retained == original);

    let replayed = store.cas(&retained["journal"]);
    assert!(replayed == receipt);
    let status = commit(retry, replayed).unwrap();
    assert_eq!(status["phase"], "committed");
    assert_eq!(status["hostCasAcknowledged"], true);
    assert_eq!(commit(retry, receipt), Err(INVALID_STATE));
    assert_eq!(private(retry, PRIVATE_REQUEST), Err(INVALID_STATE));
    assert_eq!(noctium_session_free(retry), OK);

    // Reusing the first attempt for a different transaction conflicts with
    // the original receipt, even after the store has advanced.
    let changed = begin(envelope('a'));
    prepare(changed);
    accepted(changed, 'a', 'f');
    let different = private(changed, PRIVATE_REQUEST).unwrap();
    let conflict = store.cas(&different["journal"]);
    assert_eq!(conflict["revision"], "r1");
    let status = commit(changed, conflict).unwrap();
    assert_eq!(status["phase"], "conflicted");
    assert_eq!(status["hostCasAcknowledged"], false);
    assert_eq!(noctium_session_free(changed), OK);
    assert_eq!(store.applies, 2);
    assert_eq!(store.revision, 2);
    assert!(store.values["claims/used"]["value"] == "8675310");
}
