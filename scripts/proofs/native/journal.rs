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

#[test]
fn failed_execution_keeps_staged_writes_private_and_blocks_commit() {
    let _lock = TEST_LOCK.lock().unwrap();
    let run = |attempt, left: &str, right: &str, write: &str| {
        let mut params = envelope(attempt);
        params["publicInputs"]["expected"] = json!("509");
        let session = begin(params);
        let staged = stage_value(session, "claims/used", write).unwrap();
        let read = advance(session);
        assert_eq!(read["request"]["operation"], "private_state.read.v1");
        let first = response(session, 1, json!(left), true).unwrap();
        let input = advance(session);
        assert_eq!(input["request"]["name"], "right");
        let second = response(session, 2, json!(right), false).unwrap();
        let failed = advance(session);
        assert_eq!(
            failed,
            json!({"abiVersion": ABI_VERSION, "status": "failed", "error": {"code": "execution_rejected"}})
        );

        assert_eq!(stage(session, "claims/used"), Err(INVALID_STATE));
        for event in [
            "bind",
            "persisted",
            "submitted",
            "uncertain",
            "accepted",
            "partially_accepted",
            "rejected",
        ] {
            assert_eq!(notice(session, attempt, 'b', event), Err(INVALID_STATE));
        }
        assert_eq!(private(session, PRIVATE_REQUEST), Err(INVALID_STATE));
        assert_eq!(private(session, PRIVATE_JOURNAL), Err(INVALID_STATE));
        assert_eq!(advance(session), failed);
        assert_eq!(noctium_session_free(session), OK);
        [staged, read, first, input, second, failed]
    };

    // Both sums miss the same public assertion, on opposite sides.
    let baseline = run('a', "255", "255", "8675309");
    assert_eq!(baseline, run('a', "1", "2", "8675310"));
    assert_eq!(baseline, run('c', "1", "2", "8675310"));
}
