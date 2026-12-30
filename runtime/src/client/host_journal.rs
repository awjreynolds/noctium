use super::*;
use serde_json::{Value as Json, json};

const LEFT: &str = "UIntRange<256>";
const VALUE: &str = "8675309";
const LATER_VALUE: &str = "8675310";
const COMMIT_REQUEST: u64 = 3;

fn context(attempt: char, base: &str) -> Json {
    let mut context: Json = serde_json::from_str(include_str!(
        "../../tests/fixtures/private-state/context.json"
    ))
    .unwrap();
    context["attemptId"] = json!(attempt.to_string().repeat(64));
    context["baseRevision"] = json!(base);
    context
}

fn open(context: Json) -> host::Result<host::Runtime> {
    let inputs = ["left", "right"].map(|name| (name.to_owned(), LEFT.to_owned()));
    host::Runtime::new(
        serde_json::from_value(context).unwrap(),
        &inputs.into(),
        bound().contract_address().into(),
        "apply".into(),
    )
}

fn public(value: Json) -> Json {
    let text = value.to_string();
    for private in [VALUE, LATER_VALUE, "claims/", "journalDigest"] {
        assert!(!text.contains(private), "{private}");
    }
    value
}

fn stage(runtime: &mut host::Runtime, key: &str, value: &str) -> host::Result<()> {
    runtime.stage(host::Stage {
        abi_version: 1,
        operation: host::STAGE.into(),
        capability: "store".into(),
        key: key.into(),
        ty: "Native".into(),
        value: json!(value),
    })
}

fn answer_left(runtime: &mut host::Runtime, value: &str) -> host::Result<()> {
    let bound = (Some(host::READ), Some("store"), Some(LEFT));
    runtime.finish_input("left", 1, bound.0, bound.1, bound.2, &json!(value))
}

fn answer_inputs(runtime: &mut host::Runtime) {
    runtime.begin_input("left", 1).unwrap();
    answer_left(runtime, "255").unwrap();
    assert_eq!(runtime.begin_input("right", 2), Ok(None));
    runtime
        .finish_input("right", 2, None, None, None, &json!("255"))
        .unwrap();
}

fn executed(attempt: char, base: &str, value: &str) -> host::Runtime {
    let mut runtime = open(context(attempt, base)).unwrap();
    stage(&mut runtime, "claims/used", value).unwrap();
    answer_inputs(&mut runtime);
    runtime.execution_finished(true).unwrap();
    runtime
}

fn attempt_for(attempt: char, runtime: &mut host::Runtime) -> SubmissionAttempt {
    SubmissionAttempt::new(bound(), &attempt.to_string().repeat(64), runtime).unwrap()
}

async fn accepted(
    letter: char,
    base: &str,
    value: &str,
    store: &MemoryStore,
) -> (SubmissionAttempt, host::Runtime) {
    let chain = FakeChain::new();
    let mut runtime = executed(letter, base, value);
    let mut attempt = attempt_for(letter, &mut runtime);
    attempt
        .submit_once(&mut runtime, &chain, store)
        .await
        .unwrap();
    attempt
        .observe_once(&mut runtime, &chain, store)
        .await
        .unwrap();
    (attempt, runtime)
}

struct FixedAnswer<'a> {
    store: &'a MemoryStore,
    answer: CasReceipt,
}
impl JournalStore for FixedAnswer<'_> {
    async fn load(&self, attempt_id: &str) -> std::result::Result<StoredRecord, HostFailure> {
        self.store.load(attempt_id).await
    }
    async fn persist(
        &self,
        record: &RecoveryRecord,
        expected_revision: Option<u64>,
    ) -> std::result::Result<StoreAcknowledgement, HostFailure> {
        self.store.persist(record, expected_revision).await
    }
    async fn compare_exchange(
        &self,
        _record: &RecoveryRecord,
    ) -> std::result::Result<CasReceipt, HostFailure> {
        Ok(self.answer.clone())
    }
}

fn reply(
    runtime: &mut host::Runtime,
    journal: &Json,
    pending: &Json,
    case: &Json,
) -> host::Result<()> {
    let mut reply = pending.clone();
    let mut value = json!({"outcome": "committed", "revision": "r1"});
    for field in [
        "attemptId",
        "transactionId",
        "journalDigest",
        "baseRevision",
    ] {
        value[field] = journal[field].clone();
    }
    for (field, changed) in case["overrides"].as_object().unwrap() {
        match field.as_str() {
            "requestId" | "operation" | "capability" | "schema" => {
                reply[field.as_str()] = changed.clone();
            }
            _ => value[field.as_str()] = changed.clone(),
        }
    }
    runtime.finish_cas(
        reply["requestId"].as_u64().unwrap(),
        reply["operation"].as_str(),
        reply["capability"].as_str(),
        reply["schema"].as_str(),
        value,
    )
}

fn store_answer(attempt: &SubmissionAttempt, case: &Json) -> Option<CasReceipt> {
    let mut answer = CasReceipt {
        identity: attempt.record.identity.clone(),
        revision: "r1".into(),
        committed: true,
    };
    for (field, changed) in case["overrides"].as_object().unwrap() {
        let place = match field.as_str() {
            "attemptId" => &mut answer.identity.attempt_id,
            "transactionId" => &mut answer.identity.transaction_id,
            "journalDigest" => &mut answer.identity.journal_digest,
            "baseRevision" => &mut answer.identity.base_revision,
            "revision" => &mut answer.revision,
            _ => return None,
        };
        *place = changed.as_str().unwrap().into();
    }
    Some(answer)
}

#[test]
fn host_cas_acceptance_matches_shared_redacted_cases() {
    let fixture: Json =
        serde_json::from_str(include_str!("../../tests/fixtures/host-cas/cases.json")).unwrap();
    assert_eq!(fixture["version"], 1);
    let pending = &fixture["pending"];
    block_on(async {
        let store = MemoryStore::default();
        let (mut attempt, mut runtime) = accepted('a', "r0", VALUE, &store).await;
        runtime.begin_cas(COMMIT_REQUEST).unwrap();
        let request = public(runtime.cas_metadata().unwrap());
        assert_eq!(request["id"], pending["requestId"]);
        for field in ["operation", "capability", "schema"] {
            assert_eq!(request[field], pending[field]);
        }
        let arguments = runtime.private_arguments().unwrap();
        let journal = &arguments["journal"];
        assert_eq!(journal["attemptId"], pending["attemptId"]);
        assert_eq!(journal["baseRevision"], pending["baseRevision"]);
        let mut conflicted = None;
        let mut answered_by_store = 0;
        for case in fixture["cases"].as_array().unwrap() {
            let name = case["name"].as_str().unwrap();
            match (
                case["expected"].as_str().unwrap(),
                case["after"].as_str().unwrap(),
            ) {
                ("pending", "") => {
                    let refused = reply(&mut runtime, journal, pending, case);
                    assert_eq!(refused, Err(host::Error::Response), "{name}");
                    if let Some(answer) = store_answer(&attempt, case) {
                        let store = FixedAnswer {
                            store: &store,
                            answer,
                        };
                        let refused = attempt
                            .commit_private(&mut runtime, &store, COMMIT_REQUEST)
                            .await;
                        assert_eq!(refused.err(), Some(Error::Identity), "{name}");
                        assert_eq!(attempt.phase().unwrap(), Phase::AwaitingCas, "{name}");
                        answered_by_store += 1;
                    }
                    assert_eq!(runtime.cas_metadata().as_ref(), Some(&request), "{name}");
                    assert_eq!(runtime.private_arguments().unwrap(), arguments, "{name}");
                }
                ("committed", "") => {
                    let receipt = attempt
                        .commit_private(&mut runtime, &store, COMMIT_REQUEST)
                        .await
                        .unwrap();
                    assert!(receipt.committed);
                    assert_eq!(case["overrides"]["revision"], receipt.revision);
                    let status = public(runtime.public_status());
                    assert_eq!(status["phase"], "committed");
                    assert_eq!(status["hostCasAcknowledged"], true);
                    assert_eq!(store.applies.get(), 1);
                }
                ("conflict", "") => {
                    let store = MemoryStore::default();
                    store.revision.set(2);
                    let (mut attempt, mut runtime) = accepted('a', "r0", VALUE, &store).await;
                    let receipt = attempt
                        .commit_private(&mut runtime, &store, COMMIT_REQUEST)
                        .await
                        .unwrap();
                    assert!(!receipt.committed);
                    assert_eq!(case["overrides"]["revision"], receipt.revision);
                    let status = public(runtime.public_status());
                    assert_eq!(status["phase"], "conflicted");
                    assert_eq!(status["hostCasAcknowledged"], false);
                    assert_eq!(store.applies.get(), 0);
                    conflicted = Some(runtime);
                }
                ("rejected", after) => {
                    let ended = match after {
                        "committed" => &mut runtime,
                        "conflict" => conflicted.as_mut().unwrap(),
                        other => panic!("unknown state {other}"),
                    };
                    let refused = reply(ended, journal, pending, case);
                    assert_eq!(refused, Err(host::Error::State), "{name}");
                    assert_eq!(ended.private_journal(), Err(host::Error::State), "{name}");
                    assert_eq!(ended.private_arguments(), Err(host::Error::State));
                }
                other => panic!("unknown case {other:?}"),
            }
        }
        assert_eq!(answered_by_store, 6);
    });
}

#[test]
fn provider_replies_and_staged_writes_stay_within_their_grants() {
    let mut runtime = open(context('a', "r0")).unwrap();
    let outside = stage(&mut runtime, "claims_evil/used", VALUE);
    assert_eq!(outside, Err(host::Error::Denied));
    stage(&mut runtime, "claims/used", VALUE).unwrap();
    let second = stage(&mut runtime, "claims/second", VALUE);
    assert_eq!(second, Err(host::Error::Limit));

    let request = public(runtime.begin_input("left", 1).unwrap().unwrap());
    let arguments = runtime.private_arguments().unwrap();
    assert_eq!(arguments["arguments"]["key"], "claims/secret");
    for (id, operation, capability, schema) in [
        (9, host::READ, "store", LEFT),
        (1, "wrong.v1", "store", LEFT),
        (1, host::READ, "other", LEFT),
        (1, host::READ, "store", "Bool"),
    ] {
        let bound = (Some(operation), Some(capability), Some(schema));
        let reply = runtime.finish_input("left", id, bound.0, bound.1, bound.2, &json!("255"));
        assert_eq!(
            reply,
            Err(host::Error::Response),
            "{id} {operation} {capability} {schema}"
        );
        assert_eq!(runtime.input_metadata(), Ok(Some(request.clone())));
    }
    assert_eq!(
        answer_left(&mut runtime, "0255"),
        Err(host::Error::Response)
    );
    assert_eq!(answer_left(&mut runtime, "256"), Err(host::Error::Response));
    answer_left(&mut runtime, "255").unwrap();
    assert_eq!(answer_left(&mut runtime, "255"), Err(host::Error::State));
    assert_eq!(runtime.begin_input("right", 2), Ok(None));
    let unasked = runtime.finish_input("right", 2, None, Some("store"), None, &json!("255"));
    assert_eq!(unasked, Err(host::Error::Response));
    runtime
        .finish_input("right", 2, None, None, None, &json!("255"))
        .unwrap();

    assert_eq!(runtime.private_journal(), Err(host::Error::State));
    runtime.execution_finished(true).unwrap();
    assert_eq!(runtime.private_journal(), Err(host::Error::State));
    let late = stage(&mut runtime, "claims/used", LATER_VALUE);
    assert_eq!(late, Err(host::Error::State));
    attempt_for('a', &mut runtime);
    let journal = runtime.private_journal().unwrap();
    assert_eq!(
        journal["writes"],
        json!({"claims/used": {"type": "Native", "value": VALUE}})
    );
}

#[test]
fn a_lost_commit_answer_is_repeated_after_a_later_commit() {
    block_on(async {
        let store = MemoryStore::default();
        let (mut first, mut runtime) = accepted('a', "r0", VALUE, &store).await;
        store.fail_committed_persist.set(true);
        let lost = first
            .commit_private(&mut runtime, &store, COMMIT_REQUEST)
            .await;
        assert_eq!(lost.err(), Some(Error::Persistence));
        let original = runtime.private_arguments().unwrap();
        drop((first, runtime));

        let (mut second, mut runtime) = accepted('c', "r1", LATER_VALUE, &store).await;
        let later = second
            .commit_private(&mut runtime, &store, COMMIT_REQUEST)
            .await
            .unwrap();
        assert_eq!((later.committed, later.revision.as_str()), (true, "r2"));
        assert_eq!(store.applies.get(), 2);

        let mut retry = SubmissionAttempt::recover(&store, &"a".repeat(64))
            .await
            .unwrap();
        let mut runtime = executed('a', "r0", VALUE);
        retry.restore_runtime(&mut runtime).unwrap();
        retry
            .observe_once(&mut runtime, &FakeChain::new(), &store)
            .await
            .unwrap();
        let crossed = FixedAnswer {
            store: &store,
            answer: later,
        };
        let refused = retry
            .commit_private(&mut runtime, &crossed, COMMIT_REQUEST)
            .await;
        assert_eq!(refused.err(), Some(Error::Identity));
        assert_eq!(runtime.private_arguments().unwrap(), original);
        let repeated = retry
            .commit_private(&mut runtime, &store, COMMIT_REQUEST)
            .await
            .unwrap();
        assert_eq!(
            (repeated.committed, repeated.revision.as_str()),
            (true, "r1")
        );
        assert_eq!(public(runtime.public_status())["phase"], "committed");
        assert_eq!((store.applies.get(), store.revision.get()), (2, 2));
    });
}

#[test]
fn an_attempt_without_finality_never_asks_for_a_private_commit() {
    let asks = |runtime: &mut host::Runtime| runtime.begin_cas(COMMIT_REQUEST).is_ok();
    block_on(async {
        let store = MemoryStore::default();
        let chain = FakeChain::new();
        let mut runtime = executed('e', "r0", VALUE);
        let mut uncertain = attempt_for('e', &mut runtime);
        assert!(!asks(&mut runtime));
        uncertain
            .submit_once(&mut runtime, &chain, &store)
            .await
            .unwrap();
        assert_eq!(public(runtime.public_status())["phase"], "uncertain");
        assert!(!asks(&mut runtime));
        assert_eq!(
            uncertain.cancel(&mut runtime, &store).await,
            Err(Error::CancellationAfterBroadcast)
        );
        assert!(runtime.private_journal().is_ok());
        chain.unaccepted.set(Some(|| Observation::Rejected));
        let ended = uncertain.observe_once(&mut runtime, &chain, &store).await;
        assert_eq!(ended.err(), Some(Error::Rejected));
        assert_eq!(runtime.private_journal(), Err(host::Error::State));
        assert!(!asks(&mut runtime));

        let mut runtime = executed('1', "r0", VALUE);
        let mut cancelled = attempt_for('1', &mut runtime);
        cancelled.cancel(&mut runtime, &store).await.unwrap();
        assert_eq!(runtime.private_journal(), Err(host::Error::State));
        assert!(!asks(&mut runtime));
    });
    let failed = |value: &str| {
        let mut failed = open(context('2', "r0")).unwrap();
        stage(&mut failed, "claims/used", value).unwrap();
        answer_inputs(&mut failed);
        failed.execution_finished(false).unwrap();
        failed
    };
    let status = public(failed(LATER_VALUE).public_status());
    assert_eq!(status["phase"], "failed");
    let mut failed = failed(VALUE);
    assert_eq!(public(failed.public_status()), status);
    assert_eq!(
        stage(&mut failed, "claims/used", VALUE),
        Err(host::Error::State)
    );
    for event in [
        "bind",
        "persisted",
        "submitted",
        "uncertain",
        "accepted",
        "partially_accepted",
        "rejected",
    ] {
        let notice = host::Notice {
            abi_version: 1,
            event: event.into(),
            attempt_id: "2".repeat(64),
            transaction_id: "b".repeat(64),
        };
        assert_eq!(failed.notify(notice), Err(host::Error::State), "{event}");
    }
    assert_eq!(failed.private_journal(), Err(host::Error::State));
    assert!(!asks(&mut failed));
}

#[test]
fn a_host_context_outside_its_scope_or_limits_is_refused() {
    for (pointer, value, expected) in [
        ("/limits/requests", json!(2), host::Error::Limit),
        (
            "/capabilities/0/keyPrefix",
            json!("*"),
            host::Error::Descriptor,
        ),
        (
            "/capabilities/0/keyPrefix",
            json!("claims//"),
            host::Error::Descriptor,
        ),
        (
            "/capabilities/0/namespace",
            json!("another_wallet"),
            host::Error::Descriptor,
        ),
        (
            "/providers/0/arguments/key",
            json!("claims_evil/secret"),
            host::Error::Denied,
        ),
        (
            "/operations/0/resultSchema",
            json!("Bool"),
            host::Error::Descriptor,
        ),
        (
            "/operations/0/resultSchema",
            json!(host::SOURCE_CELL_TYPE),
            host::Error::Descriptor,
        ),
    ] {
        let mut changed = context('3', "r0");
        *changed.pointer_mut(pointer).unwrap() = value.clone();
        assert_eq!(open(changed).err(), Some(expected), "{pointer} {value}");
    }

    let mut small = context('5', "r0");
    small["limits"]["privateBytes"] = json!(1024);
    small["limits"]["writes"] = json!(64);
    let mut runtime = open(small).unwrap();
    let key = |index: usize| format!("claims/{}{index}", "k".repeat(100));
    let kept = (0..64)
        .find(|index| stage(&mut runtime, &key(*index), VALUE) == Err(host::Error::Limit))
        .unwrap();
    assert!(kept > 0);
    answer_inputs(&mut runtime);
    runtime.execution_finished(true).unwrap();
    attempt_for('5', &mut runtime);
    let journal = runtime.private_journal().unwrap();
    let writes: Vec<_> = journal["writes"].as_object().unwrap().keys().collect();
    assert_eq!(
        writes,
        (0..kept)
            .map(key)
            .collect::<Vec<_>>()
            .iter()
            .collect::<Vec<_>>()
    );
}

#[test]
fn a_staged_text_above_a_ledger_cell_names_its_key_and_not_its_content() {
    let mut context = context('a', "r0");
    context["limits"]["privateBytes"] = json!(65_536);
    let mut runtime = open(context).unwrap();
    let key = "claims/left";
    let mut stage = |length: usize| {
        runtime.stage(host::Stage {
            abi_version: 1,
            operation: host::STAGE.into(),
            capability: "store".into(),
            key: key.into(),
            ty: "OpaqueString".into(),
            value: json!({"kind":"opaqueString", "value":"q".repeat(length)}),
        })
    };
    stage(32_764).unwrap();
    assert_eq!(
        stage(32_765).unwrap_err().to_string(),
        format!("{key} has 32765 bytes, the limit is 32764 bytes")
    );
}
