mod guarded_journal;

use super::super::plan::Plan;
use super::super::response::TypedResponse;
use super::super::target::{AuthenticatedNativeTarget, InvocationTarget};
use super::super::test_support::{
    PAIR_PLAN, authenticated_scalar_session, complete_source, host_plan, scalar_response,
    source_context,
};
use super::Session;
use crate::host;
use crate::refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::sync::atomic::Ordering;

fn source_map_session() -> Session {
    let mut plan = host_plan("Bool", json!({"tag":"bool","value":true}));
    plan["types"] = serde_json::from_str::<Json>(PAIR_PLAN).unwrap()["types"].clone();
    let parsed = Plan::parse(&plan, None).unwrap();
    let mut session = Session::from_json(
        plan,
        BTreeMap::new(),
        source_context(&parsed, &"a".repeat(64)),
    )
    .unwrap();
    assert_eq!(session.advance().unwrap()["status"], "completed");
    session.source_inputs.0.insert(
        "pair".into(),
        json!({
            "kind":"struct","id":"TypedWitness.Pair","fields":[
                {"name":"amount","value":{"kind":"uint","maximum":"255","value":"7"}},
                {"name":"okay","value":{"kind":"bool","value":true}}
            ]
        }),
    );
    session.plan.mode = Some("native".into());
    session.plan.native_relation = Some(json!({}));
    session.plan.binding = Some(json!({
        "schemaVersion":2,
        "inputBindings":[{"name":"pair","type":"Aggregate:t0","inputs":["z","a"]}],
        "circuitInputs":[{"name":"z","type":"Native"},{"name":"a","type":"Native"}]
    }));
    session.plan.native_input_types =
        BTreeMap::from([("z".into(), "Native".into()), ("a".into(), "Native".into())]);
    session.native_target_context_id = Some(1);
    session.plan.ledger_calls.insert(
        0,
        super::LedgerCall {
            ordinal: 0,
            operation_end: 1,
            read: None,
        },
    );
    session
}

#[test]
fn native_source_maps_agree_on_binding_order_and_refusals() {
    let mut session = source_map_session();
    let baseline = session.aggregate_budget.used.load(Ordering::Acquire);
    let partial = session.partial_native_inputs().unwrap();
    let complete = session.completed_native_inputs(&json!({})).unwrap();
    assert_eq!(partial.values, complete.values);
    assert_eq!(
        partial.values,
        BTreeMap::from([("z".into(), json!("7")), ("a".into(), json!("1"))])
    );
    let retained = session.aggregate_budget.used.load(Ordering::Acquire);
    let charges = partial.reservation.charge + complete.reservation.charge;
    assert!(partial.reservation.charge > 0 && complete.reservation.charge > 0);
    drop((partial, complete));
    assert_eq!(
        session.aggregate_budget.used.load(Ordering::Acquire),
        retained - charges
    );
    assert!(retained - charges > baseline);
    session.clear_native_guard_values();
    for (names, reason) in [
        (json!(["z", "z"]), "duplicate native circuit input value"),
        (json!(["z"]), "native source input binding mismatch"),
    ] {
        session.plan.binding.as_mut().unwrap()["inputBindings"][0]["inputs"] = names;
        refused(session.partial_native_inputs(), reason);
        refused(session.completed_native_inputs(&json!({})), reason);
        assert_eq!(
            session.aggregate_budget.used.load(Ordering::Acquire),
            baseline
        );
    }
}

#[test]
fn pinned_identity() {
    let pin: Json =
        serde_json::from_str(include_str!("../../../../tests/boundaries/identity.json")).unwrap();
    assert_eq!(crate::profile::target_json(), pin["profile"]);
    assert_eq!(crate::profile::zkir_version(), pin["zkirVersion"]);
    let versions = &pin["protocolVersions"];
    let mut session = source_map_session();
    let binding = session.plan.binding.as_mut().unwrap();
    binding["circuitName"] = json!("identity");
    binding["target"] = json!({"kind":"standalone"});
    assert_eq!(
        session.advance().unwrap()["abiVersion"],
        versions["abiVersion"]
    );
    let completion = session.private_completion(&json!({})).unwrap();
    assert_eq!(
        completion["protocolVersion"],
        versions["witnessProtocolVersion"]
    );
}

#[test]
fn failed_assertion_clears_pending_host_writes() {
    let source = json!({
        "schemaVersion":1,"kind":"host-control","name":"rollback","inputs":[],"witnesses":[],
        "functions":[{"id":"main","name":"main","parameters":[],"resultType":"Native","body":[
            {"tag":"assert","condition":{"tag":"bool","value":false},"message":"zero delta"},
            {"tag":"return","value":{"tag":"constant","value":"0"}}
        ]}],"entry":"main","limits":{"maxSteps":256}
    });
    let parsed = Plan::parse(&source, None).unwrap();
    let mut session = Session::from_json(
        source,
        BTreeMap::new(),
        source_context(&parsed, &"d".repeat(64)),
    )
    .unwrap();
    session
        .stage(
            serde_json::from_value(json!({
                "abiVersion":1,"operation":"private_state.stage.v1","capability":"private",
                "key":"cache/item","type":"Native","value":"9"
            }))
            .unwrap(),
        )
        .unwrap();
    assert_eq!(session.invocation_writes["cache/item"]["value"], "9");
    let result = session.advance().unwrap();
    assert_eq!(result["error"]["message"], "zero delta");
    assert!(session.invocation_writes.is_empty());
    assert!(session.invocation_write_reservations.is_empty());
    assert!(session.host.is_none());
    assert_eq!(session.advance().unwrap(), result);
}

#[test]
fn scalar_provider_failure_discards_staged_writes_and_refuses_handoff() {
    let attempt = "d".repeat(64);
    let retry_attempt = "e".repeat(64);
    let address = "a".repeat(64);
    let context_id = 17;
    let (mut session, binding_bytes, relation) =
        authenticated_scalar_session(context_id, &address, &attempt);
    let control_plan = session.source_plan.clone();
    let first_lookup = |session: &mut Session, attempt: &str| {
        for _ in 0..2 {
            let pending = session.advance().unwrap();
            assert_eq!(pending["status"], "need_host");
            assert_eq!(pending["request"]["name"], "cache");
            session
                .resume_typed(scalar_response(
                    &pending["request"],
                    attempt,
                    Some(json!("1")),
                ))
                .unwrap();
        }
        let pending = session.advance().unwrap();
        assert_eq!(pending["status"], "need_host");
        assert_eq!(pending["request"]["name"], "lookup");
        assert_eq!(pending["request"]["attemptId"], attempt);
        assert_eq!(
            session.private_request().unwrap()["invocationWrites"],
            json!({"cache/last": {"type": "UIntRange<256>", "value": "1"}})
        );
        pending
    };
    let pending = first_lookup(&mut session, &attempt);
    let request = &pending["request"];
    let private = session.private_request().unwrap();
    crate::refusal::refused(
        session.resume_typed(scalar_response(request, &retry_attempt, None)),
        "invalid typed control host response",
    );
    assert_eq!(session.advance().unwrap(), pending);
    assert_eq!(session.private_request().unwrap(), private);

    let failed = session
        .resume_typed(scalar_response(request, &attempt, None))
        .unwrap();
    assert_eq!(
        failed,
        json!({"abiVersion": 1, "status": "failed", "error": {"code": "execution_rejected"}})
    );
    assert!(
        session.invocation_writes.is_empty(),
        "staged writes survived failure"
    );
    assert!(session.invocation_write_reservations.is_empty());
    assert!(session.host.is_none(), "host runtime survived failure");
    refused(session.private_request(), "invalid control lifecycle state");
    refused(
        session.private_completion(&relation),
        "native witness inputs require a completed bound execution",
    );
    crate::refusal::refused(
        session.resume_typed(scalar_response(request, &attempt, Some(json!("14")))),
        "invalid control lifecycle state",
    );
    assert_eq!(session.advance().unwrap(), failed);

    // The proof and client paths both require this authenticated input handoff.
    let peek = |session: &Session| {
        session.peek_completed_invocation(
            context_id,
            &address,
            "claim",
            &control_plan,
            &binding_bytes,
            &relation,
        )
    };
    crate::refusal::refused(
        peek(&session),
        "native witness inputs require a completed bound execution",
    );

    let (mut retry, _, _) = authenticated_scalar_session(context_id, &address, &retry_attempt);
    let retry_pending = first_lookup(&mut retry, &retry_attempt);
    crate::refusal::refused(
        retry.resume_typed(scalar_response(request, &attempt, None)),
        "invalid typed control host response",
    );
    assert_eq!(retry.advance().unwrap(), retry_pending);
    complete_source(&mut retry, &retry_attempt);
    assert_eq!(retry.advance().unwrap()["result"], "14");
    assert_eq!(
        retry.private_completion(&relation).unwrap()["hostWrites"],
        json!({"cache/last": {"type": "UIntRange<256>", "value": "14"}})
    );

    let expected_inputs = peek(&retry).unwrap();
    let take = |session: &mut Session| {
        session.take_completed_invocation(
            context_id,
            &control_plan,
            &binding_bytes,
            &relation,
            &expected_inputs,
            &address,
            "claim",
        )
    };
    crate::refusal::refused(
        take(&mut session),
        "native witness inputs require a completed bound execution",
    );
    assert!(
        take(&mut retry)
            .unwrap()
            .runtime
            .has_target(&address, "claim")
    );
}

#[test]
fn completed_handoff_rejects_changed_map_and_target_without_consuming_runtime() {
    let attempt = "b".repeat(64);
    let address = "a".repeat(64);
    let context_id = 17;
    let (mut session, binding_bytes, relation) =
        authenticated_scalar_session(context_id, &address, &attempt);
    let waiting = session.advance().unwrap();
    assert_eq!(waiting["status"], "need_host");
    let waiting_budget = session.aggregate_budget.used.load(Ordering::Acquire);
    for _ in 0..4 {
        let private = session.private_request_accounted().unwrap();
        assert_eq!(private.as_json()["arguments"]["key"], "cache/last");
        assert!(session.aggregate_budget.used.load(Ordering::Acquire) > waiting_budget);
        drop(private);
        assert_eq!(
            session.aggregate_budget.used.load(Ordering::Acquire),
            waiting_budget
        );
    }
    complete_source(&mut session, &attempt);
    let complete_budget = session.aggregate_budget.used.load(Ordering::Acquire);
    for _ in 0..3 {
        let private = session.private_completion_accounted(&relation).unwrap();
        assert_eq!(private.as_json()["kind"], "typed-witness-inputs");
        assert!(session.aggregate_budget.used.load(Ordering::Acquire) > complete_budget);
        drop(private);
        assert_eq!(
            session.aggregate_budget.used.load(Ordering::Acquire),
            complete_budget
        );
    }
    let budget_after_execution = session
        .aggregate_budget
        .used
        .load(std::sync::atomic::Ordering::Acquire);
    for _ in 0..3 {
        drop(
            session
                .peek_completed_invocation(
                    context_id,
                    &address,
                    "claim",
                    &session.source_plan,
                    &binding_bytes,
                    &relation,
                )
                .unwrap(),
        );
    }
    assert_eq!(
        session
            .aggregate_budget
            .used
            .load(std::sync::atomic::Ordering::Acquire),
        budget_after_execution
    );
    let expected = session
        .peek_completed_invocation(
            context_id,
            &address,
            "claim",
            &session.source_plan,
            &binding_bytes,
            &relation,
        )
        .unwrap();
    let source_plan = session.source_plan.clone();

    let mut changed = expected.try_clone_accounted().unwrap();
    *changed.values_mut().next().unwrap() = json!("13");
    refused(
        session.take_completed_invocation(
            context_id,
            &source_plan,
            &binding_bytes,
            &relation,
            &changed,
            &address,
            "claim",
        ),
        "native witness input map changed after proof preparation",
    );
    refused(
        session.take_completed_invocation(
            context_id + 1,
            &source_plan,
            &binding_bytes,
            &relation,
            &expected,
            &address,
            "claim",
        ),
        "native target context mismatch",
    );
    refused(
        session.take_completed_invocation(
            context_id,
            &source_plan,
            &binding_bytes,
            &relation,
            &expected,
            &"c".repeat(64),
            "claim",
        ),
        "native witness invocation target changed",
    );
    refused(
        session.take_completed_invocation(
            context_id,
            &source_plan,
            &binding_bytes,
            &relation,
            &expected,
            &address,
            "other",
        ),
        "native witness invocation target changed",
    );
    let retried = session
        .peek_completed_invocation(
            context_id,
            &address,
            "claim",
            &session.source_plan,
            &binding_bytes,
            &relation,
        )
        .unwrap();
    assert_eq!(&retried.values, &expected.values);

    let completed = session
        .take_completed_invocation(
            context_id,
            &source_plan,
            &binding_bytes,
            &relation,
            &expected,
            &address,
            "claim",
        )
        .unwrap();
    assert!(completed.runtime.has_target(&address, "claim"));
    refused(
        session.take_completed_invocation(
            context_id,
            &source_plan,
            &binding_bytes,
            &relation,
            &expected,
            &address,
            "claim",
        ),
        "native witness inputs require a completed bound execution",
    );
}

// PAIR_PLAN carries a recorded 3.2 relation.
#[test]
fn aggregate_advance_results_hold_their_reservation_until_drop() {
    let plan: Json = serde_json::from_str(PAIR_PLAN).unwrap();
    let binding_text = plan["binding"].as_str().unwrap();
    let binding: Json = serde_json::from_str(binding_text).unwrap();
    let digest = hex::encode(Sha256::digest(binding_text.as_bytes()));
    let attempt = "c".repeat(64);
    let target = InvocationTarget {
        contract_address: "a".repeat(64),
        entrypoint: "claim".into(),
    };
    let mut session = Session::from_json_with_invocation_target(
        plan.clone(),
        BTreeMap::from([
            ("expected".into(), json!("14")),
            (
                "request".into(),
                json!({
                    "kind":"struct",
                    "id":"TypedWitness.Pair",
                    "fields":[
                        {"name":"amount","value":{"kind":"uint","maximum":"255","value":"7"}},
                        {"name":"okay","value":{"kind":"bool","value":true}}
                    ]
                }),
            ),
        ]),
        source_context(&Plan::parse(&plan, Some(&digest)).unwrap(), &attempt),
        Some(&digest),
        Some(target),
    )
    .unwrap();

    let pending = session.advance().unwrap();
    let response: TypedResponse = serde_json::from_value(json!({
        "protocolVersion":2,
        "requestId":pending["request"]["requestId"],
        "attemptId":attempt,
        "outcome":"value",
        "operation":pending["request"]["operation"],
        "capability":pending["request"]["capability"],
        "schema":pending["request"]["schema"],
        "value":{
            "kind":"struct",
            "id":"TypedWitness.Pair",
            "fields":[
                {"name":"amount","value":{"kind":"uint","maximum":"255","value":"14"}},
                {"name":"okay","value":{"kind":"bool","value":true}}
            ]
        }
    }))
    .unwrap();
    session.resume_typed(response).unwrap();

    let output = session.advance_accounted().unwrap();
    assert_eq!(output["status"], "completed");
    assert_eq!(output["result"]["kind"], "struct");
    let charge = session.completed_result_charge.unwrap();
    let baseline = session.aggregate_budget.used.load(Ordering::Acquire) - charge;
    assert_eq!(
        session.aggregate_budget.used.load(Ordering::Acquire),
        baseline + charge
    );
    drop(output);
    assert_eq!(
        session.aggregate_budget.used.load(Ordering::Acquire),
        baseline
    );

    for _ in 0..3 {
        let output = session.advance_accounted().unwrap();
        assert_eq!(output["result"]["kind"], "struct");
        assert_eq!(
            session.aggregate_budget.used.load(Ordering::Acquire),
            baseline + charge
        );
        drop(output);
        assert_eq!(
            session.aggregate_budget.used.load(Ordering::Acquire),
            baseline
        );
    }
    let relation = binding["nativeRelation"].clone();
    let completion = session.private_completion(&relation).unwrap();
    assert_eq!(completion["inputs"]["$helper7"], "14");
}

#[test]
fn control_expression_order_and_first_error() {
    let difference = |left: Json, right: Json| {
        host_plan(
            "Native",
            json!({"tag":"binary","operation":"sub","left":left,"right":right}),
        )
    };
    let source = difference(
        json!({"tag":"constant","value":"9"}),
        json!({"tag":"constant","value":"4"}),
    );
    let parsed = Plan::parse(&source, None).unwrap();
    let mut session = Session::from_json(
        source,
        BTreeMap::new(),
        source_context(&parsed, &"b".repeat(64)),
    )
    .unwrap();
    let completed = session.advance().unwrap();
    assert_eq!(
        completed,
        json!({"abiVersion":1,"status":"completed","result":"5"})
    );
    assert!(session.tasks.is_empty() && session.values.is_empty());
    assert_eq!(session.advance().unwrap(), completed);
    let missing = json!({"tag":"reference","name":"missing"});
    let unknown = json!({"tag":"unknown"});
    for (left, right, reason) in [
        (
            missing.clone(),
            unknown.clone(),
            "unbound control reference",
        ),
        (unknown, missing, "unsupported control expression"),
    ] {
        let error = Plan::parse(&difference(left, right), None).err().unwrap();
        assert_eq!(format!("{error:#}"), reason);
    }
}
