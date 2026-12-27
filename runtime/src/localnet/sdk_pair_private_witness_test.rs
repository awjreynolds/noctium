const PRIVATE_CALLER_KEY: &str = "noctium/TypedWitness.CallerWallet/lastRequest";
const PRIVATE_CALLER_NAMESPACE: &str = "caller-private";
const PRIVATE_CALLER_REPLY_REJECTED: &str = "private caller rejected the mismatched witness reply";

#[allow(clippy::too_many_arguments)]
fn private_caller_witness(
    bundle: &crate::artifacts::VerifiedBundle,
    address: &str,
    attempt_id: &str,
    opening: u64,
    amount: &str,
    okay: bool,
    expected: &str,
    reply: &str,
) -> anyhow::Result<crate::control::CompletedInvocation> {
    use crate::control::{AuthenticatedNativeTarget, Session};

    const PROVIDER: &str = "TypedWitness.authenticateRequest";
    const OPERATION: &str = "noctium.witness.TypedWitness.authenticateRequest.v1";
    const VALUE_TYPE: &str = "UIntRange<256>";
    let entrypoint = "forward";
    let context_id = 1;
    ensure!(
        bundle.authenticated_manifest_sha256().is_some(),
        "private caller witness requires a manifest-pinned bundle"
    );
    let plan: Json = serde_json::from_slice(bundle.file(Role::Plan)?)?;
    ensure!(
        plan["contractName"] == "TypedWitness.PairPrivateCaller"
            && plan["entrypoint"] == entrypoint,
        "wrong private caller bundle target"
    );
    let control_bytes = bundle.file(Role::WitnessControl)?;
    let control: Json = serde_json::from_slice(control_bytes)?;
    let binding = bundle.file(Role::WitnessBinding)?;
    let relation: Json = serde_json::from_slice(bundle.file(Role::Circuit)?)?;
    let target = AuthenticatedNativeTarget {
        context_id,
        contract_address: address.into(),
        entrypoint: entrypoint.into(),
        control_plan: control.clone(),
        control_plan_bytes: control_bytes.to_vec(),
        binding_bytes: binding.to_vec(),
        relation: relation.clone(),
    };
    let context = serde_json::from_value(json!({
        "protocolVersion": 1,
        "namespace": PRIVATE_CALLER_NAMESPACE,
        "baseRevision": "r0",
        "attemptId": attempt_id,
        "commitCapability": "commit",
        "capabilities": [
            {"id": PROVIDER, "namespace": PRIVATE_CALLER_NAMESPACE,
             "keyPrefix": "callbacks/", "operations": [OPERATION]},
            {"id": "private_state:TypedWitness.CallerWallet", "namespace": PRIVATE_CALLER_NAMESPACE,
             "keyPrefix": "noctium/TypedWitness.CallerWallet/", "operations": [crate::host::STAGE]},
            {"id": "commit", "namespace": PRIVATE_CALLER_NAMESPACE,
             "keyPrefix": "noctium/TypedWitness.CallerWallet/", "operations": [crate::host::CAS]}
        ],
        "operations": [{"operation": OPERATION, "argumentSchema": {"amount": VALUE_TYPE},
                        "resultSchema": VALUE_TYPE}],
        "providers": [{"input": PROVIDER, "operation": OPERATION, "capability": PROVIDER, "arguments": {}}]
    }))?;
    let opening = opening.to_string();
    let mut session = Session::from_authenticated_native_target(
        control_bytes,
        BTreeMap::from([
            ("opening".into(), json!(opening)),
            ("requestAmount".into(), json!(amount)),
            ("requestOkay".into(), json!(okay)),
            ("expected".into(), json!(expected)),
        ]),
        context,
        target,
    )?;
    let pending = session.advance()?;
    let request = &pending["request"];
    ensure!(
        pending["status"] == "need_host"
            && request["protocolVersion"] == 2
            && request["name"] == PROVIDER
            && request["operation"] == OPERATION
            && request["capability"] == PROVIDER
            && request["attemptId"] == attempt_id
            && request["arguments"] == json!([{"name": "amount", "type": VALUE_TYPE}]),
        "unexpected private caller witness request"
    );
    let private = session.private_request()?;
    ensure!(
        private["requestId"] == request["requestId"]
            && private["attemptId"] == attempt_id
            && private["namespace"] == PRIVATE_CALLER_NAMESPACE
            && private["arguments"] == json!({"amount": amount})
            && private["invocationWrites"] == json!({}),
        "wrong private caller witness arguments or premature stage"
    );
    session.resume_typed(serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "outcome": "value",
        "value": reply
    }))?)?;
    let status = session.advance()?;
    let inputs = session.peek_completed_invocation(
        context_id, address, entrypoint, &control, binding, &relation,
    );
    if status["status"] == "failed" {
        ensure!(
            reply != amount && status["error"]["code"] == "execution_rejected",
            "unexpected private caller witness failure"
        );
        let reason = "native witness inputs require a completed bound execution";
        crate::refusal::refused(inputs, reason);
        crate::refusal::refused(session.private_completion(&relation), reason);
        anyhow::bail!(PRIVATE_CALLER_REPLY_REJECTED);
    }
    ensure!(
        status["status"] == "completed" && status["result"].is_null(),
        "private caller witness did not complete with a unit result"
    );
    let inputs = inputs?;
    ensure!(
        inputs.values
            == BTreeMap::from([
                ("opening".into(), json!(opening)),
                ("requestAmount".into(), json!(amount)),
                ("requestOkay".into(), json!(okay)),
                ("expected".into(), json!(expected)),
                ("$helper5".into(), json!(reply)),
            ]),
        "wrong private caller native witness inputs"
    );
    ensure!(
        session.private_completion(&relation)?["hostWrites"]
            == json!({(PRIVATE_CALLER_KEY): {"type": VALUE_TYPE, "value": reply}}),
        "wrong private caller staged write"
    );
    let completed = session.take_completed_invocation(
        context_id, &control, binding, &relation, &inputs, address, entrypoint,
    )?;
    ensure!(
        completed.runtime.has_staged_writes(),
        "private caller handoff dropped the staged write"
    );
    Ok(completed)
}

fn check_private_caller_witness(bundle: &crate::artifacts::VerifiedBundle) -> anyhow::Result<()> {
    let address = "a1".repeat(32);
    let attempt = "f".repeat(64);
    private_caller_witness(bundle, &address, &attempt, 101, "7", true, "14", "7")?;
    let attempt = "e".repeat(64);
    let Err(error) = private_caller_witness(bundle, &address, &attempt, 101, "7", true, "14", "8")
    else {
        anyhow::bail!("private caller accepted a mismatched witness reply");
    };
    ensure!(
        error.to_string() == PRIVATE_CALLER_REPLY_REJECTED,
        "private caller refused the mismatched reply at the wrong boundary: {error:#}"
    );
    Ok(())
}
