//! Two funded advances of the authored private counter on a single deployment.
use super::*;

#[allow(dead_code)]
#[path = "../fixtures/private-authoring/321/bindings/rust/NoctiumExamples.PrivateStateCounter.advance.rs"]
mod generated;

pub(super) const KEY: &str = "noctium/NoctiumExamples.Wallet/saved";
const KEY_PREFIX: &str = "noctium/NoctiumExamples.Wallet/";
const WALLET: &str = "private_state:NoctiumExamples.Wallet";
const READ_NAME: &str = "private_state.read.NoctiumExamples.Wallet.saved.v1";
const NEXT_NAME: &str = "NoctiumExamples.nextValue";
const NEXT_OPERATION: &str = "noctium.witness.NoctiumExamples.nextValue.v1";
const SCHEMA: &str = "UIntRange<256>";
const VERIFIER_PIN: &str = "1b91e48458884264ba440d3d1d6d88a85ba76d0472dd0b38677d712443d310d6";

pub(super) fn check_bundle(bundle: &artifacts::VerifiedBundle) -> Result<()> {
    ensure!(
        artifacts::digest(bundle.source("examples/PrivateStateCounter.lean")?)
            == "6096e8fcb019a624f77b287ba94837da2a26055b45ca86216fc81f55855b79c2",
        "changed private counter source"
    );
    generated::BINDING.check_bundle(bundle)?;
    for (role, pin) in [
        (
            Role::Circuit,
            "f931af25586d8c7ce2b6fff247a36605c866a43cd84b2258efc89d8e70f1a52d",
        ),
        (
            Role::Plan,
            "2e5eccb42ad704bcc835fe945f50175c2abd699b1f6ecaa9525107f6cbb4d3b7",
        ),
        (
            Role::WitnessBinding,
            "baf6f5dba84c78e12d908adabffe25fe555cfe8b7f880a6a19ade2e3195cd2ae",
        ),
        (Role::VerifierKey, VERIFIER_PIN),
    ] {
        ensure!(
            artifacts::digest(bundle.file(role)?) == pin,
            "changed private counter bundle role {role:?}"
        );
    }
    Ok(())
}

pub(super) fn audit_call(
    bytes: &[u8],
    state: &ContractState<Db>,
    address: &str,
    count: &str,
) -> Result<()> {
    use transient_crypto::curve::Fr;

    let next = count.parse::<u8>()?;
    let previous = next.checked_sub(1).context("zero counter increment")?;
    let f = Fr::from;
    let tag = -f(2u64);
    let x = f(u64::from(next));
    // Public assertion, read slot zero, then replace that slot with nextCount.
    #[rustfmt::skip]
    let impact = [
        f(16), f(1), f(1), tag, x,
        f(12), f(1), tag, x,
        f(48), f(80), f(1), tag, f(0),
        f(12), f(1), tag, f(u64::from(previous)),
        f(16), f(1), f(1), tag, f(0),
        f(17), f(1), f(1), tag, x,
        f(145),
    ];
    audit_proved_call(bytes, state, address, b"advance", VERIFIER_PIN, &impact)
}

fn context(host: &Host<'_>, attempt: &str) -> Result<host::Context> {
    let mut context = host.context(attempt, false)?;
    for cap in &mut context.capabilities {
        cap.key_prefix = KEY_PREFIX.into();
        if cap.id == "private" {
            cap.id = WALLET.into();
        }
    }
    context.capabilities.push(host::Capability {
        id: NEXT_NAME.into(),
        namespace: host.namespace.into(),
        key_prefix: "callbacks/".into(),
        operations: vec![NEXT_OPERATION.into()],
    });
    context.operations = vec![
        host::Operation {
            operation: host::READ.into(),
            argument_schema: BTreeMap::from([("key".into(), "Key".into())]),
            result_schema: SCHEMA.into(),
        },
        host::Operation {
            operation: NEXT_OPERATION.into(),
            argument_schema: BTreeMap::from([("previous".into(), SCHEMA.into())]),
            result_schema: SCHEMA.into(),
        },
    ];
    context.providers = vec![
        host::Provider {
            input: READ_NAME.into(),
            capability: WALLET.into(),
            operation: host::READ.into(),
            arguments: BTreeMap::from([("key".into(), json!(KEY))]),
        },
        host::Provider {
            input: NEXT_NAME.into(),
            capability: NEXT_NAME.into(),
            operation: NEXT_OPERATION.into(),
            arguments: BTreeMap::new(),
        },
    ];
    Ok(context)
}

fn check_request(
    request: &Json,
    private: &Json,
    host: &Host<'_>,
    attempt: &str,
    argument_schema: Json,
    arguments: Json,
) -> Result<()> {
    let id = request["requestId"]
        .as_str()
        .context("missing counter request ID")?;
    ensure!(
        id.parse::<u64>()? > 0
            && request["protocolVersion"] == 2
            && request["attemptId"] == attempt
            && private["protocolVersion"] == 2
            && private["requestId"] == id
            && private["attemptId"] == attempt
            && private["namespace"] == host.namespace
            && private["name"] == request["name"]
            && private["operation"] == request["operation"]
            && private["capability"] == request["capability"]
            && private["invocationWrites"] == json!({}),
        "wrong counter callback identity or premature write"
    );
    ensure!(
        request["arguments"] == argument_schema && private["arguments"] == arguments,
        "wrong counter private callback arguments"
    );
    Ok(())
}

fn source(
    execution: &mut WitnessExecution,
    host: &Host<'_>,
    attempt: &str,
    expected: u8,
) -> Result<()> {
    let read = execution.advance()?;
    ensure!(
        read["status"] == "need_host",
        "counter read callback missing"
    );
    let request = &read["request"];
    let private = execution.private_request()?;
    check_request(
        request,
        &private,
        host,
        attempt,
        json!([]),
        json!({"key": KEY}),
    )?;
    let previous = match host.private_value()? {
        None if expected == 1 => 0,
        Some(saved) if expected == 2 => {
            ensure!(
                saved == json!({"type": SCHEMA, "value": "1"}),
                "wrong saved counter at second read"
            );
            saved["value"]
                .as_str()
                .context("missing saved counter")?
                .parse::<u8>()?
        }
        _ => bail!("unexpected counter state at private read"),
    };
    execution.resume_typed(
        generated::reply_private__state_dread_dNoctiumExamples_dWallet_dsaved_dv1(
            request, attempt, previous,
        )?,
    )?;

    let next = execution.advance()?;
    ensure!(
        next["status"] == "need_host",
        "counter nextValue callback missing"
    );
    let private = execution.private_request()?;
    let next_request = &next["request"];
    check_request(
        next_request,
        &private,
        host,
        attempt,
        json!([{"name": "previous", "type": SCHEMA}]),
        json!({"previous": previous.to_string()}),
    )?;
    ensure!(
        next_request["requestId"] != request["requestId"],
        "counter callbacks share a request ID"
    );
    let supplied = private["arguments"]["previous"]
        .as_str()
        .context("missing nextValue argument")?
        .parse::<u8>()?;
    let incremented = supplied.checked_add(1).context("counter overflow")?;
    ensure!(incremented == expected, "wrong nextValue result");
    execution.resume_typed(generated::reply_NoctiumExamples_dnextValue(
        next_request,
        attempt,
        incremented,
    )?)?;

    let done = execution.advance()?;
    ensure!(
        done["status"] == "completed" && done["result"] == expected.to_string(),
        "counter source result mismatch"
    );
    Ok(())
}

pub(super) async fn calls(
    host: &Host<'_>,
    target: &WitnessContractTarget,
    initial: CurrentStateContext,
    parameters: &TrustedParameters,
    ttl: u64,
    descriptor: &[u8],
    plan: &Plan,
) -> Result<Vec<Json>> {
    let operation = target.operation("advance", parameters, ttl)?;
    let mut current = Some(initial);
    let mut reports = Vec::new();
    for (expected, revision) in [(1, "r2"), (2, "r3")] {
        let attempt = attempt_id();
        let mut execution = generated::Inputs {
            arg_expected: expected,
        }
        .begin_contract_operation(
            &operation,
            &mut current,
            context(host, &attempt)?,
            parameters,
        )?;
        source(&mut execution, host, &attempt, expected)?;
        let mut proof = execution.prepare_contract_proof(&mut OsRng)?;
        let mut proved = proof
            .prove(
                &LocalProver::new(StdRng::from_entropy()),
                parameters,
                1_048_576,
                pending(),
            )
            .await?;
        ensure!(
            proved.contract_address() == target.contract_address(),
            "wrong counter proof target"
        );

        let count = expected.to_string();
        let state = create_state(plan, &BTreeMap::from([("count".into(), json!(count))]))?;
        let (next, receipt, recovery) = host
            .finalize_with_restart(
                proved.start_call_client(descriptor)?,
                &state,
                Some(&count),
                Some((target, attempt.as_str(), descriptor)),
            )
            .await?;
        let recovery = recovery.context("missing counter restart evidence")?;
        ensure!(
            receipt["event"] == "Call" && receipt["contractAddress"] == target.contract_address(),
            "wrong finalized counter operation"
        );
        let reopened = DirectoryJournal::new(
            Path::new(&required_env("NOCTIUM_TYPED_WITNESS_JOURNAL")?),
            Duration::from_secs(2),
        )
        .map_err(|_| anyhow!("counter journal reopen failed"))?;
        ensure!(
            reopened.revision(host.namespace).ok().as_deref() == Some(revision),
            "wrong counter journal revision"
        );
        let value = reopened
            .private_value(host.namespace, KEY)
            .map_err(|_| anyhow!("counter journal read failed"))?;
        ensure!(
            value == Some(json!({"type": SCHEMA, "value": count})),
            "wrong durable counter write"
        );
        let finalized = host
            .node
            .finalized_contract_state(target.contract_address())?;
        ensure!(
            receipt["contractStateSha256"] == artifacts::digest(&finalized.bytes),
            "counter receipt does not match finalized contract state"
        );
        reports.push(json!({
            "expected": count,
            "privateRevision": revision,
            "receipt": receipt,
            "recovery": recovery
        }));
        current = Some(next);
    }
    Ok(reports)
}

#[test]
#[ignore = "requires a disposable Ledger 9 development node and fresh private counter bundle"]
fn counter_finality() -> Result<()> {
    let report = block_on(run(Scenario::Counter))?;
    println!("NOCTIUM_COUNTER_FINALITY={report}");
    Ok(())
}
