//! Two sequential guarded calls on one deployment and one private namespace.
use super::*;

#[path = "../guarded_witness/impact.rs"]
pub(super) mod impact;

pub(super) const KEY: &str = "guarded/last";
const VERIFIER_PIN: &str = "8f8f90c1bff1cf44690b4f8ec30b8816a27a8043b97b740e2554d7f82f1a7048";
const PROVIDERS: [(&str, &str, &str, &str); 6] = [
    ("flag", "noctium.flag.v1", "flag", "Bool"),
    ("yesAmount", "noctium.yes.v1", "yes", "Native"),
    ("noAmount", "noctium.no.v1", "no", "Native"),
    ("unit", "noctium.unit.v1", "unit", "Unit"),
    ("empty", "noctium.empty.v1", "empty", "Aggregate:t0"),
    ("tail", "noctium.tail.v1", "tail", "Native"),
];

pub(super) fn check_bundle(bundle: &artifacts::VerifiedBundle) -> Result<()> {
    ensure!(
        artifacts::digest(bundle.source("contracts/GuardedWitness.lean")?)
            == "9e11284fedc11372af4ece2c2becea86f1e18aa37ebcfa704fe127793a58807d",
        "changed guarded source"
    );
    for (role, pin) in [
        (
            Role::Circuit,
            "7596d194bc4b75c4fa01bdfc50d7e91676e6459b012356a8363fdb8c63a72dff",
        ),
        (
            Role::Plan,
            "3cf13a318e1863688453a5105ff21ec6e7c3a3076c3e086dc5f55e231f41e394",
        ),
        (
            Role::WitnessBinding,
            "65141669f0af25d983a572e761bc864dc22d874ca1e3225db8e6d04d06c21e05",
        ),
        (
            Role::WitnessControl,
            "bb670600aef175736df57fc4584b08367f6a2ac50b4913c55fc7af50c1a9dc33",
        ),
        (Role::VerifierKey, VERIFIER_PIN),
    ] {
        ensure!(
            artifacts::digest(bundle.file(role)?) == pin,
            "changed guarded bundle role {role:?}"
        );
    }
    Ok(())
}

pub(super) fn audit_call(
    bytes: &[u8],
    state: &ContractState<Db>,
    address: &str,
    x: &str,
) -> Result<()> {
    let impact = impact::expected(transient_crypto::curve::Fr::from(x.parse::<u64>()?), -2);
    audit_proved_call(bytes, state, address, b"claim", VERIFIER_PIN, &impact)
}

fn context(host: &Host<'_>, attempt: &str) -> Result<host::Context> {
    let mut ctx = host.context(attempt, false)?;
    for cap in &mut ctx.capabilities {
        cap.key_prefix = "guarded/".into();
        if cap.id == "private" {
            cap.operations = vec![host::STAGE.into()];
        }
    }
    for (name, operation, capability, schema) in PROVIDERS {
        ctx.capabilities.push(host::Capability {
            id: capability.into(),
            namespace: host.namespace.into(),
            key_prefix: "lookup/".into(),
            operations: vec![operation.into()],
        });
        ctx.operations.push(host::Operation {
            operation: operation.into(),
            argument_schema: if name == "tail" {
                BTreeMap::from([("expected".into(), "Native".into())])
            } else {
                BTreeMap::new()
            },
            result_schema: schema.into(),
        });
        ctx.providers.push(host::Provider {
            input: name.into(),
            capability: capability.into(),
            operation: operation.into(),
            arguments: BTreeMap::new(),
        });
    }
    Ok(ctx)
}

fn source(execution: &mut WitnessExecution, attempt: &str, choice: bool, x: &str) -> Result<()> {
    let order = if choice { [0, 1, 3, 5] } else { [0, 4, 2, 5] };
    for index in order {
        let status = execution.advance()?;
        ensure!(status["status"] == "need_host", "guarded callback missing");
        let provider = PROVIDERS[index];
        let private = execution.private_request()?;
        let value = match provider.0 {
            "flag" => json!(choice),
            "unit" => json!({"kind":"unit"}),
            "empty" => json!({"kind":"struct", "id":"GuardedWitness.Empty", "fields":[]}),
            "tail" => {
                ensure!(
                    private["invocationWrites"][KEY]["value"] == x
                        && private["arguments"]["expected"] == x,
                    "tail did not see the staged amount"
                );
                json!(x)
            }
            "yesAmount" | "noAmount" => json!(x),
            _ => bail!("unexpected guarded callback"),
        };
        if index != 5 {
            ensure!(
                private["invocationWrites"] == json!({}),
                "premature private write"
            );
        }
        execution.resume_typed(GeneratedBinding::reply(
            &status["request"],
            attempt,
            provider,
            value,
        )?)?;
    }
    let done = execution.advance()?;
    ensure!(
        done["status"] == "completed" && done["result"] == x,
        "guarded source mismatch"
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
    let operation = target.operation("claim", parameters, ttl)?;
    let mut current = Some(initial);
    let mut calls = Vec::new();
    for (choice, x, revision) in [(true, "7", "r2"), (false, "0", "r3")] {
        let attempt = attempt_id();
        let mut execution = WitnessExecution::begin_contract_operation(
            &operation,
            &mut current,
            BTreeMap::from([("expected".into(), json!(x))]),
            context(host, &attempt)?,
            parameters,
            &host.node.sync()?.state.parameters,
        )?;
        source(&mut execution, &attempt, choice, x)?;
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
            "wrong proof target"
        );
        let expected = create_state(plan, &BTreeMap::from([("total".into(), json!(x))]))?;
        let (next, receipt, _) = host
            .finalize_with_restart(
                proved.start_call_client(descriptor)?,
                &expected,
                Some(x),
                choice.then_some((target, attempt.as_str(), descriptor)),
            )
            .await?;
        ensure!(
            receipt["event"] == "Call" && receipt["contractAddress"] == target.contract_address(),
            "wrong finalized operation"
        );
        let reopened = DirectoryJournal::new(
            Path::new(&required_env("NOCTIUM_TYPED_WITNESS_JOURNAL")?),
            Duration::from_secs(2),
        )
        .map_err(|_| anyhow!("guarded journal reopen failed"))?;
        ensure!(
            reopened.revision(host.namespace).ok().as_deref() == Some(revision),
            "wrong guarded journal revision"
        );
        let value = reopened
            .private_value(host.namespace, KEY)
            .map_err(|_| anyhow!("guarded journal read failed"))?;
        ensure!(
            value == Some(json!({"type":"Native","value":x})),
            "wrong durable write"
        );
        let finalized = host
            .node
            .finalized_contract_state(target.contract_address())?;
        ensure!(
            receipt["contractStateSha256"] == artifacts::digest(&finalized.bytes),
            "receipt does not match finalized contract state"
        );
        calls.push(json!({"expected":x, "privateRevision":revision, "receipt":receipt}));
        current = Some(next);
    }
    Ok(calls)
}

#[test]
#[ignore = "requires a disposable development node and fresh guarded bundle"]
fn guarded_claim_finality() -> Result<()> {
    let report = block_on(run(Scenario::Guarded))?;
    println!("NOCTIUM_GUARDED_FINALITY={report}");
    Ok(())
}
