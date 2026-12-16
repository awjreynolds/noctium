//! Two sequential guarded calls on one deployment and one private namespace.
use super::*;

#[path = "../guarded_witness/impact.rs"]
mod impact;

pub(super) const KEY: &str = "guarded/last";
const VERIFIER_PIN: &str = "bf9e2b98ec1639ff4bb411c5e9f5878776dcd684fbe51b36fc38472fc9c1a535";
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
        artifacts::digest(bundle.source("tests/GuardedWitness.lean")?)
            == "ada1a784815f34f505be167b27e6650627ad97d7e775e0e86095dd182077cf66",
        "changed guarded source"
    );
    for (role, pin) in [
        (
            Role::Circuit,
            "ae9c1dfd4c301dec377089e4512645313677e304f72efc2b8f2821cd8fe36001",
        ),
        (
            Role::Plan,
            "0cfe81d157a3ae1e9e723fbd9112ae3a7d55920efa20ae8d6aa65dc17ae89f3b",
        ),
        (
            Role::WitnessBinding,
            "f98c78ccc326463c8858c2e6590fc913d2e03687d09028a423b7729eab9d2bb8",
        ),
        (
            Role::WitnessControl,
            "1ad46259922e34880380e948d0c9bf690c88657a68e390a6c319a67dca96775e",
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
    use ledger::structure::{ContractAction, PedersenDowngradeable, ProofVersioned, Transaction};
    use noctium_runtime::funding::{CONTRACT_SEGMENT, SealedTransaction};
    use transient_crypto::{curve::Fr, proofs::ParamsVerifier};

    let Transaction::Standard(tx) = decode::<SealedTransaction>(bytes)? else {
        bail!("expected a funded transaction");
    };
    let intent = tx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("missing contract intent")?;
    let mut actions = intent.actions.iter_deref();
    let (Some(ContractAction::Call(call)), None) = (actions.next(), actions.next()) else {
        bail!("expected one guarded call");
    };
    ensure!(
        call.entry_point.0 == b"claim" && hex::encode(call.address.0.0) == address,
        "wrong guarded target"
    );
    let operation = state
        .operations
        .get(&call.entry_point)
        .context("missing installed claim")?;
    let verifier = operation.v3_vk().context("missing V3 verifier")?;
    let mut encoded = Vec::new();
    serialize::tagged_serialize(verifier, &mut encoded)?;
    ensure!(
        artifacts::digest(&encoded) == VERIFIER_PIN,
        "wrong installed claim verifier"
    );
    let ProofVersioned::V3(proof) = &call.proof else {
        bail!("expected V3 claim proof");
    };
    let binding = <transient_crypto::commitment::PureGeneratorPedersen as PedersenDowngradeable<
        Db,
    >>::downgrade(&intent.binding_commitment);
    let fields = call.public_inputs(binding)?;
    let impact = impact::expected(Fr::from(x.parse::<u64>()?));
    ensure!(
        fields.len() == 22 && fields[1] == call.communication_commitment && fields[2..] == impact,
        "unexpected guarded public statement"
    );
    let params = std::fs::read(
        Path::new(&required_env("NOCTIUM_TYPED_WITNESS_PARAMETER_CACHE")?).join("bls_midnight_2p7"),
    )?;
    ensure!(
        artifacts::digest(&params) == EXPECTED_PARAMETERS_SHA256,
        "wrong guarded verifier parameters"
    );
    let params = ParamsVerifier::read(params.as_slice())?;
    verifier.verify(&params, proof, fields.iter().copied())?;
    for index in 0..fields.len() {
        let mut changed = fields.clone();
        changed[index] = Fr::from(u64::from(fields[index] == Fr::from(0u64)));
        ensure!(
            verifier
                .verify(&params, proof, changed.into_iter())
                .is_err(),
            "accepted changed public field {index}"
        );
    }
    Ok(())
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
#[ignore = "requires a disposable Ledger 9 development node and fresh guarded bundle"]
fn guarded_claim_finality() -> Result<()> {
    let report = block_on(run(true))?;
    println!("NOCTIUM_GUARDED_FINALITY={report}");
    Ok(())
}
