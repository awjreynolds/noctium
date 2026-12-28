//! Two funded advances of the authored private counter on a single deployment.
use super::*;
use base_crypto::fab::AlignedValue;
use ledger::structure::{ContractAction, Transaction};
use noctium_runtime::funding::CONTRACT_SEGMENT;
use onchain_runtime::{
    ops::{Key, Op},
    result_mode::ResultModeVerify,
    state::{AlignedValueChecked, StateValue},
};
use refusal::refused;
use storage::arena::Sp;
use transient_crypto::{curve::Fr, repr::FieldRepr};

#[allow(dead_code)]
#[expect(
    clippy::wrong_self_convention,
    reason = "The generated binding consumes its inputs to construct a target"
)]
mod generated {
    include!(
        "../fixtures/private-authoring/321/bindings/rust/NoctiumExamples.PrivateStateCounter.advance.rs"
    );
}

pub(super) const KEY: &str = "noctium/NoctiumExamples.Wallet/saved";
const KEY_PREFIX: &str = "noctium/NoctiumExamples.Wallet/";
const WALLET: &str = "private_state:NoctiumExamples.Wallet";
const READ_NAME: &str = "private_state.read.NoctiumExamples.Wallet.saved.v1";
const NEXT_NAME: &str = "NoctiumExamples.nextValue";
const NEXT_OPERATION: &str = "noctium.witness.NoctiumExamples.nextValue.v1";
const SCHEMA: &str = "UIntRange<256>";
const VERIFIER_PIN: &str = "d004515a54711ca412e88d6b93d95414455c3e57c88d3d9ef22d645492b01711";

pub(super) fn check_bundle(bundle: &artifacts::VerifiedBundle) -> Result<()> {
    ensure!(
        artifacts::digest(bundle.source("examples/PrivateStateCounter.lean")?)
            == "b585a561d9e04697abdba547f050c524c96ca7e40fa678a0ece698248a0cf651",
        "changed private counter source"
    );
    generated::BINDING.check_bundle(bundle)?;
    for (role, pin) in [
        (
            Role::Circuit,
            "1a986239b61917a138bcc2b73cc1afb1d39017a0dbf2cc2f342e181a49998d44",
        ),
        (
            Role::Plan,
            "b27e254a8810b53b8000fe000525b4db00ac5a415b2887cba7095779f1f29653",
        ),
        (
            Role::WitnessBinding,
            "a32c3d6ff7f352256dd59e8b7795415b14bf4d690756210c73f08056c160dcd7",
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

fn expected_impact(count: &str) -> Result<Vec<Fr>> {
    let next = count.parse::<u8>()?;
    let previous = next.checked_sub(1).context("zero counter increment")?;
    let f = Fr::from;
    let (field, one_byte) = (-f(2u64), f(1));
    let (next, previous) = (f(u64::from(next)), f(u64::from(previous)));
    #[rustfmt::skip]
    let expected_is_public = [
        f(16), f(1), f(1), field, next,
        f(12), f(1), field, next,
    ];
    #[rustfmt::skip]
    let read_count = [
        f(48), f(80), f(1), one_byte, f(0),
        f(12), f(1), one_byte, previous,
    ];
    #[rustfmt::skip]
    let write_count = [
        f(16), f(1), f(1), one_byte, f(0),
        f(17), f(1), f(1), one_byte, next,
        f(145),
    ];
    Ok([&expected_is_public[..], &read_count, &write_count].concat())
}

pub(super) fn audit_call(
    bytes: &[u8],
    state: &ContractState<Db>,
    address: &str,
    count: &str,
) -> Result<()> {
    let impact = expected_impact(count)?;
    let audit =
        |bytes: &[u8]| audit_proved_call(bytes, state, address, b"advance", VERIFIER_PIN, &impact);
    audit(bytes)?;
    refused(
        audit(&with_another_stored_count(bytes)?),
        "unexpected call public statement",
    );
    Ok(())
}

fn checked(value: AlignedValue) -> Result<AlignedValueChecked> {
    value.try_into().map_err(|_| anyhow!("noncanonical value"))
}

fn stored_count(count: u8) -> Result<Op<ResultModeVerify, Db>> {
    Ok(Op::Push {
        storage: true,
        value: StateValue::Cell(Sp::new(checked(count.into())?)),
    })
}

fn with_another_stored_count(bytes: &[u8]) -> Result<Vec<u8>> {
    let Transaction::Standard(mut tx) = decode::<SealedTransaction>(bytes)? else {
        bail!("expected a funded transaction");
    };
    let intent = tx
        .intents
        .get(&CONTRACT_SEGMENT)
        .context("missing contract intent")?;
    let mut intent = (*intent).clone();
    let mut actions: Vec<_> = intent.actions.iter_deref().cloned().collect();
    let [ContractAction::Call(call)] = actions.as_mut_slice() else {
        bail!("expected one contract call");
    };
    let mut changed = (**call).clone();
    let transcript = changed
        .guaranteed_transcript
        .as_mut()
        .context("missing guaranteed transcript")?;
    let mut rewritten = (**transcript).clone();
    let mut program: Vec<_> = rewritten.program.iter().map(|op| (*op).clone()).collect();
    let position = program
        .iter()
        .position(|op| matches!(op, Op::Push { storage: true, .. }))
        .context("missing stored count")?;
    program[position] = stored_count(u8::MAX)?;
    rewritten.program = program.into_iter().collect();
    *transcript = Sp::new(rewritten);
    *call = Sp::new(changed);
    intent.actions = actions.into();
    tx.intents = tx.intents.insert(CONTRACT_SEGMENT, intent);
    let mut bytes = Vec::new();
    serialize::tagged_serialize(&SealedTransaction::Standard(tx), &mut bytes)?;
    Ok(bytes)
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
        done["status"] == "completed"
            && done["result"].as_str() == Some(expected.to_string().as_str()),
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
            &host.node.sync()?.state.parameters,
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
#[ignore = "requires a disposable development node and fresh private counter bundle"]
fn counter_finality() -> Result<()> {
    let report = block_on(run(Scenario::Counter))?;
    println!("NOCTIUM_COUNTER_FINALITY={report}");
    Ok(())
}

#[test]
fn compiled_counter_plan_gives_the_expected_statement() -> Result<()> {
    let plan: Plan = serde_json::from_slice(include_bytes!(
        "../fixtures/private-authoring/321/NoctiumExamples.PrivateStateCounter.advance.impact.json"
    ))?;
    for (previous, next) in [("0", "1"), ("1", "2")] {
        let initial = create_state(&plan, &BTreeMap::from([("count".into(), json!(previous))]))?;
        let inputs = BTreeMap::from([
            ("expected".into(), json!(next)),
            ("$helper1".into(), json!(previous)),
            ("$helper4".into(), json!(next)),
        ]);
        let execution = noctium_runtime::prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(
            execution.preimage.public_transcript_inputs,
            expected_impact(next)?
        );
    }
    Ok(())
}

#[test]
fn expected_counter_statement_is_the_ledger_10_encoding_of_its_operations() -> Result<()> {
    let pop = |result| Op::Popeq {
        cached: false,
        result,
    };
    let push = |value| -> Result<_> {
        Ok(Op::Push {
            storage: false,
            value: StateValue::Cell(Sp::new(checked(value)?)),
        })
    };
    for (previous, next) in [(0u8, 1u8), (1, 2)] {
        let expected = AlignedValue::from(Fr::from(u64::from(next)));
        let operations: [Op<ResultModeVerify, Db>; 8] = [
            push(expected.clone())?,
            pop(expected),
            Op::Dup { n: 0 },
            Op::Idx {
                cached: false,
                push_path: false,
                path: vec![Key::Value(checked(0u8.into())?)].into(),
            },
            pop(previous.into()),
            push(0u8.into())?,
            stored_count(next)?,
            Op::Ins {
                cached: false,
                n: 1,
            },
        ];
        let mut encoded = Vec::new();
        for operation in &operations {
            operation.field_repr(&mut encoded);
        }
        assert_eq!(expected_impact(&next.to_string())?, encoded);
    }
    Ok(())
}
