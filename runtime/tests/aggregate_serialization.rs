#[path = "common/refusal.rs"]
mod refusal;
#[path = "common/wire_frames.rs"]
mod wire_frames;
use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    MODULUS, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare,
    proof::TrustedParameters,
    zkir::IrSource,
};
use num_bigint::BigUint;
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use rand::rngs::OsRng;
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;
use transient_crypto::proofs::{ParamsVerifier, Zkir};
use wire_frames::wire_frames;

fn artifact_root() -> Result<PathBuf> {
    Ok(std::env::var("NOCTIUM_AGGREGATE_WIRE_ARTIFACTS")?.into())
}

fn bytes(value: &[u8]) -> Json {
    json!({"kind": "bytes", "values": value})
}

fn frame_inputs(frame: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([("frame".into(), bytes(frame))])
}

fn wire_session(
    control: &Json,
    entrypoint: &str,
    inputs: BTreeMap<String, Json>,
) -> Result<Session> {
    let binding_text = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        inputs,
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: "b".repeat(64),
            capabilities: vec![Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            }],
            operations: vec![],
            providers: vec![],
            commit_capability: "commit".into(),
            limits: Limits::default(),
        },
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: entrypoint.into(),
        }),
    )
}

fn expected_payment() -> Json {
    json!({"kind":"struct","id":"Payment","fields":[
        {"name":"info","value":{"kind":"tuple","items":[
            {"kind":"uint","maximum":"300","value":"300"},{"kind":"bool","value":true}
        ]}},
        {"name":"flags","value":{"kind":"vector","items":[
            {"kind":"bool","value":false},{"kind":"bool","value":true}
        ]}},
        {"name":"side","value":{"kind":"enum","id":"Side","variant":"Cancel","fields":[]}},
        {"name":"memo","value":bytes(&[12,42])}
    ]})
}

#[test]
#[ignore = "requires fresh AggregateSerialization Lean artifacts"]
fn readable_payload_inputs_bind_layout_and_visibility() -> Result<()> {
    let root = artifact_root()?;
    let name = "AggregateSerialization.Codec.reviewPayment";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{name}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(control["inputs"][0]["name"], "payment");
    assert_eq!(control["inputs"][0]["visibility"], "private");
    assert_eq!(control["inputs"][1]["name"], "expected");
    assert_eq!(control["inputs"][1]["visibility"], "public");
    let payment = expected_payment();
    let open = |value| {
        wire_session(
            &control,
            "reviewPayment",
            BTreeMap::from([
                ("payment".into(), value),
                ("expected".into(), payment.clone()),
            ]),
        )
    };
    let mut session = open(payment.clone())?;
    assert_eq!(session.advance()?["status"], "completed");
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    let execution = prepare(
        &plan,
        &serde_json::from_value(completion["inputs"].clone())?,
        &create_state(&plan, &BTreeMap::new())?,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    assert_eq!(
        execution.preimage.inputs,
        [300u64, 1, 0, 1, 1, 12, 42].map(Fr::from)
    );
    assert!(execution.preimage.private_transcript.is_empty());
    assert_eq!(
        json!(execution.returns_json()),
        json!({"approval":true, "memo":"42"})
    );

    let mut wrong_amount = payment.clone();
    wrong_amount["fields"][0]["value"]["items"][0]["value"] = json!("299");
    assert_eq!(open(wrong_amount)?.advance()?["status"], "failed");
    let mut malformed = payment.clone();
    malformed["fields"][3]["value"] = bytes(&[12]);
    refused(open(malformed), "aggregate byte length mismatch");
    Ok(())
}

#[test]
#[ignore = "requires fresh AggregateSerialization Lean artifacts"]
fn aggregate_wire_matches_compact_reference() -> Result<()> {
    let root = artifact_root()?;
    let name = "AggregateSerialization.Codec.transcode";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{name}.witness.control.json")),
    )?)?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let run = |frame: &[u8]| {
        prepare(
            &plan,
            &frame_inputs(frame),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let (frame, padded_frames) = wire_frames("payment")?;
    let mut result = run(&frame)?;
    check(&result, &circuit)?;
    let expected = bytes(&[44, 1, 1, 0, 1, 1, 12, 42, 0, 0]);
    assert_eq!(result.returns_json()["encoding"], expected);
    let host_result = wire_session(&control, "transcode", frame_inputs(&frame))?.advance()?;
    assert_eq!(host_result["status"], "completed");
    assert_eq!(host_result["result"], expected);
    for padded in &padded_frames {
        refused(run(padded), "unsigned value outside declared type");
        assert_eq!(
            wire_session(&control, "transcode", frame_inputs(padded))?.advance()?["status"],
            "failed"
        );
        let original = result.preimage.private_transcript.clone();
        result.preimage.private_transcript = padded
            .iter()
            .map(|byte| Fr::from(u64::from(*byte)))
            .collect();
        refused(
            result.preimage.check(&circuit),
            "Equality constraint failed",
        );
        result.preimage.private_transcript = original;
    }
    for (offset, value) in [(0, 45), (2, 2), (5, 2)] {
        let mut invalid = frame.clone();
        invalid[offset] = value;
        assert!(run(&invalid).is_err(), "invalid byte at offset {offset}");
        assert_eq!(
            wire_session(&control, "transcode", frame_inputs(&invalid))?.advance()?["status"],
            "failed"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh AggregateSerialization Lean artifacts"]
fn named_payment_return_uses_the_committed_record_layout() -> Result<()> {
    let root = artifact_root()?;
    let name = "AggregateSerialization.Codec.readPayment";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{name}.witness.control.json")),
    )?)?;
    let mut plan: Plan =
        serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let frame = wire_frames("payment")?.0;
    let inputs = frame_inputs(&frame);
    let expected = expected_payment();
    let run = |plan: &Plan, inputs: &BTreeMap<String, Json>| {
        prepare(
            plan,
            inputs,
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let mut execution = run(&plan, &inputs)?;
    check(&execution, &circuit)?;
    assert_eq!(execution.returns().len(), 7);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("payment".into(), expected.clone())])
    );
    let host_result = wire_session(&control, "readPayment", inputs.clone())?.advance()?;
    assert_eq!(host_result["status"], "completed");
    assert_eq!(host_result["result"], expected);
    for (offset, value) in [(0, 45), (2, 2), (5, 2)] {
        let mut invalid = frame.clone();
        invalid[offset] = value;
        let invalid = frame_inputs(&invalid);
        refused(
            run(&plan, &invalid).and_then(|execution| check(&execution, &circuit)),
            "unsigned value outside declared type",
        );
        assert_eq!(
            wire_session(&control, "readPayment", invalid)?.advance()?["status"],
            "failed"
        );
    }

    execution.preimage.private_transcript[7] = Fr::from(43u64);
    refused(
        execution.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    plan.return_views[0].fields.swap(5, 6);
    refused(
        run(&plan, &inputs),
        "composite return fields are out of order",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh AggregateSerialization Lean artifacts"]
fn mixed_payment_returns_keep_their_own_fields() -> Result<()> {
    let root = artifact_root()?;
    let name = "AggregateSerialization.Codec.inspectPayment";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{name}.witness.control.json")),
    )?)?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let inputs = frame_inputs(&wire_frames("payment")?.0);
    let mut execution = prepare(
        &plan,
        &inputs,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    let payment = expected_payment();
    let flags = payment["fields"][1]["value"].clone();
    let memo = bytes(&[12, 42]);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("authorized".into(), json!(true)),
            ("flags".into(), flags.clone()),
            ("memo".into(), memo.clone()),
            ("payment".into(), payment.clone()),
        ])
    );
    let result = wire_session(&control, "inspectPayment", inputs)?.advance()?;
    assert_eq!(result["status"], "completed");
    assert_eq!(
        result["result"]["fields"],
        json!([
            {"name": "accepted", "value": {"kind": "bool", "value": true}},
            {"name": "payment", "value": payment},
            {"name": "memoBytes", "value": memo},
            {"name": "flags", "value": flags},
        ])
    );
    execution.preimage.private_transcript[7] = Fr::from(43u64);
    refused(
        execution.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh default and comparison-reuse artifacts plus official K9/K10 SRS"]
fn comparison_reuse_variants_generate_and_verify_the_same_payment_statement() -> Result<()> {
    check_payment_proofs(PaymentTrial::Paired)
}

enum PaymentTrial {
    Paired,
    Keygen,
    Prove(String),
}

#[test]
#[ignore = "only for scripts/proofs/replay-inspect-payment-cost.sh"]
fn inspect_payment_cost_worker() -> Result<()> {
    let task = std::env::var("NOCTIUM_PAYMENT_COST_TASK")?;
    check_payment_proofs(match task.as_str() {
        "keygen" => PaymentTrial::Keygen,
        "default" | "comparison" => PaymentTrial::Prove(task),
        _ => anyhow::bail!("unexpected inspectPayment task"),
    })
}

fn check_payment_proofs(trial: PaymentTrial) -> Result<()> {
    use serialize::{tagged_deserialize, tagged_serialize};
    use std::io::{BufReader, Write};
    use std::time::Instant;
    use transient_crypto::proofs::{ProverKey, VerifierKey};

    const DEFAULT_RELATION_SHA256: &str =
        "6c04854a7680fb793b715a68ee984fb1dee216869dde9714c403d1d0ad3136bc";
    const COMPARISON_RELATION_SHA256: &str =
        "25afb43f3e164db82c8f9a346518946bfcacc6293290c6f0d79fcb56491a703a";
    const IMPACT_SHA256: &str = "8d7e9436fc2ab02a5c386e56cb5f9dc70448974e4e833403036fa0b38de3d0f7";
    const K9_SRS_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
    const K10_SRS_SHA256: &str = "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42";

    let root = artifact_root()?;
    let srs_root = PathBuf::from(std::env::var("NOCTIUM_AGGREGATE_WIRE_SRS_DIR")?);
    let modes = [
        ("default", 10u8, DEFAULT_RELATION_SHA256, K10_SRS_SHA256),
        ("comparison", 9u8, COMPARISON_RELATION_SHA256, K9_SRS_SHA256),
    ];
    let expected_name = "AggregateSerialization.Codec.inspectPayment";
    let inputs = frame_inputs(&wire_frames("payment")?.0);

    let default_impact = fs::read(
        root.join("default")
            .join(format!("{expected_name}.impact.json")),
    )?;
    assert_eq!(hex::encode(Sha256::digest(&default_impact)), IMPACT_SHA256);
    let plan: Plan = serde_json::from_slice(&default_impact)?;
    assert_eq!(plan.entrypoint, "inspectPayment");
    let state = create_state(&plan, &BTreeMap::new())?;
    let mut execution = prepare(
        &plan,
        &inputs,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(
        execution.returns_json()["authorized"],
        json!(true),
        "the shared witness must be accepted"
    );
    assert!(execution.preimage.private_transcript.len() > 7);

    let mut circuits = Vec::with_capacity(modes.len());
    let mut expected_statement: Option<Vec<Fr>> = None;
    for (mode, expected_k, relation_pin, srs_pin) in modes {
        if matches!(&trial, PaymentTrial::Prove(selected) if selected != mode) {
            continue;
        }
        let mode_root = root.join(mode);
        let impact = fs::read(mode_root.join(format!("{expected_name}.impact.json")))?;
        assert_eq!(
            impact, default_impact,
            "{mode} Impact must be byte-identical"
        );

        let relation_bytes = fs::read(mode_root.join(format!("{expected_name}.zkir")))?;
        assert_eq!(hex::encode(Sha256::digest(&relation_bytes)), relation_pin);
        let circuit = IrSource::load(relation_bytes.as_slice())?;
        assert_eq!(circuit.k(), expected_k, "{mode} relation degree");
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);

        let srs_bytes = fs::read(srs_root.join(format!("bls_midnight_2p{expected_k}")))?;
        let parameters = TrustedParameters::from_bytes(&srs_bytes, expected_k, srs_pin)?;
        assert_eq!(parameters.sha256(), srs_pin);
        let verifier_parameters = ParamsVerifier::read(srs_bytes.as_slice())?;
        let pk = mode_root.join("payment.pk");
        let vk = mode_root.join("payment.vk");
        let (prover_key, verifier_key): (ProverKey<IrSource>, VerifierKey) = match trial {
            PaymentTrial::Paired => block_on(circuit.keygen(&parameters))?,
            PaymentTrial::Keygen => {
                let (prover, verifier) = block_on(circuit.keygen(&parameters))?;
                let mut bytes = Vec::new();
                tagged_serialize(&prover, &mut bytes)?;
                fs::File::create_new(pk)?.write_all(&bytes)?;
                bytes.clear();
                tagged_serialize(&verifier, &mut bytes)?;
                fs::File::create_new(vk)?.write_all(&bytes)?;
                continue;
            }
            PaymentTrial::Prove(_) => (
                tagged_deserialize(BufReader::new(fs::File::open(pk)?))?,
                tagged_deserialize(BufReader::new(fs::File::open(vk)?))?,
            ),
        };
        let start = Instant::now();
        let (proof, statement, activity) =
            block_on(circuit.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
        let elapsed = start.elapsed();
        assert_eq!(activity, execution.activity_schedule);
        let (commitment, _) = execution.preimage.communications_commitment.unwrap();
        assert!(execution.preimage.public_transcript_inputs.is_empty());
        assert_eq!(statement, [execution.preimage.binding_input, commitment]);
        if let Some(expected) = &expected_statement {
            assert_eq!(&statement, expected, "{mode} public statement");
        } else {
            expected_statement = Some(statement.clone());
        }
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
        if matches!(trial, PaymentTrial::Prove(_)) {
            let mut wrong = statement.clone();
            wrong[1] = Fr::from(0u64);
            assert_ne!(wrong, statement);
            assert!(
                verifier_key
                    .verify(&verifier_parameters, &proof, wrong.into_iter())
                    .is_err()
            );
            let mut bytes = Vec::new();
            for field in &statement {
                tagged_serialize(field, &mut bytes)?;
            }
            println!(
                "PAYMENT_COST {}",
                json!({
                    "mode": mode, "proveNanoseconds": elapsed.as_nanos(),
                    "statementSha256": hex::encode(Sha256::digest(&bytes)),
                    "relationSha256": relation_pin, "srsSha256": srs_pin,
                })
            );
        }
        println!(
            "verified inspectPayment proof: mode={mode}, k={expected_k}, relation_sha256={relation_pin}, srs_sha256={srs_pin}, statement_fields={}",
            statement.len()
        );
        circuits.push((mode, circuit));
    }

    execution.preimage.private_transcript[7] = Fr::from(43u64);
    for (mode, circuit) in &circuits {
        refused_in(
            format_args!(
                "{mode} relation must reject a changed private frame under the original commitment"
            ),
            execution.preimage.check(circuit),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh AggregateSerialization Lean artifacts"]
fn aggregate_results_bind_the_caller_to_the_callee() -> Result<()> {
    let root = artifact_root()?;
    let load = |name: &str| -> Result<(Plan, IrSource)> {
        let plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
        let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
        Ok((plan, circuit))
    };
    let (caller_plan, caller_circuit) = load("AggregateSerialization.PaymentCaller.claim")?;
    let (callee_plan, callee_circuit) = load("AggregateSerialization.Codec.inspectPayment")?;
    let caller = ContractAddress(HashOutput([8; 32]));
    let callee = ContractAddress(HashOutput([9; 32]));
    let callee_state = create_state(&callee_plan, &BTreeMap::new())?;
    let callee_execution = prepare(
        &callee_plan,
        &frame_inputs(&wire_frames("payment")?.0),
        &callee_state,
        &INITIAL_PARAMETERS,
        callee,
    )?;
    let caller_state = noctium_runtime::constructor::deployment_state(
        &caller_plan,
        &BTreeMap::from([("route".into(), bytes(&callee.0.0))]),
    )?;
    let mut expected = BTreeMap::from([
        ("opening".into(), json!("101")),
        ("amount".into(), json!("300")),
        ("approved".into(), json!(true)),
        ("expectedMemo".into(), bytes(&[12, 42])),
    ]);
    let prepare_caller = |inputs: &BTreeMap<String, Json>| {
        prepare(
            &caller_plan,
            inputs,
            &caller_state,
            &INITIAL_PARAMETERS,
            caller,
        )
    };
    let assemble = |source: &noctium_runtime::Execution| {
        assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: source,
                    circuit: &caller_circuit,
                    initial_context: QueryContext::new(caller_state.clone(), caller),
                    entry_point: EntryPointBuf(b"claim".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &callee_execution,
                    circuit: &callee_circuit,
                    initial_context: QueryContext::new(callee_state.clone(), callee),
                    entry_point: EntryPointBuf(b"inspectPayment".to_vec()),
                    communication_commitment_rand: Fr::from(101u64),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };
    let source = prepare_caller(&expected)?;
    let intent = assemble(&source)?;
    let mut calls = intent.calls();
    assert!(calls.next().unwrap().calls(calls.next().unwrap()));

    expected.insert("amount".into(), json!("299"));
    let changed = prepare_caller(&expected)?;
    check(&changed, &caller_circuit)?;
    refused(
        assemble(&changed),
        "contract claim has no matching later call in this intent",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh AggregateSerialization Lean artifacts"]
fn decoded_fields_drive_approval_without_returning_the_record() -> Result<()> {
    let root = artifact_root()?;
    let name = "AggregateSerialization.Codec.authorize";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{name}.witness.control.json")),
    )?)?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let run = |frame: &[u8]| {
        prepare(
            &plan,
            &frame_inputs(frame),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let frame = wire_frames("approval")?.0;
    let mut result = run(&frame)?;
    check(&result, &circuit)?;
    assert_eq!(
        result.returns_json(),
        BTreeMap::from([("approval".into(), json!("42"))])
    );
    let host_result = wire_session(&control, "authorize", frame_inputs(&frame))?.advance()?;
    assert_eq!(host_result["status"], "completed");
    assert_eq!(host_result["result"], "42");
    for (offset, value) in [(2, 0), (4, 0), (5, 1)] {
        let mut denied = frame.clone();
        denied[offset] = value;
        assert!(run(&denied).is_err());
        assert_eq!(
            wire_session(&control, "authorize", frame_inputs(&denied))?.advance()?["status"],
            "failed"
        );
        let before = result.preimage.private_transcript[offset];
        result.preimage.private_transcript[offset] = Fr::from(u64::from(value));
        refused(result.preimage.check(&circuit), "Failed direct assertion");
        result.preimage.private_transcript[offset] = before;
    }
    result.preimage.private_transcript[7] = Fr::from(43u64);
    refused(
        result.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh AggregateSerialization Lean artifacts"]
fn private_vector_index_is_bounded_and_binds_the_selected_result() -> Result<()> {
    let root = artifact_root()?;
    let name = "AggregateSerialization.Codec.choose";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{name}.witness.control.json")),
    )?)?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let frame = [1, 12, 1, 42, 1, 88];
    let inputs = |position: u64| {
        let mut inputs = frame_inputs(&frame);
        inputs.insert("position".into(), json!(position.to_string()));
        inputs
    };
    let run = |position| {
        prepare(
            &plan,
            &inputs(position),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let host = |position| wire_session(&control, "choose", inputs(position))?.advance();
    for (position, expected) in [(0, "12"), (1, "42"), (2, "88")] {
        let execution = run(position)?;
        check(&execution, &circuit)?;
        assert_eq!(execution.returns_json()["choice"], expected);
        let response = host(position)?;
        assert_eq!(response["status"], "completed");
        assert_eq!(response["result"], expected);
    }
    let mut last = run(2)?;
    assert_eq!(last.preimage.private_transcript, [Fr::from(2u64)]);
    // Position 3 would select the same fallback leaf without the native bound.
    for position in [3, 255] {
        refused(
            run(position).and_then(|execution| check(&execution, &circuit)),
            "native circuit assertion or preimage check failed",
        );
        assert_eq!(host(position)?["status"], "failed");
        last.preimage.private_transcript[0] = Fr::from(position);
        assert!(check(&last, &circuit).is_err());
    }
    last.preimage.private_transcript[0] = Fr::from(1u64);
    refused(
        last.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh AggregateSerialization Lean artifacts"]
fn hosted_and_native_wire_checks_agree() -> Result<()> {
    let root = artifact_root()?;
    let name = "AggregateSerialization.HostedCodec.decode";
    let control: Json = serde_json::from_slice(&fs::read(
        root.join(format!("{name}.witness.control.json")),
    )?)?;
    let binding_text = control["binding"].as_str().unwrap();
    let binding: Json = serde_json::from_str(binding_text)?;
    let open = |frame: &[u8]| wire_session(&control, "decode", frame_inputs(frame));
    let mut frame = [0u8; 36];
    frame[2] = 42;
    let mut session = open(&frame)?;
    let hosted = session.advance()?;
    assert_eq!(hosted["status"], "completed");
    let completed = session.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completed["inputs"].clone())?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{name}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(root.join(format!("{name}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &inputs,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    assert_eq!(execution.returns_json()["encoding"], bytes(&frame));
    assert_eq!(hosted["result"], bytes(&frame));
    frame[35] = 91;
    assert_eq!(open(&frame)?.advance()?["status"], "failed");
    refused(
        prepare(
            &plan,
            &frame_inputs(&frame),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "helper assertion failed",
    );
    frame[35] = 0;

    let modulus: BigUint = MODULUS.parse()?;
    frame[2..34].copy_from_slice(&modulus.to_bytes_le());
    let mut invalid = open(&frame)?;
    assert_eq!(invalid.advance()?["status"], "failed");
    let mut other_version = [0u8; 36];
    other_version[1] = 1;
    let mut invalid = open(&other_version)?;
    assert_eq!(invalid.advance()?["status"], "failed");
    Ok(())
}
