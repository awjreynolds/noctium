#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value, ValueAtom};
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan,
    artifacts::digest,
    check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
    proof::TrustedParameters,
};
use onchain_runtime::state::{ChargedState, StateValue};
use rand::rngs::OsRng;
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    fab::AlignedValueExt,
    proofs::{ParamsVerifier, Zkir},
};

const WITNESS: &str = "OpaqueByteWitnessCell.readPrivateBytes";
const OPERATION: &str = "noctium.witness.OpaqueByteWitnessCell.readPrivateBytes.v1";
const BINDING: &str = "df6bd546a78df4b52b97d6595fce308625a006e1e8ef588d1d470fc7949490c0";

fn opaque(bytes: &[u8]) -> Json {
    json!({"kind": "opaqueBytes", "values": bytes})
}

fn session(control: Json, case: u8) -> Result<Session> {
    let context = Context {
        protocol_version: host::PROTOCOL_VERSION,
        namespace: "opaque-cell".into(),
        base_revision: "0".repeat(64),
        attempt_id: format!("{case:064x}"),
        capabilities: vec![
            Capability {
                id: WITNESS.into(),
                namespace: "opaque-cell".into(),
                key_prefix: "lookup/".into(),
                operations: vec![OPERATION.into()],
            },
            Capability {
                id: "commit".into(),
                namespace: "opaque-cell".into(),
                key_prefix: "claims/".into(),
                operations: vec![host::CAS.into()],
            },
        ],
        operations: vec![Operation {
            operation: OPERATION.into(),
            argument_schema: BTreeMap::from([("caseId".into(), "UIntRange<256>".into())]),
            result_schema: "OpaqueBytes".into(),
        }],
        providers: vec![Provider {
            input: WITNESS.into(),
            operation: OPERATION.into(),
            capability: WITNESS.into(),
            arguments: BTreeMap::new(),
        }],
        commit_capability: "commit".into(),
        limits: Limits::default(),
    };
    Session::from_json_with_invocation_target(
        control,
        BTreeMap::from([("caseId".into(), json!(case.to_string()))]),
        context,
        Some(BINDING),
        Some(InvocationTarget {
            contract_address: "00".repeat(32),
            entrypoint: "publish".into(),
        }),
    )
}

fn reply(request: &Json, value: Json) -> TypedResponse {
    TypedResponse {
        protocol_version: 2,
        request_id: request["requestId"].as_str().unwrap().into(),
        attempt_id: request["attemptId"].as_str().unwrap().into(),
        operation: OPERATION.into(),
        capability: WITNESS.into(),
        schema: "OpaqueBytes".into(),
        outcome: "value".into(),
        value: Some(value),
        error: None,
    }
}

// The logical payload is public on readback. The physical Compress atom has a
// nonzero suffix for every nonempty payload, including one ending in zero.
fn stored_atom(bytes: &[u8]) -> serde_json::Result<AlignedValue> {
    serde_json::from_value(json!({
        "value": Value(vec![ValueAtom(bytes.to_vec())]),
        "alignment": Alignment::singleton(AlignmentAtom::Compress),
    }))
}

fn raw_cell(bytes: &[u8]) -> serde_json::Result<AlignedValue> {
    let mut encoded = bytes.to_vec();
    if !encoded.is_empty() {
        encoded.push(1);
    }
    stored_atom(&encoded)
}

fn assert_cell(state: &ChargedState<Db>, bytes: &[u8]) -> Fr {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("missing root array")
    };
    let StateValue::Cell(cell) = &*slots.get(0).unwrap() else {
        panic!("missing bytes cell")
    };
    let expected = raw_cell(bytes).unwrap();
    assert_eq!(**cell, expected);
    let mut projection = Vec::new();
    expected.value_only_field_repr(&mut projection);
    assert_eq!(projection.len(), 1);
    projection[0]
}

// Local operation proofs over the prepared checker context. The verifier
// sees the Compress field. The concrete Cell and typed return check raw bytes.
fn prove(
    execution: &Execution,
    circuit: &CheckedCircuit,
    parameters: &TrustedParameters,
    verifier_params: &ParamsVerifier,
    projection_index: usize,
) -> Result<()> {
    assert_eq!(circuit.k(), 9);
    let (prover, verifier) = block_on(circuit.keygen(parameters))?;
    let (proof, proved, activity) =
        block_on(circuit.prove(OsRng, parameters, prover, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    assert!(activity.iter().all(Option::is_none));
    let (commitment, _) = execution.preimage.communications_commitment.unwrap();
    let mut statement = vec![execution.preimage.binding_input, commitment];
    statement.extend_from_slice(&execution.preimage.public_transcript_inputs);
    assert_eq!(proved, statement);
    verifier.verify(verifier_params, &proof, statement.iter().copied())?;
    statement[2 + projection_index] = statement[2 + projection_index] + Fr::from(1u64);
    refused_in(
        "proof accepted a changed Compress field",
        verifier.verify(verifier_params, &proof, statement.into_iter()),
        "Invalid outer proof",
    );
    Ok(())
}

#[test]
#[ignore = "requires NOCTIUM_OPAQUE_BYTE_WITNESS_DIR and NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR"]
fn opaque_bytes_provider_discloses_one_cell_and_rejects_noncanonical_replies() -> Result<()> {
    let dir = PathBuf::from(std::env::var("NOCTIUM_OPAQUE_BYTE_WITNESS_DIR")?);
    let artifact = |suffix: &str, pin: &str| -> Result<Vec<u8>> {
        let bytes = fs::read(dir.join(format!(
            "OpaqueByteWitnessCell.OpaqueByteWitnessCell.{suffix}"
        )))?;
        assert_eq!(digest(&bytes), pin, "unexpected {suffix}");
        Ok(bytes)
    };
    let control: Json = serde_json::from_slice(&artifact(
        "publish.witness.control.json",
        "e1a491f07c7d8fd4b163908cf0ad385c6708fd95f1768dd97daa94ce9d676293",
    )?)?;
    assert_eq!(
        control["binding"].as_str().unwrap().as_bytes(),
        artifact("publish.witness.json", BINDING)?
    );
    let plan: Plan = serde_json::from_slice(&artifact(
        "publish.impact.json",
        "9f63d6469239aa12f8a5d5dad2888e5096245329e001a14bc5f0500d87661533",
    )?)?;
    let zkir = artifact(
        "publish.zkir",
        "d1303175d5f72054d8cf3c067d66a4749b161a49fcb821915954590a189b4e12",
    )?;
    let circuit = load_circuit(zkir.as_slice())?;
    let relation = serde_json::from_slice(&zkir)?;
    let read: Plan = serde_json::from_slice(&artifact(
        "readBytes.impact.json",
        "bc661f1fbcb63175c7a16db3b0b0e611163fde268e4988977535cf2d4931d85e",
    )?)?;
    let read_circuit = load_circuit(
        artifact(
            "readBytes.zkir",
            "df213d94a6e43fcc43dd861b1bdd4282742dfd7ec447bd2b23780f2945c5d94b",
        )?
        .as_slice(),
    )?;
    let srs = fs::read(
        PathBuf::from(std::env::var("NOCTIUM_OPAQUE_BYTE_WITNESS_SRS_DIR")?)
            .join("bls_midnight_2p9"),
    )?;
    let parameters = TrustedParameters::from_bytes(
        &srs,
        9,
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )?;
    let verifier_params = ParamsVerifier::read(srs.as_slice())?;
    let address = ContractAddress::default();
    let initial = create_state(&plan, &BTreeMap::from([("bytes".into(), opaque(&[42]))]))?;
    assert_eq!(raw_cell(&[0, 255, 0])?.value.0[0].0, vec![0, 255, 0, 1]);
    refused(
        stored_atom(&[0, 255, 0]),
        "aligned value is not in normal form (has trailing zero bytes)",
    );

    let mut old_plan = plan.clone();
    old_plan.opaque_bytes_codec = None;
    refused(
        create_state(
            &old_plan,
            &BTreeMap::from([("bytes".into(), opaque(&[42]))]),
        ),
        "opaque byte plan lacks codec marker",
    );

    // Retain the typed provider and native binding, but remove only disclose.
    // The control layer must fail before exposing any input for a Cell write.
    let mut private = control.clone();
    let returned = &mut private["functions"][0]["body"][1]["value"];
    assert_eq!(returned["tag"], "disclose");
    *returned = returned["value"].take();
    let mut denied = session(private, 1)?;
    let pending = denied.advance()?;
    assert_eq!(pending["status"], "need_host");
    denied.resume_typed(reply(&pending["request"], opaque(&[0, 255, 0])))?;
    assert_eq!(
        denied.advance()?,
        json!({"abiVersion":1,"status":"failed","error":{"code":"execution_rejected"}})
    );
    refused(
        denied.private_completion(&relation),
        "native witness inputs require a completed bound execution",
    );

    for (case, bytes) in [(0, &[][..]), (1, &[0, 255, 0][..])] {
        let mut provider = session(control.clone(), case)?;
        let pending = provider.advance()?;
        assert_eq!(pending["status"], "need_host");
        let request = &pending["request"];
        assert_eq!(request["schema"], "OpaqueBytes");
        assert_eq!(request["name"], WITNESS);
        assert_eq!(
            provider.private_request()?["arguments"],
            json!({"caseId":case.to_string()})
        );
        for (invalid, reason) in [
            (
                json!({"kind":"opaqueString","value":"x"}),
                "invalid opaque byte object",
            ),
            (
                json!({"kind":"opaqueBytes","values":[256]}),
                "expected canonical opaque byte integer",
            ),
        ] {
            let error = provider.resume_typed(reply(request, invalid)).unwrap_err();
            assert_eq!(error.root_cause().to_string(), reason);
            assert_eq!(provider.advance()?, pending);
            refused(
                provider.private_completion(&relation),
                "native witness inputs require a completed bound execution",
            );
        }
        provider.resume_typed(reply(request, opaque(bytes)))?;
        let done = provider.advance()?;
        assert_eq!(done["status"], "completed");
        assert_eq!(done["result"], opaque(bytes));
        let completion = provider.private_completion(&relation)?;
        assert_eq!(
            completion["inputs"],
            json!({"caseId":case.to_string(), "$helper2":opaque(bytes)})
        );
        let inputs = serde_json::from_value(completion["inputs"].clone())?;
        let mut write = prepare(&plan, &inputs, &initial, &INITIAL_PARAMETERS, address)?;
        assert_eq!(check(&write, &circuit)?, vec![None; 5]);
        let projection = assert_cell(&write.after.state, bytes);
        assert_cell(&initial, &[42]);
        assert_eq!(write.preimage.private_transcript, [projection]);
        assert_eq!(
            write.preimage.public_transcript_outputs,
            [Fr::from(case as u64)]
        );
        // Five Impact groups of widths 5, 4, 5, 5 and 1. The fourth pushes
        // the single Compress projection immediately before the insert.
        assert_eq!(write.preimage.public_transcript_inputs.len(), 20);
        assert_eq!(write.preimage.public_transcript_inputs[18], projection);
        let observed = prepare(
            &read,
            &BTreeMap::new(),
            &write.after.state,
            &INITIAL_PARAMETERS,
            address,
        )?;
        assert_eq!(check(&observed, &read_circuit)?, vec![None; 3]);
        assert_eq!(observed.after.state, write.after.state);
        assert_eq!(observed.returns_json()["payload"], opaque(bytes));
        assert_eq!(observed.preimage.public_transcript_outputs, [projection]);
        assert_eq!(observed.preimage.public_transcript_inputs[8], projection);
        prove(&write, &circuit, &parameters, &verifier_params, 18)?;
        prove(&observed, &read_circuit, &parameters, &verifier_params, 8)?;
        write.preimage.public_transcript_inputs[18] = projection + Fr::from(1u64);
        refused(
            write.preimage.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );
    }
    Ok(())
}
