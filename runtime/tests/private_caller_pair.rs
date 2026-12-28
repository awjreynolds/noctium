#[path = "common/exact.rs"]
mod exact;
use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::{INITIAL_PARAMETERS, ProofPreimageVersioned};
use noctium_runtime::{
    CheckedCircuit, Plan,
    artifacts::digest,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    control::{InvocationTarget, Session, TypedResponse},
    create_state, host, load_circuit, prepare,
};
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::Path};
use transient_crypto::curve::Fr;

const CALLER: &str = "TypedWitness.PairPrivateCaller.forward";
const CALLEE: &str = "TypedWitness.PairCallArguments.claim";
const AUTHENTICATE: &str = "TypedWitness.authenticateRequest";
const CALLER_PREFIX: &str = "noctium/TypedWitness.CallerWallet/";
const OPENING: u64 = 101;

struct Artifacts {
    plan: Plan,
    circuit: CheckedCircuit,
    relation: Json,
    control: Json,
    binding_digest: String,
}

impl Artifacts {
    fn load(root: &Path, stem: &str) -> Result<Self> {
        let read = |suffix: &str| fs::read(root.join(format!("{stem}.{suffix}")));
        let binding = read("witness.json")?;
        let control: Json = serde_json::from_slice(&read("witness.control.json")?)?;
        assert_eq!(control["binding"], std::str::from_utf8(&binding)?);
        let binding_json: Json = serde_json::from_slice(&binding)?;
        let circuit = read("zkir")?;
        let relation: Json = serde_json::from_slice(&circuit)?;
        assert_eq!(binding_json["nativeRelation"], relation);
        Ok(Self {
            plan: serde_json::from_slice(&read("impact.json")?)?,
            circuit: load_circuit(circuit.as_slice())?,
            relation,
            control,
            binding_digest: digest(&binding),
        })
    }

    fn start(
        &self,
        inputs: BTreeMap<String, Json>,
        address: ContractAddress,
        entrypoint: &str,
        context: Json,
    ) -> Result<Session> {
        Session::from_json_with_invocation_target(
            self.control.clone(),
            inputs,
            serde_json::from_value(context)?,
            Some(&self.binding_digest),
            Some(InvocationTarget {
                contract_address: hex::encode(address.0.0),
                entrypoint: entrypoint.into(),
            }),
        )
    }
}

fn pair(amount: &str) -> Json {
    json!({
        "kind": "struct", "id": "TypedWitness.Pair", "fields": [
            {"name": "amount", "value": {"kind": "uint", "maximum": "255", "value": amount}},
            {"name": "okay", "value": {"kind": "bool", "value": true}}
        ]
    })
}

fn reply(request: &Json, value: Json) -> Result<TypedResponse> {
    Ok(serde_json::from_value(json!({
        "protocolVersion": 2, "requestId": request["requestId"], "attemptId": request["attemptId"],
        "operation": request["operation"], "capability": request["capability"],
        "schema": request["schema"], "outcome": "value", "value": value
    }))?)
}

fn caller_context() -> Json {
    let namespace = "caller";
    let operation = "noctium.witness.TypedWitness.authenticateRequest.v1";
    let private = "private_state:TypedWitness.CallerWallet";
    json!({
        "protocolVersion": 1, "namespace": namespace, "baseRevision": "preview-r0",
        "attemptId": "c".repeat(64), "commitCapability": "commit",
        "capabilities": [
            {"id": AUTHENTICATE, "namespace": namespace, "keyPrefix": "lookup/", "operations": [operation]},
            {"id": private, "namespace": namespace, "keyPrefix": CALLER_PREFIX, "operations": [host::STAGE]},
            {"id": "commit", "namespace": namespace, "keyPrefix": CALLER_PREFIX, "operations": [host::CAS]}
        ],
        "operations": [{"operation": operation, "argumentSchema": {"amount": "UIntRange<256>"},
            "resultSchema": "UIntRange<256>"}],
        "providers": [{"input": AUTHENTICATE, "operation": operation, "capability": AUTHENTICATE, "arguments": {}}]
    })
}

fn callee_context() -> Json {
    let namespace = "callee";
    let operation = "noctium.pair.v1";
    json!({
        "protocolVersion": 1, "namespace": namespace, "baseRevision": "preview-r0",
        "attemptId": "d".repeat(64), "commitCapability": "commit",
        "capabilities": [
            {"id": "pair", "namespace": namespace, "keyPrefix": "lookup/", "operations": [operation]},
            {"id": "private", "namespace": namespace, "keyPrefix": "cache/", "operations": [host::STAGE]},
            {"id": "commit", "namespace": namespace, "keyPrefix": "cache/", "operations": [host::CAS]}
        ],
        "operations": [{"operation": operation, "argumentSchema": {"request": "Aggregate:t0"},
            "resultSchema": "Aggregate:t0"}],
        "providers": [{"input": "pair", "operation": operation, "capability": "pair", "arguments": {}}]
    })
}

#[test]
#[ignore = "requires fresh caller and callee Lean artifacts in NOCTIUM_PRIVATE_CALLER_ARTIFACTS"]
fn private_caller_and_callee_stage_and_assemble_linked_calls() -> Result<()> {
    let root =
        std::path::PathBuf::from(std::env::var_os("NOCTIUM_PRIVATE_CALLER_ARTIFACTS").expect(
            "set NOCTIUM_PRIVATE_CALLER_ARTIFACTS to the directory containing caller/ and callee/",
        ));
    let caller = Artifacts::load(&root.join("caller"), CALLER)?;
    let callee = Artifacts::load(&root.join("callee"), CALLEE)?;
    let caller_address = ContractAddress(HashOutput([8; 32]));
    let callee_address = ContractAddress(HashOutput([0xaa; 32]));

    let mut session = callee.start(
        BTreeMap::from([
            ("expected".into(), json!("14")),
            ("request".into(), pair("7")),
        ]),
        callee_address,
        "claim",
        callee_context(),
    )?;
    let pending = session.advance()?;
    assert_eq!(pending["status"], "need_host");
    assert_eq!(pending["request"]["name"], "pair");
    assert_eq!(
        session.private_request()?["arguments"]["request"],
        pair("7")
    );
    let callee_request = &pending["request"];
    session.resume_typed(reply(callee_request, pair("14"))?)?;
    assert_eq!(session.advance()?["status"], "completed");
    let completion = session.private_completion(&callee.relation)?;
    assert_eq!(
        completion["hostWrites"],
        json!({"cache/last": {"type": "UIntRange<256>", "value": "14"}})
    );
    let callee_state = create_state(
        &callee.plan,
        &BTreeMap::from([("total".into(), json!("1"))]),
    )?;
    let callee_call = prepare(
        &callee.plan,
        &serde_json::from_value(completion["inputs"].clone())?,
        &callee_state,
        &INITIAL_PARAMETERS,
        callee_address,
    )?;
    assert_eq!(
        callee_call.after.state,
        create_state(
            &callee.plan,
            &BTreeMap::from([("total".into(), json!("14"))])
        )?
    );

    let caller_state = create_state(
        &caller.plan,
        &BTreeMap::from([(
            "route".into(),
            json!({"kind": "bytes", "values": callee_address.0.0}),
        )]),
    )?;
    for (amount, answer) in [("7", "8"), ("6", "6"), ("7", "7")] {
        let mut session = caller.start(
            BTreeMap::from([
                ("opening".into(), json!(OPENING.to_string())),
                ("requestAmount".into(), json!(amount)),
                ("requestOkay".into(), json!(true)),
                ("expected".into(), json!("14")),
            ]),
            caller_address,
            "forward",
            caller_context(),
        )?;
        let pending = session.advance()?;
        assert_eq!(pending["status"], "need_host");
        assert_eq!(pending["request"]["name"], AUTHENTICATE);
        assert_eq!(session.private_request()?["arguments"]["amount"], amount);
        exact::refused(
            session.resume_typed(reply(callee_request, pair("14"))?),
            "invalid typed control host response",
        );
        assert_eq!(session.advance()?, pending);
        session.resume_typed(reply(&pending["request"], json!(answer))?)?;
        if amount != answer {
            assert_eq!(session.advance()?["status"], "failed");
            exact::refused(
                session.private_completion(&caller.relation),
                "native witness inputs require a completed bound execution",
            );
            continue;
        }
        assert_eq!(session.advance()?["status"], "completed");
        let completion = session.private_completion(&caller.relation)?;
        assert_eq!(
            completion["hostWrites"],
            json!({"noctium/TypedWitness.CallerWallet/lastRequest": {"type": "UIntRange<256>", "value": amount}})
        );
        let caller_call = prepare(
            &caller.plan,
            &serde_json::from_value(completion["inputs"].clone())?,
            &caller_state,
            &INITIAL_PARAMETERS,
            caller_address,
        )?;
        let intent = assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: &caller_call,
                    circuit: &caller.circuit,
                    initial_context: QueryContext::new(caller_state.clone(), caller_address),
                    entry_point: EntryPointBuf(b"forward".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &callee_call,
                    circuit: &callee.circuit,
                    initial_context: QueryContext::new(callee_state.clone(), callee_address),
                    entry_point: EntryPointBuf(b"claim".to_vec()),
                    communication_commitment_rand: Fr::from(OPENING),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        );
        if amount == "6" {
            let error = intent.expect_err("different call arguments must break the link");
            assert!(
                error
                    .to_string()
                    .contains("contract claim has no matching later call"),
                "{error:#}"
            );
            continue;
        }
        let intent = intent?;
        let mut calls = intent.calls();
        let first = calls.next().expect("caller");
        let second = calls.next().expect("callee");
        assert!(calls.next().is_none() && first.calls(second));
        assert_eq!(
            (first.address, &first.entry_point[..]),
            (caller_address, b"forward".as_slice())
        );
        assert_eq!(
            (second.address, &second.entry_point[..]),
            (callee_address, b"claim".as_slice())
        );
        let ProofPreimageVersioned::V2(caller_preimage) = &first.proof else {
            panic!("expected a caller preimage");
        };
        assert_eq!(
            caller_preimage.private_transcript,
            [OPENING, 7, 1, 14, 7].map(Fr::from)
        );
        let ProofPreimageVersioned::V2(callee_preimage) = &second.proof else {
            panic!("expected a callee preimage");
        };
        assert_eq!(callee_preimage.inputs, [7u64, 1].map(Fr::from));
        assert_eq!(
            callee_preimage.communications_commitment,
            Some((second.communication_commitment, Fr::from(OPENING)))
        );
    }
    Ok(())
}
