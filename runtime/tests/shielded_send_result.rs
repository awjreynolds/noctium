#![cfg(feature = "zkir-321")]

use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::coin::{Info as ShieldedCoinInfo, Nonce, PublicKey, ShieldedTokenType};
use coin_structure::contract::ContractAddress;
use coin_structure::transfer::{Recipient, SenderEvidence};
use futures::executor::block_on;
use noctium_runtime::{
    Plan, aggregates::Schema, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare, proof::TrustedParameters, zkir::IrSource,
};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{curve::Fr, proofs::{ParamsVerifier, Zkir}};

const ENTRY: &str = "ShieldedSendResultFixture.inspect";
const RESULT_ID: &str = "Noctium.Midnight.ShieldedSendResult";
const MAYBE_ID: &str = "Noctium.Midnight.MaybeShieldedCoinInfo";
const COIN_ID: &str = "Noctium.Midnight.ShieldedCoinInfo";
const UINT128_MAX: &str = "340282366920938463463374607431768211455";
const OFFICIAL_K12_SRS_SHA256: &str =
    "ef08eb3fcf62df8f72c515cffa027e681808b530cb016eea104115545ef6d5c8";

fn oracle() -> Result<Json> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../tests");
    let fixture: Json = serde_json::from_slice(&fs::read(
        root.join("fixtures/shielded-send-result/compact-0.36.1.json"),
    )?)?;
    assert_eq!(
        fixture["sourceSha256"],
        hex::encode(Sha256::digest(fs::read(
            root.join("compact/ShieldedSendResult.compact")
        )?))
    );
    assert_eq!(fixture["cases"].as_array().unwrap().len(), 9);
    Ok(fixture)
}

#[test]
fn native_coin_descriptors_and_claims_match_compact_send_results() -> Result<()> {
    let oracle = oracle()?;
    let source = ShieldedCoinInfo {
        nonce: Nonce(HashOutput([2; 32])),
        type_: ShieldedTokenType(HashOutput([1; 32])),
        value: 5,
    };
    let self_address = ContractAddress::default();
    let nullifier = source.nullifier(&SenderEvidence::Contract(self_address));
    for case in oracle["cases"].as_array().unwrap() {
        let amount: u128 = case["amount"].as_str().unwrap().parse()?;
        let remaining = source.value.checked_sub(amount).unwrap();
        let sent = source.evolve_from(b"midnight:kernel:nonce_evolve", amount, source.type_);
        let recipient = match case["recipient"].as_str().unwrap() {
            "self" => Recipient::Contract(self_address),
            "other" => Recipient::Contract(ContractAddress(HashOutput([4; 32]))),
            "wallet" => Recipient::User(PublicKey(HashOutput([3; 32]))),
            _ => unreachable!(),
        };
        let sent_commitment = sent.commitment(&recipient);
        let mut spends = vec![hex::encode(sent_commitment.0.0)];
        let mut receives = Vec::new();
        if case["recipient"] == "self" {
            receives.push(hex::encode(sent_commitment.0.0));
        }
        let result = &case["result"];
        assert_eq!(result["sent"], json!({
            "nonce":hex::encode(sent.nonce.0.0),
            "color":hex::encode(sent.type_.0.0),
            "value":amount.to_string(),
        }));
        if remaining == 0 {
            assert_eq!(result["change"], json!({
                "is_some":false,
                "value":{"nonce":"00".repeat(32),"color":"00".repeat(32),"value":"0"},
            }));
        } else {
            let change = source.evolve_from(
                b"midnight:kernel:nonce_evolve/2", remaining, source.type_,
            );
            let commitment = change.commitment(&Recipient::Contract(self_address));
            spends.push(hex::encode(commitment.0.0));
            receives.push(hex::encode(commitment.0.0));
            assert_eq!(result["change"], json!({
                "is_some":true,
                "value":{
                    "nonce":hex::encode(change.nonce.0.0),
                    "color":hex::encode(change.type_.0.0),
                    "value":remaining.to_string(),
                },
            }));
        }
        spends.sort();
        receives.sort();
        assert_eq!(case["claimedNullifiers"], json!([hex::encode(nullifier.0.0)]));
        assert_eq!(case["claimedShieldedSpends"], json!(spends));
        assert_eq!(case["claimedShieldedReceives"], json!(receives));
    }
    assert!(source.value.checked_sub(6).is_none());
    Ok(())
}

fn bytes(hex_value: &str) -> Json {
    json!({"kind":"bytes", "values":hex::decode(hex_value).unwrap()})
}

fn coin(value: &Json) -> Json {
    json!({
        "kind":"struct", "id":COIN_ID, "fields":[
            {"name":"nonce", "value":bytes(value["nonce"].as_str().unwrap())},
            {"name":"color", "value":bytes(value["color"].as_str().unwrap())},
            {"name":"value", "value":{
                "kind":"uint", "maximum":UINT128_MAX, "value":value["value"]
            }}
        ]
    })
}

fn result_value(result: &Json) -> Json {
    json!({
        "kind":"struct", "id":RESULT_ID, "fields":[
            {"name":"change", "value":{
                "kind":"struct", "id":MAYBE_ID, "fields":[
                    {"name":"is_some", "value":{
                        "kind":"bool", "value":result["change"]["is_some"]
                    }},
                    {"name":"value", "value":coin(&result["change"]["value"])}
                ]
            }},
            {"name":"sent", "value":coin(&result["sent"])}
        ]
    })
}

fn frame_coin(value: &Json, frame: &mut Vec<u8>) {
    frame.extend(hex::decode(value["nonce"].as_str().unwrap()).unwrap());
    frame.extend(hex::decode(value["color"].as_str().unwrap()).unwrap());
    let amount: u128 = value["value"].as_str().unwrap().parse().unwrap();
    frame.extend(amount.to_le_bytes());
}

fn expected_frame(result: &Json) -> Json {
    let mut frame = Vec::with_capacity(161);
    frame.push(u8::from(result["change"]["is_some"].as_bool().unwrap()));
    frame_coin(&result["change"]["value"], &mut frame);
    frame_coin(&result["sent"], &mut frame);
    assert_eq!(frame.len(), 161);
    json!({"kind":"bytes", "values":frame})
}

fn session(control: &Json, value: Json) -> Result<Session> {
    let binding_text = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("result".into(), value)]),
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
            entrypoint: "inspect".into(),
        }),
    )
}

#[test]
#[ignore = "requires fresh ShieldedSendResultFixture artifacts and official k12 parameters"]
fn compact_send_results_roundtrip_the_native_return_abi() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_SHIELDED_SEND_RESULT_DIR")?);
    let oracle = oracle()?;
    assert_eq!(oracle["compact"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(oracle["overspendRejected"], json!(["self", "other", "wallet"]));
    let control: Json = serde_json::from_slice(&fs::read(root.join(format!(
        "{ENTRY}.witness.control.json"
    )))?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let schema = Schema::from_json(&serde_json::to_vec(&control["types"][0]["schema"])?)?;
    let plan: Plan = serde_json::from_slice(&fs::read(root.join(format!("{ENTRY}.impact.json")))?)?;
    let relation = IrSource::load(fs::File::open(root.join(format!("{ENTRY}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    assert_eq!(plan.circuit.inputs.len(), 131);
    assert_eq!(plan.circuit.outputs.len(), 1);
    assert_eq!(plan.circuit.outputs[0].name, "encodedResult");
    assert_eq!(relation.k(), 12);
    let parameter_bytes = fs::read(std::env::var("NOCTIUM_SHIELDED_SEND_RESULT_K12_SRS")?)?;
    let parameters = TrustedParameters::from_bytes(
        &parameter_bytes, 12, OFFICIAL_K12_SRS_SHA256,
    )?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
    let mut proof_count = 0;

    for case in oracle["cases"].as_array().unwrap() {
        let value = result_value(&case["result"]);
        let leaves = schema.flatten_leaves_json(&serde_json::to_vec(&value)?)?;
        assert_eq!(leaves.len(), plan.circuit.inputs.len());
        let mut wire = session(&control, value.clone())?;
        assert_eq!(wire.advance()?["status"], "completed");
        let completion = wire.private_completion(&binding["nativeRelation"])?;
        let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
        let expected: BTreeMap<_, _> = plan
            .circuit
            .inputs
            .iter()
            .zip(leaves)
            .map(|(input, leaf)| {
                let value = match leaf.as_bool() {
                    Some(true) => json!("1"),
                    Some(false) => json!("0"),
                    None => leaf,
                };
                (input.name.clone(), value)
            })
            .collect();
        assert_eq!(inputs, expected);
        let mut execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["serializedResult"], expected_frame(&case["result"]));
        if case["recipient"] == "self" {
            let (proof, statement, activity) = block_on(relation.prove(
                OsRng, &parameters, prover_key.clone(), &execution.preimage,
            ))?;
            assert_eq!(activity, execution.activity_schedule);
            verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
            let (commitment, _) = execution.preimage.communications_commitment.unwrap();
            assert_eq!(statement.get(1), Some(&commitment));
            let mut altered_statement = statement.clone();
            altered_statement[1] = commitment + Fr::from(1u64);
            assert!(verifier_key.verify(
                &verifier_parameters, &proof, altered_statement.iter().copied(),
            ).is_err());
            if case["amount"] == "2" {
                for (field, changed_value) in [
                    ("result.sent.value", "3"),
                    ("result.change.value.value", "4"),
                ] {
                    let mut altered_inputs = inputs.clone();
                    altered_inputs.insert(field.into(), json!(changed_value));
                    let altered = prepare(
                        &plan,
                        &altered_inputs,
                        &initial,
                        &ledger::structure::INITIAL_PARAMETERS,
                        ContractAddress::default(),
                    )?;
                    check(&altered, &relation)?;
                    assert_ne!(altered.returns_json(), execution.returns_json());
                    let (changed_commitment, _) =
                        altered.preimage.communications_commitment.unwrap();
                    let mut changed_statement = statement.clone();
                    changed_statement[1] = changed_commitment;
                    assert!(verifier_key.verify(
                        &verifier_parameters, &proof, changed_statement.iter().copied(),
                    ).is_err());
                }
            }
            proof_count += 1;
        }
        let (commitment, opening) = execution.preimage.communications_commitment.unwrap();
        execution.preimage.communications_commitment = Some((commitment + Fr::from(1u64), opening));
        assert!(check(&execution, &relation).is_err());
    }
    assert_eq!(proof_count, 3);

    let mut malformed = result_value(&oracle["cases"][0]["result"]);
    malformed["fields"][0]["value"]["fields"][0]["value"] = json!({
        "kind":"uint", "maximum":"2", "value":"2"
    });
    match session(&control, malformed) {
        Ok(mut wire) => assert_eq!(wire.advance()?["status"], "failed"),
        Err(_) => {}
    }
    Ok(())
}
