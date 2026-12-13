#![cfg(feature = "zkir-321")]

//! Offline proof of the selected synthetic escrow release. No wallet or node.
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Plan, check, create_state, prepare, proof::TrustedParameters, zkir::IrSource,
};
use rand::rngs::OsRng;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    hash::transient_hash,
    proofs::{ParamsVerifier, Zkir},
};

const ZKIR_SHA: &str = "9afccff3bee112fa5dea590acb11569a44e48527c34a320882c689955f71dfc4";
const IMPACT_SHA: &str = "370e4c4810e1f6886080434df3a0cad960031b4efb1889c0320c4094374a4a6a";

fn srs_pin(k: u8) -> &'static str {
    match k {
        6 => "cf2ad6be7d0fedf5bec2aaa35f6be4aca33053d74268fdf5aa54fcb2891ea6df",
        7 => "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
        8 => "909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933",
        9 => "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
        10 => "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42",
        _ => panic!("unreviewed escrow parameter power {k}"),
    }
}

#[test]
#[ignore = "requires fresh EligibilityEscrow.release artifacts and official SRS directory"]
fn eligibility_escrow_release_proves_and_rejects_substitution() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_ELIGIBILITY_ESCROW_DIR")?);
    let circuit_bytes = fs::read(directory.join("EligibilityEscrow.release.zkir"))?;
    assert_eq!(hex::encode(Sha256::digest(&circuit_bytes)), ZKIR_SHA);
    let circuit = IrSource::load(circuit_bytes.as_slice())?;
    let plan_bytes = fs::read(directory.join("EligibilityEscrow.release.impact.json"))?;
    assert_eq!(hex::encode(Sha256::digest(&plan_bytes)), IMPACT_SHA);
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    assert_eq!(plan.entrypoint, "release");
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref()
    ));

    let k = circuit.k();
    let parameter_bytes = fs::read(
        PathBuf::from(env::var("NOCTIUM_ELIGIBILITY_ESCROW_SRS_DIR")?)
            .join(format!("bls_midnight_2p{k}")),
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, k, srs_pin(k))?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;

    let beneficiary = 7u64;
    let credential = 9u64;
    let tag = transient_hash(&[17u64, credential, beneficiary].map(Fr::from));
    let state = create_state(
        &plan,
        &BTreeMap::from([
            (
                "eligibilityTag".into(),
                json!(noctium_runtime::field_decimal(tag)),
            ),
            ("locked".into(), json!("42")),
            ("credited".into(), json!("0")),
            ("payee".into(), json!("0")),
        ]),
    )?;
    let execution = prepare(
        &plan,
        &BTreeMap::from([
            ("beneficiary".into(), json!("7")),
            ("tag".into(), json!(noctium_runtime::field_decimal(tag))),
            ("credential".into(), json!("9")),
        ]),
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert!(execution.activity_schedule.iter().all(Option::is_none));
    let credit_position = execution.preimage.public_transcript_inputs.len() - 22 + 9;
    assert_eq!(
        execution.preimage.public_transcript_inputs[credit_position],
        Fr::from(42u64)
    );
    let communication = execution.preimage.communications_commitment.unwrap().0;
    let expected_statement: Vec<_> = [execution.preimage.binding_input, communication]
        .into_iter()
        .chain(execution.preimage.public_transcript_inputs.iter().copied())
        .collect();

    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (proof, statement, activity) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    assert_eq!(statement, expected_statement);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    let mut changed_credit = statement.clone();
    changed_credit[2 + credit_position] = Fr::from(41u64);
    assert!(
        verifier_key
            .verify(&verifier_parameters, &proof, changed_credit.into_iter())
            .is_err()
    );

    // A different circuit with the same public statement and SRS gets a
    // distinct key. Change the private eligibility hash domain only.
    let mut changed_ir: Value = serde_json::from_slice(&circuit_bytes)?;
    let hash = changed_ir["instructions"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|row| row["op"] == "transient_hash")
        .unwrap();
    assert_eq!(hash["inputs"][0], "0x11");
    hash["inputs"][0] = json!("0x12");
    let altered = IrSource::load(serde_json::to_vec(&changed_ir)?.as_slice())?;
    assert_eq!(altered.k(), k);
    let (_, wrong_verifier) = block_on(altered.keygen(&parameters))?;
    assert!(
        wrong_verifier
            .verify(&verifier_parameters, &proof, statement.into_iter())
            .is_err()
    );

    println!(
        "verified escrow proof, k={k}, circuit={ZKIR_SHA}, srs={}, changed credit and verifier rejected",
        parameters.sha256()
    );
    Ok(())
}
