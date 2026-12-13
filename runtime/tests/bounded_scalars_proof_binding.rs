#![cfg(feature = "zkir-321")]

use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan, artifacts::digest, check, create_state, field_value, prepare,
    proof::TrustedParameters, zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, StateValue};
use rand::rngs::OsRng;
use serde_json::json;
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Proof, VerifierKey, Zkir},
};

const SOURCE: &[u8] = include_bytes!("../../examples/BoundedScalars.lean");
const PROFILE: &[u8] = include_bytes!("../../profiles/midnight-ledger-9-zkir-3.2.1-target.json");
const ROW_POWER: u8 = 7;
// The two statement header fields precede the first five-field Impact push.
const EXPECTED_PUSH_FIELD: usize = 6;
const SRS_SHA: &str = "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d";
const SOURCE_SHA: &str = "e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e";
const PROFILE_SHA: &str = "02b4242c2561232daea1d7d1d29bde68f3157eb9eed8cfb037254a0013f40093";
const MANIFEST_SHA: &str = "3f33edf973b476d9cca7a8913b9aa41da24e7d9b8a085e501aca426471dde208";
const ZKIR_SHA: &str = "42295d09dfeaf9420f607ea848875522a867dd6f34ce5e7c97c35b393b3c1364";
const COMPARISON_SHA: &str = "7dc1f3afba1e67d76f8fbfa0229b599f1a654a0974e7a0b91e2c19f0b34a66f6";
// Independently regenerated with the pinned upstream CLI and the same K7 SRS.
const BASELINE_VK: &str = "d8f9d926a3fd6b9edf6dcf59978727b9ea2b39d494f59e060840ce3fd9af4326";
const COMPARISON_VK: &str = "971d1d159a44a4e5b7a634ca1ba56e98906d18e9e819463b6ac1eccd1aedafda";
const IMPACT_SHA: &str = "e1d29e220ab016de0df7366381ae4c634a4fdad193e34a1387ff8d3d328d1f2c";

fn verify_identity(
    source: &[u8],
    profile: &[u8],
    manifest: &[u8],
    zkir: &[u8],
    impact: &[u8],
    zkir_sha: &str,
) -> Result<(), &'static str> {
    for (bytes, pin, label) in [
        (source, SOURCE_SHA, "source"),
        (profile, PROFILE_SHA, "profile"),
        (manifest, MANIFEST_SHA, "manifest"),
        (zkir, zkir_sha, "ZKIR"),
        (impact, IMPACT_SHA, "Impact"),
    ] {
        if digest(bytes) != pin {
            return Err(label);
        }
    }
    Ok(())
}

fn assert_total(state: &ChargedState<Db>, expected: u64) {
    let StateValue::Array(cells) = state.get_ref() else {
        panic!("expected contract state cells");
    };
    let StateValue::Cell(value) = cells.get(0).expect("total state slot") else {
        panic!("expected total cell");
    };
    assert_eq!(**value, field_value(Fr::from(expected)));
}

fn prepared(plan: &Plan, state: &ChargedState<Db>, expected: u32) -> Execution {
    prepare(
        plan,
        &BTreeMap::from([
            ("expected".into(), json!(expected.to_string())),
            ("left".into(), json!("255")),
            ("right".into(), json!("255")),
        ]),
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
    .expect("prepare the bound operation against the initial cell")
}

// This pinned call has no skipped Impact groups. Its statement is the binding
// and communication commitment followed by the ordered Impact input fields.
fn public_statement(execution: &Execution) -> Vec<Fr> {
    assert!(execution.activity_schedule.iter().all(Option::is_none));
    let (commitment, _) = execution
        .preimage
        .communications_commitment
        .expect("prepared call has a communication commitment");
    [execution.preimage.binding_input, commitment]
        .into_iter()
        .chain(execution.preimage.public_transcript_inputs.iter().copied())
        .collect()
}

#[test]
#[ignore = "requires freshly emitted artifacts and the official SRS documented for BoundedScalars.apply"]
fn bounded_scalars_apply_generates_and_binds_a_native_proof() {
    let dir = PathBuf::from(
        env::var_os("NOCTIUM_BOUNDED_SCALARS_PROOF_DIR")
            .expect("set NOCTIUM_BOUNDED_SCALARS_PROOF_DIR to fresh ledger emission"),
    );
    let baseline = prove_bound_call(dir, ZKIR_SHA, BASELINE_VK);
    if let Some(optimized) = env::var_os("NOCTIUM_BOUNDED_SCALARS_COMPARISON_DIR") {
        let comparison = prove_bound_call(PathBuf::from(optimized), COMPARISON_SHA, COMPARISON_VK);
        assert_eq!(
            baseline.statement, comparison.statement,
            "public statement changed"
        );
        for (case, other) in [(&baseline, &comparison), (&comparison, &baseline)] {
            assert!(
                other
                    .verifier_key
                    .verify(
                        &case.verifier_parameters,
                        &case.proof,
                        case.statement.iter().copied(),
                    )
                    .is_err(),
                "a proof must fail under the other relation's verifier key"
            );
        }
        println!("Both exchanged verifier keys rejected");
    }
}

struct VerifiedCall {
    statement: Vec<Fr>,
    proof: Proof,
    verifier_key: VerifierKey,
    verifier_parameters: ParamsVerifier,
}

// Each pinned relation gets a fresh key pair and proof.
fn prove_bound_call(dir: PathBuf, zkir_sha: &str, vk_sha: &str) -> VerifiedCall {
    let manifest = fs::read(dir.join("noctium.json")).expect("read compiler manifest");
    let zkir = fs::read(dir.join("BoundedScalars.apply.zkir")).expect("read native relation");
    let impact = fs::read(dir.join("BoundedScalars.apply.impact.json")).expect("read Impact plan");

    let mut altered_zkir = zkir.clone();
    altered_zkir.push(b' ');
    assert_eq!(
        verify_identity(SOURCE, PROFILE, &manifest, &altered_zkir, &impact, zkir_sha),
        Err("ZKIR")
    );
    assert_eq!(
        verify_identity(SOURCE, b"{}", &manifest, &zkir, &impact, zkir_sha),
        Err("profile")
    );
    verify_identity(SOURCE, PROFILE, &manifest, &zkir, &impact, zkir_sha)
        .expect("source, profile and emitted bytes match the reviewed operation");

    let plan: Plan = serde_json::from_slice(&impact).expect("read bound Impact plan");
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref(),
    ));
    let circuit = IrSource::load(zkir.as_slice()).expect("read bound native relation");
    let k = circuit.k();
    assert_eq!(
        k, ROW_POWER,
        "the bound native relation uses the reviewed SRS size"
    );
    let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))]))
        .expect("construct the exact zero state");
    assert_total(&initial, 0);
    let execution = prepared(&plan, &initial, 510);
    assert_eq!(
        check(&execution, &circuit).expect("native witness checks"),
        execution.activity_schedule
    );
    assert_total(&execution.after.state, 510);
    assert!(execution.returns().is_empty());
    assert_eq!(
        execution.preimage.private_transcript,
        [255u64, 255].map(Fr::from)
    );
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        [510u64, 0].map(Fr::from)
    );

    let rejected = prepared(&plan, &initial, 509);
    assert!(check(&rejected, &circuit).is_err());
    assert_total(&initial, 0);

    let parameter_path = env::var_os("NOCTIUM_BOUNDED_SCALARS_PROOF_SRS")
        .expect("set NOCTIUM_BOUNDED_SCALARS_PROOF_SRS to the pinned official SRS");
    let parameter_bytes = fs::read(parameter_path).expect("read official SRS");
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, k, SRS_SHA)
        .expect("SRS digest and encoding match the selected circuit");
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())
        .expect("parse verifier parameters from the validated SRS");
    let (prover_key, verifier_key) =
        block_on(circuit.keygen(&parameters)).expect("generate fresh keys for the pinned relation");

    let statement = public_statement(&execution);
    let changed_statement = public_statement(&rejected);
    assert_eq!(statement.len(), changed_statement.len());
    assert_eq!(statement[..2], changed_statement[..2]);
    assert_eq!(statement[EXPECTED_PUSH_FIELD], Fr::from(510u64));
    assert_eq!(changed_statement[EXPECTED_PUSH_FIELD], Fr::from(509u64));
    let (proof, proved_statement, activity) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &execution.preimage))
            .expect("prove the prepared operation with fresh randomness");
    assert_eq!(activity, execution.activity_schedule);
    assert_eq!(
        proved_statement, statement,
        "prove exactly the prepared public statement"
    );
    verifier_key
        .verify(&verifier_parameters, &proof, statement.iter().copied())
        .expect("verify against the independently assembled public statement");
    assert!(
        verifier_key
            .verify(&verifier_parameters, &proof, changed_statement.into_iter())
            .is_err(),
        "the same proof must reject the public statement prepared with expected 509"
    );

    let mut changed_push = statement.clone();
    changed_push[EXPECTED_PUSH_FIELD] = Fr::from(509u64);
    assert!(
        verifier_key
            .verify(&verifier_parameters, &proof, changed_push.into_iter())
            .is_err(),
        "changing only the expected field in the first Impact push invalidates the proof"
    );

    let mut statement_bytes = Vec::new();
    for field in &statement {
        tagged_serialize(field, &mut statement_bytes)
            .expect("serialize the public statement field");
    }
    let mut verifier_key_bytes = Vec::new();
    tagged_serialize(&verifier_key, &mut verifier_key_bytes)
        .expect("serialize verifier key in memory");
    let statement_sha = digest(&statement_bytes);
    let verifier_sha = digest(&verifier_key_bytes);
    assert_eq!(verifier_sha, vk_sha, "verifier identity changed");
    println!(
        "{}",
        json!({
            "operation": "BoundedScalars.apply",
            "ledgerRevision": noctium_runtime::LEDGER_REVISION,
            "zkirRevision": noctium_runtime::profile::REVISION,
            "sourceSha256": SOURCE_SHA,
            "profileSha256": PROFILE_SHA,
            "manifestSha256": MANIFEST_SHA,
            "zkirSha256": zkir_sha,
            "impactSha256": IMPACT_SHA,
            "rowPowerK": k,
            "srsSha256": parameters.sha256(),
            "statementSha256": statement_sha,
            "verifierKeySha256": verifier_sha,
            "initialTotal": 0,
            "verifiedTotal": 510,
            "alteredExpectedRejected": 509
        })
    );
    VerifiedCall {
        statement,
        proof,
        verifier_key,
        verifier_parameters,
    }
}
