#[path = "common/input.rs"]
mod input;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use input::input_path;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan, artifacts::digest, check, create_state, prepare, proof::TrustedParameters,
    zkir::IrSource,
};
use onchain_runtime::state::{ChargedState, StateValue};
use rand::rngs::OsRng;
use refusal::{refused, refused_in};
use serde_json::json;
use serialize::tagged_serialize;
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Proof, VerifierKey, Zkir},
};

const SOURCE: &[u8] = include_bytes!("../../examples/BoundedScalars.lean");
const PROFILE: &[u8] =
    include_bytes!("../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json");
const ROW_POWER: u8 = 9;
// The two statement header fields precede the first five-field Impact push.
const EXPECTED_PUSH_FIELD: usize = 6;
const SRS_SHA: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
const SOURCE_SHA: &str = "e921d4a30ff26727a80086eac4010b5cd58d7f98b73067d31c3e6dd78178b33e";
const PROFILE_SHA: &str = "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871";
const MANIFEST_SHA: &str = "a2c25877f5fb681c5984fc4cd8067129e7696acee0837fc792ad8a366a17c8c6";
const ZKIR_SHA: &str = "8aeb08d81940acc480c24f1fc0bb7a091217b4f4c93fdcf15852016a8005093f";
const COMPARISON_MANIFEST_SHA: &str =
    "d8c659d69ea3565df972007aead83f9c83a2fbd48fbae3ca49b612e079ae2d7e";
const COMPARISON_SHA: &str = "0d0e7cf7280eb4116d965d7674361a44555d321ae90629c7f502bf99f02943eb";
// Independently regenerated with the pinned upstream CLI and the same K9 SRS.
const BASELINE_VK: &str = "d8f9d926a3fd6b9edf6dcf59978727b9ea2b39d494f59e060840ce3fd9af4326";
const COMPARISON_VK: &str = "971d1d159a44a4e5b7a634ca1ba56e98906d18e9e819463b6ac1eccd1aedafda";
const IMPACT_SHA: &str = "dfd99dc9af831a8dc7bbf1bd3d5a9298b590e625684c3db9551c973fb979f410";

struct Relation {
    manifest_sha: &'static str,
    zkir_sha: &'static str,
    vk_sha: &'static str,
}

const BASELINE: Relation = Relation {
    manifest_sha: MANIFEST_SHA,
    zkir_sha: ZKIR_SHA,
    vk_sha: BASELINE_VK,
};
const COMPARISON: Relation = Relation {
    manifest_sha: COMPARISON_MANIFEST_SHA,
    zkir_sha: COMPARISON_SHA,
    vk_sha: COMPARISON_VK,
};

fn verify_identity(
    source: &[u8],
    profile: &[u8],
    manifest: &[u8],
    zkir: &[u8],
    impact: &[u8],
    relation: &Relation,
) -> Result<(), &'static str> {
    for (bytes, pin, label) in [
        (source, SOURCE_SHA, "source"),
        (profile, PROFILE_SHA, "profile"),
        (manifest, relation.manifest_sha, "manifest"),
        (zkir, relation.zkir_sha, "ZKIR"),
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
    assert_eq!(
        **value,
        AlignedValue::from(u16::try_from(expected).unwrap())
    );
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
    prove_baseline();
}

#[test]
#[ignore = "needs the relations with and without shared range checks, and the K9 parameters"]
fn each_bounded_scalars_relation_rejects_the_proof_of_the_other() {
    let optimized = input_path(
        "NOCTIUM_BOUNDED_SCALARS_COMPARISON_DIR",
        "the output of examples/BoundedScalars.lean with --dedup-range-checks",
    );
    let baseline = prove_baseline();
    let comparison = prove_bound_call(optimized, &COMPARISON);
    assert_eq!(
        baseline.statement, comparison.statement,
        "public statement changed"
    );
    for (case, other) in [(&baseline, &comparison), (&comparison, &baseline)] {
        refused_in(
            "a proof must fail under the other relation's verifier key",
            other.verifier_key.verify(
                &case.verifier_parameters,
                &case.proof,
                case.statement.iter().copied(),
            ),
            "Invalid outer proof",
        );
    }
    println!("Both exchanged verifier keys rejected");
}

fn prove_baseline() -> VerifiedCall {
    let dir = input_path(
        "NOCTIUM_BOUNDED_SCALARS_PROOF_DIR",
        "the ledger output of examples/BoundedScalars.lean",
    );
    prove_bound_call(dir, &BASELINE)
}

struct VerifiedCall {
    statement: Vec<Fr>,
    proof: Proof,
    verifier_key: VerifierKey,
    verifier_parameters: ParamsVerifier,
}

// Each pinned relation gets a fresh key pair and proof.
fn prove_bound_call(dir: PathBuf, relation: &Relation) -> VerifiedCall {
    let manifest = fs::read(dir.join("noctium.json")).expect("read compiler manifest");
    let zkir = fs::read(dir.join("BoundedScalars.apply.zkir")).expect("read native relation");
    let impact = fs::read(dir.join("BoundedScalars.apply.impact.json")).expect("read Impact plan");

    let mut altered_zkir = zkir.clone();
    altered_zkir.push(b' ');
    assert_eq!(
        verify_identity(SOURCE, PROFILE, &manifest, &altered_zkir, &impact, relation),
        Err("ZKIR")
    );
    assert_eq!(
        verify_identity(SOURCE, b"{}", &manifest, &zkir, &impact, relation),
        Err("profile")
    );
    verify_identity(SOURCE, PROFILE, &manifest, &zkir, &impact, relation)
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
    refused(rejected.preimage.check(&circuit), "Failed direct assertion");
    assert_total(&initial, 0);

    let parameter_path = input_path(
        "NOCTIUM_BOUNDED_SCALARS_PROOF_SRS",
        "the K9 parameter file bls_midnight_2p9",
    );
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
    refused_in(
        "the same proof must reject the public statement prepared with expected 509",
        verifier_key.verify(&verifier_parameters, &proof, changed_statement.into_iter()),
        "Invalid outer proof",
    );

    let mut changed_push = statement.clone();
    changed_push[EXPECTED_PUSH_FIELD] = Fr::from(509u64);
    refused_in(
        "changing only the expected field in the first Impact push invalidates the proof",
        verifier_key.verify(&verifier_parameters, &proof, changed_push.into_iter()),
        "Invalid outer proof",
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
    assert_eq!(verifier_sha, relation.vk_sha, "verifier identity changed");
    println!(
        "{}",
        json!({
            "operation": "BoundedScalars.apply",
            "ledgerRevision": noctium_runtime::LEDGER_REVISION,
            "zkirRevision": noctium_runtime::profile::REVISION,
            "sourceSha256": SOURCE_SHA,
            "profileSha256": PROFILE_SHA,
            "manifestSha256": relation.manifest_sha,
            "zkirSha256": relation.zkir_sha,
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
