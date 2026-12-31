#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use noctium_runtime::{
    Expr, Plan, Value, check, create_state, evaluate, load_circuit, prepare,
    proof::TrustedParameters,
};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, fs::File, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Zkir},
};

const PROOF_K: u8 = 9;
const CONVERT_RELATION_SHA256: &str =
    "ae27e1e2fc8737ee7a38feeb84d4f72dcfc0f8c8445c8748b5b4dfc82794c36d";
const STAGED_NARROW_RELATION_SHA256: &str =
    "10872b0a47202155bdaa06a95434ade6d716d1621a9547f9a3ef46dfb387a4b9";
const OFFICIAL_SRS_SHA256: &str =
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

#[test]
#[ignore = "requires fresh CheckedEnumCasts artifacts in NOCTIUM_CHECKED_ENUM_CASTS_DIR"]
fn numeric_enum_casts_match_the_compact_ordinals_and_bounds() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_CHECKED_ENUM_CASTS_DIR").expect("NOCTIUM_CHECKED_ENUM_CASTS_DIR"),
    );
    let run = |entrypoint: &str,
               inputs: &[(&str, &str)]|
     -> anyhow::Result<BTreeMap<String, Json>> {
        let stem = format!("CheckedEnumCasts.CheckedEnumCasts.{entrypoint}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
        let initial = create_state(&plan, &BTreeMap::new())?;
        let inputs = inputs
            .iter()
            .map(|(name, value)| ((*name).into(), json!(value)))
            .collect();
        let execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        Ok(execution.returns_json())
    };

    let converted = run("convert", &[("fieldOrdinal", "0"), ("uintOrdinal", "2")])?;
    assert_eq!(converted["fromField"]["variant"], "Pending");
    assert_eq!(converted["fromUInt"]["variant"], "Done");
    assert_eq!(converted["first"]["variant"], "Pending");
    assert_eq!(
        run("convert", &[("fieldOrdinal", "2"), ("uintOrdinal", "0")])?["fromField"]["variant"],
        "Done"
    );
    refused(
        run("convert", &[("fieldOrdinal", "3"), ("uintOrdinal", "0")]),
        "aggregate enum tag out of range",
    );
    refused(
        run("convert", &[("fieldOrdinal", "0"), ("uintOrdinal", "3")]),
        "aggregate enum tag out of range",
    );

    let extracted = run("extract", &[("choice.$tag", "2")])?;
    assert_eq!(extracted["fieldValue"], "2");
    assert_eq!(extracted["unsignedValue"], "2");
    assert_eq!(run("narrow", &[("choice.$tag", "1")])?["narrowValue"], "1");
    refused(
        run("narrow", &[("choice.$tag", "2")]),
        "unsigned value outside declared type",
    );

    for ordinal in ["0", "1"] {
        assert_eq!(
            run("stagedNarrow", &[("fieldOrdinal", ordinal)])?,
            BTreeMap::from([("narrowValue".to_string(), json!(ordinal))])
        );
    }
    let narrowing_error = run("stagedNarrow", &[("fieldOrdinal", "2")]).unwrap_err();
    assert!(format!("{narrowing_error:#}").contains("unsigned value outside declared type"));
    let admission_error = run("stagedNarrow", &[("fieldOrdinal", "3")]).unwrap_err();
    assert!(format!("{admission_error:#}").contains("unsigned value outside declared type"));

    let stem = "CheckedEnumCasts.CheckedEnumCasts.stagedNarrow";
    let plan_document: Json =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let constraints = plan_document["circuit"]["constraints"]
        .as_array()
        .expect("the emitted circuit has constraints");
    // Both invalid inputs have the same host error. Pin the separate enum
    // admission constraint so the Uint1 output bound cannot mask its loss.
    assert_eq!(constraints.len(), 1);
    let admission = &constraints[0];
    assert_eq!(admission["value"]["name"], "fieldOrdinal");
    assert_eq!(admission["body"]["tag"], "eq");
    assert_eq!(admission["body"]["left"]["value"]["type"], "UIntRange<3>");
    assert_eq!(
        admission["body"]["left"]["value"]["value"]["yes"]["name"],
        admission["name"]
    );
    let narrowed = &plan_document["circuit"]["outputs"][0];
    assert_eq!(narrowed["expression"]["value"]["name"], "fieldOrdinal");
    assert_eq!(narrowed["expression"]["body"]["type"], "UIntRange<2>");
    assert_eq!(
        narrowed["expression"]["body"]["value"]["value"]["name"],
        narrowed["expression"]["name"]
    );
    assert_eq!(plan_document["returns"][0]["type"], "UIntRange<2>");

    let admission: Expr = serde_json::from_value(admission.clone())?;
    let narrowing: Expr = serde_json::from_value(narrowed["expression"].clone())?;
    let ordinal_env = |ordinal: u64| {
        noctium_runtime::Environment::from_iter([(
            "fieldOrdinal".into(),
            Value::Native(Fr::from(ordinal)),
        )])
    };
    let admitted = ordinal_env(2);
    assert_eq!(evaluate(&admission, &admitted)?, Value::Bool(true));
    assert_eq!(
        evaluate(&narrowing, &admitted).unwrap_err().to_string(),
        "unsigned value outside declared type"
    );
    assert_eq!(
        evaluate(&admission, &ordinal_env(3))
            .unwrap_err()
            .to_string(),
        "unsigned value outside declared type"
    );

    let plan: Plan = serde_json::from_value(plan_document)?;
    let relation_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
    assert_eq!(
        hex::encode(Sha256::digest(&relation_bytes)),
        STAGED_NARROW_RELATION_SHA256
    );
    let relation = load_circuit(relation_bytes.as_slice())?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &BTreeMap::from([("fieldOrdinal".into(), json!("1"))]),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        [Fr::from(1u64)]
    );
    let mut changed_output = execution.preimage.clone();
    changed_output.public_transcript_outputs[0] = Fr::from(0u64);
    refused(
        changed_output.check(relation.as_ir()),
        "Public transcript input mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh CheckedEnumCasts artifacts and the pinned trusted SRS"]
fn checked_enum_casts_generates_and_binds_native_proof() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_CHECKED_ENUM_CASTS_DIR").expect("NOCTIUM_CHECKED_ENUM_CASTS_DIR"),
    );
    let relation_bytes =
        fs::read(directory.join("CheckedEnumCasts.CheckedEnumCasts.convert.zkir"))?;
    assert_eq!(
        hex::encode(Sha256::digest(&relation_bytes)),
        CONVERT_RELATION_SHA256
    );
    let relation = load_circuit(relation_bytes.as_slice())?;
    assert_eq!(relation.k(), PROOF_K);

    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("CheckedEnumCasts.CheckedEnumCasts.convert.impact.json"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &BTreeMap::from([
            ("fieldOrdinal".into(), json!("0")),
            ("uintOrdinal".into(), json!("2")),
        ]),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(
        execution.preimage.public_transcript_outputs,
        [Fr::from(0u64), Fr::from(2u64)]
    );
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    let returns = execution.returns_json();
    assert_eq!(returns["fromField"]["variant"], "Pending");
    assert_eq!(returns["fromUInt"]["variant"], "Done");
    assert_eq!(returns["first"]["variant"], "Pending");

    for input in 0..2 {
        let mut invalid_ordinal = execution.preimage.clone();
        invalid_ordinal.public_transcript_outputs[input] = Fr::from(3u64);
        refused(
            invalid_ordinal.check(relation.as_ir()),
            "Failed direct assertion",
        );
    }

    let parameter_bytes = fs::read(
        env::var_os("NOCTIUM_CHECKED_ENUM_CAST_PROOF_PARAMETERS")
            .expect("NOCTIUM_CHECKED_ENUM_CAST_PROOF_PARAMETERS"),
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, PROOF_K, OFFICIAL_SRS_SHA256)?;
    assert_eq!(parameters.sha256(), OFFICIAL_SRS_SHA256);
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
    let (proof, statement, activity) =
        block_on(relation.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    let (return_commitment, _) = execution
        .preimage
        .communications_commitment
        .expect("public returns are bound by the communication commitment");
    assert_eq!(statement.get(1), Some(&return_commitment));
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;

    let mut changed_return_commitment = statement;
    changed_return_commitment[1] = return_commitment + Fr::from(1u64);
    refused(
        verifier_key.verify(
            &verifier_parameters,
            &proof,
            changed_return_commitment.iter().copied(),
        ),
        "Invalid outer proof",
    );
    Ok(())
}
