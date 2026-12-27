#[path = "common/public_value.rs"]
mod public_value;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use noctium_runtime::{
    Plan, check, create_state, prepare, proof::TrustedParameters, zkir::IrSource,
};
use public_value::with_public_value;
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, env, fs, fs::File, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Zkir},
};

#[test]
#[ignore = "requires fresh PureHelpers artifacts and official K9 parameters"]
fn declared_pure_helper_preserves_its_assertion_and_checked_cast() -> Result<()> {
    let directory =
        PathBuf::from(env::var_os("NOCTIUM_PURE_HELPERS_DIR").expect("NOCTIUM_PURE_HELPERS_DIR"));
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("PureHelpers.calculate.impact.json"),
    )?)?;
    let circuit = IrSource::load(File::open(directory.join("PureHelpers.calculate.zkir"))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;

    let evaluate = |value: &str, expected: &str| {
        prepare(
            &plan,
            &BTreeMap::from([
                ("value".into(), json!(value)),
                ("expected".into(), json!(expected)),
            ]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    for (input, output) in [("7", "8"), ("255", "256")] {
        let execution = evaluate(input, input)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["answer"], json!(output));
        assert_eq!(execution.after.state, state);
    }
    refused(evaluate("7", "8"), "helper assertion failed");
    refused(
        evaluate("256", "256"),
        "unsigned value outside declared type",
    );
    let execution = evaluate("7", "7")?;
    let seven = Fr::from(7u64);
    let too_wide = with_public_value(&execution.preimage, seven, Fr::from(256u64));
    refused(too_wide.check(&circuit), "Bit bound failed");
    let mut unequal = execution.preimage.clone();
    assert_eq!(unequal.public_transcript_outputs, [seven, seven]);
    unequal.public_transcript_outputs[1] = Fr::from(8u64);
    let bound = unequal.public_transcript_inputs.iter_mut().rev();
    for expected in bound.filter(|value| **value == seven).take(2) {
        *expected = Fr::from(8u64);
    }
    refused(unequal.check(&circuit), "Failed direct assertion");
    let parameter_bytes =
        fs::read(env::var_os("NOCTIUM_PURE_HELPERS_SRS").expect("NOCTIUM_PURE_HELPERS_SRS"))?;
    const SRS_SHA256: &str = "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";
    assert_eq!(circuit.k(), 9);
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, 9, SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (proof, mut statement, activity) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    let (commitment, _) = execution.preimage.communications_commitment.unwrap();
    assert_eq!(statement.get(1), Some(&commitment));
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    statement[1] = commitment + Fr::from(1u64);
    refused(
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied()),
        "Invalid outer proof",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh ReadableLinkedHelpers artifacts"]
fn linked_readable_helpers_preserve_native_argument_order() -> Result<()> {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_READABLE_LINKED_HELPERS_DIR")
            .expect("NOCTIUM_READABLE_LINKED_HELPERS_DIR"),
    );
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("LinkedHelperContract.calculate.impact.json"),
    )?)?;
    let circuit = IrSource::load(File::open(
        directory.join("LinkedHelperContract.calculate.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    for (x, y, result) in [("7", "2", "207"), ("2", "7", "702")] {
        let execution = prepare(
            &plan,
            &BTreeMap::from([("x".into(), json!(x)), ("y".into(), json!(y))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["result"], json!(result));
        assert_eq!(execution.after.state, state);
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh HelperShadow artifacts and compact.json"]
fn helper_shadow_outer_preserves_selected_field_seven_return() -> Result<()> {
    let directory =
        PathBuf::from(env::var_os("NOCTIUM_HELPER_SHADOW_DIR").expect("NOCTIUM_HELPER_SHADOW_DIR"));
    let oracle: serde_json::Value =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert_eq!(oracle["accepted"]["outer"], "7");
    assert_eq!(oracle["accepted"]["distinct"], "7");
    assert_eq!(oracle["rejection"]["exitCode"], 255);
    assert_eq!(oracle["rejection"]["outputDirectoryAbsent"], true);
    assert!(
        oracle["rejection"]["diagnostic"]
            .as_str()
            .is_some_and(|message| message
                .contains("invalid context for reference to variable name measure"))
    );

    for entry in ["outer", "distinct"] {
        let stem = format!("HelperShadow.{entry}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let circuit = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
        let state = create_state(&plan, &BTreeMap::new())?;
        let execution = prepare(
            &plan,
            &BTreeMap::new(),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["answer"], json!("7"));
        assert_eq!(execution.after.state, state);
    }
    Ok(())
}
