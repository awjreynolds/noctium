#[path = "common/refusal.rs"]
mod refusal;
use anyhow::{Context, Result};
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Plan, Value, canonical_field, check, create_state, field_value, load_circuit, max_uint,
    prepare, profile, proof::TrustedParameters,
};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Zkir},
};

const ENTRY: &str = "MaximumUintMultiplyBit.multiply";
const K: u8 = 9;
const OFFICIAL_SRS_SHA256: &str =
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

#[test]
#[ignore = "requires fresh MaximumUintMultiplyBit artifacts and official proving parameters"]
fn maximum_uint_by_bit_returns_exact_value_and_binds_both_proofs() -> Result<()> {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_MAXIMUM_UINT_MULTIPLY_BIT_DIR")
            .context("NOCTIUM_MAXIMUM_UINT_MULTIPLY_BIT_DIR")?,
    );
    let plan_bytes = fs::read(directory.join(format!("{ENTRY}.impact.json")))?;
    let relation_bytes = fs::read(directory.join(format!("{ENTRY}.zkir")))?;
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let relation = load_circuit(relation_bytes.as_slice())?;
    let model = relation.model();
    let maximum = max_uint();
    let maximum_text = maximum.to_str_radix(10);
    let uint248 = format!("UIntRange<{}>", &maximum + 1u8);
    assert!(profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref(),
    ));
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| (
                input.name.as_str(),
                input.ty.as_str(),
                input.visibility.as_str()
            ))
            .collect::<Vec<_>>(),
        [
            ("value", uint248.as_str(), "private"),
            ("bit", "UIntRange<2>", "private")
        ],
    );
    let [result] = plan.returns.as_slice() else {
        panic!("expected one public return");
    };
    assert_eq!(
        (
            result.name.as_str(),
            result.ty.as_str(),
            result.visibility.as_str()
        ),
        ("result", uint248.as_str(), "public")
    );
    assert!(plan.call_inputs.is_empty());
    let state = create_state(&plan, &BTreeMap::new())?;
    let prepare_with_bit = |bit: &str| {
        prepare(
            &plan,
            &BTreeMap::from([
                ("value".into(), json!(maximum_text)),
                ("bit".into(), json!(bit)),
            ]),
            &state,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    match prepare_with_bit("2") {
        Ok(_) => panic!("UInt1 accepted the value 2"),
        Err(error) => {
            assert!(format!("{error:#}").contains("unsigned value outside declared type"))
        }
    }

    assert_eq!(relation.k(), K);
    let parameter_bytes = fs::read(
        env::var_os("NOCTIUM_MAXIMUM_UINT_MULTIPLY_BIT_SRS")
            .context("NOCTIUM_MAXIMUM_UINT_MULTIPLY_BIT_SRS")?,
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, K, OFFICIAL_SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
    let empty_call_input = AlignedValue::concat(&[]);

    for (bit, expected, changed) in [
        ("1", maximum_text.as_str(), "0"),
        ("0", "0", maximum_text.as_str()),
    ] {
        let execution = prepare_with_bit(bit)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), json!(expected))])
        );
        assert_eq!(
            execution.returns(),
            &[(
                "result".into(),
                Value::UInt {
                    number: expected.parse()?,
                    maximum: maximum.clone(),
                }
            )]
        );

        let mut invalid_bit = execution.preimage.clone();
        assert_eq!(
            invalid_bit.private_transcript,
            [canonical_field(&maximum_text)?, canonical_field(bit)?]
        );
        invalid_bit.private_transcript[1] = Fr::from(2u64);
        refused(invalid_bit.check(relation.as_ir()), "Bit bound failed");

        let (proof, statement, activity) =
            block_on(relation.prove(OsRng, &parameters, prover_key.clone(), &execution.preimage))?;
        assert_eq!(activity, execution.activity_schedule);
        let (commitment, opening) = execution
            .preimage
            .communications_commitment
            .context("result communication commitment")?;
        let expected_commitment = onchain_runtime::communication_commitment(
            empty_call_input.clone(),
            field_value(canonical_field(expected)?),
            opening,
        );
        assert_eq!(commitment, expected_commitment);
        assert_eq!(statement.get(1), Some(&commitment));
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;

        let changed_commitment = onchain_runtime::communication_commitment(
            empty_call_input.clone(),
            field_value(canonical_field(changed)?),
            opening,
        );
        assert_ne!(changed_commitment, commitment);
        let mut changed_statement = statement;
        changed_statement[1] = changed_commitment;
        refused(
            verifier_key.verify(&verifier_parameters, &proof, changed_statement.into_iter()),
            "Invalid outer proof",
        );
    }

    println!(
        "profile={}, plan_sha256={}, relation_sha256={}, srs_sha256={}, k={}, rows={}, verified_proofs=2",
        profile::NAME,
        hex::encode(Sha256::digest(&plan_bytes)),
        hex::encode(Sha256::digest(&relation_bytes)),
        parameters.sha256(),
        K,
        model.rows(),
    );
    Ok(())
}
