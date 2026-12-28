#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{CheckedCircuit, Plan, check, create_state, load_circuit, prepare};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires fresh BooleanParity artifacts in NOCTIUM_BOOLEAN_PARITY_DIR"]
fn pinned_boolean_values_operators_and_casts_match_native() -> Result<()> {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_BOOLEAN_PARITY_DIR").expect("NOCTIUM_BOOLEAN_PARITY_DIR"),
    );
    let artifact = |entry: &str| -> Result<(Plan, CheckedCircuit)> {
        let base = format!("BooleanParity.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{base}.impact.json")))?)?,
            load_circuit(File::open(directory.join(format!("{base}.zkir")))?)?,
        ))
    };

    let (table_plan, table) = artifact("truthTable")?;
    let table_state = create_state(&table_plan, &BTreeMap::new())?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    for left in [false, true] {
        for right in [false, true] {
            let execution = prepare(
                &table_plan,
                &BTreeMap::from([("left".into(), json!(left)), ("right".into(), json!(right))]),
                &table_state,
                parameters,
                address,
            )?;
            check(&execution, &table)?;
            assert_eq!(
                execution.returns_json(),
                BTreeMap::from([
                    ("alwaysFalse".into(), json!(false)),
                    ("alwaysTrue".into(), json!(true)),
                    ("notResult".into(), json!(!left)),
                    ("andResult".into(), json!(left && right)),
                    ("orResult".into(), json!(left || right)),
                    ("equalResult".into(), json!(left == right)),
                    ("differentResult".into(), json!(left != right)),
                ])
            );
            let mut forged = execution;
            forged.preimage.public_transcript_outputs[0] = Fr::from(2u64);
            refused_in(
                "Boolean field must be zero or one",
                forged.preimage.check(table.as_ir()),
                "Expected boolean",
            );
        }
    }
    exact::refused(
        prepare(
            &table_plan,
            &BTreeMap::from([("left".into(), json!(1)), ("right".into(), json!(false))]),
            &table_state,
            parameters,
            address,
        ),
        "invalid input 'left': Bool input requires boolean",
    );

    let (convert_plan, convert) = artifact("convert")?;
    let convert_state = create_state(&convert_plan, &BTreeMap::new())?;
    let max_field = "52435875175126190479447740508185965837690552500527637822603658699938581184512";
    for flag in [false, true] {
        for field in ["0", max_field] {
            let amount = if flag { "255" } else { "0" };
            let bit = if flag { "1" } else { "0" };
            let execution = prepare(
                &convert_plan,
                &BTreeMap::from([
                    ("flag".into(), json!(flag)),
                    ("field".into(), json!(field)),
                    ("amount".into(), json!(amount)),
                ]),
                &convert_state,
                parameters,
                address,
            )?;
            check(&execution, &convert)?;
            assert_eq!(
                execution.returns_json(),
                BTreeMap::from([
                    ("asField".into(), json!(bit)),
                    ("asBit".into(), json!(bit)),
                    ("fromField".into(), json!(field != "0")),
                    ("fromAmount".into(), json!(amount != "0")),
                    ("defaultBool".into(), json!(false)),
                ])
            );
        }
    }

    let (narrow_plan, narrow) = artifact("narrow")?;
    let narrow_state = create_state(&narrow_plan, &BTreeMap::new())?;
    let narrow_flag = |flag: Json| {
        prepare(
            &narrow_plan,
            &BTreeMap::from([("flag".into(), flag)]),
            &narrow_state,
            parameters,
            address,
        )
    };
    let zero = narrow_flag(json!(false))?;
    check(&zero, &narrow)?;
    assert_eq!(zero.returns_json()["zero"], "0");
    exact::refused(
        narrow_flag(json!(true)),
        "unsigned value outside declared type",
    );
    let mut forged = zero;
    forged.preimage.public_transcript_outputs[0] = Fr::from(1u64);
    refused(
        forged.preimage.check(narrow.as_ir()),
        "Equality constraint failed",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh Boolean artifacts and official K9 parameters"]
fn boolean_relations_generate_and_bind_native_proofs() -> Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::proof::TrustedParameters;
    use rand::rngs::OsRng;
    use std::fs;
    use transient_crypto::proofs::{ParamsVerifier, Zkir};

    let artifacts = PathBuf::from(
        env::var_os("NOCTIUM_BOOLEAN_PARITY_DIR").expect("NOCTIUM_BOOLEAN_PARITY_DIR"),
    );
    let srs = PathBuf::from(
        env::var_os("NOCTIUM_BOOLEAN_PROOF_PARAMETERS_DIR")
            .expect("NOCTIUM_BOOLEAN_PROOF_PARAMETERS_DIR"),
    );
    for (entry, inputs) in [
        (
            "BooleanParity.truthTable",
            json!({"left": true, "right": false}),
        ),
        (
            "BooleanParity.convert",
            json!({"flag": true, "field": "0", "amount": "255"}),
        ),
        ("BooleanParity.narrow", json!({"flag": false})),
        (
            "LazyBoolean.lazy",
            json!({"andEnabled": false, "orEnabled": true,
            "nestedOuter": true, "nestedInner": true, "amount": "2"}),
        ),
    ] {
        let relation = load_circuit(File::open(artifacts.join(format!("{entry}.zkir")))?)?;
        assert_eq!(relation.k(), 9, "{entry}");
        let plan: Plan =
            serde_json::from_reader(File::open(artifacts.join(format!("{entry}.impact.json")))?)?;
        let execution = prepare(
            &plan,
            &serde_json::from_value(inputs)?,
            &create_state(&plan, &BTreeMap::new())?,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        let bytes = fs::read(srs.join("bls_midnight_2p9"))?;
        let parameters = TrustedParameters::from_bytes(
            &bytes,
            9,
            "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
        )?;
        let verifier_parameters = ParamsVerifier::read(bytes.as_slice())?;
        let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
        let (proof, mut statement, activity) =
            block_on(relation.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
        assert_eq!(activity, execution.activity_schedule);
        let (commitment, _) = execution.preimage.communications_commitment.unwrap();
        assert_eq!(statement.get(1), Some(&commitment), "{entry}");
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
        statement[1] = commitment + Fr::from(1u64);
        refused_in(
            format_args!("{entry} proof must bind the original commitment"),
            verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied()),
            "Invalid outer proof",
        );
    }
    Ok(())
}
