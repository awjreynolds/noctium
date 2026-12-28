#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::load_circuit;
use noctium_runtime::{Expr, Plan, check, create_state, prepare};
use refusal::{refused, refused_in};
use serde_json::json;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
fn typed_boolean_gates_bind_truth_tables_and_eager_assertions() {
    let plan: Plan = serde_json::from_str(include_str!(
        "fixtures/boolean-gates/321/BooleanGates.truthTable.impact.json"
    ))
    .unwrap();
    let circuit = load_circuit(
        include_bytes!("fixtures/boolean-gates/321/BooleanGates.truthTable.zkir").as_slice(),
    )
    .unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    for left in [false, true] {
        for right in [false, true] {
            let inputs =
                BTreeMap::from([("left".into(), json!(left)), ("right".into(), json!(right))]);
            let execution = prepare(
                &plan,
                &inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            )
            .unwrap();
            check(&execution, &circuit).unwrap();
            assert_eq!(
                execution.returns_json(),
                BTreeMap::from([
                    ("andResult".into(), json!(left && right)),
                    ("orResult".into(), json!(left || right)),
                    ("notLeftResult".into(), json!(!left)),
                    ("xorResult".into(), json!(left ^ right)),
                    ("xorThreeResult".into(), json!(left ^ right ^ true)),
                ])
            );
            let mut forged = plan.clone();
            forged.returns[0].expression = Expr::Bool {
                value: !(left && right),
            };
            let forged = prepare(
                &forged,
                &inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            )
            .unwrap();
            refused(
                forged.preimage.check(circuit.as_ir()),
                "Communications commitment mismatch",
            );
        }
    }
    for (plan_json, circuit_json, name, expected) in [
        (
            include_str!("fixtures/boolean-gates/321/BooleanGates.andEager.impact.json"),
            include_bytes!("fixtures/boolean-gates/321/BooleanGates.andEager.zkir").as_slice(),
            "andGuardResult",
            false,
        ),
        (
            include_str!("fixtures/boolean-gates/321/BooleanGates.orEager.impact.json"),
            include_bytes!("fixtures/boolean-gates/321/BooleanGates.orEager.zkir").as_slice(),
            "orGuardResult",
            true,
        ),
    ] {
        let plan: Plan = serde_json::from_str(plan_json).unwrap();
        let circuit = load_circuit(circuit_json).unwrap();
        let initial = create_state(&plan, &BTreeMap::new()).unwrap();
        let mut execution = prepare(
            &plan,
            &BTreeMap::from([("enabled".into(), json!(true))]),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
        .unwrap();
        check(&execution, &circuit).unwrap();
        assert_eq!(execution.returns_json()[name], json!(expected));
        execution.preimage.private_transcript[0] = Fr::from(0u64);
        refused(
            execution.preimage.check(circuit.as_ir()),
            "Failed direct assertion",
        );
        refused(
            prepare(
                &plan,
                &BTreeMap::from([("enabled".into(), json!(false))]),
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            ),
            "helper assertion failed",
        );
    }
}

fn lazy_boolean_inputs(
    and_enabled: bool,
    or_enabled: bool,
    nested_outer: bool,
    nested_inner: bool,
    amount: u8,
) -> BTreeMap<String, serde_json::Value> {
    BTreeMap::from([
        ("andEnabled".into(), json!(and_enabled)),
        ("orEnabled".into(), json!(or_enabled)),
        ("nestedOuter".into(), json!(nested_outer)),
        ("nestedInner".into(), json!(nested_inner)),
        ("amount".into(), json!(amount.to_string())),
    ])
}

#[test]
#[ignore = "requires fresh LazyBoolean outputs in NOCTIUM_LAZY_BOOLEAN_DIR"]
fn lazy_boolean_gates_skip_inactive_uint1_narrowing() -> anyhow::Result<()> {
    let directory =
        PathBuf::from(env::var_os("NOCTIUM_LAZY_BOOLEAN_DIR").expect("NOCTIUM_LAZY_BOOLEAN_DIR"));
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join("LazyBoolean.lazy.impact.json")).unwrap())
            .unwrap();
    let circuit_bytes = fs::read(directory.join("LazyBoolean.lazy.zkir")).unwrap();
    let circuit = load_circuit(circuit_bytes.as_slice()).unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    let inactive_narrowing = prepare(
        &plan,
        &lazy_boolean_inputs(false, true, false, false, 2),
        &initial,
        parameters,
        address,
    )
    .expect("false AND and true OR skip UInt1 narrowing");
    check(&inactive_narrowing, &circuit).unwrap();
    assert_eq!(
        inactive_narrowing.returns_json(),
        BTreeMap::from([
            ("andResult".into(), json!(false)),
            ("orResult".into(), json!(true)),
            ("nestedResult".into(), json!(false)),
        ])
    );
    assert_eq!(
        inactive_narrowing.preimage.private_transcript,
        vec![
            Fr::from(0u64),
            Fr::from(1u64),
            Fr::from(0u64),
            Fr::from(0u64),
            Fr::from(2u64),
        ]
    );
    let nested_short_circuit = prepare(
        &plan,
        &lazy_boolean_inputs(false, true, true, true, 2),
        &initial,
        parameters,
        address,
    )
    .expect("nested true OR skips UInt1 narrowing");
    check(&nested_short_circuit, &circuit).unwrap();
    assert_eq!(
        nested_short_circuit.returns_json()["nestedResult"],
        json!(true)
    );

    let valid_narrowing = prepare(
        &plan,
        &lazy_boolean_inputs(true, false, true, false, 1),
        &initial,
        parameters,
        address,
    )?;
    check(&valid_narrowing, &circuit)?;
    assert_eq!(
        valid_narrowing.returns_json(),
        BTreeMap::from([
            ("andResult".into(), json!(true)),
            ("orResult".into(), json!(true)),
            ("nestedResult".into(), json!(true)),
        ])
    );

    let mut active_and = inactive_narrowing;
    active_and.preimage.private_transcript[0] = Fr::from(1u64);
    assert_eq!(
        active_and.returns_json()["andResult"],
        json!(false),
        "the forged active input keeps the accepted public result"
    );
    refused_in(
        "native relation rejects active UInt1 narrowing even when the public result stays unchanged",
        active_and.preimage.check(circuit.as_ir()),
        "Bit bound failed",
    );

    for (and_enabled, or_enabled, nested_outer, nested_inner) in [
        (true, true, false, false),
        (false, false, false, false),
        (false, true, true, false),
    ] {
        assert!(
            prepare(
                &plan,
                &lazy_boolean_inputs(and_enabled, or_enabled, nested_outer, nested_inner, 2),
                &initial,
                parameters,
                address,
            )
            .is_err(),
            "active UInt1 narrowing must reject amount 2"
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh LazyConditional outputs in NOCTIUM_LAZY_CONDITIONAL_DIR"]
fn lazy_conditionals_check_both_skipped_cast_branches() {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_LAZY_CONDITIONAL_DIR").expect("NOCTIUM_LAZY_CONDITIONAL_DIR"),
    );
    let plan: Plan = serde_json::from_slice(
        &fs::read(directory.join("LazyConditional.branches.impact.json")).unwrap(),
    )
    .unwrap();
    let circuit_bytes = fs::read(directory.join("LazyConditional.branches.zkir")).unwrap();
    let circuit = load_circuit(circuit_bytes.as_slice()).unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let inputs = |then_condition: bool, else_condition: bool, amount: &str| {
        BTreeMap::from([
            ("thenCondition".into(), json!(then_condition)),
            ("elseCondition".into(), json!(else_condition)),
            ("amount".into(), json!(amount)),
        ])
    };
    let accepted_inputs = inputs(false, true, "3");

    let accepted = prepare(&plan, &accepted_inputs, &initial, parameters, address)
        .expect("false then and true else skip both invalid UInt1 casts");
    check(&accepted, &circuit).unwrap();
    assert_eq!(
        accepted.returns_json(),
        BTreeMap::from([
            ("thenResult".into(), json!(true)),
            ("elseResult".into(), json!(true)),
            ("boundedResult".into(), json!("3")),
        ])
    );
    assert_eq!(
        accepted.preimage.private_transcript,
        vec![Fr::from(0u64), Fr::from(1u64), Fr::from(3u64)]
    );

    let active_valid = prepare(
        &plan,
        &inputs(true, true, "1"),
        &initial,
        parameters,
        address,
    )
    .expect("active UInt1 narrowing accepts one");
    check(&active_valid, &circuit).unwrap();
    assert_eq!(active_valid.returns_json()["boundedResult"], json!("1"));

    for (private_index, active_then, active_else, active_value, result_name) in [
        (0, true, true, 1u64, "thenResult"),
        (1, false, false, 0u64, "elseResult"),
    ] {
        let active_inputs = inputs(active_then, active_else, "3");
        assert!(
            prepare(&plan, &active_inputs, &initial, parameters, address).is_err(),
            "host preparation rejects active {result_name} narrowing"
        );
        let mut forged = prepare(&plan, &accepted_inputs, &initial, parameters, address).unwrap();
        forged.preimage.private_transcript[private_index] = Fr::from(active_value);
        assert_eq!(
            forged.returns_json()[result_name],
            json!(true),
            "active invalid narrowing keeps the accepted result"
        );
        assert!(
            check(&forged, &circuit).is_err(),
            "native relation rejects active UInt1 narrowing for {result_name}"
        );
    }
}

#[test]
#[ignore = "requires fresh LazyConditional artifacts and official K9 parameters"]
fn lazy_conditional_bounded_join_generates_and_binds_native_proof() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::proof::TrustedParameters;
    use rand::rngs::OsRng;
    use transient_crypto::proofs::{ParamsVerifier, Zkir};

    let directory = PathBuf::from(
        env::var_os("NOCTIUM_LAZY_CONDITIONAL_DIR").expect("NOCTIUM_LAZY_CONDITIONAL_DIR"),
    );
    let parameter_directory = PathBuf::from(
        env::var_os("NOCTIUM_LAZY_CONDITIONAL_PROOF_PARAMETERS_DIR")
            .expect("NOCTIUM_LAZY_CONDITIONAL_PROOF_PARAMETERS_DIR"),
    );
    let plan: Plan = serde_json::from_slice(&fs::read(
        directory.join("LazyConditional.branches.impact.json"),
    )?)?;
    let relation = load_circuit(fs::File::open(
        directory.join("LazyConditional.branches.zkir"),
    )?)?;
    assert_eq!(relation.k(), 9);
    let execution = prepare(
        &plan,
        &BTreeMap::from([
            ("thenCondition".into(), json!(false)),
            ("elseCondition".into(), json!(true)),
            ("amount".into(), json!("3")),
        ]),
        &create_state(&plan, &BTreeMap::new())?,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(execution.returns_json()["boundedResult"], json!("3"));
    check(&execution, &relation)?;

    let parameter_bytes = fs::read(parameter_directory.join("bls_midnight_2p9"))?;
    let parameters = TrustedParameters::from_bytes(
        &parameter_bytes,
        9,
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
    let (proof, mut statement, activity) =
        block_on(relation.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    let (commitment, _) = execution.preimage.communications_commitment.unwrap();
    assert_eq!(statement.get(1), Some(&commitment));
    statement[1] = commitment + Fr::from(1u64);
    refused_in(
        "proof must bind the original communications commitment",
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied()),
        "Invalid outer proof",
    );
    Ok(())
}
