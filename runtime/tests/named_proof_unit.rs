#[path = "common/constraints.rs"]
mod constraints;
#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use constraints::Relation;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session},
    create_state, host, load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};
use transient_crypto::curve::Fr;

fn portable_fixture(
    directory: &Path,
    stem: &str,
    inputs: BTreeMap<String, Json>,
) -> anyhow::Result<Session> {
    let path = directory.join(format!("{stem}.witness.control.json"));
    let plan: Json = serde_json::from_slice(&fs::read(path)?)?;
    let binding = plan["binding"].as_str().expect("embedded witness binding");
    let digest = hex::encode(Sha256::digest(binding.as_bytes()));
    let (_, entrypoint) = stem.rsplit_once('.').expect("qualified entrypoint");
    let context = host::Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "fixture-r0".into(),
        attempt_id: "d".repeat(64),
        capabilities: vec![
            host::Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "cache/".into(),
                operations: vec![host::CAS.into()],
            },
            host::Capability {
                id: "private".into(),
                namespace: "noctium".into(),
                key_prefix: "cache/".into(),
                operations: vec![host::STAGE.into()],
            },
        ],
        operations: vec![],
        providers: vec![],
        commit_capability: "commit".into(),
        limits: host::Limits::default(),
    };
    Session::from_json_with_invocation_target(
        plan,
        inputs,
        context,
        Some(&digest),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: entrypoint.into(),
        }),
    )
}

fn run_portable_fixture(
    directory: &Path,
    stem: &str,
    inputs: BTreeMap<String, Json>,
) -> anyhow::Result<Json> {
    portable_fixture(directory, stem, inputs)?.advance()
}

#[test]
#[ignore = "requires fresh NamedProofUnit artifacts in NOCTIUM_NAMED_PROOF_UNIT_DIR"]
fn named_proof_unit_enforces_the_predicate_without_effects_or_returns() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NAMED_PROOF_UNIT_DIR").expect("NOCTIUM_NAMED_PROOF_UNIT_DIR"),
    );
    let stem = "NamedProofUnit.checkGate";
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let prepare_for = |allowed| {
        prepare(
            &plan,
            &BTreeMap::<String, Json>::from([("allowed".into(), json!(allowed))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };

    let accepted = prepare_for(true)?;
    assert_eq!(check(&accepted, &circuit)?, accepted.activity_schedule);
    assert!(accepted.returns_json().is_empty());
    assert_eq!(accepted.after.state, state);

    let rejected = prepare_for(false)?;
    refused(
        rejected.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh NamedProofUnit artifacts in NOCTIUM_NAMED_PROOF_UNIT_DIR"]
fn nested_unit_assertion_blocks_the_continuation_on_false() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NAMED_PROOF_UNIT_DIR").expect("NOCTIUM_NAMED_PROOF_UNIT_DIR"),
    );
    let stem = "NamedProofUnit.checkNestedGate";
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let run_host = |enabled, allowed, second_allowed| {
        let inputs = BTreeMap::from([
            ("enabled".into(), json!(enabled)),
            ("allowed".into(), json!(allowed)),
            ("secondAllowed".into(), json!(second_allowed)),
        ]);
        run_portable_fixture(&directory, stem, inputs)
    };
    let completed = run_host(false, false, false)?;
    assert_eq!(completed["result"], json!("9"));
    let first_failure = run_host(true, false, true)?;
    assert_eq!(first_failure["status"], "failed");
    assert_eq!(first_failure["error"]["message"], "first gate denied");
    let second_failure = run_host(true, true, false)?;
    assert_eq!(second_failure["status"], "failed");
    assert_eq!(second_failure["error"]["message"], "second gate denied");
    let gate_failure = run_portable_fixture(
        &directory,
        "NamedProofUnit.checkGate",
        BTreeMap::from([("allowed".into(), json!(false))]),
    )?;
    assert_eq!(gate_failure["status"], "failed");
    assert_eq!(gate_failure["error"]["message"], "allowed must hold");

    let state = create_state(&plan, &BTreeMap::new())?;
    let prepare_for = |enabled, allowed, second_allowed| {
        prepare(
            &plan,
            &BTreeMap::<String, Json>::from([
                ("enabled".into(), json!(enabled)),
                ("allowed".into(), json!(allowed)),
                ("secondAllowed".into(), json!(second_allowed)),
            ]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };

    for (enabled, allowed, second_allowed, expected) in
        [(false, false, false, "9"), (true, true, true, "7")]
    {
        let accepted = prepare_for(enabled, allowed, second_allowed)?;
        check(&accepted, &circuit)?;
        assert_eq!(
            accepted.returns_json(),
            BTreeMap::from([("result".into(), json!(expected))])
        );
    }

    refused(prepare_for(true, false, true), "helper assertion failed");
    refused(prepare_for(true, true, false), "helper assertion failed");

    let accepted = prepare_for(true, true, true)?;
    let relation = Relation::new(&fs::read(directory.join(format!("{stem}.zkir")))?);
    for name in ["%input_allowed", "%input_secondAllowed"] {
        let altered = relation.with_public(&accepted, name, Fr::from(0u64));
        refused(altered.check(circuit.as_ir()), "Failed direct assertion");
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh NamedProofUnit artifacts in NOCTIUM_NAMED_PROOF_UNIT_DIR"]
fn conditional_unit_assertions_check_only_the_selected_branch() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NAMED_PROOF_UNIT_DIR").expect("NOCTIUM_NAMED_PROOF_UNIT_DIR"),
    );
    let stem = "NamedProofUnit.checkConditionalUnit";
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let inputs = |choice, first, second| {
        BTreeMap::from([
            ("choice".into(), json!(choice)),
            ("first".into(), json!(first)),
            ("second".into(), json!(second)),
        ])
    };
    let prepare_for = |choice, first, second| {
        prepare(
            &plan,
            &inputs(choice, first, second),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };

    for (choice, first, second) in [(true, true, false), (false, false, true)] {
        let accepted = prepare_for(choice, first, second)?;
        check(&accepted, &circuit)?;
        assert_eq!(
            accepted.returns_json(),
            BTreeMap::from([("result".into(), json!("7"))])
        );
    }
    for (choice, first, second, message) in [
        (true, false, true, "positive arm denied"),
        (false, true, false, "negative arm denied"),
    ] {
        refused(
            prepare_for(choice, first, second),
            "helper assertion failed",
        );
        let failed = run_portable_fixture(&directory, stem, inputs(choice, first, second))?;
        assert_eq!(failed["status"], "failed");
        assert_eq!(failed["error"]["message"], message);
    }

    let relation = Relation::new(&fs::read(directory.join(format!("{stem}.zkir")))?);
    for (choice, name) in [(true, "%input_first"), (false, "%input_second")] {
        let accepted = prepare_for(choice, choice, !choice)?;
        let altered = relation.with_public(&accepted, name, Fr::from(0u64));
        refused(altered.check(circuit.as_ir()), "Failed direct assertion");
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh NamedProofUnit artifacts in NOCTIUM_NAMED_PROOF_UNIT_DIR"]
fn unit_helper_argument_assertion_rejects_false_and_binds_the_input() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NAMED_PROOF_UNIT_DIR").expect("NOCTIUM_NAMED_PROOF_UNIT_DIR"),
    );
    let stem = "NamedProofUnit.checkUnitHelperArgument";
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let prepare_for = |allowed| {
        prepare(
            &plan,
            &BTreeMap::<String, Json>::from([("allowed".into(), json!(allowed))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };

    let accepted = prepare_for(true)?;
    check(&accepted, &circuit)?;
    assert_eq!(
        accepted.returns_json(),
        BTreeMap::from([("result".into(), json!("11"))])
    );
    assert!(accepted.preimage.inputs.is_empty());
    assert!(accepted.preimage.private_transcript.is_empty());
    refused(prepare_for(false), "helper assertion failed");
    let failed = run_portable_fixture(
        &directory,
        stem,
        BTreeMap::from([("allowed".into(), json!(false))]),
    )?;
    assert_eq!(failed["status"], "failed");
    assert_eq!(failed["error"]["message"], "helper argument denied");

    let relation = Relation::new(&fs::read(directory.join(format!("{stem}.zkir")))?);
    let altered = relation.with_public(&accepted, "%input_allowed", Fr::from(0u64));
    refused(altered.check(circuit.as_ir()), "Failed direct assertion");
    Ok(())
}

#[test]
#[ignore = "requires fresh NamedProofUnit artifacts in NOCTIUM_NAMED_PROOF_UNIT_DIR"]
fn nested_unit_tuple_assertions_preserve_left_to_right_order() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NAMED_PROOF_UNIT_DIR").expect("NOCTIUM_NAMED_PROOF_UNIT_DIR"),
    );
    let stem = "NamedProofUnit.checkNestedUnitTuple";
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit_path = directory.join(format!("{stem}.zkir"));
    let circuit = load_circuit(fs::File::open(&circuit_path)?)?;
    let inputs = |first, second| {
        BTreeMap::from([
            ("first".into(), json!(first)),
            ("second".into(), json!(second)),
        ])
    };

    let mut invocation = portable_fixture(&directory, stem, inputs(true, true))?;
    let completed = invocation.advance()?;
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], json!("7"));
    for (first, second, message) in [
        (false, true, "outer tuple denied"),
        (true, false, "inner tuple denied"),
        (false, false, "outer tuple denied"),
    ] {
        let failed = run_portable_fixture(&directory, stem, inputs(first, second))?;
        assert_eq!(failed["status"], "failed");
        assert_eq!(failed["error"]["message"], message);
    }

    let relation: Json = serde_json::from_slice(&fs::read(&circuit_path)?)?;
    let completion = invocation.private_completion(&relation)?;
    let native_inputs = serde_json::from_value(completion["inputs"].clone())?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let accepted = prepare(
        &plan,
        &native_inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(check(&accepted, &circuit)?, accepted.activity_schedule);
    assert_eq!(
        accepted.returns_json(),
        BTreeMap::from([("result".into(), json!("7"))])
    );

    let relation = Relation::new(&fs::read(&circuit_path)?);
    for name in ["%input_first", "%input_second"] {
        let altered = relation.with_public(&accepted, name, Fr::from(0u64));
        refused(altered.check(circuit.as_ir()), "Failed direct assertion");
    }
    Ok(())
}
