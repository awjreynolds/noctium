//! Two independently prepared operations in one checked native intent.
use base_crypto::{fab::AlignedValue, hash::HashOutput};
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, field_decimal, load_circuit, prepare,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf, StateValue},
};
use rand::rngs::OsRng;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{commitment::Pedersen, curve::Fr, hash::transient_hash};

#[path = "support/eligibility_escrow_fields.rs"]
mod escrow_fields;

fn bytes(value: &[u8; 32]) -> serde_json::Value {
    json!({"kind":"bytes", "values": value.as_slice()})
}

fn assert_public_u64(plan: &Plan, state: &ChargedState<Db>, name: &str, value: u64) {
    let slot = plan
        .state
        .iter()
        .position(|cell| cell.name == name)
        .expect("named public cell");
    let StateValue::Array(cells) = state.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Cell(actual) = cells.get(slot).expect("declared public cell") else {
        panic!("expected {name} cell")
    };
    assert_eq!(**actual, AlignedValue::from(value), "{name}");
}

fn claim_must_fail(result: anyhow::Result<noctium_runtime::assembly::NativeIntent>) {
    let error = match result {
        Err(error) => error,
        Ok(_) => panic!("unmatched claim assembled"),
    };
    assert!(
        matches!(
            error.to_string().as_str(),
            "official native call forest partition failed"
                | "contract claim has no matching later call in this intent"
                | "native entrypoint differs from the checked relation"
        ),
        "{error:#}"
    );
}

#[test]
#[ignore = "requires fresh EligibilityRegistry and EscrowVault entrypoint artifacts"]
fn eligibility_registry_authorizes_one_bound_escrow_credit() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_ELIGIBILITY_PAIR_DIR")?);
    let load = |name: &str| -> anyhow::Result<(Plan, CheckedCircuit)> {
        let plan_bytes = fs::read(directory.join(format!("{name}.impact.json")))?;
        let circuit_bytes = fs::read(directory.join(format!("{name}.zkir")))?;
        let (plan_sha, circuit_sha) = match name {
            "EligibilityRegistry.authorize" => (
                "29166ffcbd19ee24561d7366f30aeaf86a243df375bbc4a5f1e617ffbfa68fc9",
                "4dcb39dd3d15a4fe95a4a0911b1c931f909dd6bf32d18f87e38a921b5a9254d5",
            ),
            "EscrowVault.release" => (
                "daabe77389e8c7dd176623d5ed89623ac39d07d6614375b45cf14a44ba84e62b",
                "aa2bbc8e8f7099e6f576b1fa38b2ae046257212fec542103fd663632a97c97b9",
            ),
            _ => anyhow::bail!("unexpected entrypoint"),
        };
        anyhow::ensure!(hex::encode(Sha256::digest(&plan_bytes)) == plan_sha);
        anyhow::ensure!(hex::encode(Sha256::digest(&circuit_bytes)) == circuit_sha);
        let plan = serde_json::from_slice(&plan_bytes)?;
        let circuit = load_circuit(circuit_bytes.as_slice())?;
        Ok((plan, circuit))
    };
    let (registry_plan, registry_circuit) = load("EligibilityRegistry.authorize")?;
    let (vault_plan, vault_circuit) = load("EscrowVault.release")?;
    assert_eq!(registry_plan.entrypoint, "authorize");
    assert_eq!(vault_plan.entrypoint, "release");
    // Distinct bytes expose byte-order and limb-order errors in the claim.
    let registry = ContractAddress(HashOutput(std::array::from_fn(|i| i as u8)));
    let vault = ContractAddress(HashOutput([0xbbu8; 32]));
    let beneficiary = Fr::from(7u64);
    let credential = Fr::from(9u64);
    let tag = transient_hash(&[Fr::from(17u64), credential, beneficiary]);
    let tag_text = field_decimal(tag);
    let registry_initial = noctium_runtime::constructor::deployment_state(
        &registry_plan,
        &BTreeMap::from([
            ("eligibleBeneficiary".into(), json!("7")),
            ("eligibilityTag".into(), json!(tag_text)),
        ]),
    )?;
    let vault_state = |destination: &[u8; 32]| {
        noctium_runtime::constructor::deployment_state(
            &vault_plan,
            &BTreeMap::from([
                ("registry".into(), bytes(destination)),
                ("locked".into(), json!("42")),
            ]),
        )
    };
    let vault_initial = vault_state(&registry.0.0)?;
    let registry_inputs = BTreeMap::from([
        ("beneficiary".into(), json!("7")),
        ("tag".into(), json!(tag_text)),
        ("credential".into(), json!("9")),
    ]);
    let registry_execution = prepare(
        &registry_plan,
        &registry_inputs,
        &registry_initial,
        &INITIAL_PARAMETERS,
        registry,
    )?;
    assert_eq!(
        check(&registry_execution, &registry_circuit)?,
        registry_execution.activity_schedule
    );
    let expected_registry = create_state(
        &registry_plan,
        &BTreeMap::from([
            ("eligibleBeneficiary".into(), json!("7")),
            ("eligibilityTag".into(), json!(tag_text)),
            ("used".into(), json!(true)),
        ]),
    )?;
    assert_eq!(
        registry_execution.after.state.get_ref(),
        expected_registry.get_ref()
    );
    let vault_inputs = |tag_value: &str| {
        BTreeMap::from([
            ("opening".into(), json!("11")),
            ("beneficiary".into(), json!("7")),
            ("tag".into(), json!(tag_value)),
        ])
    };
    let vault_execution = prepare(
        &vault_plan,
        &vault_inputs(&tag_text),
        &vault_initial,
        &INITIAL_PARAMETERS,
        vault,
    )?;
    assert_eq!(
        check(&vault_execution, &vault_circuit)?,
        vault_execution.activity_schedule
    );
    let expected_vault = create_state(
        &vault_plan,
        &BTreeMap::from([
            ("registry".into(), bytes(&registry.0.0)),
            ("locked".into(), json!("0")),
            ("credited".into(), json!("42")),
            ("payee".into(), json!("7")),
        ]),
    )?;
    assert_eq!(
        vault_execution.after.state.get_ref(),
        expected_vault.get_ref()
    );
    assert_public_u64(&vault_plan, &vault_initial, "credited", 0);
    assert_public_u64(&vault_plan, &vault_execution.after.state, "credited", 42);

    // The next request starts from both checked post-states. Each owner rejects
    // its own replay check. No second execution is adopted by this test.
    let registry_post = registry_execution.after.state.clone();
    let vault_post = vault_execution.after.state.clone();
    let registry_replay = prepare(
        &registry_plan,
        &registry_inputs,
        &registry_post,
        &INITIAL_PARAMETERS,
        registry,
    )?;
    let registry_error =
        check(&registry_replay, &registry_circuit).expect_err("registry replay accepted");
    assert_eq!(
        registry_error.to_string(),
        "native circuit assertion or preimage check failed"
    );
    let vault_replay = prepare(
        &vault_plan,
        &vault_inputs(&tag_text),
        &vault_post,
        &INITIAL_PARAMETERS,
        vault,
    )?;
    let vault_error = check(&vault_replay, &vault_circuit).expect_err("vault replay accepted");
    assert_eq!(
        vault_error.to_string(),
        "native circuit assertion or preimage check failed"
    );
    for (replay_vault, replay_registry, selector, expected) in [
        (true, true, "authorize", &vault_error),
        (true, false, "wrong", &vault_error),
        (true, false, "authorize", &vault_error),
        (false, true, "authorize", &registry_error),
    ] {
        let (parent, parent_state) = if replay_vault {
            (&vault_replay, &vault_post)
        } else {
            (&vault_execution, &vault_initial)
        };
        let (child, child_state) = if replay_registry {
            (&registry_replay, &registry_post)
        } else {
            (&registry_execution, &registry_initial)
        };
        let error = assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: parent,
                    circuit: &vault_circuit,
                    initial_context: QueryContext::new(parent_state.clone(), vault),
                    entry_point: EntryPointBuf(b"release".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: child,
                    circuit: &registry_circuit,
                    initial_context: QueryContext::new(child_state.clone(), registry),
                    entry_point: EntryPointBuf(selector.as_bytes().to_vec()),
                    communication_commitment_rand: Fr::from(11u64),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
        .err()
        .expect("replayed pair accepted");
        assert_eq!(error.to_string(), expected.to_string());
    }

    // Compile the same source with only its credited write removed. Both
    // changed native artifacts have their own fixed digests.
    let mutant_dir = PathBuf::from(env::var("NOCTIUM_ELIGIBILITY_MUTANT_DIR")?);
    let mutant_plan_bytes = fs::read(mutant_dir.join("EscrowVault.release.impact.json"))?;
    let mutant_circuit_bytes = fs::read(mutant_dir.join("EscrowVault.release.zkir"))?;
    assert_eq!(
        hex::encode(Sha256::digest(&mutant_plan_bytes)),
        "62fe03463318ae799e5914b37b5602ccd7a0567784f2d8f635101da92e97479d"
    );
    assert_eq!(
        hex::encode(Sha256::digest(&mutant_circuit_bytes)),
        "c328178c155fcf6cb9fd01dfde874af7bb0ebdc0f582521ee8c5f40b93667983"
    );
    let mutant_plan: Plan = serde_json::from_slice(&mutant_plan_bytes)?;
    let mutant_circuit = load_circuit(mutant_circuit_bytes.as_slice())?;
    assert_eq!(mutant_plan.entrypoint, "release");
    let mutant_execution = prepare(
        &mutant_plan,
        &vault_inputs(&tag_text),
        &vault_initial,
        &INITIAL_PARAMETERS,
        vault,
    )?;
    assert_eq!(
        check(&mutant_execution, &mutant_circuit)?,
        mutant_execution.activity_schedule
    );
    let mutant_post = mutant_execution.after.state.clone();
    let expected_mutant = create_state(
        &mutant_plan,
        &BTreeMap::from([
            ("registry".into(), bytes(&registry.0.0)),
            ("locked".into(), json!("0")),
            ("credited".into(), json!("0")),
            ("payee".into(), json!("7")),
        ]),
    )?;
    assert_eq!(mutant_post.get_ref(), expected_mutant.get_ref());
    assert_public_u64(&mutant_plan, &mutant_post, "credited", 0);
    let mutant_replay = prepare(
        &mutant_plan,
        &vault_inputs(&tag_text),
        &mutant_post,
        &INITIAL_PARAMETERS,
        vault,
    )?;
    let mutant_error =
        check(&mutant_replay, &mutant_circuit).expect_err("mutated vault replay accepted");
    assert_eq!(
        mutant_error.to_string(),
        "native circuit assertion or preimage check failed"
    );
    let assemble = |caller: &Execution, starting: &ChargedState<Db>| {
        assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: caller,
                    circuit: &vault_circuit,
                    initial_context: QueryContext::new(starting.clone(), vault),
                    entry_point: EntryPointBuf(b"release".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &registry_execution,
                    circuit: &registry_circuit,
                    initial_context: QueryContext::new(registry_initial.clone(), registry),
                    entry_point: EntryPointBuf(b"authorize".to_vec()),
                    communication_commitment_rand: Fr::from(11u64),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };
    let checked = assemble(&vault_execution, &vault_initial)?;
    let mut calls = checked.calls();
    let parent = calls.next().expect("checked vault");
    let child = calls.next().expect("checked registry");
    assert!(parent.calls(child));
    assert!(calls.next().is_none());
    let binding: Pedersen = checked.binding_commitment.into();
    let vault_statement = parent.public_inputs(binding)?;
    let registry_statement = child.public_inputs(binding)?;
    assert_eq!(
        vault_statement.get(29),
        Some(&child.communication_commitment)
    );
    for (call, statement, execution, output) in [
        (
            parent,
            &vault_statement,
            &vault_execution,
            "NOCTIUM_ASSEMBLED_VAULT_FIELDS",
        ),
        (
            child,
            &registry_statement,
            &registry_execution,
            "NOCTIUM_ASSEMBLED_REGISTRY_FIELDS",
        ),
    ] {
        assert_eq!(
            statement.get(2..),
            Some(execution.preimage.public_transcript_inputs.as_slice())
        );
        let public = escrow_fields::public_case(call, binding, statement, tag)?;
        if let Some(path) = env::var_os(output) {
            serde_json::to_writer(fs::File::create_new(path)?, &public)?;
        }
    }
    let mutant_pair = assemble_checked_calls(
        &[
            CheckedNativeCall {
                execution: &mutant_execution,
                circuit: &mutant_circuit,
                initial_context: QueryContext::new(vault_initial.clone(), vault),
                entry_point: EntryPointBuf(b"release".to_vec()),
                communication_commitment_rand: Fr::from(53u64),
            },
            CheckedNativeCall {
                execution: &registry_execution,
                circuit: &registry_circuit,
                initial_context: QueryContext::new(registry_initial.clone(), registry),
                entry_point: EntryPointBuf(b"authorize".to_vec()),
                communication_commitment_rand: Fr::from(11u64),
            },
        ],
        &INITIAL_PARAMETERS,
        1_800_000_000,
        &mut OsRng,
    )?;
    let mut mutant_calls = mutant_pair.calls();
    let mutant_parent = mutant_calls.next().expect("mutated vault");
    let mutant_child = mutant_calls.next().expect("mutated registry");
    assert!(mutant_parent.calls(mutant_child));
    assert!(mutant_calls.next().is_none());

    for (selector, opening) in [(b"else".as_slice(), 11u64), (b"authorize".as_slice(), 12)] {
        claim_must_fail(assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: &vault_execution,
                    circuit: &vault_circuit,
                    initial_context: QueryContext::new(vault_initial.clone(), vault),
                    entry_point: EntryPointBuf(b"release".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &registry_execution,
                    circuit: &registry_circuit,
                    initial_context: QueryContext::new(registry_initial.clone(), registry),
                    entry_point: EntryPointBuf(selector.to_vec()),
                    communication_commitment_rand: Fr::from(opening),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        ));
    }

    let wrong_destination = vault_state(&[0xccu8; 32])?;
    let wrong_target = prepare(
        &vault_plan,
        &vault_inputs(&tag_text),
        &wrong_destination,
        &INITIAL_PARAMETERS,
        vault,
    )?;
    check(&wrong_target, &vault_circuit)?;
    claim_must_fail(assemble(&wrong_target, &wrong_destination));
    let changed_tag = field_decimal(tag + Fr::from(1u64));
    let wrong_argument = prepare(
        &vault_plan,
        &vault_inputs(&changed_tag),
        &vault_initial,
        &INITIAL_PARAMETERS,
        vault,
    )?;
    check(&wrong_argument, &vault_circuit)?;
    claim_must_fail(assemble(&wrong_argument, &vault_initial));
    claim_must_fail(assemble_checked_calls(
        &[CheckedNativeCall {
            execution: &vault_execution,
            circuit: &vault_circuit,
            initial_context: QueryContext::new(vault_initial, vault),
            entry_point: EntryPointBuf(b"release".to_vec()),
            communication_commitment_rand: Fr::from(53u64),
        }],
        &INITIAL_PARAMETERS,
        1_800_000_000,
        &mut OsRng,
    ));
    Ok(())
}
