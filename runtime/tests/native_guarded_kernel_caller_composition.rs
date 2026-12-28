#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{coin::PublicAddress, contract::ContractAddress};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, load_circuit, prepare, prepare_with_context,
};
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn fresh_artifacts(stem: &str) -> (Plan, CheckedCircuit) {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_GUARDED_KERNEL_COMPOSITION_DIR")
            .expect("set NOCTIUM_GUARDED_KERNEL_COMPOSITION_DIR to fresh Lean emission"),
    );
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit =
        load_circuit(fs::File::open(directory.join(format!("{stem}.zkir"))).unwrap()).unwrap();
    (plan, circuit)
}

fn bytes(value: [u8; 32]) -> Json {
    json!({"kind":"bytes", "values":value})
}

#[test]
#[ignore = "requires fresh Lean artifacts in NOCTIUM_GUARDED_KERNEL_COMPOSITION_DIR"]
fn guarded_context_and_composed_parent_bind_to_checked_native_relation() -> anyhow::Result<()> {
    let (child_plan, child_circuit) = fresh_artifacts("GuardedKernelChild.inspect");
    let (parent_plan, parent_circuit) = fresh_artifacts("GuardedKernelParent.forward");
    let child = ContractAddress(HashOutput(std::array::from_fn(|index| (index + 1) as u8)));
    let parent = ContractAddress(HashOutput([99; 32]));
    let external = ContractAddress(HashOutput([23; 32]));
    let color = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let zero = [0; 32];
    let child_state = create_state(&child_plan, &BTreeMap::new())?;
    let child_inputs = |enabled| {
        BTreeMap::from([
            ("enabled".into(), json!(enabled)),
            ("color".into(), bytes(color.0)),
            ("isUnshielded".into(), json!(true)),
        ])
    };
    let child_context = |caller| {
        let mut context = QueryContext::new(child_state.clone(), child);
        context.call_context.caller = caller;
        context.call_context.balance = context.call_context.balance.insert(
            coin_structure::coin::TokenType::Unshielded(coin_structure::coin::UnshieldedTokenType(
                color,
            )),
            17,
        );
        context
    };

    for (enabled, caller) in [
        (true, None),
        (false, None),
        (true, Some(PublicAddress::Contract(parent))),
        (false, Some(PublicAddress::Contract(parent))),
    ] {
        let context = child_context(caller);
        let execution = prepare_with_context(
            &child_plan,
            &child_inputs(enabled),
            context.clone(),
            &INITIAL_PARAMETERS,
        )?;
        assert_eq!(
            check(&execution, &child_circuit)?,
            execution.activity_schedule
        );
        let returns = execution.returns_json();
        assert_eq!(
            returns["selfAddress"],
            bytes(if enabled { child.0.0 } else { zero })
        );
        assert_eq!(returns["hasCaller"], json!(enabled && caller.is_some()));
        assert_eq!(
            returns["contractCaller"],
            json!(enabled && caller.is_some())
        );
        assert_eq!(
            returns["callerContract"],
            bytes(if enabled && caller.is_some() {
                parent.0.0
            } else {
                zero
            }),
        );
        assert_eq!(returns["callerUser"], bytes(zero));
        assert_eq!(
            returns["tokenBalance"],
            json!(if enabled { "17" } else { "0" })
        );
        assert_eq!(execution.after.state, child_state);

        if enabled {
            let mut wrong = context;
            wrong.call_context.caller = Some(PublicAddress::Contract(external));
            refused(
                wrong.query(
                    &execution.program,
                    None,
                    &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
                ),
                "mismatch between expected",
            );
            let mut altered = execution.preimage;
            let returned = altered.public_transcript_outputs.last_mut().unwrap();
            *returned = *returned + Fr::from(1u64);
            refused(
                altered.check(child_circuit.as_ir()),
                "Public transcript input mismatch",
            );
        }
    }

    let parent_state = create_state(
        &parent_plan,
        &BTreeMap::from([("observedCaller".into(), bytes(zero))]),
    )?;
    let parent_inputs = |expected_parent, expected_balance| {
        BTreeMap::from([
            ("target".into(), bytes(child.0.0)),
            ("color".into(), bytes(color.0)),
            ("opening".into(), json!("101")),
            ("expectedSelf".into(), bytes(child.0.0)),
            ("expectedParent".into(), bytes(expected_parent)),
            ("expectedBalance".into(), json!(expected_balance)),
        ])
    };
    let assemble = |actual_parent, expected_parent, expected_balance| -> anyhow::Result<()> {
        let parent_execution = prepare(
            &parent_plan,
            &parent_inputs(expected_parent, expected_balance),
            &parent_state,
            &INITIAL_PARAMETERS,
            actual_parent,
        )?;
        assert_eq!(
            check(&parent_execution, &parent_circuit)?,
            parent_execution.activity_schedule
        );
        assert_eq!(
            parent_execution.after.state,
            create_state(
                &parent_plan,
                &BTreeMap::from([("observedCaller".into(), bytes(expected_parent))]),
            )?,
        );
        let context = child_context(Some(PublicAddress::Contract(ContractAddress(HashOutput(
            expected_parent,
        )))));
        let child_execution = prepare_with_context(
            &child_plan,
            &child_inputs(true),
            context.clone(),
            &INITIAL_PARAMETERS,
        )?;
        assert_eq!(
            check(&child_execution, &child_circuit)?,
            child_execution.activity_schedule
        );
        let calls = [
            CheckedNativeCall {
                execution: &parent_execution,
                circuit: &parent_circuit,
                initial_context: QueryContext::new(parent_state.clone(), actual_parent),
                entry_point: EntryPointBuf(b"forward".to_vec()),
                communication_commitment_rand: Fr::from(73u64),
            },
            CheckedNativeCall {
                execution: &child_execution,
                circuit: &child_circuit,
                initial_context: context,
                entry_point: EntryPointBuf(b"inspect".to_vec()),
                communication_commitment_rand: Fr::from(101u64),
            },
        ];
        assemble_checked_calls(&calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)?;
        Ok(())
    };
    assemble(parent, parent.0.0, "17")?;
    refused(
        assemble(parent, external.0.0, "17"),
        "supplied caller context does not match the contract call forest",
    );
    refused(
        assemble(parent, parent.0.0, "18"),
        "contract claim has no matching later call in this intent",
    );
    Ok(())
}
