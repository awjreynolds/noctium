#![cfg(feature = "zkir-321")]

use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::{coin::PublicAddress, contract::ContractAddress};
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    Db, Execution, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, prepare, prepare_with_context,
    zkir::IrSource,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf},
};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn load(root: &PathBuf, stem: &str) -> Result<(Plan, IrSource)> {
    let plan = serde_json::from_slice(&fs::read(root.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(fs::File::open(root.join(format!("{stem}.zkir")))?)?;
    Ok((plan, relation))
}

fn bytes(address: ContractAddress) -> Json {
    json!({"kind":"bytes","values":address.0.0})
}

fn parent_inputs(
    target: ContractAddress,
    expected_self: ContractAddress,
    expected_caller: ContractAddress,
) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("target".into(), bytes(target)),
        ("opening".into(), json!("101")),
        ("expectedSelf".into(), bytes(expected_self)),
        ("expectedCaller".into(), bytes(expected_caller)),
    ])
}

fn child_context(
    state: ChargedState<Db>,
    self_address: ContractAddress,
    caller: ContractAddress,
) -> QueryContext<Db> {
    let mut context = QueryContext::new(state, self_address);
    context.call_context.caller = Some(PublicAddress::Contract(caller));
    context
}

fn call<'a>(
    execution: &'a Execution,
    relation: &'a IrSource,
    context: QueryContext<Db>,
    entry: &str,
    opening: u64,
) -> CheckedNativeCall<'a> {
    CheckedNativeCall {
        execution,
        circuit: relation,
        initial_context: context,
        entry_point: EntryPointBuf(entry.as_bytes().to_vec()),
        communication_commitment_rand: Fr::from(opening),
    }
}

#[test]
#[ignore = "requires fresh DistinctCallerSelf Ledger 9 / ZKIR 3.2.1 artifacts"]
fn distinct_callee_self_and_immediate_caller_bind_checked_call() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_DISTINCT_CALLER_SELF_DIR")?);
    let (parent_plan, parent_relation) = load(&root, "DistinctCallerA.run")?;
    let (child_plan, child_relation) = load(&root, "DistinctCallerB.inspect")?;
    let a = ContractAddress(HashOutput([0x11; 32]));
    let b = ContractAddress(HashOutput([0x22; 32]));
    let c = ContractAddress(HashOutput([0x33; 32]));
    assert_ne!(a, b);

    let initial_a = create_state(&parent_plan, &BTreeMap::new())?;
    let initial_b = create_state(&child_plan, &BTreeMap::new())?;
    let context_a = QueryContext::new(initial_a.clone(), a);
    let context_b = child_context(initial_b.clone(), b, a);
    let parent = prepare(
        &parent_plan,
        &parent_inputs(b, b, a),
        &initial_a,
        &INITIAL_PARAMETERS,
        a,
    )?;
    let child = prepare_with_context(
        &child_plan,
        &BTreeMap::new(),
        context_b.clone(),
        &INITIAL_PARAMETERS,
    )?;
    check(&parent, &parent_relation)?;
    check(&child, &child_relation)?;
    assert_eq!(parent.returns_json()["observedSelf"], bytes(b));
    assert_eq!(parent.returns_json()["observedCaller"], bytes(a));
    assert_eq!(child.returns_json()["selfAddress"], bytes(b));
    assert_eq!(child.returns_json()["callerAddress"], bytes(a));
    assert_eq!(parent.after.state, initial_a);
    assert_eq!(child.after.state, initial_b);
    assert_eq!(
        parent.after.effects.claimed_contract_calls.iter().count(),
        1
    );

    let matched = [
        call(&parent, &parent_relation, context_a.clone(), "run", 53),
        call(&child, &child_relation, context_b.clone(), "inspect", 101),
    ];
    let intent = assemble_checked_calls(&matched, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)?;
    let calls = intent.calls().collect::<Vec<_>>();
    assert_eq!(calls.len(), 2);
    assert_eq!(calls[0].address, a);
    assert_eq!(calls[1].address, b);
    assert!(calls[0].calls(calls[1]));

    let swapped_parent = prepare(
        &parent_plan,
        &parent_inputs(b, a, b),
        &initial_a,
        &INITIAL_PARAMETERS,
        a,
    )?;
    check(&swapped_parent, &parent_relation)?;
    let swapped = [
        call(
            &swapped_parent,
            &parent_relation,
            context_a.clone(),
            "run",
            53,
        ),
        call(&child, &child_relation, context_b.clone(), "inspect", 101),
    ];
    let swapped_error =
        assemble_checked_calls(&swapped, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
            .err()
            .expect("swapped parent commitment must reject");
    assert_eq!(
        swapped_error.to_string(),
        "contract claim has no matching later call in this intent"
    );

    let wrong_parent_context = child_context(initial_b.clone(), b, c);
    let wrong_parent_child = prepare_with_context(
        &child_plan,
        &BTreeMap::new(),
        wrong_parent_context.clone(),
        &INITIAL_PARAMETERS,
    )?;
    check(&wrong_parent_child, &child_relation)?;
    assert_eq!(wrong_parent_child.returns_json()["callerAddress"], bytes(c));
    let wrong_parent_claim = prepare(
        &parent_plan,
        &parent_inputs(b, b, c),
        &initial_a,
        &INITIAL_PARAMETERS,
        a,
    )?;
    check(&wrong_parent_claim, &parent_relation)?;
    let wrong_parent = [
        call(
            &wrong_parent_claim,
            &parent_relation,
            context_a.clone(),
            "run",
            53,
        ),
        call(
            &wrong_parent_child,
            &child_relation,
            wrong_parent_context,
            "inspect",
            101,
        ),
    ];
    let wrong_parent_error = assemble_checked_calls(
        &wrong_parent,
        &INITIAL_PARAMETERS,
        1_800_000_000,
        &mut OsRng,
    )
    .err()
    .expect("incorrect child parent context must reject");
    assert_eq!(
        wrong_parent_error.to_string(),
        "supplied caller context does not match the contract call forest"
    );

    let wrong_target_context = child_context(initial_b.clone(), c, a);
    let wrong_target_child = prepare_with_context(
        &child_plan,
        &BTreeMap::new(),
        wrong_target_context.clone(),
        &INITIAL_PARAMETERS,
    )?;
    check(&wrong_target_child, &child_relation)?;
    assert_eq!(wrong_target_child.returns_json()["selfAddress"], bytes(c));
    let wrong_target_claim = prepare(
        &parent_plan,
        &parent_inputs(b, c, a),
        &initial_a,
        &INITIAL_PARAMETERS,
        a,
    )?;
    check(&wrong_target_claim, &parent_relation)?;
    let wrong_target = [
        call(&wrong_target_claim, &parent_relation, context_a, "run", 53),
        call(
            &wrong_target_child,
            &child_relation,
            wrong_target_context,
            "inspect",
            101,
        ),
    ];
    let wrong_target_error = assemble_checked_calls(
        &wrong_target,
        &INITIAL_PARAMETERS,
        1_800_000_000,
        &mut OsRng,
    )
    .err()
    .expect("incorrect child target context must reject");
    assert_eq!(
        wrong_target_error.to_string(),
        "contract claim has no matching later call in this intent"
    );
    Ok(())
}
