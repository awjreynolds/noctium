#[path = "common/call_relation.rs"]
mod call_relation;
#[path = "common/exact.rs"]
mod exact;
use anyhow::Context;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, load_circuit, prepare,
};
use onchain_runtime::{
    context::QueryContext,
    state::{ChargedState, EntryPointBuf},
};
use rand::rngs::OsRng;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

use ledger::structure::INITIAL_PARAMETERS;

#[test]
#[ignore = "requires fresh TypedContractReference artifacts"]
fn typed_contract_reference_routes_to_the_stored_target_and_selector() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_TYPED_CONTRACT_REFERENCE_DIR")?);
    let load = |stem: &str| -> anyhow::Result<(Plan, CheckedCircuit)> {
        let plan = call_relation::load(File::open(
            directory.join(format!("TypedRef{stem}.impact.json")),
        )?)?;
        let circuit = load_circuit(File::open(directory.join(format!("TypedRef{stem}.zkir")))?)?;
        Ok((plan, circuit))
    };
    let (target_plan, target_circuit) = load("Target.update")?;
    let (caller_plan, caller_circuit) = load("Caller.forward")?;

    let target = ContractAddress(HashOutput([9; 32]));
    let caller = ContractAddress(HashOutput([8; 32]));
    let other_target = ContractAddress(HashOutput([10; 32]));
    let target_state = |total: &str| {
        create_state(
            &target_plan,
            &BTreeMap::from([("total".into(), json!(total))]),
        )
    };
    let initial_target = target_state("0")?;
    let target_inputs = BTreeMap::from([("amount".into(), json!("7"))]);
    let target_execution = prepare(
        &target_plan,
        &target_inputs,
        &initial_target,
        &INITIAL_PARAMETERS,
        target,
    )?;
    assert_eq!(target_execution.after.state, target_state("7")?);
    assert_eq!(
        target_execution.returns_json(),
        BTreeMap::from([("stored".into(), json!("7"))])
    );

    let caller_state = |routed_to: ContractAddress| {
        create_state(
            &caller_plan,
            &BTreeMap::from([(
                "route".into(),
                json!({"kind": "bytes", "values": routed_to.0.0}),
            )]),
        )
    };
    let initial_caller = caller_state(target)?;
    let forward_inputs = BTreeMap::from([
        ("noctium_opening_0".into(), json!("101")),
        ("amount".into(), json!("7")),
        ("noctium_result_1".into(), json!("7")),
    ]);
    let assemble = |source: &noctium_runtime::Execution,
                    circuit: &CheckedCircuit,
                    route: &ChargedState<Db>,
                    routed_to: ContractAddress,
                    child: &noctium_runtime::Execution,
                    caller_entry: &str,
                    selector: EntryPointBuf| {
        assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: source,
                    circuit,
                    initial_context: QueryContext::new(route.clone(), caller),
                    entry_point: EntryPointBuf(caller_entry.as_bytes().to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: child,
                    circuit: &target_circuit,
                    initial_context: QueryContext::new(initial_target.clone(), routed_to),
                    entry_point: selector,
                    communication_commitment_rand: Fr::from(101u64),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };

    let update = EntryPointBuf(b"update".to_vec());
    let other_execution = prepare(
        &target_plan,
        &target_inputs,
        &initial_target,
        &INITIAL_PARAMETERS,
        other_target,
    )?;
    let mut renamed = prepare(
        &target_plan,
        &target_inputs,
        &initial_target,
        &INITIAL_PARAMETERS,
        target,
    )?;
    renamed.preimage.key_location.0 = "other".into();
    check(&renamed, &target_circuit)?;
    let assert_route = |forward: &Plan,
                        circuit: &CheckedCircuit,
                        stored: &ChargedState<Db>,
                        inputs: &BTreeMap<String, serde_json::Value>|
     -> anyhow::Result<()> {
        let execution = prepare(forward, inputs, stored, &INITIAL_PARAMETERS, caller)?;
        let composed = assemble(
            &execution,
            circuit,
            stored,
            target,
            &target_execution,
            &forward.entrypoint,
            update.clone(),
        )?;
        let calls = composed.calls().collect::<Vec<_>>();
        assert_eq!(calls.len(), 2);
        assert!(calls[0].calls(calls[1]));
        assert_eq!(calls[1].address, target);
        exact::refused(
            assemble(
                &execution,
                circuit,
                stored,
                other_target,
                &other_execution,
                &forward.entrypoint,
                update.clone(),
            ),
            "contract claim has no matching later call in this intent",
        );
        exact::refused(
            assemble(
                &execution,
                circuit,
                stored,
                target,
                &target_execution,
                &forward.entrypoint,
                EntryPointBuf(b"other".to_vec()),
            ),
            "native entrypoint differs from the checked relation",
        );
        exact::refused(
            assemble(
                &execution,
                circuit,
                stored,
                target,
                &renamed,
                &forward.entrypoint,
                EntryPointBuf(b"other".to_vec()),
            ),
            "contract claim has no matching later call in this intent",
        );
        Ok(())
    };

    assert_route(
        &caller_plan,
        &caller_circuit,
        &initial_caller,
        &forward_inputs,
    )?;

    let empty_list = BTreeMap::from([("routes".into(), json!([]))]);
    let record_cell = BTreeMap::from([(
        "route".into(),
        json!({
            "target": {"kind": "bytes", "values": other_target.0.0},
            "enabled": false
        }),
    )]);
    let inputs = BTreeMap::from([(
        "replacement".into(),
        json!({"kind": "bytes", "values": target.0.0}),
    )]);
    for (write, forward, initial) in [
        ("ListCaller.addRoute", "ListCaller.forward", &empty_list),
        (
            "RecordCaller.setRoute",
            "RecordCaller.forward",
            &record_cell,
        ),
        (
            "RecordListCaller.addRoute",
            "RecordListCaller.forward",
            &empty_list,
        ),
    ] {
        let (write_plan, write_circuit) = load(write)?;
        let (forward_plan, forward_circuit) = load(forward)?;
        let state =
            create_state(&write_plan, initial).with_context(|| format!("{write} initial state"))?;
        let written = prepare(&write_plan, &inputs, &state, &INITIAL_PARAMETERS, caller)
            .with_context(|| format!("{write} execution"))?;
        check(&written, &write_circuit).with_context(|| format!("{write} relation"))?;
        assert_route(
            &forward_plan,
            &forward_circuit,
            &written.after.state,
            &forward_inputs,
        )
        .with_context(|| format!("{forward} call assembly"))?;
    }

    let owner = json!({"kind": "bytes", "values": ([1u8; 32])});
    let list_owner_inputs = BTreeMap::from([("owner".into(), owner.clone())]);
    let mut nested_write_inputs = inputs;
    nested_write_inputs.insert("owner".into(), owner.clone());
    let mut nested_call_inputs = forward_inputs.clone();
    nested_call_inputs.insert("owner".into(), owner);
    let mut missing_owner_inputs = nested_call_inputs.clone();
    missing_owner_inputs.insert(
        "owner".into(),
        json!({"kind": "bytes", "values": ([2u8; 32])}),
    );
    for (init, write, forward, two_keys) in [
        (
            None,
            "NestedMapCaller.insertRoute",
            "NestedMapCaller.forward",
            false,
        ),
        (
            Some(("NestedListCaller.initializeOwner", false)),
            "NestedListCaller.addRoute",
            "NestedListCaller.forward",
            false,
        ),
        (
            Some(("DeepMapCaller.initializeOwner", false)),
            "DeepMapCaller.insertRoute",
            "DeepMapCaller.forward",
            true,
        ),
        (
            Some(("DeepListCaller.initializeBucket", true)),
            "DeepListCaller.addRoute",
            "DeepListCaller.forward",
            true,
        ),
    ] {
        let (write_plan, write_circuit) = load(write)?;
        let (forward_plan, forward_circuit) = load(forward)?;
        let state = create_state(&write_plan, &empty_list)?;
        let mut write_inputs = nested_write_inputs.clone();
        let mut call_inputs = nested_call_inputs.clone();
        let mut absent_owner = missing_owner_inputs.clone();
        let bucket = json!({"kind": "bytes", "values": ([3u8; 32])});
        if two_keys {
            write_inputs.insert("bucket".into(), bucket.clone());
            call_inputs.insert("bucket".into(), bucket.clone());
            absent_owner.insert("bucket".into(), bucket.clone());
        }
        let state = if let Some((init, needs_bucket)) = init {
            let (plan, circuit) = load(init)?;
            let mut inputs = list_owner_inputs.clone();
            if needs_bucket {
                inputs.insert("bucket".into(), bucket);
            }
            let initialized = prepare(&plan, &inputs, &state, &INITIAL_PARAMETERS, caller)
                .with_context(|| format!("{init} execution"))?;
            check(&initialized, &circuit).with_context(|| format!("{init} relation"))?;
            initialized.after.state
        } else {
            state
        };
        let written = prepare(
            &write_plan,
            &write_inputs,
            &state,
            &INITIAL_PARAMETERS,
            caller,
        )
        .with_context(|| format!("{write} execution"))?;
        check(&written, &write_circuit).with_context(|| format!("{write} relation"))?;
        assert_route(
            &forward_plan,
            &forward_circuit,
            &written.after.state,
            &call_inputs,
        )
        .with_context(|| format!("{forward} call assembly"))?;
        exact::refused(
            prepare(
                &forward_plan,
                &absent_owner,
                &written.after.state,
                &INITIAL_PARAMETERS,
                caller,
            ),
            "missing map path key",
        );
        if two_keys {
            call_inputs.insert(
                "bucket".into(),
                json!({"kind": "bytes", "values": ([4u8; 32])}),
            );
            exact::refused(
                prepare(
                    &forward_plan,
                    &call_inputs,
                    &written.after.state,
                    &INITIAL_PARAMETERS,
                    caller,
                ),
                "missing map path key",
            );
        }
    }

    let bytes_value = |address: ContractAddress| json!({"kind": "bytes", "values": address.0.0});
    let key_target = ContractAddress(HashOutput([15; 32]));
    let (put, put_circuit) = load("RecordKeyCaller.insertRoute")?;
    let initial = create_state(
        &put,
        &BTreeMap::from([
            ("routes".into(), json!([])),
            ("direct".into(), json!([])),
            ("nested".into(), json!([])),
        ]),
    )?;
    let put_inputs = BTreeMap::from([
        ("keyTarget".into(), bytes_value(key_target)),
        ("replacement".into(), bytes_value(target)),
    ]);
    let inserted = prepare(&put, &put_inputs, &initial, &INITIAL_PARAMETERS, caller)?;
    check(&inserted, &put_circuit)?;
    let mut keyed_inputs = forward_inputs.clone();
    keyed_inputs.insert("keyTarget".into(), bytes_value(key_target));
    for operation in ["forward", "forwardDirect"] {
        let (plan, circuit) = load(&format!("RecordKeyCaller.{operation}"))?;
        assert_route(&plan, &circuit, &inserted.after.state, &keyed_inputs)?;
        let mut missing = keyed_inputs.clone();
        missing.insert("keyTarget".into(), bytes_value(target));
        exact::refused(
            prepare(
                &plan,
                &missing,
                &inserted.after.state,
                &INITIAL_PARAMETERS,
                caller,
            ),
            "missing map path key",
        );
    }

    let (init, init_circuit) = load("RecordKeyCaller.initializeOwner")?;
    let owner = json!({"kind": "bytes", "values": ([7u8; 32])});
    let initialized = prepare(
        &init,
        &BTreeMap::from([("owner".into(), owner.clone())]),
        &inserted.after.state,
        &INITIAL_PARAMETERS,
        caller,
    )?;
    check(&initialized, &init_circuit)?;
    let (put_nested, put_nested_circuit) = load("RecordKeyCaller.insertNestedRoute")?;
    let mut nested_put = put_inputs;
    nested_put.insert("owner".into(), owner.clone());
    let inserted_nested = prepare(
        &put_nested,
        &nested_put,
        &initialized.after.state,
        &INITIAL_PARAMETERS,
        caller,
    )?;
    check(&inserted_nested, &put_nested_circuit)?;
    let (nested_forward, nested_forward_circuit) = load("RecordKeyCaller.forwardNested")?;
    keyed_inputs.insert("owner".into(), owner);
    assert_route(
        &nested_forward,
        &nested_forward_circuit,
        &inserted_nested.after.state,
        &keyed_inputs,
    )?;

    let (echo_target_plan, echo_target_circuit) = load("EchoTarget.echo")?;
    let (echo_caller_plan, echo_caller_circuit) = load("EchoCaller.forward")?;
    let echo_target_address = ContractAddress(HashOutput([11; 32]));
    let echo_caller_address = ContractAddress(HashOutput([12; 32]));
    let echo_value = ContractAddress(HashOutput([13; 32]));
    let substitute = ContractAddress(HashOutput([14; 32]));
    let empty_echo_target = create_state(&echo_target_plan, &BTreeMap::new())?;
    let empty_echo_caller = create_state(&echo_caller_plan, &BTreeMap::new())?;
    let echo_target_execution = prepare(
        &echo_target_plan,
        &BTreeMap::from([("target".into(), bytes_value(echo_value))]),
        &empty_echo_target,
        &INITIAL_PARAMETERS,
        echo_target_address,
    )?;
    assert_eq!(
        echo_target_execution.returns_json(),
        BTreeMap::from([("result".into(), bytes_value(echo_value))])
    );

    let echo_inputs = BTreeMap::from([
        ("noctium_opening_0".into(), json!("101")),
        ("target".into(), bytes_value(echo_target_address)),
        ("argument".into(), bytes_value(echo_value)),
        ("noctium_result_1".into(), bytes_value(echo_value)),
    ]);
    let echo_entry = EntryPointBuf(b"echo".to_vec());
    let prepare_echo_caller = |inputs: &BTreeMap<String, serde_json::Value>| {
        prepare(
            &echo_caller_plan,
            inputs,
            &empty_echo_caller,
            &INITIAL_PARAMETERS,
            echo_caller_address,
        )
    };
    let assemble_echo = |caller: &noctium_runtime::Execution,
                         target: &noctium_runtime::Execution| {
        assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: caller,
                    circuit: &echo_caller_circuit,
                    initial_context: QueryContext::new(
                        empty_echo_caller.clone(),
                        echo_caller_address,
                    ),
                    entry_point: EntryPointBuf(b"forward".to_vec()),
                    communication_commitment_rand: Fr::from(151u64),
                },
                CheckedNativeCall {
                    execution: target,
                    circuit: &echo_target_circuit,
                    initial_context: QueryContext::new(
                        empty_echo_target.clone(),
                        echo_target_address,
                    ),
                    entry_point: echo_entry.clone(),
                    communication_commitment_rand: Fr::from(101u64),
                },
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };
    let echo_caller_execution = prepare_echo_caller(&echo_inputs)?;
    let claims = &echo_caller_execution.after.effects.claimed_contract_calls;
    assert_eq!(claims.iter().count(), 1);
    let (_, claimed_address, selector, _) = claims.iter().next().unwrap().into_inner();
    assert_eq!(claimed_address, echo_target_address);
    assert_eq!(selector, echo_entry.ep_hash());

    let echo_intent = assemble_echo(&echo_caller_execution, &echo_target_execution)?;
    let echo_calls = echo_intent.calls().collect::<Vec<_>>();
    assert_eq!(echo_calls.len(), 2);
    assert!(echo_calls[0].calls(echo_calls[1]));
    assert_eq!(echo_calls[1].address, echo_target_address);

    let mut wrong_expected = echo_inputs.clone();
    wrong_expected.insert("noctium_result_1".into(), bytes_value(substitute));
    let wrong_expected_execution = prepare_echo_caller(&wrong_expected)?;
    exact::refused(
        assemble_echo(&wrong_expected_execution, &echo_target_execution),
        "contract claim has no matching later call in this intent",
    );

    let mut wrong_argument = echo_inputs;
    wrong_argument.insert("argument".into(), bytes_value(substitute));
    let wrong_argument_execution = prepare_echo_caller(&wrong_argument)?;
    exact::refused(
        assemble_echo(&wrong_argument_execution, &echo_target_execution),
        "contract claim has no matching later call in this intent",
    );
    Ok(())
}
