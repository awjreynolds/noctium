use super::*;
use ledger::structure::INITIAL_PARAMETERS;
use transient_crypto::curve::Fr;

fn bytes32(value: HashOutput) -> Json {
    json!({"kind":"bytes", "values":value.0})
}

#[test]
fn ledger_caller_guard_accepts_only_the_parent_in_the_call_forest() {
    use crate::{check, prepare, prepare_with_context, refusal::refused};
    use coin_structure::coin::{PublicAddress, UserAddress};

    let child_plan: Plan = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/contract-caller/321/ProtectedCallee.move.impact.json"
    ))
    .unwrap();
    let child_circuit = crate::load_circuit(
        include_bytes!("../../../tests/fixtures/contract-caller/321/ProtectedCallee.move.zkir")
            .as_slice(),
    )
    .unwrap();
    let mut parent_plan: Plan = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/contract-caller/321/ForwardingCaller.forward.impact.json"
    ))
    .unwrap();
    let parent_circuit = crate::load_circuit(
        include_bytes!("../../../tests/fixtures/contract-caller/321/ForwardingCaller.forward.zkir")
            .as_slice(),
    )
    .unwrap();
    let parent = ContractAddress(HashOutput([21; 32]));
    let child = ContractAddress(HashOutput([22; 32]));
    let wrong_parent = ContractAddress(HashOutput([23; 32]));
    let child_state = |enforce, balance| {
        create_state(
            &child_plan,
            &BTreeMap::from([
                ("permitted".into(), bytes32(parent.0)),
                ("enforce".into(), json!(enforce)),
                ("balance".into(), json!(balance)),
            ]),
        )
        .unwrap()
    };
    let child_initial = child_state(true, "10");
    let query = |caller: Option<PublicAddress>| {
        let mut context = QueryContext::new(child_initial.clone(), child);
        context.call_context.caller = caller;
        context
    };
    let child_inputs = BTreeMap::from([("amount".into(), json!("3"))]);
    for imposter in [
        None,
        Some(PublicAddress::User(UserAddress(parent.0))),
        Some(PublicAddress::Contract(wrong_parent)),
    ] {
        refused(
            prepare_with_context(
                &child_plan,
                &child_inputs,
                query(imposter),
                &INITIAL_PARAMETERS,
            ),
            "required contract caller mismatch",
        );
    }
    let claimed_child = query(Some(PublicAddress::Contract(parent)));
    let execution = prepare_with_context(
        &child_plan,
        &child_inputs,
        claimed_child.clone(),
        &INITIAL_PARAMETERS,
    )
    .unwrap();
    check(&execution, &child_circuit).unwrap();
    assert_eq!(execution.after.state, child_state(true, "13"));
    let inactive = prepare(
        &child_plan,
        &child_inputs,
        &child_state(false, "10"),
        &INITIAL_PARAMETERS,
        child,
    )
    .unwrap();
    check(&inactive, &child_circuit).unwrap();
    assert_eq!(
        inactive
            .activity_schedule
            .iter()
            .filter_map(|count| *count)
            .collect::<Vec<_>>(),
        [1, 4, 10]
    );

    let child_call = || CheckedNativeCall {
        execution: &execution,
        circuit: &child_circuit,
        initial_context: claimed_child.clone(),
        entry_point: EntryPointBuf(b"move".to_vec()),
        communication_commitment_rand: Fr::from(101u64),
    };
    let assemble = |calls: &[CheckedNativeCall<'_>]| {
        assemble_checked_calls(calls, &INITIAL_PARAMETERS, 1_800_000_000, &mut OsRng)
    };
    refused(
        assemble(&[child_call()]),
        "supplied caller context does not match the contract call forest",
    );
    let data = create_state(
        &parent_plan,
        &BTreeMap::from([("marker".into(), json!("0"))]),
    )
    .unwrap();
    let inputs = BTreeMap::from([
        ("target".into(), bytes32(child.0)),
        ("enabled".into(), json!(true)),
        ("amount".into(), json!("3")),
    ]);
    assert_eq!(
        prepare(&parent_plan, &inputs, &data, &INITIAL_PARAMETERS, parent)
            .err()
            .unwrap()
            .to_string(),
        "typed call requires continuation preparation"
    );
    assert_eq!(parent_plan.continuations.len(), 1);
    let site = parent_plan.continuations.remove(0);
    site.validate(&parent_plan, &inputs).unwrap();
    assert_eq!(site.layout.method, "move");
    assert_eq!(site.wires.len(), 1);
    for actual in [parent, wrong_parent] {
        let context = QueryContext::new(data.clone(), actual);
        let mut cursor = PreparationCursor::from_context(
            &parent_plan,
            &inputs,
            context.clone(),
            &INITIAL_PARAMETERS,
            true,
        )
        .unwrap();
        while !claims(&parent_plan.operations[cursor.next_operation]) {
            assert!(matches!(
                cursor.step().unwrap(),
                PreparationStep::Operation { .. }
            ));
        }
        assert!(
            evaluate(&site.guard, &cursor.env)
                .unwrap()
                .boolean()
                .unwrap()
        );
        assert_eq!(
            evaluate(&site.target, &cursor.env).unwrap().public_json(),
            bytes32(child.0)
        );
        assert_eq!(site.arguments.len(), 1);
        assert_eq!(
            evaluate(&site.arguments[0], &cursor.env)
                .unwrap()
                .public_json(),
            child_inputs["amount"]
        );
        let checked = child_call();
        cursor
            .supply_inputs(&BTreeMap::from([
                (
                    site.opening.clone(),
                    json!(field_decimal(checked.communication_commitment_rand)),
                ),
                (
                    site.wires[0].clone(),
                    checked.execution.returns_json()["result"].clone(),
                ),
            ]))
            .unwrap();
        let forwarded = finish_preparation(cursor).unwrap();
        assert_eq!(forwarded.returns_json()["result"], json!("13"));
        check(&forwarded, &parent_circuit).unwrap();
        let parent_call = CheckedNativeCall {
            execution: &forwarded,
            circuit: &parent_circuit,
            initial_context: context,
            entry_point: EntryPointBuf(b"forward".to_vec()),
            communication_commitment_rand: Fr::from(73u64),
        };
        let forest = assemble(&[parent_call, checked]);
        if actual == parent {
            forest.unwrap();
        } else {
            assert_eq!(
                forest.err().unwrap().to_string(),
                "supplied caller context does not match the contract call forest"
            );
        }
    }
}
