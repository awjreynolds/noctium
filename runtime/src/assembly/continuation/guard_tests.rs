use super::*;
use crate::plan::continuation::Field;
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
        let Arguments::Ordered(arguments) = site.evaluate_arguments(&cursor.env).unwrap() else {
            panic!("a scalar call has no argument record")
        };
        assert_eq!(arguments.len(), 1);
        assert_eq!(arguments[0].public_json(), child_inputs["amount"]);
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

#[test]
fn grouped_result_layout_digest_and_private_suffix_are_ordered() -> Result<()> {
    let mut plan: Plan = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/contract-caller/321/ForwardingCaller.forward.impact.json"
    ))?;
    let mut site = plan.continuations.remove(0);
    let inputs = BTreeMap::from([
        ("target".into(), bytes32(HashOutput([22; 32]))),
        ("enabled".into(), json!(true)),
        ("amount".into(), json!("7")),
    ]);
    site.validate(&plan, &inputs)?;
    let layout = json!({
        "interface":"Payment", "method":"pay",
        "parameters":[{"name":"requested","type":"UIntRange<256>"}],
        "resultGroup":"receipt",
        "returns":[{"name":"amount","type":"UIntRange<256>"},{"name":"approved","type":"Bool"}]
    });
    site.layout = serde_json::from_value(layout.clone())?;
    site.interface_digest = crate::artifacts::digest(&serde_json::to_vec(&layout)?);
    assert_eq!(
        site.interface_digest,
        "d357a6e39bc3e8e270d4b7369972e05d8f077747e8a0073d4190fb59b36cfc43"
    );
    plan.circuit.inputs.last_mut().unwrap().ty = "UIntRange<256>".into();
    site.wires.push("noctium_result_2".into());
    plan.circuit.inputs.push(serde_json::from_value(json!({
        "name":"noctium_result_2","visibility":"private","type":"Bool"
    }))?);
    site.validate(&plan, &inputs)?;
    use crate::refusal::refused;
    let rejects = |changed| {
        let mut candidate = site.clone();
        candidate.layout = serde_json::from_value(changed).unwrap();
        refused(
            candidate.validate(&plan, &inputs),
            "invalid call continuation",
        );
    };
    let malformed = |changed, reason: &str| {
        refused(
            serde_json::from_value::<crate::plan::continuation::Layout>(changed),
            reason,
        );
    };
    for (key, value) in layout.as_object().unwrap() {
        let mut missing = layout.clone();
        missing.as_object_mut().unwrap().remove(key);
        if key == "resultGroup" {
            rejects(missing);
        } else {
            malformed(missing, &format!("missing field `{key}`"));
        }
        let mut changed = layout.clone();
        changed[key] = json!("other");
        if let Some(items) = value.as_array() {
            malformed(changed, "expected a sequence");
            for (index, item) in items.iter().enumerate() {
                let mut missing = layout.clone();
                missing[key].as_array_mut().unwrap().remove(index);
                rejects(missing);
                let mut extra = layout.clone();
                extra[key]
                    .as_array_mut()
                    .unwrap()
                    .insert(index, item.clone());
                rejects(extra);
                for member in item.as_object().unwrap().keys() {
                    let mut missing = layout.clone();
                    missing[key][index].as_object_mut().unwrap().remove(member);
                    malformed(missing, &format!("missing field `{member}`"));
                    let mut changed = layout.clone();
                    changed[key][index][member] = json!("other");
                    rejects(changed);
                }
                let mut extra = layout.clone();
                extra[key][index]["extra"] = json!(true);
                malformed(extra, "unknown field `extra`");
            }
        } else {
            rejects(changed);
        }
    }
    let mut extra = layout.clone();
    extra["extra"] = json!(true);
    malformed(extra, "unknown field `extra`");
    for index in 0..site.wires.len() {
        let mut altered = site.clone();
        altered.wires[index] = site.opening.clone();
        refused(
            altered.validate(&plan, &inputs),
            "invalid call continuation",
        );
        let mut altered = site.clone();
        altered.wires.remove(index);
        refused(
            altered.validate(&plan, &inputs),
            "invalid call continuation",
        );
        let mut altered = site.clone();
        altered.wires.insert(index, "extra".into());
        refused(
            altered.validate(&plan, &inputs),
            "invalid call continuation",
        );
    }
    site.wires.reverse();
    refused(
        site.validate(&plan, &inputs),
        "caller inputs must exclude continuation wires",
    );
    Ok(())
}

#[test]
fn grouped_result_skips_opaque_string_without_resolving_child() -> Result<()> {
    let mut plan: Plan = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/contract-caller/321/ForwardingCaller.forward.impact.json"
    ))?;
    let mut site = plan.continuations.remove(0);
    site.layout.result_group = Some("receipt".into());
    site.layout.returns.push(Field {
        name: "message".into(),
        ty: "OpaqueString".into(),
        nominal: None,
    });
    site.wires.push("message_wire".into());
    site.interface_digest = crate::artifacts::digest(&serde_json::to_vec(&site.layout)?);
    plan.circuit.inputs.push(crate::Input {
        name: "message_wire".into(),
        ty: "OpaqueString".into(),
        visibility: "private".into(),
    });
    let inputs = BTreeMap::from([
        ("target".into(), bytes32(HashOutput([22; 32]))),
        ("enabled".into(), json!(false)),
        ("amount".into(), json!("7")),
    ]);
    site.validate(&plan, &inputs)?;
    let data = create_state(&plan, &BTreeMap::from([("marker".into(), json!("0"))]))?;
    let mut cursor = PreparationCursor::from_context(
        &plan,
        &inputs,
        QueryContext::new(data, ContractAddress(HashOutput([21; 32]))),
        &INITIAL_PARAMETERS,
        true,
    )?;
    while !claims(&plan.operations[cursor.next_operation]) {
        assert!(matches!(cursor.step()?, PreparationStep::Operation { .. }));
    }
    let (additions, child) = resume_site(&site, &cursor.env, |_| -> Result<()> {
        panic!("resolved skipped child")
    })?;
    assert!(child.is_none());
    cursor.supply_inputs(&additions.0)?;
    assert_eq!(
        cursor.env["message_wire"],
        Value::OpaqueString(String::new())
    );
    assert_eq!(
        finish_preparation(cursor)?.returns_json()["result"],
        json!("0")
    );
    Ok(())
}
