use super::*;

#[test]
fn inactive_reads_bind_typed_defaults_without_reading_storage_or_keys() -> Result<()> {
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion": 2, "entrypoint": "inspect",
        "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
        "state": [
            {"name":"flag","kind":{"cell":"Bool"}},
            {"name":"count","kind":{"tree":{"counter":true}}},
            {"name":"slots","kind":{"map":["Native","UIntRange<65536>"]}},
            {"name":"members","kind":{"tree":{"set":"Native"}}}
        ],
        "operations": [], "reads": []
    }))?;
    let key = Expr::Reference {
        name: "missing".into(),
    };
    for (step, expected) in [
        (
            ConstructorStep::Read {
                state: "flag".into(),
                destination: "v".into(),
            },
            Value::Bool(false),
        ),
        (
            ConstructorStep::Read {
                state: "count".into(),
                destination: "v".into(),
            },
            Value::UInt {
                number: 0u8.into(),
                maximum: u64::MAX.into(),
            },
        ),
        (
            ConstructorStep::Lookup {
                state: "slots".into(),
                destination: "v".into(),
                key: key.clone(),
            },
            Value::UInt {
                number: 0u8.into(),
                maximum: u16::MAX.into(),
            },
        ),
        (
            ConstructorStep::Member {
                state: "slots".into(),
                destination: "v".into(),
                key: key.clone(),
            },
            Value::Bool(false),
        ),
        (
            ConstructorStep::Member {
                state: "members".into(),
                destination: "v".into(),
                key,
            },
            Value::Bool(false),
        ),
    ] {
        let mut bindings = crate::Environment::new();
        step.apply(&plan, &mut [], &mut bindings, false)?;
        assert_eq!(bindings["v"], expected);
        crate::refusal::refused(
            step.apply(&plan, &mut [], &mut bindings, false),
            "duplicate constructor read binding",
        );
    }
    Ok(())
}

#[test]
fn ordered_steps_reject_underflow_missing_keys_and_false_assertions() -> Result<()> {
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion": 2, "entrypoint": "inspect",
        "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
        "state": [{"name":"count","kind":{"tree":{"counter":true}}},
            {"name":"slots","kind":{"map":["Native","Native"]}}],
        "operations": [], "reads": []
    }))?;
    let state = create_state(
        &plan,
        &BTreeMap::from([("count".into(), json!("0")), ("slots".into(), json!([]))]),
    )?;
    let env = crate::Environment::from_iter([
        (
            "amount".into(),
            Value::UInt {
                number: 1u32.into(),
                maximum: u32::MAX.into(),
            },
        ),
        ("key".into(), input_value("Native", &json!("8"))?),
        ("bad".into(), Value::Bool(false)),
    ]);
    let check = |effect, expected| {
        crate::refusal::refused(
            apply_ordered_actions(
                &plan,
                &[ConstructorAction::Step {
                    effect,
                    guard: None,
                }],
                &env,
                state.clone(),
            ),
            expected,
        )
    };
    check(
        ConstructorStep::Decrement {
            state: "count".into(),
            amount: Expr::Reference {
                name: "amount".into(),
            },
        },
        "constructor Counter underflow",
    );
    check(
        ConstructorStep::Lookup {
            state: "slots".into(),
            key: Expr::Reference { name: "key".into() },
            destination: "n".into(),
        },
        "constructor lookup missing key",
    );
    check(
        ConstructorStep::Require {
            condition: Expr::Reference { name: "bad".into() },
        },
        "constructor assertion failed",
    );
    Ok(())
}

#[test]
fn historic_inserts_keep_prior_roots_and_the_highest_cursor() -> Result<()> {
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion": 2, "entrypoint": "inspect",
        "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
        "state": [{"name":"history","kind":{"merkleTree":3,"historic":true}}],
        "operations": [], "reads": []
    }))?;
    let state = create_state(&plan, &BTreeMap::from([("history".into(), json!([]))]))?;
    let insert = |index: Option<&str>| ConstructorAction::MerkleInsert {
        state: "history".into(),
        hash: Expr::Reference {
            name: "hash".into(),
        },
        index: index.map(|name| Expr::Reference { name: name.into() }),
    };
    let position = |n: u64| Value::UInt {
        number: n.into(),
        maximum: u64::MAX.into(),
    };
    let mut env = crate::Environment::from_iter([
        ("hash".into(), Value::Bytes(vec![7; 32])),
        ("high".into(), position(6)),
        ("low".into(), position(1)),
    ]);
    let actions = [insert(Some("high")), insert(Some("low")), insert(None)];
    let full = apply_ordered_actions(&plan, &actions, &env, state.clone())?;
    let slots = split_root(full.get_ref(), 1)?;
    let (_, count, roots) = crate::native_state::merkle_tree_parts(&slots[0], 3, true)?;
    assert_eq!(count, 8);
    assert_eq!(roots.unwrap().iter().count(), 4);
    crate::refusal::refused(
        apply_ordered_actions(&plan, &[insert(None)], &env, full),
        "MerkleTree insertion exceeds capacity",
    );
    env.insert("hash".into(), Value::Bytes(vec![7; 31]));
    crate::refusal::refused(
        apply_ordered_actions(&plan, &actions, &env, state),
        "MerkleTree insertion requires Bytes32",
    );
    Ok(())
}

#[test]
fn implicit_constructor_rejects_even_a_complete_storage_image() -> Result<()> {
    let mut plan: Plan =
        serde_json::from_str(include_str!("../../tests/fixtures/unsigned/plan.json"))?;
    let values = BTreeMap::from([("total".into(), json!("0"))]);
    let expected = create_state(&plan, &values)?;
    for constructor in [None, Some(Default::default())] {
        plan.constructor = constructor;
        assert_eq!(deployment_state(&plan, &BTreeMap::new())?, expected);
        crate::refusal::refused(
            deployment_state(&plan, &values),
            "constructor argument schema mismatch",
        );
    }
    Ok(())
}

#[test]
fn changing_an_eight_byte_cell_requires_an_unsealed_slot() {
    let mut plan: Plan = serde_json::from_value(json!({
        "schemaVersion": 2, "entrypoint": "write",
        "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
        "state": [{"name": "count", "kind": {"cell": "UIntRange<18446744073709551616>"}}],
        "operations": [], "reads": []
    }))
    .unwrap();
    let state = |n: u64| {
        ChargedState::new(join_root(vec![StateValue::Cell(Sp::new(
            AlignedValue::from(n),
        ))]))
    };
    let (before, after) = (state(1), state(2));
    check_sealed_state(&plan, &before, &after).unwrap();
    plan.state[0].sealed = true;
    check_sealed_state(&plan, &before, &before).unwrap();
    assert_eq!(
        check_sealed_state(&plan, &before, &after)
            .unwrap_err()
            .to_string(),
        "entrypoint changed sealed state cell"
    );
}

#[test]
fn storage_width_precedes_default_and_inactive_read_materialization() {
    for length in [1024, 1025, 16_777_216] {
        let ty = format!("Bytes<{length}>");
        for kind in [json!({"cell": ty}), json!({"tree": {"scalar": ty}})] {
            let decl = StateDecl {
                name: "payload".into(),
                kind,
                sealed: false,
            };
            let value = default_value(&decl);
            if length == 1024 {
                assert_eq!(value.unwrap()["values"].as_array().unwrap().len(), length);
            } else {
                assert_eq!(
                    value.unwrap_err().to_string(),
                    "ledger byte type exceeds the storage limit"
                );
            }
        }
        let inactive = crate::value::inactive_read_value(&ty);
        if length == 1024 {
            assert!(matches!(inactive, Ok(Value::Bytes(bytes)) if bytes.len() == length));
        } else {
            assert!(inactive.is_err_and(
                |error| error.to_string() == "ledger byte type exceeds the storage limit"
            ));
        }
    }
}

#[test]
fn set_member_and_remove_check_the_key_before_storage() -> Result<()> {
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion": 2, "entrypoint": "inspect",
        "circuit": {"inputs": [], "sharedBindings": [], "outputs": []},
        "state": [{"name":"members","kind":{"tree":{"set":"Native"}}}],
        "operations": [], "reads": []
    }))?;
    let key = Expr::Reference { name: "key".into() };
    let member = ConstructorStep::Member {
        state: "members".into(),
        key: key.clone(),
        destination: "present".into(),
    };
    let remove = ConstructorStep::Remove {
        state: "members".into(),
        key: key.clone(),
    };
    let mut bindings = crate::Environment::new();
    for step in [&member, &remove] {
        let mut slots = [StateValue::Null];
        bindings.insert("key".into(), Value::Bool(false));
        crate::refusal::refused(
            step.apply(&plan, &mut slots, &mut bindings, true),
            "constructor nested Map key type mismatch",
        );
        bindings.insert("key".into(), input_value("Native", &json!("7"))?);
        crate::refusal::refused(
            step.apply(&plan, &mut slots, &mut bindings, true),
            "constructor expected a collection",
        );
    }
    let mut slots = [StateValue::Map(HashMap::new())];
    ConstructorStep::Insert {
        state: "members".into(),
        key,
    }
    .apply(&plan, &mut slots, &mut bindings, true)?;
    member.apply(&plan, &mut slots, &mut bindings, true)?;
    assert_eq!(bindings.remove("present"), Some(Value::Bool(true)));
    remove.apply(&plan, &mut slots, &mut bindings, true)?;
    member.apply(&plan, &mut slots, &mut bindings, true)?;
    assert_eq!(bindings["present"], Value::Bool(false));
    Ok(())
}
