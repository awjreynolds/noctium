// The temporary token driver embeds the same fresh artifacts used by this test.
#[test]
fn delegated_burn_checks_spender_escrow_and_supply() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "burnFrom");
    let circuit = generated_circuit(&dir, "burnFrom");
    let control = generated_control(&dir, "burnFrom");
    let owner_secret = [17u8; 32];
    let spender_secret = [18u8; 32];
    let owner_encryption = [7u8; 32];
    let spender_encryption = [8u8; 32];
    let owner = account_id(&owner_secret);
    let spender = account_id(&spender_secret);
    let owner_scalar = encryption_scalar(&owner_encryption);
    let spender_scalar = encryption_scalar(&spender_encryption);
    let owner_pk = EmbeddedGroupAffine::generator() * owner_scalar;
    let spender_pk = EmbeddedGroupAffine::generator() * spender_scalar;
    let mut state = initial_state(&generated_plan(&dir, "registerWithKey"));
    for (attempt, id, secret, encryption, pk) in [
        (1, owner, &owner_secret, &owner_encryption, owner_pk),
        (2, spender, &spender_secret, &spender_encryption, spender_pk),
    ] {
        let inputs = BTreeMap::from([
            ("accountId".into(), bytes(&id)),
            ("pk".into(), point_json(pk)),
        ]);
        state = run_entry(
            "registerWithKey",
            inputs,
            secret,
            encryption,
            &[],
            None,
            attempt,
            &state,
        )
        .map_err(anyhow::Error::msg)?
        .0;
    }
    let owner_ct = |snapshot: &ChargedState<Db>, name: &str| {
        ciphertext_from_fields(&map_record(&plan, snapshot, name, &owner), 0)
    };
    let owner_call =
        |entry: &str, inputs, seeds: &[[u8; 32]], balance, attempt, snapshot: &ChargedState<Db>| {
            run_entry(
                entry,
                inputs,
                &owner_secret,
                &owner_encryption,
                seeds,
                balance,
                attempt,
                snapshot,
            )
            .map(|result| result.0)
            .map_err(anyhow::Error::msg)
        };
    let mut mint = BTreeMap::from([
        ("recipient".into(), bytes(&owner)),
        ("recipientPk".into(), point_json(owner_pk)),
        ("value".into(), json!("12")),
        ("epoch".into(), json!("1")),
    ]);
    insert_ciphertext_inputs(&mut mint, "previous", owner_ct(&state, "pending"));
    state = owner_call("mint", mint, &[[0x31; 32]], None, 3, &state)?;
    let mut sweep = BTreeMap::from([("accountId".into(), bytes(&owner))]);
    insert_ciphertext_inputs(&mut sweep, "balance", owner_ct(&state, "balances"));
    insert_ciphertext_inputs(&mut sweep, "pending", owner_ct(&state, "pending"));
    state = owner_call("sweep", sweep, &[], None, 4, &state)?;
    state = owner_call(
        "approve",
        approve_inputs(&plan, &state, &owner, &spender, spender_pk, 5, false),
        &[[0x35; 32]],
        Some(owner_ct(&state, "balances")),
        5,
        &state,
    )?;
    let balance = owner_ct(&state, "balances");
    let escrow = |snapshot: &ChargedState<Db>| {
        escrow_ciphertexts(&escrow_record(&plan, snapshot, &owner, &spender))
    };
    let (spender_ct, owner_ct, memo) = escrow(&state);
    assert_eq!(decrypt_small(balance, owner_scalar, 64), 7);
    assert_eq!(decrypt_small(spender_ct, spender_scalar, 64), 5);
    assert_eq!(decrypt_small(owner_ct, owner_scalar, 64), 5);
    assert_eq!(decrypt_owner_memo(memo, owner_scalar, 64), 5);
    assert_eq!(view("totalSupply", None, &state)["supply"], "12");

    let seed = [0x39; 32];
    let inputs = |amount, epoch| {
        collect_native_inputs_result(
            "burnFrom",
            &control,
            escrow_spend_inputs(&plan, &state, &owner, &spender, owner_pk, amount, epoch),
            &spender_secret,
            &spender_encryption,
            &[seed],
            Some(spender_ct),
            6,
        )
    };
    let execute = |candidate: &Plan, args: &BTreeMap<String, Json>, snapshot: &ChargedState<Db>| {
        prepare(
            candidate,
            args,
            snapshot,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    // Supply and the owner's liquid balance both exceed the escrow limit.
    let failure = inputs(6, 1).expect_err("escrow overspend passed witness collection");
    let status: Json = serde_json::from_str(&failure)?;
    assert_eq!(status["status"], "failed");
    assert_eq!(status["error"]["code"], "execution_rejected");
    for amount in [0, 2, 5] {
        let args = inputs(amount, 1).map_err(anyhow::Error::msg)?;
        let execution = execute(&plan, &args, &state)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["caller"], bytes(&spender));
        let after = &execution.after.state;
        let (spent, owned, memo) = escrow(after);
        assert_eq!(decrypt_small(spent, spender_scalar, 64), 5 - amount);
        assert_eq!(decrypt_small(owned, owner_scalar, 64), 5 - amount);
        assert_eq!(decrypt_owner_memo(memo, owner_scalar, 64), 5 - amount);
        assert_eq!(
            view("totalSupply", None, after)["supply"],
            (12 - amount).to_string()
        );
        assert_eq!(
            escrow_spend_epoch_record(&plan, after, &owner, &spender),
            vec![Fr::from(1u64)]
        );
        for map in ["balances", "pending"] {
            for account in [&owner, &spender] {
                assert_eq!(
                    map_record(&plan, after, map, account),
                    map_record(&plan, &state, map, account)
                );
            }
        }
        if amount == 2 {
            assert_rejects_spend_overspend(&plan, &circuit, &args, &state, 6);
            let reject = |candidate: &noctium_runtime::Execution, reason: &str| {
                let error = check(candidate, &circuit).expect_err(reason);
                assert_eq!(
                    error.to_string(),
                    "native circuit assertion or preimage check failed",
                    "{reason} failed at an unrelated boundary"
                );
            };
            // Each mutation starts from the accepted spender witness.
            for (input, expected, replacement) in [
                ("$helper9", spender_secret, owner_secret),
                ("$helper11", spender_encryption, owner_encryption),
            ] {
                let mut changed = args.clone();
                assert_eq!(
                    changed.insert(input.into(), bytes(&replacement)),
                    Some(bytes(&expected))
                );
                reject(&execute(&plan, &changed, &state)?, input);
            }

            // Keep both IDs, escrow and witness fixed. Change only the
            // key stored at that ID to another registered, valid curve point.
            let StateValue::Array(root) = state.get_ref() else {
                panic!("expected root array")
            };
            let key_slot = plan
                .state
                .iter()
                .position(|slot| slot.name == "encryptionKeys")
                .unwrap();
            let StateValue::Map(keys) = root.get(key_slot).unwrap() else {
                panic!("expected key map")
            };
            assert_ne!(coordinates(spender_pk), coordinates(owner_pk));
            for (id, other, current, replacement, reason) in [
                (
                    spender,
                    owner,
                    spender_pk,
                    owner_pk,
                    "mismatched registered spender key",
                ),
                (
                    owner,
                    spender,
                    owner_pk,
                    spender_pk,
                    "mismatched registered owner key",
                ),
            ] {
                let record = (*keys.get(&AlignedValue::from(other)).unwrap()).clone();
                let changed_keys = StateValue::Map(keys.insert(id.into(), record));
                let changed = ChargedState::new(StateValue::Array(
                    root.insert(key_slot, changed_keys).unwrap(),
                ));
                assert_record(&plan, &state, "encryptionKeys", &id, &coordinates(current));
                assert_record(
                    &plan,
                    &changed,
                    "encryptionKeys",
                    &id,
                    &coordinates(replacement),
                );
                reject(&execute(&plan, &args, &changed)?, reason);
            }

            // Keep the approved witness and both map keys. Replace one stored
            // point at a time with its counterpart from the other ciphertext.
            let escrow_slot = plan
                .state
                .iter()
                .position(|slot| slot.name == "escrow")
                .unwrap();
            let StateValue::Map(owners) = root.get(escrow_slot).unwrap() else {
                panic!("expected escrow owner map")
            };
            let StateValue::Map(spenders) = &*owners.get(&AlignedValue::from(owner)).unwrap()
            else {
                panic!("expected escrow spender map")
            };
            let StateValue::Cell(record) = &*spenders.get(&AlignedValue::from(spender)).unwrap()
            else {
                panic!("expected escrow cell")
            };
            let original = escrow_record(&plan, &state, &owner, &spender);
            for (offset, source, reason) in [
                (0, 4, "mismatched spender C1"),
                (2, 6, "mismatched spender C2"),
                (4, 0, "mismatched owner C1"),
                (6, 2, "mismatched owner C2"),
            ] {
                let mut replaced = (**record).clone();
                replaced.value.0[offset..offset + 2]
                    .clone_from_slice(&record.value.0[source..source + 2]);
                let cell = StateValue::Cell(storage::arena::Sp::new(replaced));
                let child = StateValue::Map(spenders.insert(spender.into(), cell));
                let tree = StateValue::Map(owners.insert(owner.into(), child));
                let changed =
                    ChargedState::new(StateValue::Array(root.insert(escrow_slot, tree).unwrap()));
                let mut expected = original.clone();
                expected.copy_within(source..source + 2, offset);
                assert_ne!(original, expected);
                assert_eq!(escrow_record(&plan, &changed, &owner, &spender), expected);
                reject(&execute(&plan, &args, &changed)?, reason);
            }

            let mut owner_return = plan.clone();
            owner_return.returns[0].expression = noctium_runtime::Expr::Reference {
                name: "fromAddress".into(),
            };
            let changed = execute(&owner_return, &args, &state)?;
            assert_ne!(owner, spender);
            assert_eq!(changed.returns_json()["caller"], bytes(&owner));
            reject(&changed, "owner returned instead of spender");

            let skipped = inputs(amount, 2).map_err(anyhow::Error::msg)?;
            reject(&execute(&plan, &skipped, &state)?, "skipped spend epoch");
        }
    }
    Ok(())
}
