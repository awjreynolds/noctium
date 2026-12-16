// Both approval and delegated burn start from two registered accounts and
// twelve swept tokens. The replay driver embeds its freshly emitted artifacts.
fn approval_start(
    dir: &std::path::Path,
    owner_secret: &[u8; 32],
    spender_secret: &[u8; 32],
    owner_encryption: &[u8; 32],
    spender_encryption: &[u8; 32],
) -> anyhow::Result<ChargedState<Db>> {
    let owner = account_id(owner_secret);
    let spender = account_id(spender_secret);
    let owner_pk = EmbeddedGroupAffine::generator() * encryption_scalar(owner_encryption);
    let spender_pk = EmbeddedGroupAffine::generator() * encryption_scalar(spender_encryption);
    let plan = generated_plan(dir, "registerWithKey");
    let mut state = initial_state(&plan);
    for (attempt, id, secret, encryption, pk) in [
        (1, owner, owner_secret, owner_encryption, owner_pk),
        (2, spender, spender_secret, spender_encryption, spender_pk),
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
                owner_secret,
                owner_encryption,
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
    owner_call("sweep", sweep, &[], None, 4, &state)
}

// Reuse the accepted witness and change just one registration per check.
fn assert_escrow_key_binding(
    plan: &Plan,
    circuit: &IrSource,
    state: &ChargedState<Db>,
    args: &BTreeMap<String, Json>,
    owner: [u8; 32],
    spender: [u8; 32],
    owner_pk: EmbeddedGroupAffine,
    spender_pk: EmbeddedGroupAffine,
) -> anyhow::Result<()> {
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
        assert_record(plan, state, "encryptionKeys", &id, &coordinates(current));
        assert_record(
            plan,
            &changed,
            "encryptionKeys",
            &id,
            &coordinates(replacement),
        );
        let candidate = prepare(
            plan,
            args,
            &changed,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        let error = check(&candidate, circuit).expect_err(reason);
        assert_eq!(
            error.to_string(),
            "native circuit assertion or preimage check failed",
            "{reason} failed at an unrelated boundary"
        );
    }
    Ok(())
}

#[test]
fn approval_initializes_both_escrow_copies() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "approve");
    let circuit = generated_circuit(&dir, "approve");
    let control = generated_control(&dir, "approve");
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

    let mut state = approval_start(
        &dir,
        &owner_secret,
        &spender_secret,
        &owner_encryption,
        &spender_encryption,
    )?;
    let balance = |snapshot: &ChargedState<Db>| {
        ciphertext_from_fields(&map_record(&plan, snapshot, "balances", &owner), 0)
    };
    let escrow = |snapshot: &ChargedState<Db>| {
        escrow_ciphertexts(&escrow_record(&plan, snapshot, &owner, &spender))
    };
    let identity = EmbeddedGroupAffine::generator() * EmbeddedFr::from(0u64);
    assert_empty_allowance(&allowance_view(&owner, &spender, &state), identity);
    // Ten exceeds the seven liquid tokens after the first approval. Replacing
    // the allowance must refund the old five before reserving the new ten.
    for (attempt, amount, previous, seed) in
        [(5, 5, false, 0x35), (6, 10, true, 0x36), (7, 0, true, 0x37)]
    {
        let available = if previous {
            add_ciphertexts(balance(&state), escrow(&state).1)
        } else {
            balance(&state)
        };
        assert_eq!(decrypt_small(available, owner_scalar, 64), 12);
        let inputs = |value| {
            collect_native_inputs_result(
                "approve",
                &control,
                approve_inputs(&plan, &state, &owner, &spender, spender_pk, value, previous),
                &owner_secret,
                &owner_encryption,
                &[[seed; 32]],
                Some(available),
                attempt,
            )
        };
        if amount == 10 {
            let failure = inputs(13).expect_err("approved more than the refunded balance");
            let status: Json = serde_json::from_str(&failure)?;
            assert_eq!(status["status"], "failed");
            assert_eq!(status["error"]["code"], "execution_rejected");
        }
        let args = inputs(amount).map_err(anyhow::Error::msg)?;
        let execution = prepare(
            &plan,
            &args,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["caller"], bytes(&owner));
        if amount == 10 {
            assert_escrow_key_binding(
                &plan, &circuit, &state, &args, owner, spender, owner_pk, spender_pk,
            )?;
            assert_rejects_previous_owner_mismatch(
                &plan,
                &circuit,
                &args,
                &state,
                escrow(&state).1,
                owner_pk,
            );
        }
        let after = &execution.after.state;
        let (spent, owned, memo) = escrow(after);
        assert_eq!(decrypt_small(spent, spender_scalar, 64), amount);
        assert_eq!(decrypt_small(owned, owner_scalar, 64), amount);
        assert_eq!(decrypt_owner_memo(memo, owner_scalar, 64), amount);
        assert_eq!(decrypt_small(balance(after), owner_scalar, 64), 12 - amount);
        assert_eq!(view("totalSupply", None, after)["supply"], "12");
        assert_eq!(
            map_record(&plan, after, "balances", &spender),
            map_record(&plan, &state, "balances", &spender)
        );
        state = execution.after.state.clone();
    }
    Ok(())
}
