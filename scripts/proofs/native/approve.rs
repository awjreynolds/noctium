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
    circuit: &CheckedCircuit,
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

    let state = approval_start(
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
    let check_balances = |snapshot: &ChargedState<Db>, allowance: u64, supply: u64| {
        let (spent, owned, memo) = escrow(snapshot);
        assert_eq!(decrypt_small(spent, spender_scalar, 64), allowance);
        assert_eq!(decrypt_small(owned, owner_scalar, 64), allowance);
        assert_eq!(decrypt_owner_memo(memo, owner_scalar, 64), allowance);
        assert_eq!(
            decrypt_small(balance(snapshot), owner_scalar, 64),
            supply - allowance
        );
        let (getter, unchanged) =
            run_generated_view(&dir, "totalSupply", BTreeMap::new(), snapshot).unwrap();
        assert!(unchanged, "totalSupply changed the escrow history state");
        assert_eq!(getter["supply"], supply.to_string());
    };
    let approve = |state: &ChargedState<Db>,
                   amount: u64,
                   previous: bool,
                   supply: u64,
                   seed: u8,
                   attempt: u64|
     -> anyhow::Result<(ChargedState<Db>, BTreeMap<String, Json>)> {
        let available = if previous {
            add_ciphertexts(balance(state), escrow(state).1)
        } else {
            balance(state)
        };
        assert_eq!(decrypt_small(available, owner_scalar, 64), supply);
        let inputs = |value| {
            collect_native_inputs_result(
                "approve",
                &control,
                approve_inputs(&plan, state, &owner, &spender, spender_pk, value, previous),
                &owner_secret,
                &owner_encryption,
                &[[seed; 32]],
                Some(available),
                attempt,
            )
        };
        let failure = inputs(supply + 1).expect_err("approved more than the refunded balance");
        let status: Json = serde_json::from_str(&failure)?;
        assert_eq!(status["status"], "failed");
        assert_eq!(status["error"]["code"], "execution_rejected");
        let args = inputs(amount).map_err(anyhow::Error::msg)?;
        let execution = prepare(
            &plan,
            &args,
            state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["caller"], bytes(&owner));
        if amount == 10 {
            assert_escrow_key_binding(
                &plan, &circuit, state, &args, owner, spender, owner_pk, spender_pk,
            )?;
            assert_rejects_previous_owner_mismatch(
                &plan,
                &circuit,
                &args,
                state,
                escrow(state).1,
                owner_pk,
            );
        }
        let after = &execution.after.state;
        check_balances(after, amount, supply);
        assert_eq!(
            map_record(&plan, after, "balances", &spender),
            map_record(&plan, state, "balances", &spender)
        );
        Ok((after.clone(), args))
    };
    // Ten exceeds the seven liquid tokens. The first replacement refunds five.
    let (first, _) = approve(&state, 5, false, 12, 0x35, 5)?;
    let (replaced, original_inputs) = approve(&first, 10, true, 12, 0x36, 6)?;
    approve(&replaced, 0, true, 12, 0x37, 7)?;

    // Branch from the same original approval. Burning two leaves only three
    // refundable tokens and seven liquid tokens. Supply drops to ten.
    let burn_plan = generated_plan(&dir, "burnFrom");
    let (burned, _) = run_entry(
        "burnFrom",
        escrow_spend_inputs(&burn_plan, &first, &owner, &spender, owner_pk, 2, 1),
        &spender_secret,
        &spender_encryption,
        &[[0x39; 32]],
        Some(escrow(&first).0),
        8,
        &first,
    )
    .map_err(anyhow::Error::msg)?;
    check_balances(&burned, 3, 10);
    assert_ciphertext(&plan, &burned, "balances", &owner, balance(&first));

    // The original replacement witness was valid for this same owner,
    // spender, liquid ciphertext and amount, but refunds the stale five.
    let stale = prepare(
        &plan,
        &original_inputs,
        &burned,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    let error = check(&stale, &circuit).expect_err("accepted stale pre-burn allowance");
    assert_eq!(
        error.to_string(),
        "native circuit assertion or preimage check failed"
    );

    let (reserved, _) = approve(&burned, 10, true, 10, 0x3a, 9)?;
    let (cleared, _) = approve(&reserved, 0, true, 10, 0x3b, 10)?;
    for snapshot in [&burned, &reserved, &cleared] {
        assert_eq!(
            escrow_spend_epoch_record(&plan, snapshot, &owner, &spender),
            vec![Fr::from(1u64)]
        );
    }

    // Nine still fits after a second burn, but the first refund witness
    // assumes three refundable tokens instead of the remaining two.
    let (_, prior_nine) = approve(&burned, 9, true, 10, 0x3c, 11)?;
    // Credit memos and the escrow owner memo occupy separate ledger paths.
    let clear_plan = generated_plan(&dir, "clearMemos");
    assert_eq!(memo_records(&clear_plan, &burned, &owner).0, 1);
    let clear = |epoch: &str, attempt| {
        run_entry(
            "clearMemos",
            BTreeMap::from([
                ("accountId".into(), bytes(&owner)),
                ("expectedEpoch".into(), json!(epoch)),
            ]),
            &owner_secret,
            &owner_encryption,
            &[],
            None,
            attempt,
            &burned,
        )
    };
    assert_eq!(
        clear("0", 12).err().as_deref(),
        Some("native circuit assertion or preimage check failed")
    );
    let (cleared_credits, _) = clear("1", 13).map_err(anyhow::Error::msg)?;
    assert_eq!(
        memo_records(&clear_plan, &cleared_credits, &owner),
        (0, Vec::new())
    );
    assert_eq!(
        escrow_record(&plan, &cleared_credits, &owner, &spender),
        escrow_record(&plan, &burned, &owner, &spender)
    );
    for name in ["balances", "pending", "encryptionKeys", "creditEpochs"] {
        assert_eq!(
            map_record(&plan, &cleared_credits, name, &owner),
            map_record(&plan, &burned, name, &owner)
        );
    }
    check_balances(&cleared_credits, 3, 10);
    let still_valid = prepare(
        &plan,
        &prior_nine,
        &cleared_credits,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&still_valid, &circuit)?, still_valid.activity_schedule);
    check_balances(&still_valid.after.state, 9, 10);
    assert_eq!(
        escrow_spend_epoch_record(&plan, &cleared_credits, &owner, &spender),
        vec![Fr::from(1u64)]
    );
    let (twice, _) = run_entry(
        "burnFrom",
        escrow_spend_inputs(&burn_plan, &cleared_credits, &owner, &spender, owner_pk, 1, 2),
        &spender_secret,
        &spender_encryption,
        &[[0x3d; 32]],
        Some(escrow(&cleared_credits).0),
        14,
        &cleared_credits,
    )
    .map_err(anyhow::Error::msg)?;
    check_balances(&twice, 2, 9);
    assert_ciphertext(&plan, &twice, "balances", &owner, balance(&first));
    let stale_nine = prepare(
        &plan,
        &prior_nine,
        &twice,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&stale_nine, &circuit)
            .expect_err("accepted refund from before second burn")
            .to_string(),
        "native circuit assertion or preimage check failed"
    );
    let (renewed, _) = approve(&twice, 9, true, 9, 0x3e, 15)?;
    assert_eq!(
        escrow_spend_epoch_record(&plan, &renewed, &owner, &spender),
        vec![Fr::from(2u64)]
    );
    // Continue with the same owner key. The replacement resets the
    // allowance, but the spend epoch and cumulative supply debit persist.
    let (third, _) = run_entry(
        "burnFrom",
        escrow_spend_inputs(&burn_plan, &renewed, &owner, &spender, owner_pk, 4, 3),
        &spender_secret,
        &spender_encryption,
        &[[0x3f; 32]],
        Some(escrow(&renewed).0),
        16,
        &renewed,
    )
    .map_err(anyhow::Error::msg)?;
    check_balances(&third, 5, 5);
    let (last, mut stale_total) = approve(&third, 1, true, 5, 0x40, 17)?;
    // A request for one fits. Reusing the previous available total does not.
    assert_eq!(
        stale_total.insert("$helper20".into(), json!("9")),
        Some(json!("5"))
    );
    let stale_refund = prepare(
        &plan,
        &stale_total,
        &third,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(
        check(&stale_refund, &circuit)
            .expect_err("accepted stale available total across renewals")
            .to_string(),
        "native circuit assertion or preimage check failed"
    );
    assert_eq!(
        escrow_spend_epoch_record(&plan, &last, &owner, &spender),
        vec![Fr::from(3u64)]
    );
    let amounts = [&first, &burned, &twice, &renewed, &third, &last]
        .map(|snapshot| decrypt_owner_memo(escrow(snapshot).2, owner_scalar, 64));
    assert_eq!(amounts, [5, 3, 2, 9, 5, 1]);
    // The old memo remains readable, but its amount is stale.
    assert_ne!(
        &escrow_record(&plan, &burned, &owner, &spender)[8..11],
        &escrow_record(&plan, &last, &owner, &spender)[8..11]
    );
    Ok(())
}
