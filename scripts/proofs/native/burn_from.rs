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
    let execute = |args: &BTreeMap<String, Json>| {
        prepare(
            &plan,
            args,
            &state,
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
        let execution = execute(&args)?;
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
            let mut wrong_signer = args;
            assert_eq!(
                wrong_signer.insert("$helper9".into(), bytes(&owner_secret)),
                Some(bytes(&spender_secret))
            );
            assert!(
                check(&execute(&wrong_signer)?, &circuit).is_err(),
                "accepted owner secret as spender"
            );
            let skipped = inputs(amount, 2).map_err(anyhow::Error::msg)?;
            assert!(
                check(&execute(&skipped)?, &circuit).is_err(),
                "accepted skipped spend epoch"
            );
        }
    }
    Ok(())
}
