// Included in the temporary token driver by replay-token-rewrite-cost.py.

/// A registered owner with a spendable balance of 12. Returns the account, its
/// public key and the state after the first three calls.
fn swept_owner(
    dir: &std::path::Path,
    owner: &[u8; 32],
    secret: &[u8; 32],
) -> anyhow::Result<([u8; 32], EmbeddedGroupAffine, ChargedState<Db>)> {
    let plan = generated_plan(dir, "registerWithKey");
    let account = account_id(owner);
    let pk = EmbeddedGroupAffine::generator() * encryption_scalar(secret);
    let identity = || BTreeMap::from([("accountId".to_string(), bytes(&account))]);
    let ciphertext = |state: &ChargedState<Db>, name: &str| {
        ciphertext_from_fields(&map_record(&plan, state, name, &account), 0)
    };
    let run = |entry: &str, values, seeds: &[[u8; 32]], attempt, state: &ChargedState<Db>| {
        run_generated_entry(dir, entry, values, owner, secret, seeds, attempt, state)
            .map(|answer| answer.0)
            .map_err(anyhow::Error::msg)
    };

    let mut register = identity();
    register.insert("pk".into(), point_json(pk));
    let state = run("registerWithKey", register, &[], 1, &initial_state(&plan))?;
    let mut mint = BTreeMap::from([
        ("recipient".into(), bytes(&account)),
        ("recipientPk".into(), point_json(pk)),
        ("value".into(), json!("12")),
        ("epoch".into(), json!("1")),
    ]);
    insert_ciphertext_inputs(&mut mint, "previous", ciphertext(&state, "pending"));
    let state = run("mint", mint, &[[0x31; 32]], 2, &state)?;
    let mut sweep = identity();
    insert_ciphertext_inputs(&mut sweep, "balance", ciphertext(&state, "balances"));
    insert_ciphertext_inputs(&mut sweep, "pending", ciphertext(&state, "pending"));
    let state = run("sweep", sweep, &[], 3, &state)?;
    Ok((account, pk, state))
}

#[test]
#[ignore = "requires paired token relations in NOCTIUM_TOKEN_REWRITE_DIR"]
fn burn_rewrites_reject_at_the_kept_range_check() -> anyhow::Result<()> {
    let root = std::path::PathBuf::from(std::env::var("NOCTIUM_TOKEN_REWRITE_DIR")?);
    let dir = root.join("default");
    let plan = generated_plan(&dir, "burn");
    let control = generated_control(&dir, "burn");
    let (owner, secret) = ([17u8; 32], [7u8; 32]);
    let (account, _, state) = swept_owner(&dir, &owner, &secret)?;
    let balance = ciphertext_from_fields(&map_record(&plan, &state, "balances", &account), 0);
    let mut burn = BTreeMap::from([("accountId".to_string(), bytes(&account))]);
    burn.insert("value".into(), json!("2"));
    insert_ciphertext_inputs(&mut burn, "balance", balance);
    let inputs = collect_native_inputs_result(
        "burn",
        &control,
        burn,
        &owner,
        &secret,
        &[[0x33; 32]],
        Some(balance),
        5,
    )
    .map_err(anyhow::Error::msg)?;
    let execution = prepare(
        &plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    // The burn amount is the first private input in the emitted relation.
    assert_eq!(execution.preimage.private_transcript[0], Fr::from(2u64));

    // "unchecked" also drops the kept checks, so the range error must disappear there.
    for (mode, checked) in [("before", true), ("default", true), ("unchecked", false)] {
        let circuit = generated_circuit(&root.join(mode), "burn");
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        for (amount, range_error) in [
            (Fr::from(13u64), "is not 248-bit"),
            (Fr::from(u128::MAX) + Fr::from(1u64), "is not 128-bit"),
        ] {
            let mut changed = execution.preimage.clone();
            changed.private_transcript[0] = amount;
            let error = format!("{:?}", changed.check(circuit.as_ir()).unwrap_err());
            assert_eq!(error.contains(range_error), checked, "{mode}: {error}");
            println!("{mode} rejected: {error}");
        }
    }
    Ok(())
}
