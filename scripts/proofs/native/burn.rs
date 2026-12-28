#[test]
fn direct_burn_checks_spendable_amount_against_larger_supply() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "burn");
    let circuit = generated_circuit(&dir, "burn");
    let control = generated_control(&dir, "burn");
    let owner = [17u8; 32];
    let secret = [7u8; 32];
    let account = account_id(&owner);
    let key = encryption_scalar(&secret);
    let pk = EmbeddedGroupAffine::generator() * key;
    let mut state = initial_state(&generated_plan(&dir, "registerWithKey"));
    let run = |entry: &str, values, seeds: &[[u8; 32]], attempt, snapshot: &ChargedState<Db>| {
        run_generated_entry(
            &dir, entry, values, &owner, &secret, seeds, attempt, snapshot,
        )
        .map(|answer| answer.0)
        .map_err(anyhow::Error::msg)
    };
    let identity = || BTreeMap::from([("accountId".to_string(), bytes(&account))]);
    let mut register = identity();
    register.insert("pk".into(), point_json(pk));
    state = run("registerWithKey", register, &[], 1, &state)?;
    let ciphertext = |snapshot: &ChargedState<Db>, name: &str| {
        ciphertext_from_fields(&map_record(&plan, snapshot, name, &account), 0)
    };
    // Only the first credit becomes spendable. Five more tokens stay pending.
    for (epoch, amount, seed) in [(1, 12, 0x31), (2, 5, 0x32)] {
        let mut mint = BTreeMap::from([
            ("recipient".into(), bytes(&account)),
            ("recipientPk".into(), point_json(pk)),
            ("value".into(), json!(amount.to_string())),
            ("epoch".into(), json!(epoch.to_string())),
        ]);
        insert_ciphertext_inputs(&mut mint, "previous", ciphertext(&state, "pending"));
        state = run("mint", mint, &[[seed; 32]], epoch * 2, &state)?;
        if epoch == 1 {
            let mut sweep = identity();
            insert_ciphertext_inputs(&mut sweep, "balance", ciphertext(&state, "balances"));
            insert_ciphertext_inputs(&mut sweep, "pending", ciphertext(&state, "pending"));
            state = run("sweep", sweep, &[], 3, &state)?;
        }
    }
    let spendable = ciphertext(&state, "balances");
    let pending = ciphertext(&state, "pending");
    assert_eq!(decrypt_small(spendable, key, 64), 12);
    assert_eq!(decrypt_small(pending, key, 64), 5);
    assert_eq!(view("totalSupply", None, &state)["supply"], "17");
    let inputs = |amount: u64, current: Ciphertext, seed: u8| {
        let mut values = identity();
        values.insert("value".into(), json!(amount.to_string()));
        insert_ciphertext_inputs(&mut values, "balance", current);
        collect_native_inputs_result(
            "burn",
            &control,
            values,
            &owner,
            &secret,
            &[[seed; 32]],
            Some(current),
            5,
        )
    };
    let rejected =
        inputs(13, spendable, 0x33).expect_err("pending credit cannot fund an overspend");
    let status: Json = serde_json::from_str(&rejected)?;
    assert_eq!(status["status"], "failed");
    assert_eq!(status["error"]["code"], "execution_rejected");
    let execute = |args: &BTreeMap<String, Json>, snapshot: &ChargedState<Db>| {
        prepare(
            &plan,
            args,
            snapshot,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    };
    let sample = |amount: u64,
                  args: &BTreeMap<String, Json>,
                  before: &ChargedState<Db>,
                  execution: &noctium_runtime::Execution|
     -> anyhow::Result<Json> {
        let old_supply: u64 = view("totalSupply", None, before)["supply"]
            .as_str()
            .unwrap()
            .parse()?;
        assert_eq!(check(execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["caller"], bytes(&account));
        let after = &execution.after.state;
        let supply: u64 = view("totalSupply", None, after)["supply"]
            .as_str()
            .unwrap()
            .parse()?;
        assert_eq!(supply, old_supply - amount);
        let caller: [u8; 32] =
            serde_json::from_value(execution.returns_json()["caller"]["values"].clone())?;
        let oracles = burn_fixture::Trace::direct(&plan, before, args, after)?;
        assert_eq!(
            decrypt_small(ciphertext(after, "balances"), key, 64),
            old_supply - 5 - amount
        );
        assert_ciphertext(&plan, after, "pending", &account, pending);
        // Compare the synthetic public groups with the actual entering and final records.
        use transient_crypto::repr::FieldRepr;
        let groups: Vec<Vec<Fr>> = execution
            .program
            .iter()
            .map(|op| {
                let mut group = Vec::new();
                op.field_repr(&mut group);
                group
            })
            .collect();
        assert!(groups
            .iter()
            .flatten()
            .eq(execution.preimage.public_transcript_inputs.iter()));
        assert_eq!(groups.len(), 34);
        let decimals = |xs: &[Fr]| xs.iter().copied().map(field_decimal).collect::<Vec<_>>();
        Ok(json!({
            "amount": amount,
            // Capture the synthetic session's exact input map passed to prepare.
            "operands": args,
            "account": account,
            "caller": caller,
            "supply": supply,
            "oracles": oracles,
            "pending": decimals(&map_record(&plan, before, "pending", &account)),
            "pendingAfter": decimals(&map_record(&plan, after, "pending", &account)),
            "registeredKey": decimals(&map_record(&plan, before, "encryptionKeys", &account)),
            "balance": decimals(&map_record(&plan, before, "balances", &account)),
            "ciphertext": decimals(&map_record(&plan, after, "balances", &account)),
            "privateTape": decimals(&execution.preimage.private_transcript),
            "skips": execution.activity_schedule,
            "publicTape": decimals(&execution.preimage.public_transcript_outputs),
            "groups": groups.iter().map(|g| decimals(g)).collect::<Vec<_>>()
        }))
    };
    let mut settlements = Vec::new();
    for amount in [0, 2, 12] {
        let args = inputs(amount, spendable, 0x33).map_err(anyhow::Error::msg)?;
        let execution = execute(&args, &state)?;
        settlements.push(sample(amount, &args, &state, &execution)?);
        let after = &execution.after.state;
        if amount == 12 {
            let Err(error) = execute(&args, after) else {
                anyhow::bail!("prepared a second full debit against supply five");
            };
            assert_eq!(error.to_string(), "unsigned subtraction underflow");
        }
        if amount == 2 {
            let stale = execute(&args, after)?;
            assert_eq!(
                check(&stale, &circuit).unwrap_err().to_string(),
                "native circuit assertion or preimage check failed",
                "accepted the prior ciphertext after a positive debit"
            );
            let current = ciphertext(after, "balances");
            let fresh = inputs(2, current, 0x34).map_err(anyhow::Error::msg)?;
            let second = execute(&fresh, after)?;
            settlements.push(sample(2, &fresh, after, &second)?);
            let end = &second.after.state;
            assert_eq!(view("totalSupply", None, end)["supply"], "13");
            assert_eq!(decrypt_small(ciphertext(end, "balances"), key, 64), 8);
            assert_ciphertext(&plan, end, "pending", &account, pending);
            let mut changed = args;
            assert_eq!(
                changed.insert("$helper14".into(), json!("13")),
                Some(json!("12"))
            );
            let wrong_balance = execute(&changed, &state)?;
            assert_eq!(
                check(&wrong_balance, &circuit).unwrap_err().to_string(),
                "native circuit assertion or preimage check failed",
                "accepted changed plaintext"
            );
        }
    }
    if let Some(path) = std::env::var_os("NOCTIUM_DIRECT_BURN_FIXTURE") {
        std::fs::write(path, serde_json::to_vec(&settlements)?)?;
    }
    Ok(())
}
