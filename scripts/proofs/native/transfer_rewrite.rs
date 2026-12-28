// Included in the temporary token driver by replay-token-rewrite-cost.py.
#[test]
#[ignore = "requires paired token relations in NOCTIUM_TOKEN_REWRITE_DIR"]
fn transfer_rewrites_reject_at_the_kept_checks() -> anyhow::Result<()> {
    let root = std::path::PathBuf::from(std::env::var("NOCTIUM_TOKEN_REWRITE_DIR")?);
    let dir = root.join("default");
    let plan = generated_plan(&dir, "transfer");
    let (owner, secret) = ([17u8; 32], [7u8; 32]);
    let (account, _, state) = swept_owner(&dir, &owner, &secret)?;
    let recipient_owner = [18u8; 32];
    let recipient = account_id(&recipient_owner);
    let recipient_secret = [8u8; 32];
    let recipient_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&recipient_secret);
    let register = BTreeMap::from([
        ("accountId".into(), bytes(&recipient)),
        ("pk".into(), point_json(recipient_pk)),
    ]);
    let state = run_generated_entry(
        &dir,
        "registerWithKey",
        register,
        &recipient_owner,
        &recipient_secret,
        &[],
        4,
        &state,
    )
    .map_err(anyhow::Error::msg)?
    .0;

    let ciphertext = |name: &str, account: &[u8; 32]| {
        ciphertext_from_fields(&map_record(&plan, &state, name, account), 0)
    };
    let balance = ciphertext("balances", &account);
    let mut transfer = BTreeMap::from([
        ("accountId".into(), bytes(&account)),
        ("recipient".into(), bytes(&recipient)),
        ("recipientPk".into(), point_json(recipient_pk)),
        ("value".into(), json!("5")),
        ("epoch".into(), json!("1")),
    ]);
    insert_ciphertext_inputs(&mut transfer, "balance", balance);
    insert_ciphertext_inputs(&mut transfer, "pending", ciphertext("pending", &recipient));
    let inputs = collect_native_inputs_result(
        "transfer",
        &generated_control(&dir, "transfer"),
        transfer,
        &owner,
        &secret,
        &[[0x41; 32]],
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
    // The transferred amount is the first private input in the emitted relation.
    assert_eq!(execution.preimage.private_transcript[0], Fr::from(5u64));

    // An amount of 6 is in range and changes the new ciphertext. The Impact row that
    // publishes its opened coordinates refuses it. "unchecked" drops the kept range
    // checks, so only the range errors must disappear there.
    let cases = [
        (
            Fr::from(6u64),
            "Public transcript input mismatch for input 340",
            true,
        ),
        (Fr::from(13u64), "is not 248-bit", false),
        (
            Fr::from(u128::MAX) + Fr::from(1u64),
            "is not 128-bit",
            false,
        ),
    ];
    for (mode, checked) in [("before", true), ("default", true), ("unchecked", false)] {
        let circuit = generated_circuit(&root.join(mode), "transfer");
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        for (amount, expected, always) in cases {
            let mut changed = execution.preimage.clone();
            changed.private_transcript[0] = amount;
            let error = format!("{:?}", changed.check(circuit.as_ir()).unwrap_err());
            assert_eq!(
                error.contains(expected),
                checked || always,
                "{mode}: {error}"
            );
            println!("{mode} rejected: transfer: {error}");
        }
    }
    Ok(())
}
