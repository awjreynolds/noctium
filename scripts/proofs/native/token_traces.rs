/// One fixed run over the token's entrypoints. Every refusal repeats an accepted call on the
/// ledger it left, names a wrong epoch, or reads a ledger that was never initialized.
struct TokenTraces<'a> {
    directory: &'a std::path::Path,
    state: ChargedState<Db>,
    traced: bool,
    rows: Vec<Json>,
}

/// A witness-backed call: its arguments, who signs it, its seeds and the ciphertext it decrypts.
struct TokenCall<'a> {
    entry: &'a str,
    values: BTreeMap<String, Json>,
    party: &'a TokenParty,
    seeds: &'a [[u8; 32]],
    available: Option<Ciphertext>,
}

struct TokenParty {
    identity: [u8; 32],
    encryption: [u8; 32],
    id: [u8; 32],
    key: EmbeddedGroupAffine,
}

impl TokenParty {
    fn new(identity: u8, encryption: u8) -> Self {
        let (identity, encryption) = ([identity; 32], [encryption; 32]);
        Self {
            identity,
            encryption,
            id: account_id(&identity),
            key: EmbeddedGroupAffine::generator() * encryption_scalar(&encryption),
        }
    }
}

impl TokenTraces<'_> {
    /// Run one call and keep the ledger it leaves. `initialized` false reads a ledger that
    /// differs only in that cell, and never keeps it.
    fn step(
        &mut self,
        entry: &str,
        inputs: &BTreeMap<String, Json>,
        initialized: bool,
    ) -> anyhow::Result<bool> {
        let plan = generated_plan(self.directory, entry);
        let circuit = generated_circuit(self.directory, entry);
        let before = if initialized {
            self.state.clone()
        } else {
            uninitialized(&plan, &self.state)
        };
        let call = TracedCall {
            contract: "OpenZeppelinPort.ConfidentialToken",
            entrypoint: entry,
            plan: &plan,
            circuit: &circuit,
            address: coin_structure::contract::ContractAddress::default(),
        };
        let impact = if self.traced {
            vec![call.trace(inputs, &before, &before)?]
        } else {
            Vec::new()
        };
        let execution = execute_sequence_call(&plan, &circuit, inputs, &before, call.address);
        let accepted = accept_or_refuse(execution)?;
        if let (Some(execution), true) = (&accepted, initialized) {
            self.state = execution.after.state.clone();
        }
        self.rows.push(json!({
            "accepted": accepted.is_some(),
            "initialized": initialized,
            "impact": impact,
        }));
        Ok(accepted.is_some())
    }

    fn signed(&mut self, call: TokenCall) -> anyhow::Result<BTreeMap<String, Json>> {
        let inputs = collect_native_inputs_result(
            call.entry,
            &generated_control(self.directory, call.entry),
            call.values,
            &call.party.identity,
            &call.party.encryption,
            call.seeds,
            call.available,
            self.rows.len() as u64 + 1,
        )
        .map_err(anyhow::Error::msg)?;
        anyhow::ensure!(
            self.step(call.entry, &inputs, true)?,
            "{} was refused",
            call.entry
        );
        Ok(inputs)
    }

    /// Make a call, then repeat it with the same arguments on the ledger it left.
    fn twice(&mut self, call: TokenCall) -> anyhow::Result<()> {
        let entry = call.entry;
        let inputs = self.signed(call)?;
        self.refused(entry, &inputs, true)
    }

    fn refused(
        &mut self,
        entry: &str,
        inputs: &BTreeMap<String, Json>,
        initialized: bool,
    ) -> anyhow::Result<()> {
        anyhow::ensure!(
            !self.step(entry, inputs, initialized)?,
            "{entry} was accepted"
        );
        Ok(())
    }

    fn read(&mut self, entry: &str, arguments: &[(&str, &[u8; 32])]) -> anyhow::Result<()> {
        let inputs = token_arguments(arguments);
        anyhow::ensure!(self.step(entry, &inputs, true)?, "{entry} was refused");
        Ok(())
    }

    fn stored(&self, name: &str, id: &[u8; 32]) -> Ciphertext {
        let plan = generated_plan(self.directory, "approve");
        ciphertext_from_fields(&map_record(&plan, &self.state, name, id), 0)
    }
}

fn token_arguments(arguments: &[(&str, &[u8; 32])]) -> BTreeMap<String, Json> {
    arguments
        .iter()
        .map(|(name, value)| ((*name).into(), bytes(value)))
        .collect()
}

fn uninitialized(plan: &Plan, state: &ChargedState<Db>) -> ChargedState<Db> {
    let slot = plan
        .state
        .iter()
        .position(|field| field.name == "initialized")
        .expect("initialized cell");
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected root state array")
    };
    // Zero has the same bytes in every cell encoding, so only the value changes.
    let mut flag = state_cell(plan, state, "initialized").clone();
    flag.value = AlignedValue::from(false).value;
    let cell = StateValue::Cell(storage::arena::Sp::new(flag));
    let slots = slots.insert(slot, cell).expect("slot in range");
    ChargedState::new(StateValue::Array(slots))
}

fn token_sequence(directory: &std::path::Path, traced: bool) -> anyhow::Result<Vec<Json>> {
    let (owner, spender) = (TokenParty::new(17, 7), TokenParty::new(18, 8));
    let mut run = TokenTraces {
        directory,
        state: initial_state(&generated_plan(directory, "registerWithKey")),
        traced,
        rows: Vec::new(),
    };
    token_credits(&mut run, &owner, &spender)?;
    token_allowances(&mut run, &owner, &spender)?;
    token_reads(&mut run, &owner, &spender)?;
    Ok(run.rows)
}

fn token_register(party: &TokenParty) -> TokenCall<'_> {
    TokenCall {
        entry: "registerWithKey",
        values: BTreeMap::from([
            ("accountId".into(), bytes(&party.id)),
            ("pk".into(), point_json(party.key)),
        ]),
        party,
        seeds: &[],
        available: None,
    }
}

/// Register both accounts, credit and settle the owner, then spend the owner's balance.
fn token_credits(
    run: &mut TokenTraces,
    owner: &TokenParty,
    spender: &TokenParty,
) -> anyhow::Result<()> {
    run.twice(token_register(owner))?;
    run.signed(token_register(spender))?;
    let mut mint = BTreeMap::from([
        ("recipient".into(), bytes(&owner.id)),
        ("recipientPk".into(), point_json(owner.key)),
        ("value".into(), json!("12")),
        ("epoch".into(), json!("1")),
    ]);
    insert_ciphertext_inputs(&mut mint, "previous", run.stored("pending", &owner.id));
    run.signed(TokenCall {
        entry: "mint",
        values: mint,
        party: owner,
        seeds: &[[0x31; 32]],
        available: None,
    })?;
    let mut sweep = BTreeMap::from([("accountId".into(), bytes(&owner.id))]);
    insert_ciphertext_inputs(&mut sweep, "balance", run.stored("balances", &owner.id));
    insert_ciphertext_inputs(&mut sweep, "pending", run.stored("pending", &owner.id));
    run.twice(TokenCall {
        entry: "sweep",
        values: sweep,
        party: owner,
        seeds: &[],
        available: None,
    })?;
    // The transfer is the spender's first credit, so it creates a credit count and a memo list. The
    // move is its sender's second credit, so the conditions on creating them are false.
    for (entry, recipient, value, epoch, seed) in [
        ("transfer", spender, "3", "1", 0x41),
        ("_move", owner, "1", "2", 0x42),
    ] {
        let balance = run.stored("balances", &owner.id);
        let mut values = BTreeMap::from([
            ("accountId".into(), bytes(&owner.id)),
            ("recipient".into(), bytes(&recipient.id)),
            ("recipientPk".into(), point_json(recipient.key)),
            ("epoch".into(), json!(epoch)),
            ("value".into(), json!(value)),
        ]);
        insert_ciphertext_inputs(&mut values, "balance", balance);
        insert_ciphertext_inputs(&mut values, "pending", run.stored("pending", &recipient.id));
        run.twice(TokenCall {
            entry,
            values,
            party: owner,
            seeds: &[[seed; 32]],
            available: Some(balance),
        })?;
    }
    let balance = run.stored("balances", &owner.id);
    let mut burn = BTreeMap::from([
        ("accountId".into(), bytes(&owner.id)),
        ("value".into(), json!("1")),
    ]);
    insert_ciphertext_inputs(&mut burn, "balance", balance);
    run.twice(TokenCall {
        entry: "burn",
        values: burn,
        party: owner,
        seeds: &[[0x43; 32]],
        available: Some(balance),
    })
}

/// Approve the spender once, spend from the allowance twice, then clear the owner's memos.
fn token_allowances(
    run: &mut TokenTraces,
    owner: &TokenParty,
    spender: &TokenParty,
) -> anyhow::Result<()> {
    let plan = generated_plan(run.directory, "approve");
    let (from, by) = (&owner.id, &spender.id);
    run.twice(TokenCall {
        entry: "approve",
        values: approve_inputs(&plan, &run.state, from, by, spender.key, 7, false),
        party: owner,
        seeds: &[[0x51; 32]],
        available: Some(run.stored("balances", from)),
    })?;
    let allowance = |state: &ChargedState<Db>| {
        Some(escrow_ciphertexts(&escrow_record(&plan, state, from, by)).0)
    };
    run.twice(TokenCall {
        entry: "transferFrom",
        values: transfer_from_inputs(
            &plan,
            &run.state,
            from,
            by,
            by,
            owner.key,
            spender.key,
            2,
            1,
            2,
        ),
        party: spender,
        seeds: &[[0x61; 32], [0x62; 32]],
        available: allowance(&run.state),
    })?;
    run.twice(TokenCall {
        entry: "burnFrom",
        values: escrow_spend_inputs(&plan, &run.state, from, by, owner.key, 1, 2),
        party: spender,
        seeds: &[[0x63; 32]],
        available: allowance(&run.state),
    })?;
    // The owner has had two credits. Clearing leaves that count, so a repeat would succeed.
    let clear = |epoch: &str| {
        BTreeMap::from([
            ("accountId".into(), bytes(from)),
            ("expectedEpoch".into(), json!(epoch)),
        ])
    };
    let mut inputs = run.signed(TokenCall {
        entry: "clearMemos",
        values: clear("2"),
        party: owner,
        seeds: &[],
        available: None,
    })?;
    inputs.extend(clear("3"));
    run.refused("clearMemos", &inputs, true)
}

/// Read known and unknown accounts. `balanceOf` and `pendingOf` refuse only on a ledger that
/// was never initialized. The other reads have no condition to refuse on.
fn token_reads(
    run: &mut TokenTraces,
    owner: &TokenParty,
    spender: &TokenParty,
) -> anyhow::Result<()> {
    let stranger = &[9; 32];
    run.read("totalSupply", &[])?;
    run.read("isRegistered", &[("account", &owner.id)])?;
    run.read("isRegistered", &[("account", stranger)])?;
    for entry in ["balanceOf", "pendingOf"] {
        run.read(entry, &[("account", &spender.id)])?;
        run.read(entry, &[("account", stranger)])?;
        run.refused(entry, &token_arguments(&[("account", stranger)]), false)?;
    }
    for by in [&spender.id, stranger] {
        run.read("allowance", &[("owner", &owner.id), ("spender", by)])?;
    }
    run.read(
        "allowance",
        &[("owner", stranger), ("spender", &spender.id)],
    )?;
    run.read("computeAccountId", &[("secret", &owner.identity)])
}
