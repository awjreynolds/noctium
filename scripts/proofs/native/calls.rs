// Token calls whose circuit and plan have a kernel-checked source equivalence.
// The export holds only the fixed test identities, amounts and seeds below.
mod proved_call {
    use super::*;
    use transient_crypto::repr::FieldRepr;

    pub(super) struct Party {
        pub(super) identity: [u8; 32],
        pub(super) encryption: [u8; 32],
    }

    pub(super) struct Recorder {
        dir: std::path::PathBuf,
        cases: Vec<Json>,
    }

    fn fields(values: &[Fr]) -> Vec<String> {
        values.iter().copied().map(field_decimal).collect()
    }

    // Opaque metadata cells stay null, because the proofs never decode them.
    fn node(value: &StateValue<Db>) -> Json {
        match value {
            StateValue::Null => Json::Null,
            StateValue::Cell(cell) => {
                let mut values = Vec::new();
                cell.value_only_field_repr(&mut values);
                json!({"cell": fields(&values)})
            }
            StateValue::Array(parts) => {
                json!({"array": parts.iter().map(|part| node(&part)).collect::<Vec<_>>()})
            }
            StateValue::Map(map) => {
                let entries = map.iter().map(|entry| {
                    let atoms = &entry.0.value.0;
                    assert_eq!(atoms.len(), 1, "one Bytes32 key atom");
                    let mut key = atoms[0].0.clone();
                    key.resize(32, 0);
                    json!([key, node(&entry.1)])
                });
                json!({"map": entries.collect::<Vec<_>>()})
            }
            _ => panic!("unexpected token state node"),
        }
    }

    fn ledger(plan: &Plan, state: &ChargedState<Db>) -> Json {
        let slots = plan.state.iter().map(|slot| {
            let value = match slot.name.as_str() {
                "name" | "symbol" | "decimals" => Json::Null,
                name => node(state_slot(plan, state, name)),
            };
            json!([slot.name, value])
        });
        Json::Array(slots.collect())
    }

    impl Recorder {
        pub(super) fn new(dir: std::path::PathBuf) -> Self {
            Self {
                dir,
                cases: Vec::new(),
            }
        }

        #[allow(clippy::too_many_arguments)]
        pub(super) fn call(
            &mut self,
            entry: &str,
            label: &str,
            values: BTreeMap<String, Json>,
            party: &Party,
            seeds: &[[u8; 32]],
            available: Option<Ciphertext>,
            state: &ChargedState<Db>,
        ) -> anyhow::Result<ChargedState<Db>> {
            let arguments = collect_native_inputs_result(
                entry,
                &generated_control(&self.dir, entry),
                values,
                &party.identity,
                &party.encryption,
                seeds,
                available,
                self.cases.len() as u64 + 1,
            )
            .map_err(anyhow::Error::msg)?;
            Ok(self.record(entry, label, arguments, state)?.after.state)
        }

        // Reads have no witness control plan, so callers supply the circuit arguments.
        pub(super) fn record(
            &mut self,
            entry: &str,
            label: &str,
            arguments: BTreeMap<String, Json>,
            state: &ChargedState<Db>,
        ) -> anyhow::Result<noctium_runtime::Execution> {
            let plan = generated_plan(&self.dir, entry);
            let execution = prepare(
                &plan,
                &arguments,
                state,
                &ledger::structure::INITIAL_PARAMETERS,
                coin_structure::contract::ContractAddress::default(),
            )?;
            assert_eq!(
                check(&execution, &generated_circuit(&self.dir, entry))?,
                execution.activity_schedule
            );
            let groups: Vec<Vec<String>> = execution
                .program
                .iter()
                .map(|op| {
                    let mut group = Vec::new();
                    op.field_repr(&mut group);
                    fields(&group)
                })
                .collect();
            self.cases.push(json!({
                "entry": entry,
                "label": label,
                "before": ledger(&plan, state),
                "after": ledger(&plan, &execution.after.state),
                "arguments": arguments,
                "publicTape": fields(&execution.preimage.public_transcript_outputs),
                "privateTape": fields(&execution.preimage.private_transcript),
                "activeGroups": groups,
                "skips": execution.activity_schedule,
                "returns": execution.returns_json(),
            }));
            Ok(execution)
        }

        pub(super) fn save(self, variable: &str) -> anyhow::Result<()> {
            if let Some(path) = std::env::var_os(variable) {
                let generator = coordinates(EmbeddedGroupAffine::generator()).map(field_decimal);
                let fixture = json!({"generator": generator, "cases": self.cases});
                serde_json::to_writer(std::fs::File::create_new(path)?, &fixture)?;
            }
            Ok(())
        }
    }
}

#[test]
fn approvals_match_their_source_calls() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "approve");
    let owner = proved_call::Party {
        identity: [17; 32],
        encryption: [7; 32],
    };
    let spender = proved_call::Party {
        identity: [18; 32],
        encryption: [8; 32],
    };
    let owner_id = account_id(&owner.identity);
    let spender_id = account_id(&spender.identity);
    let spender_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&spender.encryption);
    let owner_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&owner.encryption);
    let ready = approval_start(
        &dir,
        &owner.identity,
        &spender.identity,
        &owner.encryption,
        &spender.encryption,
    )?;
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut approve = |label: &str, amount, previous, seed, state: &ChargedState<Db>| {
        let balance = ciphertext_from_fields(&map_record(&plan, state, "balances", &owner_id), 0);
        let available = if previous {
            let record = escrow_record(&plan, state, &owner_id, &spender_id);
            add_ciphertexts(balance, escrow_ciphertexts(&record).1)
        } else {
            balance
        };
        let values = approve_inputs(
            &plan,
            state,
            &owner_id,
            &spender_id,
            spender_pk,
            amount,
            previous,
        );
        let seeds = [[seed; 32]];
        recorder.call(
            "approve",
            label,
            values,
            &owner,
            &seeds,
            Some(available),
            state,
        )
    };
    let first = approve("first allowance", 5, false, 0x35, &ready)?;
    let replaced = approve("larger replacement", 10, true, 0x36, &first)?;
    approve("revocation", 0, true, 0x37, &replaced)?;
    let record = escrow_record(&plan, &first, &owner_id, &spender_id);
    let (burned, _) = run_entry(
        "burnFrom",
        escrow_spend_inputs(&plan, &first, &owner_id, &spender_id, owner_pk, 2, 1),
        &spender.identity,
        &spender.encryption,
        &[[0x39; 32]],
        Some(escrow_ciphertexts(&record).0),
        8,
        &first,
    )
    .map_err(anyhow::Error::msg)?;
    approve("replacement after a delegated burn", 9, true, 0x3c, &burned)?;
    recorder.save("NOCTIUM_PROVED_APPROVE_FIXTURE")
}

#[test]
fn transfers_match_their_source_calls() -> anyhow::Result<()> {
    credits_match_their_source_calls("transfer", false, "NOCTIUM_PROVED_TRANSFER_FIXTURE")
}

#[test]
fn moves_match_their_source_calls() -> anyhow::Result<()> {
    credits_match_their_source_calls("_move", true, "NOCTIUM_PROVED_MOVE_FIXTURE")
}

// `_move` is `transfer` without the rejection of a self-recipient.
fn credits_match_their_source_calls(
    entry: &str,
    to_self: bool,
    variable: &str,
) -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, entry);
    let sender = proved_call::Party {
        identity: [17; 32],
        encryption: [7; 32],
    };
    let recipient_encryption = [8; 32];
    let key = |encryption| EmbeddedGroupAffine::generator() * encryption_scalar(encryption);
    let own = (account_id(&sender.identity), key(&sender.encryption));
    let other = (account_id(&[18; 32]), key(&recipient_encryption));
    let ready = approval_start(
        &dir,
        &sender.identity,
        &[18; 32],
        &sender.encryption,
        &recipient_encryption,
    )?;
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut credit = |label: &str,
                      (recipient, recipient_pk): ([u8; 32], EmbeddedGroupAffine),
                      amount: u64,
                      epoch: u64,
                      seed: u8,
                      state: &ChargedState<Db>| {
        let stored = |name, id| ciphertext_from_fields(&map_record(&plan, state, name, id), 0);
        let balance = stored("balances", &own.0);
        let mut values = BTreeMap::from([
            ("accountId".into(), bytes(&own.0)),
            ("recipient".into(), bytes(&recipient)),
            ("recipientPk".into(), point_json(recipient_pk)),
            ("epoch".into(), json!(epoch.to_string())),
            ("value".into(), json!(amount.to_string())),
        ]);
        insert_ciphertext_inputs(&mut values, "balance", balance);
        insert_ciphertext_inputs(&mut values, "pending", stored("pending", &recipient));
        let seeds = [[seed; 32]];
        recorder.call(entry, label, values, &sender, &seeds, Some(balance), state)
    };
    let first = credit("first credit", other, 5, 1, 0x41, &ready)?;
    let mut last = credit("credit to an existing memo list", other, 3, 2, 0x42, &first)?;
    if to_self {
        // The mint was the first credit of this account.
        last = credit("credit to its own account", own, 1, 2, 0x44, &last)?;
        let secret = encryption_scalar(&sender.encryption);
        for (name, amount) in [("balances", 3), ("pending", 1)] {
            let stored = ciphertext_from_fields(&map_record(&plan, &last, name, &own.0), 0);
            assert_eq!(decrypt_small(stored, secret, 64), amount, "{name}");
        }
    }
    let balance = if to_self { 3 } else { 4 };
    credit("remaining balance", other, balance, 3, 0x43, &last)?;
    recorder.save(variable)
}

#[test]
fn memo_clears_match_their_source_calls() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "clearMemos");
    let owner = proved_call::Party {
        identity: [17; 32],
        encryption: [7; 32],
    };
    let owner_id = account_id(&owner.identity);
    let ready = approval_start(
        &dir,
        &owner.identity,
        &[18; 32],
        &owner.encryption,
        &[8; 32],
    )?;
    assert_eq!(memo_records(&plan, &ready, &owner_id).0, 1);
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut clear = |label: &str, state: &ChargedState<Db>| {
        let values = BTreeMap::from([
            ("accountId".into(), bytes(&owner_id)),
            ("expectedEpoch".into(), json!("1")),
        ]);
        let after = recorder.call("clearMemos", label, values, &owner, &[], None, state)?;
        assert_eq!(memo_records(&plan, &after, &owner_id), (0, Vec::new()));
        anyhow::Ok(after)
    };
    let cleared = clear("one memo", &ready)?;
    clear("no memo left", &cleared)?;
    recorder.save("NOCTIUM_PROVED_CLEAR_MEMOS_FIXTURE")
}

#[test]
fn registrations_match_their_source_calls() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut state = initial_state(&generated_plan(&dir, "registerWithKey"));
    for (label, identity, encryption) in [
        ("first account", [17; 32], [7; 32]),
        ("another account", [18; 32], [8; 32]),
    ] {
        let party = proved_call::Party {
            identity,
            encryption,
        };
        let values = register_inputs(&party);
        state = recorder.call("registerWithKey", label, values, &party, &[], None, &state)?;
    }
    recorder.save("NOCTIUM_PROVED_REGISTER_FIXTURE")
}

fn register_inputs(party: &proved_call::Party) -> BTreeMap<String, Json> {
    let pk = EmbeddedGroupAffine::generator() * encryption_scalar(&party.encryption);
    BTreeMap::from([
        ("accountId".into(), bytes(&account_id(&party.identity))),
        ("pk".into(), point_json(pk)),
    ])
}

#[test]
fn sweeps_match_their_source_calls() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "sweep");
    let owner = proved_call::Party {
        identity: [17; 32],
        encryption: [7; 32],
    };
    let owner_id = account_id(&owner.identity);
    let owner_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&owner.encryption);
    let stored = |state: &ChargedState<Db>, name: &str| {
        ciphertext_from_fields(&map_record(&plan, state, name, &owner_id), 0)
    };
    let mint = |amount: u64, epoch: u64, seed: u8, state: &ChargedState<Db>| {
        let mut values = BTreeMap::from([
            ("recipient".into(), bytes(&owner_id)),
            ("recipientPk".into(), point_json(owner_pk)),
            ("value".into(), json!(amount.to_string())),
            ("epoch".into(), json!(epoch.to_string())),
        ]);
        insert_ciphertext_inputs(&mut values, "previous", stored(state, "pending"));
        run_entry(
            "mint",
            values,
            &owner.identity,
            &owner.encryption,
            &[[seed; 32]],
            None,
            seed.into(),
            state,
        )
        .map(|result| result.0)
        .map_err(anyhow::Error::msg)
    };
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut sweep = |label: &str, total: u64, state: &ChargedState<Db>| {
        let mut values = BTreeMap::from([("accountId".into(), bytes(&owner_id))]);
        insert_ciphertext_inputs(&mut values, "balance", stored(state, "balances"));
        insert_ciphertext_inputs(&mut values, "pending", stored(state, "pending"));
        let after = recorder.call("sweep", label, values, &owner, &[], None, state)?;
        let secret = encryption_scalar(&owner.encryption);
        assert_eq!(decrypt_small(stored(&after, "balances"), secret, 64), total);
        assert_eq!(decrypt_small(stored(&after, "pending"), secret, 64), 0);
        anyhow::Ok(after)
    };
    let (registered, _) = run_entry(
        "registerWithKey",
        register_inputs(&owner),
        &owner.identity,
        &owner.encryption,
        &[],
        None,
        1,
        &initial_state(&plan),
    )
    .map_err(anyhow::Error::msg)?;
    let first = sweep("first credit", 12, &mint(12, 1, 0x31, &registered)?)?;
    let second = sweep("credit onto a balance", 17, &mint(5, 2, 0x32, &first)?)?;
    sweep("nothing pending", 17, &second)?;
    recorder.save("NOCTIUM_PROVED_SWEEP_FIXTURE")
}

#[test]
fn delegated_transfers_match_their_source_calls() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "transferFrom");
    let spender = proved_call::Party {
        identity: [18; 32],
        encryption: [8; 32],
    };
    let (owner_secret, owner_encryption) = ([17; 32], [7; 32]);
    let owner_id = account_id(&owner_secret);
    let spender_id = account_id(&spender.identity);
    let owner_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&owner_encryption);
    let spender_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&spender.encryption);
    let ready = approval_start(
        &dir,
        &owner_secret,
        &spender.identity,
        &owner_encryption,
        &spender.encryption,
    )?;
    let balance = ciphertext_from_fields(&map_record(&plan, &ready, "balances", &owner_id), 0);
    let (approved, _) = run_entry(
        "approve",
        approve_inputs(&plan, &ready, &owner_id, &spender_id, spender_pk, 7, false),
        &owner_secret,
        &owner_encryption,
        &[[0x51; 32]],
        Some(balance),
        5,
        &ready,
    )
    .map_err(anyhow::Error::msg)?;
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut spend = |label: &str,
                     (recipient, recipient_pk),
                     amount: u64,
                     remaining: u64,
                     epochs: (u64, u64),
                     seed: u8,
                     state: &ChargedState<Db>| {
        let values = transfer_from_inputs(
            &plan,
            state,
            &owner_id,
            &spender_id,
            &recipient,
            owner_pk,
            recipient_pk,
            amount,
            epochs.0,
            epochs.1,
        );
        let allowance = |state: &ChargedState<Db>| {
            escrow_ciphertexts(&escrow_record(&plan, state, &owner_id, &spender_id)).0
        };
        let seeds = [[seed; 32], [seed + 1; 32]];
        let after = recorder.call(
            "transferFrom",
            label,
            values,
            &spender,
            &seeds,
            Some(allowance(state)),
            state,
        )?;
        let secret = encryption_scalar(&spender.encryption);
        assert_eq!(decrypt_small(allowance(&after), secret, 64), remaining);
        anyhow::Ok(after)
    };
    // The spender has no spend counter, credit counter or memo list yet. The mint gave
    // the owner a credit counter and a memo list.
    let (to_spender, to_owner) = ((spender_id, spender_pk), (owner_id, owner_pk));
    let first = spend(
        "first spend to a new recipient",
        to_spender,
        2,
        5,
        (1, 1),
        0x61,
        &approved,
    )?;
    let second = spend(
        "spend back to the owner",
        to_owner,
        1,
        4,
        (2, 2),
        0x63,
        &first,
    )?;
    spend(
        "remaining allowance",
        to_spender,
        4,
        0,
        (3, 2),
        0x65,
        &second,
    )?;
    recorder.save("NOCTIUM_PROVED_TRANSFER_FROM_FIXTURE")
}

#[test]
fn burns_match_their_source_calls() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "burn");
    let owner = proved_call::Party {
        identity: [17; 32],
        encryption: [7; 32],
    };
    let owner_id = account_id(&owner.identity);
    let ready = approval_start(
        &dir,
        &owner.identity,
        &[18; 32],
        &owner.encryption,
        &[8; 32],
    )?;
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut burn = |label: &str, amount: u64, seed: u8, state: &ChargedState<Db>| {
        let stored =
            |state| ciphertext_from_fields(&map_record(&plan, state, "balances", &owner_id), 0);
        let balance = stored(state);
        let mut values = BTreeMap::from([
            ("accountId".into(), bytes(&owner_id)),
            ("value".into(), json!(amount.to_string())),
        ]);
        insert_ciphertext_inputs(&mut values, "balance", balance);
        let seeds = [[seed; 32]];
        let after = recorder.call("burn", label, values, &owner, &seeds, Some(balance), state)?;
        let secret = encryption_scalar(&owner.encryption);
        let spent = decrypt_small(balance, secret, 64) - decrypt_small(stored(&after), secret, 64);
        assert_eq!(spent, amount);
        anyhow::Ok(after)
    };
    let partial = burn("part of the balance", 5, 0x45, &ready)?;
    let rest = decrypt_small(
        ciphertext_from_fields(&map_record(&plan, &partial, "balances", &owner_id), 0),
        encryption_scalar(&owner.encryption),
        64,
    );
    burn("remaining balance", rest, 0x46, &partial)?;
    recorder.save("NOCTIUM_PROVED_BURN_FIXTURE")
}

#[test]
fn delegated_burns_match_their_source_calls() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "burnFrom");
    let spender = proved_call::Party {
        identity: [18; 32],
        encryption: [8; 32],
    };
    let (owner_secret, owner_encryption) = ([17; 32], [7; 32]);
    let owner_id = account_id(&owner_secret);
    let spender_id = account_id(&spender.identity);
    let owner_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&owner_encryption);
    let spender_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&spender.encryption);
    let ready = approval_start(
        &dir,
        &owner_secret,
        &spender.identity,
        &owner_encryption,
        &spender.encryption,
    )?;
    let balance = ciphertext_from_fields(&map_record(&plan, &ready, "balances", &owner_id), 0);
    let (approved, _) = run_entry(
        "approve",
        approve_inputs(&plan, &ready, &owner_id, &spender_id, spender_pk, 7, false),
        &owner_secret,
        &owner_encryption,
        &[[0x51; 32]],
        Some(balance),
        1,
        &ready,
    )
    .map_err(anyhow::Error::msg)?;
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut burn = |label: &str, amount: u64, epoch: u64, seed: u8, state: &ChargedState<Db>| {
        let record = escrow_record(&plan, state, &owner_id, &spender_id);
        let values = escrow_spend_inputs(
            &plan,
            state,
            &owner_id,
            &spender_id,
            owner_pk,
            amount,
            epoch,
        );
        let allowance = Some(escrow_ciphertexts(&record).0);
        recorder.call(
            "burnFrom",
            label,
            values,
            &spender,
            &[[seed; 32]],
            allowance,
            state,
        )
    };
    // The first spend of a pair creates its counter. The next one reads it.
    let first = burn("first spend", 3, 1, 0x52, &approved)?;
    burn("remaining allowance", 4, 2, 0x53, &first)?;
    recorder.save("NOCTIUM_PROVED_BURN_FROM_FIXTURE")
}

#[test]
fn reads_match_their_source_calls() -> anyhow::Result<()> {
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "approve");
    let (owner, spender) = ([17; 32], [18; 32]);
    let (owner_encryption, spender_encryption) = ([7; 32], [8; 32]);
    let (owner_id, spender_id) = (account_id(&owner), account_id(&spender));
    let spender_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&spender_encryption);
    let ready = approval_start(
        &dir,
        &owner,
        &spender,
        &owner_encryption,
        &spender_encryption,
    )?;
    let stored = |state, name, id| ciphertext_from_fields(&map_record(&plan, state, name, id), 0);
    let balance = stored(&ready, "balances", &owner_id);
    let approve = approve_inputs(&plan, &ready, &owner_id, &spender_id, spender_pk, 5, false);
    let mut transfer = BTreeMap::from([
        ("accountId".into(), bytes(&owner_id)),
        ("recipient".into(), bytes(&spender_id)),
        ("recipientPk".into(), point_json(spender_pk)),
        ("epoch".into(), json!("1")),
        ("value".into(), json!("3")),
    ]);
    insert_ciphertext_inputs(&mut transfer, "balance", balance);
    insert_ciphertext_inputs(
        &mut transfer,
        "pending",
        stored(&ready, "pending", &spender_id),
    );
    let owned = |entry: &str, inputs, seed: u8| {
        run_entry(
            entry,
            inputs,
            &owner,
            &owner_encryption,
            &[[seed; 32]],
            Some(balance),
            seed.into(),
            &ready,
        )
        .map(|result| result.0)
        .map_err(anyhow::Error::msg)
    };
    let approved = owned("approve", approve, 0x71)?;
    let credited = owned("transfer", transfer, 0x72)?;
    let empty = initial_state(&plan);
    let named = |values: &[(&str, &[u8; 32])]| -> BTreeMap<String, Json> {
        let pairs = values.iter();
        pairs
            .map(|(name, value)| ((*name).into(), bytes(value)))
            .collect()
    };
    let mut recorder = proved_call::Recorder::new(dir.clone());
    // Each pair has the same arguments and different answers.
    let mut pair = |entry: &str, arguments: BTreeMap<String, Json>, used: &ChargedState<Db>| {
        let first = recorder.record(entry, "initial ledger", arguments.clone(), &empty)?;
        let later = recorder.record(entry, "used ledger", arguments, used)?;
        assert_ne!(first.returns_json(), later.returns_json());
        let circuit = generated_circuit(&dir, entry);
        for (mut preimage, other) in [
            (first.preimage.clone(), &later.preimage),
            (later.preimage.clone(), &first.preimage),
        ] {
            assert!(preimage.check(circuit.as_ir()).is_ok());
            preimage.communications_commitment = other.communications_commitment;
            assert_eq!(
                preimage.check(circuit.as_ir()).unwrap_err().to_string(),
                "Communications commitment mismatch",
                "{entry} returned the answer of another state"
            );
        }
        anyhow::Ok(())
    };
    pair("totalSupply", BTreeMap::new(), &ready)?;
    pair("isRegistered", named(&[("account", &owner_id)]), &ready)?;
    pair("balanceOf", named(&[("account", &owner_id)]), &ready)?;
    pair("pendingOf", named(&[("account", &spender_id)]), &credited)?;
    let escrow = [("owner", &owner_id), ("spender", &spender_id)];
    pair("allowance", named(&escrow), &approved)?;
    let other_spender = named(&[("owner", &owner_id), ("spender", &owner_id)]);
    recorder.record(
        "allowance",
        "owner without this spender",
        other_spender,
        &approved,
    )?;
    for (label, secret) in [("an account secret", &owner), ("another secret", &spender)] {
        let run = recorder.record(
            "computeAccountId",
            label,
            named(&[("secret", secret)]),
            &empty,
        )?;
        assert_eq!(run.returns_json()["accountId"], bytes(&account_id(secret)));
    }
    recorder.save("NOCTIUM_PROVED_READS_FIXTURE")
}
