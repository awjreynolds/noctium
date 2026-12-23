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
            seed: u8,
            available: Ciphertext,
            state: &ChargedState<Db>,
        ) -> anyhow::Result<ChargedState<Db>> {
            let plan = generated_plan(&self.dir, entry);
            let arguments = collect_native_inputs_result(
                entry,
                &generated_control(&self.dir, entry),
                values,
                &party.identity,
                &party.encryption,
                &[[seed; 32]],
                Some(available),
                seed.into(),
            )
            .map_err(anyhow::Error::msg)?;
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
            let after = execution.after.state.clone();
            self.cases.push(json!({
                "entry": entry,
                "label": label,
                "before": ledger(&plan, state),
                "after": ledger(&plan, &after),
                "arguments": arguments,
                "publicTape": fields(&execution.preimage.public_transcript_outputs),
                "privateTape": fields(&execution.preimage.private_transcript),
                "activeGroups": groups,
                "skips": execution.activity_schedule,
                "caller": execution.returns_json()["caller"]["values"],
            }));
            Ok(after)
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
        recorder.call("approve", label, values, &owner, seed, available, state)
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
    let dir = std::path::PathBuf::from(std::env::var("NOCTIUM_TRANSFER_ARTIFACTS")?);
    let plan = generated_plan(&dir, "transfer");
    let sender = proved_call::Party {
        identity: [17; 32],
        encryption: [7; 32],
    };
    let recipient_encryption = [8; 32];
    let sender_id = account_id(&sender.identity);
    let recipient_id = account_id(&[18; 32]);
    let recipient_pk = EmbeddedGroupAffine::generator() * encryption_scalar(&recipient_encryption);
    let ready = approval_start(
        &dir,
        &sender.identity,
        &[18; 32],
        &sender.encryption,
        &recipient_encryption,
    )?;
    let mut recorder = proved_call::Recorder::new(dir.clone());
    let mut transfer = |label: &str, amount: u64, epoch: u64, seed, state: &ChargedState<Db>| {
        let stored = |name, id| ciphertext_from_fields(&map_record(&plan, state, name, id), 0);
        let balance = stored("balances", &sender_id);
        let mut values = BTreeMap::from([
            ("accountId".into(), bytes(&sender_id)),
            ("recipient".into(), bytes(&recipient_id)),
            ("recipientPk".into(), point_json(recipient_pk)),
            ("epoch".into(), json!(epoch.to_string())),
            ("value".into(), json!(amount.to_string())),
        ]);
        insert_ciphertext_inputs(&mut values, "balance", balance);
        insert_ciphertext_inputs(&mut values, "pending", stored("pending", &recipient_id));
        recorder.call("transfer", label, values, &sender, seed, balance, state)
    };
    let first = transfer("first credit", 5, 1, 0x41, &ready)?;
    let second = transfer("credit to an existing memo list", 3, 2, 0x42, &first)?;
    transfer("remaining balance", 4, 3, 0x43, &second)?;
    recorder.save("NOCTIUM_PROVED_TRANSFER_FIXTURE")
}
