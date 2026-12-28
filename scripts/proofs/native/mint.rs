#[test]
#[ignore = "requires fresh default ConfidentialToken artifacts in NOCTIUM_MINT_ARTIFACTS"]
fn confidential_token_mint_native_observation() -> anyhow::Result<()> {
    prepare_observed_mint(&mint_artifacts()).map(|_| ())
}

fn mint_artifacts() -> std::path::PathBuf {
    std::path::PathBuf::from(
        std::env::var_os("NOCTIUM_MINT_ARTIFACTS").expect("set the default artifact directory"),
    )
}

fn load_pinned_mint(directory: &std::path::Path) -> anyhow::Result<(Plan, CheckedCircuit, Json)> {
    // Parse the same buffers we hash, even if another build replaces files.
    let checked = |suffix: &str, pin: &str| -> anyhow::Result<Vec<u8>> {
        let bytes = std::fs::read(generated_artifact(directory, "mint", suffix))?;
        assert_eq!(
            noctium_runtime::artifacts::digest(&bytes),
            pin,
            "unexpected mint {suffix}"
        );
        Ok(bytes)
    };
    let plan: Plan = serde_json::from_slice(&checked(
        ".impact.json",
        "d064281e5d7e2085246351c85379a8190086e481725df30442055bdb9fa1385b",
    )?)?;
    let circuit = load_circuit(
        checked(
            ".zkir",
            "e883e2521fbf62afc304cc820ad823adde4e98e4de59e051b6687374c1980ea5",
        )?
        .as_slice(),
    )?;
    let control: Json = serde_json::from_slice(&checked(
        ".witness.control.json",
        "d530ac536ad6b6f0a5a57d6513c9a29b48f7e8a4002195d4ed40fcf69e285bf5",
    )?)?;
    Ok((plan, circuit, control))
}

struct ObservedMint<'a> {
    directory: &'a std::path::Path,
    plan: Plan,
    control: Json,
    account: [u8; 32],
    key: EmbeddedGroupAffine,
    account_secret: [u8; 32],
    encryption_secret: [u8; 32],
}

impl<'a> ObservedMint<'a> {
    fn register(
        directory: &'a std::path::Path,
    ) -> anyhow::Result<(Self, CheckedCircuit, ChargedState<Db>)> {
        Self::register_with(directory, load_pinned_mint(directory)?)
    }

    fn register_with(
        directory: &'a std::path::Path,
        (plan, circuit, control): (Plan, CheckedCircuit, Json),
    ) -> anyhow::Result<(Self, CheckedCircuit, ChargedState<Db>)> {
        let account_secret = [17u8; 32];
        let encryption_secret = [7u8; 32];
        let account = account_id(&account_secret);
        let secret = encryption_scalar(&encryption_secret);
        let generator = EmbeddedGroupAffine::generator();
        let key = generator * secret;
        let (registered, _, _) = run_generated_entry(
            directory,
            "registerWithKey",
            BTreeMap::from([
                ("accountId".into(), bytes(&account)),
                ("pk".into(), point_json(key)),
            ]),
            &account_secret,
            &encryption_secret,
            &[],
            1,
            &initial_state(&generated_plan(directory, "registerWithKey")),
        )
        .map_err(anyhow::Error::msg)?;
        let fixture = Self {
            directory,
            plan,
            control,
            account,
            key,
            account_secret,
            encryption_secret,
        };
        assert_eq!(fixture.supply(&registered)?, 0);
        assert!(!fixture.has_entry(&registered, "creditEpochs"));
        assert!(!fixture.has_entry(&registered, "memos"));
        Ok((fixture, circuit, registered))
    }

    fn has_entry(&self, state: &ChargedState<Db>, name: &str) -> bool {
        let StateValue::Map(map) = state_slot(&self.plan, state, name) else {
            panic!("expected {name} map");
        };
        let key: AlignedValue = self.account.into();
        map.get(&key).is_some()
    }

    fn supply(&self, state: &ChargedState<Db>) -> anyhow::Result<u128> {
        let (returns, unchanged) =
            run_generated_view(self.directory, "totalSupply", BTreeMap::new(), state)
                .map_err(anyhow::Error::msg)?;
        assert!(unchanged, "supply view modified the ledger");
        let amount = returns["supply"].as_str().unwrap().parse::<u128>()?;
        assert_eq!(
            state_cell(&self.plan, state, "totalSupply"),
            &AlignedValue::from(amount)
        );
        Ok(amount)
    }

    fn pending(&self, state: &ChargedState<Db>) -> Ciphertext {
        ciphertext_from_fields(&map_record(&self.plan, state, "pending", &self.account), 0)
    }

    fn inputs(
        &self,
        state: &ChargedState<Db>,
        amount: u128,
        epoch: u64,
        seed: u8,
        attempt: u64,
    ) -> BTreeMap<String, Json> {
        let mut values = BTreeMap::from([
            ("recipient".into(), bytes(&self.account)),
            ("value".into(), json!(amount.to_string())),
            ("recipientPk".into(), point_json(self.key)),
            ("epoch".into(), json!(epoch.to_string())),
        ]);
        insert_ciphertext_inputs(&mut values, "previous", self.pending(state));
        collect_native_inputs(
            "mint",
            &self.control,
            values,
            &self.account_secret,
            &self.encryption_secret,
            &[[seed; 32]],
            None,
            attempt,
        )
    }

    fn prepare(
        &self,
        state: &ChargedState<Db>,
        inputs: &BTreeMap<String, Json>,
    ) -> anyhow::Result<noctium_runtime::Execution> {
        prepare(
            &self.plan,
            inputs,
            state,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )
    }
}

#[test]
#[ignore = "requires fresh default ConfidentialToken artifacts in NOCTIUM_MINT_ARTIFACTS"]
fn confidential_token_mint_public_sequence() -> anyhow::Result<()> {
    let directory = mint_artifacts();
    let (fixture, circuit, mut state) = ObservedMint::register(&directory)?;
    let mut records = Vec::new();
    let requests = [(10, 1), (7, 1), (7, 2), (u128::MAX, 3), (1, 3)];
    for (index, (amount, epoch)) in requests.into_iter().enumerate() {
        let inputs = fixture.inputs(&state, amount, epoch, 0x31 + index as u8, 2 + index as u64);
        // Classify the native result before consulting the separate policy.
        let accepted = match fixture.prepare(&state, &inputs) {
            Ok(execution) => match check(&execution, &circuit) {
                Ok(_) => {
                    state = execution.after.state.clone();
                    true
                }
                Err(error)
                    if error.to_string() == "native circuit assertion or preimage check failed" =>
                {
                    false
                }
                Err(error) => return Err(error.into()),
            },
            Err(error)
                if error.root_cause().to_string() == "unsigned value outside declared type" =>
            {
                false
            }
            Err(error) => return Err(error),
        };
        let observed_epoch = if fixture.has_entry(&state, "creditEpochs") {
            let epochs = map_record(&fixture.plan, &state, "creditEpochs", &fixture.account);
            assert_eq!(epochs.len(), 1);
            Some(field_decimal(epochs[0]).parse::<u64>()?)
        } else {
            None
        };
        let memos = fixture
            .has_entry(&state, "memos")
            .then(|| memo_records(&fixture.plan, &state, &fixture.account).0);
        records.push(json!({
            "amount": amount.to_string(),
            "requestedEpoch": epoch,
            "accepted": accepted,
            "supply": fixture.supply(&state)?.to_string(),
            "epoch": observed_epoch,
            "memos": memos,
        }));
    }
    println!("{}", Json::Array(records));
    Ok(())
}

fn prepare_observed_mint(
    directory: &std::path::Path,
) -> anyhow::Result<(CheckedCircuit, noctium_runtime::Execution)> {
    let (fixture, circuit, registered) = ObservedMint::register(directory)?;
    let account = fixture.account;
    let secret = encryption_scalar(&fixture.encryption_secret);
    let generator = EmbeddedGroupAffine::generator();
    let key = fixture.key;
    let supply = |state: &ChargedState<Db>| fixture.supply(state);
    let pending = |state: &ChargedState<Db>| fixture.pending(state);
    let mint = |state: &ChargedState<Db>, amount: u128, epoch: u64, seed: u8, attempt| {
        let inputs = fixture.inputs(state, amount, epoch, seed, attempt);
        let execution = fixture.prepare(state, &inputs)?;
        check(&execution, &circuit)?;
        Ok::<_, anyhow::Error>((execution.after.state.clone(), inputs))
    };

    let (before, _) = mint(&registered, 10, 1, 0x31, 2)?;
    let prior = supply(&before)?;
    assert_eq!(prior, 10);
    assert_eq!(decrypt_small(pending(&before), secret, 10), 10);
    let (after, inputs) = mint(&before, 7, 2, 0x32, 3)?;
    let (rerandomized, _) = mint(&before, 7, 2, 0x33, 4)?;
    let (different, _) = mint(&before, 8, 2, 0x32, 5)?;
    // The public supply delta reveals the amount even when the ciphertext changes.
    assert_ne!(pending(&after).c1, pending(&rerandomized).c1);
    for (state, delta) in [(&after, 7), (&rerandomized, 7), (&different, 8)] {
        assert_eq!(supply(state)? - prior, delta);
        assert_eq!(
            decrypt_small(pending(state), secret, 18) as u128,
            prior + delta
        );
        assert_eq!(
            map_record(&fixture.plan, state, "creditEpochs", &account),
            [Fr::from(2u64)]
        );
        let (count, memos) = memo_records(&fixture.plan, state, &account);
        assert_eq!(count, 2);
        assert_eq!(memos[1..], memo_records(&fixture.plan, &before, &account).1);
        let newest = Memo {
            ephemeral: point_from_coordinates(memos[0][0], memos[0][1]),
            amount: memos[0][2],
        };
        assert_eq!(decrypt_credit_memo(newest, secret, 8) as u128, delta);
    }

    // Vary one valid input at a time. Preparation must succeed so rejection
    // comes from the native relation comparing its inputs with the ledger.
    let prepare_mint = |values: &BTreeMap<String, Json>| fixture.prepare(&before, values);
    let reject = |values: &BTreeMap<String, Json>, label: &str| -> anyhow::Result<()> {
        let execution = prepare_mint(values)?;
        let error = check(&execution, &circuit).expect_err(label);
        assert_eq!(
            error.to_string(),
            "native circuit assertion or preimage check failed"
        );
        Ok(())
    };
    let mut stale = inputs.clone();
    stale.insert("epoch".into(), json!("1"));
    reject(&stale, "accepted stale epoch")?;
    let mut wrong_key = inputs.clone();
    wrong_key.insert("recipientPk".into(), point_json(key + generator));
    reject(&wrong_key, "accepted another key")?;
    let execution = prepare_mint(&inputs)?;
    assert_eq!(execution.after.state, after);
    let mut wrong_pending = inputs;
    let old = pending(&before);
    let alternate = Ciphertext {
        c1: old.c1 + generator,
        c2: old.c2 + key,
    };
    assert_eq!(decrypt_small(alternate, secret, 10), 10);
    insert_ciphertext_inputs(&mut wrong_pending, "previous", alternate);
    reject(
        &wrong_pending,
        "accepted a different ciphertext for the same amount",
    )?;

    let (cap, mut overflow) = mint(&before, u128::MAX - prior, 2, 0x34, 6)?;
    assert_eq!(supply(&cap)?, u128::MAX);
    // The private input still fits UInt128. Only the resulting supply overflows.
    overflow.insert("value".into(), json!((u128::MAX - prior + 1).to_string()));
    let error = prepare_mint(&overflow)
        .err()
        .expect("accepted supply overflow");
    assert_eq!(
        error.root_cause().to_string(),
        "unsigned value outside declared type"
    );
    Ok((circuit, execution))
}

#[test]
#[ignore = "requires NOCTIUM_MINT_ARTIFACTS and the official k=15 SRS in NOCTIUM_MINT_PROOF_SRS"]
fn confidential_token_mint_proves_and_binds_native_statement() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use noctium_runtime::proof::TrustedParameters;
    use rand::rngs::OsRng;
    use transient_crypto::{
        proofs::{ParamsVerifier, Zkir},
        repr::FieldRepr,
    };

    let directory = mint_artifacts();
    let (circuit, execution) = prepare_observed_mint(&directory)?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    assert_eq!(circuit.k(), 15);

    // Both history entries exist on this second mint. Pad the two skipped
    // initializers independently of the prover, using the actual Impact ops.
    let mut schedule = vec![None; 75];
    schedule[33..37].copy_from_slice(&[4, 6, 8, 1].map(Some));
    schedule[42..46].copy_from_slice(&[4, 6, 5, 1].map(Some));
    assert_eq!(execution.activity_schedule, schedule);
    let (commitment, _) = execution.preimage.communications_commitment.unwrap();
    let mut statement = vec![execution.preimage.binding_input, commitment];
    let mut active = execution.program.iter();
    let mut first_padding = None;
    for group in &schedule {
        match group {
            None => active
                .next()
                .expect("missing Impact op")
                .field_repr(&mut statement),
            Some(width) => {
                first_padding.get_or_insert(statement.len());
                statement.extend(std::iter::repeat_n(Fr::from(0u64), *width));
            }
        }
    }
    assert!(active.next().is_none());
    assert_eq!(statement.len(), 300);
    // The final one-field insert follows the push of the updated supply.
    let supply = statement.len() - 2;
    assert_eq!(statement[supply], Fr::from(17u64));

    let parameter_bytes = std::fs::read(
        std::env::var_os("NOCTIUM_MINT_PROOF_SRS").expect("set the official k=15 SRS path"),
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, 15, MINT_SRS_SHA)
        .expect("validate the pinned SRS");
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (proof, proved, activity) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, schedule);
    assert_eq!(proved, statement);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    for (index, label) in [
        (1, "communication commitment"),
        (first_padding.unwrap(), "inactive memo initializer"),
        (supply, "new supply"),
    ] {
        let mut altered = statement.clone();
        altered[index] = altered[index] + Fr::from(1u64);
        assert_eq!(
            verifier_key
                .verify(&verifier_parameters, &proof, altered.into_iter())
                .unwrap_err()
                .to_string(),
            "Invalid outer proof",
            "proof accepted a changed {label}",
        );
    }
    println!(
        "{}",
        json!({
            "operation": "ConfidentialToken.mint",
            "rowPowerK": circuit.k(),
            "srsSha256": parameters.sha256(),
            "statementFields": statement.len(),
            "activeGroups": execution.program.len(),
            "paddedGroups": schedule.len() - execution.program.len(),
            "initialSupply": 10,
            "verifiedSupply": 17,
            "alteredSupplyRejected": 18,
        })
    );
    Ok(())
}

include!("sequences.rs");

#[path = "mint_seed_owners.rs"]
mod mint_seed_owners;
