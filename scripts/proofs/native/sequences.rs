/// Run the public operation sequences through the pinned native checker. The
/// caller binds every artifact directory to its reviewed or edited digests.
#[test]
#[ignore = "requires a request file in NOCTIUM_SEQUENCE_REQUEST"]
fn operation_sequences_native_trace() -> anyhow::Result<()> {
    let path = std::env::var_os("NOCTIUM_SEQUENCE_REQUEST").expect("set the request file");
    let request: Json = serde_json::from_slice(&std::fs::read(path)?)?;
    let hashes = sequence_hashes(&request["hashes"])?;
    let mut traces = Vec::new();
    let mut registration = Json::Null;
    for job in request["jobs"].as_array().expect("jobs") {
        let directory = std::path::Path::new(job["artifacts"].as_str().expect("artifacts"));
        let steps = job["steps"].as_array().expect("steps");
        let traced = job["impact"] == json!(true);
        let rows = match job["operation"].as_str() {
            Some("claim") => claim_sequence(directory, &job["initial"], steps, traced)?,
            Some("mint") => {
                let (registered, rows) = mint_sequence(directory, steps, traced)?;
                registration = registered;
                rows
            }
            Some("token") => token_sequence(directory, traced)?,
            Some("escrow") => escrow_sequence(directory, &job["initial"], steps, &hashes, traced)?,
            other => anyhow::bail!("unknown operation: {other:?}"),
        };
        traces.push(Json::Array(rows));
    }
    let generator = point_json(EmbeddedGroupAffine::generator());
    println!(
        "{}",
        json!({ "traces": traces, "registration": registration, "generator": generator })
    );
    Ok(())
}

/// The Lean run reads its hash results from this table, so recompute each one.
fn sequence_hashes(rows: &Json) -> anyhow::Result<BTreeMap<Vec<String>, String>> {
    let mut table = BTreeMap::new();
    for row in rows.as_array().expect("hashes") {
        let words: Vec<String> = serde_json::from_value(row["words"].clone())?;
        let fields = words
            .iter()
            .map(|word| noctium_runtime::canonical_field(word))
            .collect::<anyhow::Result<Vec<Fr>>>()?;
        let digest = field_decimal(transient_crypto::hash::transient_hash(&fields));
        anyhow::ensure!(
            row["digest"] == json!(digest),
            "fixture hash differs from the native hash: {words:?} gives {digest}"
        );
        table.insert(words, digest);
    }
    Ok(table)
}

fn sequence_text<'a>(object: &'a Json, key: &str) -> &'a str {
    object[key]
        .as_str()
        .unwrap_or_else(|| panic!("missing {key}"))
}

fn sequence_inputs(step: &Json, names: &[&str]) -> BTreeMap<String, Json> {
    names
        .iter()
        .map(|name| ((*name).to_owned(), step[*name].clone()))
        .collect()
}

fn load_sequence_entry(
    directory: &std::path::Path,
    name: &str,
) -> anyhow::Result<(Plan, IrSource)> {
    let plan = serde_json::from_slice(&std::fs::read(
        directory.join(format!("{name}.impact.json")),
    )?)?;
    let circuit = IrSource::load(std::fs::File::open(directory.join(format!("{name}.zkir")))?)?;
    Ok((plan, circuit))
}

/// Separate a refusal by the checker or ledger from a broken harness.
fn accept_or_refuse<T>(result: anyhow::Result<T>) -> anyhow::Result<Option<T>> {
    const REFUSALS: [&str; 5] = [
        "native circuit assertion or preimage check failed",
        "native state transcript rejected (spent nullifier or state mismatch)",
        "unsigned value outside declared type",
        "official native call forest partition failed",
        "contract claim has no matching later call in this intent",
    ];
    match result {
        Ok(value) => Ok(Some(value)),
        Err(error) if REFUSALS.contains(&error.root_cause().to_string().as_str()) => Ok(None),
        Err(error) => Err(error),
    }
}

fn execute_sequence_call(
    plan: &Plan,
    circuit: &IrSource,
    inputs: &BTreeMap<String, Json>,
    state: &ChargedState<Db>,
    address: coin_structure::contract::ContractAddress,
) -> anyhow::Result<noctium_runtime::Execution> {
    let execution = prepare(
        plan,
        inputs,
        state,
        &ledger::structure::INITIAL_PARAMETERS,
        address,
    )?;
    check(&execution, circuit)?;
    Ok(execution)
}

fn claim_sequence(
    directory: &std::path::Path,
    initial: &Json,
    steps: &[Json],
    traced: bool,
) -> anyhow::Result<Vec<Json>> {
    let (plan, circuit) = load_sequence_entry(directory, "PrivateClaim.claim")?;
    let mut state = noctium_runtime::create_state(
        &plan,
        &BTreeMap::from([
            ("acceptedRoot".into(), initial["acceptedRoot"].clone()),
            ("campaignId".into(), initial["campaignId"].clone()),
            ("spent".into(), json!([])),
        ]),
    )?;
    let names = [
        "root",
        "campaign",
        "suppliedNullifier",
        "secret",
        "sibling0",
        "sibling1",
        "direction0",
        "direction1",
    ];
    let configured = ["acceptedRoot", "campaignId"];
    let unspent = state.clone();
    let claim = TracedCall {
        contract: "PrivateClaim",
        entrypoint: "claim",
        plan: &plan,
        circuit: &circuit,
        address: coin_structure::contract::ContractAddress::default(),
    };
    let frame = configured.map(|name| state_cell(&plan, &state, name).clone());
    let mut rows = Vec::new();
    for step in steps {
        let inputs = sequence_inputs(step, &names);
        let impact = if traced {
            vec![claim.trace(&inputs, &state, &unspent)?]
        } else {
            Vec::new()
        };
        let call = execute_sequence_call(&plan, &circuit, &inputs, &state, claim.address);
        let accepted = accept_or_refuse(call)?;
        if let Some(execution) = &accepted {
            check_inserted_rows(execution, &circuit, "%input_root", "%input_direction0")?;
            state = execution.after.state.clone();
        }
        for (name, before) in configured.iter().zip(&frame) {
            anyhow::ensure!(
                state_cell(&plan, &state, name) == before,
                "configuration changed"
            );
        }
        let StateValue::Map(spent) = state_slot(&plan, &state, "spent") else {
            anyhow::bail!("missing spent map")
        };
        let nullifier = noctium_runtime::canonical_field(sequence_text(step, "suppliedNullifier"))?;
        let recorded = spent.get(&AlignedValue::from(nullifier)).is_some_and(
            |value| matches!(&*value, StateValue::Cell(cell) if **cell == AlignedValue::from(true)),
        );
        rows.push(json!({
            "accepted": accepted.is_some(),
            "nullifierSpent": recorded,
            "spentCount": spent.size().to_string(),
            "impact": impact,
        }));
    }
    Ok(rows)
}

/// Return the registration inputs with the rows, so that the Lean run can start from the same key.
fn mint_sequence(
    directory: &std::path::Path,
    steps: &[Json],
    traced: bool,
) -> anyhow::Result<(Json, Vec<Json>)> {
    let material = (
        generated_plan(directory, "mint"),
        generated_circuit(directory, "mint"),
        generated_control(directory, "mint"),
    );
    let (fixture, circuit, mut state) = ObservedMint::register_with(directory, material)?;
    let registration = json!({
        "accountId": bytes(&fixture.account),
        "pk": point_json(fixture.key),
        "$helper2": bytes(&fixture.account_secret),
        "$helper4": bytes(&fixture.encryption_secret),
    });
    let registered = state.clone();
    let mint = TracedCall {
        contract: "OpenZeppelinPort.ConfidentialToken",
        entrypoint: "mint",
        plan: &fixture.plan,
        circuit: &circuit,
        address: coin_structure::contract::ContractAddress::default(),
    };
    let mut rows = Vec::new();
    for (index, step) in steps.iter().enumerate() {
        let inputs = fixture.inputs(
            &state,
            sequence_text(step, "value").parse()?,
            sequence_text(step, "epoch").parse()?,
            0x31 + index as u8,
            2 + index as u64,
        );
        let impact = if traced {
            vec![mint.trace(&inputs, &state, &registered)?]
        } else {
            Vec::new()
        };
        let call = fixture.prepare(&state, &inputs).and_then(|execution| {
            check(&execution, &circuit)?;
            Ok(execution)
        });
        let accepted = accept_or_refuse(call)?;
        if let Some(execution) = &accepted {
            state = execution.after.state.clone();
        }
        let epoch = if fixture.has_entry(&state, "creditEpochs") {
            field_decimal(map_record(&fixture.plan, &state, "creditEpochs", &fixture.account)[0])
        } else {
            "0".into()
        };
        let memos = if fixture.has_entry(&state, "memos") {
            memo_records(&fixture.plan, &state, &fixture.account).0
        } else {
            0
        };
        rows.push(json!({
            "accepted": accepted.is_some(),
            "supply": fixture.supply(&state)?.to_string(),
            "creditEpoch": epoch,
            "memos": memos.to_string(),
            "impact": impact,
        }));
    }
    Ok((registration, rows))
}

type SequenceOwners = (ChargedState<Db>, ChargedState<Db>);

struct SequencePair {
    registry: (Plan, IrSource),
    vault: (Plan, IrSource),
    registry_address: coin_structure::contract::ContractAddress,
    vault_address: coin_structure::contract::ContractAddress,
}

impl SequencePair {
    /// Trace each owner's call alone. The commitment that joins them is checked in `call`.
    fn trace(
        &self,
        owners: &SequenceOwners,
        initial: &SequenceOwners,
        step: &Json,
    ) -> anyhow::Result<Vec<Json>> {
        let registry = TracedCall {
            contract: "EligibilityRegistry",
            entrypoint: "authorize",
            plan: &self.registry.0,
            circuit: &self.registry.1,
            address: self.registry_address,
        };
        let vault = TracedCall {
            contract: "EscrowVault",
            entrypoint: "release",
            plan: &self.vault.0,
            circuit: &self.vault.1,
            address: self.vault_address,
        };
        let authorize = sequence_inputs(step, &["beneficiary", "tag", "credential"]);
        let release = sequence_inputs(step, &["opening", "beneficiary", "tag"]);
        Ok(vec![
            registry.trace(&authorize, &owners.0, &initial.0)?,
            vault.trace(&release, &owners.1, &initial.1)?,
        ])
    }

    fn initial(&self, initial: &Json) -> anyhow::Result<SequenceOwners> {
        let registry = noctium_runtime::create_state(
            &self.registry.0,
            &BTreeMap::from([
                (
                    "eligibleBeneficiary".into(),
                    initial["eligibleBeneficiary"].clone(),
                ),
                ("eligibilityTag".into(), initial["eligibilityTag"].clone()),
                ("used".into(), json!(false)),
            ]),
        )?;
        let vault = noctium_runtime::create_state(
            &self.vault.0,
            &BTreeMap::from([
                ("registry".into(), bytes(&self.registry_address.0.0)),
                ("locked".into(), initial["locked"].clone()),
                ("credited".into(), json!("0")),
                ("payee".into(), json!("0")),
            ]),
        )?;
        Ok((registry, vault))
    }

    /// Both owners' calls must check and join one intent before either state moves.
    fn call(&self, owners: &SequenceOwners, step: &Json) -> anyhow::Result<SequenceOwners> {
        use noctium_runtime::assembly::{CheckedNativeCall, assemble_checked_calls};
        use onchain_runtime::{context::QueryContext, state::EntryPointBuf};

        let registry = execute_sequence_call(
            &self.registry.0,
            &self.registry.1,
            &sequence_inputs(step, &["beneficiary", "tag", "credential"]),
            &owners.0,
            self.registry_address,
        )?;
        let vault = execute_sequence_call(
            &self.vault.0,
            &self.vault.1,
            &sequence_inputs(step, &["opening", "beneficiary", "tag"]),
            &owners.1,
            self.vault_address,
        )?;
        let opening = noctium_runtime::canonical_field(sequence_text(step, "childOpening"))?;
        assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: &vault,
                    circuit: &self.vault.1,
                    initial_context: QueryContext::new(owners.1.clone(), self.vault_address),
                    entry_point: EntryPointBuf(b"release".to_vec()),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &registry,
                    circuit: &self.registry.1,
                    initial_context: QueryContext::new(owners.0.clone(), self.registry_address),
                    entry_point: EntryPointBuf(b"authorize".to_vec()),
                    communication_commitment_rand: opening,
                },
            ],
            &ledger::structure::INITIAL_PARAMETERS,
            1_800_000_000,
            &mut rand::rngs::OsRng,
        )?;
        Ok((registry.after.state.clone(), vault.after.state.clone()))
    }
}

fn escrow_sequence(
    directory: &std::path::Path,
    initial: &Json,
    steps: &[Json],
    hashes: &BTreeMap<Vec<String>, String>,
    traced: bool,
) -> anyhow::Result<Vec<Json>> {
    use base_crypto::hash::HashOutput;
    use coin_structure::contract::ContractAddress;

    let pair = SequencePair {
        registry: load_sequence_entry(directory, "EligibilityRegistry.authorize")?,
        vault: load_sequence_entry(directory, "EscrowVault.release")?,
        registry_address: ContractAddress(HashOutput(std::array::from_fn(|i| i as u8))),
        vault_address: ContractAddress(HashOutput([0xbb; 32])),
    };
    let unpaid = pair.initial(initial)?;
    let mut owners = unpaid.clone();
    let mut rows = Vec::new();
    for step in steps {
        let child = ["childOpening", "beneficiary", "tag"]
            .map(|key| sequence_text(step, key).to_owned())
            .to_vec();
        anyhow::ensure!(
            hashes.contains_key(&child),
            "child commitment outside the fixture"
        );
        let impact = if traced {
            pair.trace(&owners, &unpaid, step)?
        } else {
            Vec::new()
        };
        let accepted = accept_or_refuse(pair.call(&owners, step))?;
        let refused = accepted.is_none();
        owners = accepted.unwrap_or(owners);
        let used = state_cell(&pair.registry.0, &owners.0, "used");
        anyhow::ensure!(
            [false, true]
                .iter()
                .any(|flag| used == &AlignedValue::from(*flag)),
            "invalid used flag"
        );
        let number = |name: &str| -> anyhow::Result<String> {
            let mut fields = Vec::new();
            state_cell(&pair.vault.0, &owners.1, name).value_only_field_repr(&mut fields);
            anyhow::ensure!(fields.len() == 1, "expected one field in {name}");
            Ok(field_decimal(fields[0]))
        };
        rows.push(json!({
            "accepted": !refused,
            "used": used == &AlignedValue::from(true),
            "locked": number("locked")?,
            "credited": number("credited")?,
            "payee": number("payee")?,
            "impact": impact,
        }));
    }
    Ok(rows)
}

include!("impact_traces.rs");
include!("token_traces.rs");
include!("row_checks.rs");
