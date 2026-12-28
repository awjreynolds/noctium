use super::*;
use crate::refusal::refused;
struct ConstantRng(u8, usize);
impl rand::RngCore for ConstantRng {
    fn next_u32(&mut self) -> u32 {
        u32::from_le_bytes([self.0; 4])
    }
    fn next_u64(&mut self) -> u64 {
        u64::from_le_bytes([self.0; 8])
    }
    fn fill_bytes(&mut self, bytes: &mut [u8]) {
        self.1 += 1;
        assert!(self.1 <= 128, "entropy sampling did not stop");
        bytes.fill(self.0);
    }
    fn try_fill_bytes(&mut self, bytes: &mut [u8]) -> std::result::Result<(), rand::Error> {
        self.fill_bytes(bytes);
        Ok(())
    }
}
impl CryptoRng for ConstantRng {}

#[test]
fn constructor_bounds_zero_and_noncanonical_host_entropy() {
    let (plan, config, circuit) = sample();
    for byte in [0, 255] {
        let mut rng = ConstantRng(byte, 0);
        let error = build_with_rng(
            &plan,
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractOperation::new(None, None),
            &circuit,
            2_000_000_000,
            None,
            &mut rng,
        )
        .err()
        .unwrap();
        assert_eq!(error.to_string(), "host entropy rejected");
        assert_eq!(rng.1, 128);
    }
    let mut rng = ConstantRng(1, 0);
    assert_eq!(
        nonzero_random(&mut rng).unwrap(),
        Fr::from_le_bytes(&[1; 32]).unwrap()
    );
    assert_eq!(rng.1, 1);
}
fn selected_fixture_json() -> Json {
    let mut value: Json =
        serde_json::from_str(include_str!("../../tests/fixtures/unsigned/plan.json")).unwrap();
    {
        value["target"] = json!(crate::profile::NAME);
        value["targetProfile"] = crate::profile::target_json();
    }
    value
}
fn selected_fixture_plan() -> Plan {
    serde_json::from_value(selected_fixture_json()).unwrap()
}
fn fixture_circuit() -> Vec<u8> {
    let mut circuit: Json =
        serde_json::from_slice(include_bytes!("../../tests/fixtures/unsigned/circuit.zkir"))
            .unwrap();
    circuit["version"] = crate::profile::zkir_version();
    circuit.to_string().into_bytes()
}
fn sample() -> (Plan, Config, CheckedCircuit) {
    (
        selected_fixture_plan(),
        serde_json::from_value(
            json!({"inputs":{"left":"255","right":"255","expected":"510"},"state":{}}),
        )
        .unwrap(),
        crate::load_circuit(fixture_circuit().as_slice()).unwrap(),
    )
}
fn prepared_composition_offer_case() -> (Execution, CheckedCircuit, QueryContext<Db>) {
    let (plan, config, circuit) = sample();
    let initial_context = QueryContext::new(
        crate::constructor::deployment_state(&plan, &config.state).unwrap(),
        coin_structure::contract::ContractAddress::default(),
    );
    let execution = crate::prepare_with_context(
        &plan,
        &config.inputs,
        initial_context.clone(),
        &ledger::structure::INITIAL_PARAMETERS,
    )
    .unwrap();
    (execution, circuit, initial_context)
}
fn operation_entries(names: &[&str]) -> Vec<(String, ContractOperation)> {
    names
        .iter()
        .map(|name| (name.to_string(), ContractOperation::new(None, None)))
        .collect()
}

#[test]
fn direct_composition_offer_keeps_321_behavior() {
    let (execution, circuit, initial_context) = prepared_composition_offer_case();
    let checked = CheckedNativeCall {
        execution: &execution,
        circuit: &circuit,
        initial_context,
        entry_point: EntryPointBuf(b"apply".to_vec()),
        communication_commitment_rand: Fr::from(42u64),
    };
    assert!(
        checked
            .composition_offer(&ledger::structure::INITIAL_PARAMETERS)
            .is_ok()
    );
}
#[test]
fn constructor_uses_fresh_randomness_and_roundtrips_real_preimage() {
    let (plan, config, circuit) = sample();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    // A key-free operation tests constructor/checker semantics only. CLI integration
    // separately validates real tagged prover and verifier keys before building.
    let first = build(
        &plan,
        &config,
        parameters,
        ContractOperation::new(None, None),
        &circuit,
        2_000_000_000,
    )
    .unwrap();
    let second = build(
        &plan,
        &config,
        parameters,
        ContractOperation::new(None, None),
        &circuit,
        2_000_000_000,
    )
    .unwrap();
    assert_ne!(first.address, second.address);
    let first_proof = real_preimage(&first.call).unwrap();
    let second_proof = real_preimage(&second.call).unwrap();
    assert_ne!(
        first_proof.communications_commitment,
        second_proof.communications_commitment
    );
    assert_ne!(
        first_proof.communications_commitment.unwrap().1,
        Fr::from(0u64)
    );
    let (decoded, _) = roundtrip(&first.call).unwrap();
    assert_eq!(
        real_preimage(&decoded)
            .unwrap()
            .check(circuit.as_ir())
            .unwrap()
            .len(),
        8
    );
    let (decoded, _) = roundtrip(&first.deploy).unwrap();
    assert_eq!(decoded.ttl.to_secs(), 2_000_000_000);
}
// The recorded claim plan and circuit are pinned to the 3.2.1 target.
#[test]
fn pure_call_retains_the_transcript_required_by_ledger_sequencing() {
    let plan: Plan = serde_json::from_slice(include_bytes!(
        "../../tests/fixtures/curve-witness/321/CurveWitness.claim.impact.json"
    ))
    .unwrap();
    let circuit = crate::load_circuit(
        include_bytes!("../../tests/fixtures/curve-witness/321/CurveWitness.claim.zkir").as_slice(),
    )
    .unwrap();
    let config: Config = serde_json::from_value(json!({
        "state": {},
        "inputs": {
            "scalar": {"kind": "jubjubScalar", "value": "0"},
            "expectedScalar": {"kind": "jubjubScalar", "value": "0"},
            "$helper5": {"kind": "jubjubScalar", "value": "0"},
            "point": {"kind": "jubjubPoint", "x": "0", "y": "1"},
            "expectedPoint": {"kind": "jubjubPoint", "x": "0", "y": "1"},
            "$helper8": {"kind": "jubjubPoint", "x": "0", "y": "1"}
        }
    }))
    .unwrap();
    let built = build(
        &plan,
        &config,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractOperation::new(None, None),
        &circuit,
        2_000_000_000,
    )
    .unwrap();
    let Some(ContractAction::Call(call)) = built.call.actions.iter_deref().next() else {
        panic!("expected a call");
    };
    assert!(
        call.guaranteed_transcript
            .as_ref()
            .unwrap()
            .program
            .is_empty()
    );
    assert!(call.fallible_transcript.is_none());
    assert!(
        real_preimage(&built.call)
            .unwrap()
            .check(circuit.as_ir())
            .unwrap()
            .is_empty()
    );
}
#[test]
fn wrong_inputs_reject_the_real_constructor_preimage() {
    let (plan, mut config, circuit) = sample();
    let assemble = |config: &Config| {
        build(
            &plan,
            config,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractOperation::new(None, None),
            &circuit,
            2_000_000_000,
        )
    };
    assemble(&config).unwrap();
    config.inputs.insert("expected".into(), json!("509"));
    refused(
        assemble(&config),
        "constructor preimage rejected by official checker",
    );
}
#[test]
fn private_output_rollback_and_no_overwrite() {
    let path = std::env::temp_dir().join(format!("noctium-assembly-test-{}", OsRng.r#gen::<u64>()));
    {
        let directory = OutputDirectory::new(&path).unwrap();
        directory.write("private.bin", b"synthetic").unwrap();
        refused(
            OutputDirectory::new(&path),
            "output directory must be new: File exists",
        );
        refused(
            directory.write("private.bin", b"replacement"),
            "File exists",
        );
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            assert_eq!(
                fs::metadata(&path).unwrap().permissions().mode() & 0o777,
                0o700
            );
            assert_eq!(
                fs::metadata(path.join("private.bin"))
                    .unwrap()
                    .permissions()
                    .mode()
                    & 0o777,
                0o600
            );
        }
    }
    assert!(!path.exists());
}
#[test]
fn invalid_assembly_leaves_destination_absent() {
    let path =
        std::env::temp_dir().join(format!("noctium-assembly-invalid-{}", OsRng.r#gen::<u64>()));
    crate::refusal::refused(
        assemble(
            Inputs {
                metadata: b"{}",
                plan: b"{}",
                circuit: b"{}",
                chain_parameters: b"",
                config: b"{}",
                ttl_unix: 2_000_000_000,
            },
            &NoParameters,
            &path,
        ),
        "source plan lacks contractName",
    );
    assert!(!path.exists());
}
use transient_crypto::proofs::ParamsProver;
struct NoParameters;
impl ParamsProverProvider for NoParameters {
    async fn get_params(&self, _: u8) -> std::io::Result<ParamsProver> {
        Err(std::io::Error::other("no parameters"))
    }
}

/// The metadata a compiler would write for these files.
fn recorded(plan: &[u8], circuit: &[u8]) -> Vec<u8> {
    let digest = crate::artifacts::digest;
    let entry = json!({"name": "apply", "nativePlanSha256": digest(plan),
        "nativeCircuitSha256": digest(circuit)});
    let contract = json!({"name": "BoundedScalars", "entrypoints": [entry]});
    json!({"schemaVersion": crate::compiler_record::METADATA_VERSION,
        "stateLayout": crate::state_layout::supported_json(), "contracts": [contract]})
    .to_string()
    .into_bytes()
}
#[test]
fn assembly_refuses_a_circuit_or_plan_that_the_compiler_did_not_record() {
    let path =
        std::env::temp_dir().join(format!("noctium-assembly-record-{}", OsRng.r#gen::<u64>()));
    let plan = serde_json::to_vec(&selected_fixture_json()).unwrap();
    let circuit = fixture_circuit();
    let circuit = circuit.as_slice();
    let mut weaker: Json = serde_json::from_slice(circuit).unwrap();
    let steps = weaker["instructions"].as_array_mut().unwrap();
    let last = steps
        .iter()
        .rposition(|step| step["op"] == "assert")
        .unwrap();
    steps.remove(last);
    let mut other = selected_fixture_json();
    other["operations"].as_array_mut().unwrap().pop();
    let metadata = recorded(&plan, circuit);
    let refusal = |metadata: &[u8], plan: &[u8], circuit: &[u8]| {
        let inputs = Inputs {
            metadata,
            plan,
            circuit,
            chain_parameters: b"",
            config: b"{}",
            ttl_unix: 2_000_000_000,
        };
        let error = assemble(inputs, &NoParameters, &path)
            .unwrap_err()
            .to_string();
        assert!(!path.exists());
        error
    };
    let weaker = weaker.to_string().into_bytes();
    let other = other.to_string().into_bytes();
    for (reason, error) in [
        (
            "circuit differs from the compiler record",
            refusal(&metadata, &plan, &weaker),
        ),
        (
            "plan differs from the compiler record",
            refusal(&metadata, &other, circuit),
        ),
        (
            "unsupported compiler metadata version",
            refusal(b"{}", &plan, circuit),
        ),
        // The recorded files pass, and assembly stops at the next input.
        (
            "invalid private configuration (line 1, column 2)",
            refusal(&metadata, &plan, circuit),
        ),
    ] {
        assert_eq!(error, reason);
    }
}
#[test]
fn malformed_private_config_discards_value_bearing_parser_cause() {
    let path =
        std::env::temp_dir().join(format!("noctium-assembly-privacy-{}", OsRng.r#gen::<u64>()));
    let selected_plan = serde_json::to_vec(&selected_fixture_json()).unwrap();
    let circuit = fixture_circuit();
    let circuit = circuit.as_slice();
    let error = assemble(
        Inputs {
            metadata: &recorded(&selected_plan, circuit),
            plan: &selected_plan,
            circuit,
            chain_parameters: b"",
            config: br#"{"inputs":"SENTINEL_SECRET_PRIVATE_CONFIG","state":{}}"#,
            ttl_unix: 2_000_000_000,
        },
        &NoParameters,
        &path,
    )
    .unwrap_err();
    for rendered in [
        format!("{error}"),
        format!("{error:#}"),
        format!("{error:?}"),
    ] {
        assert!(rendered.contains("invalid private configuration"));
        assert!(!rendered.contains("SENTINEL_SECRET_PRIVATE_CONFIG"));
    }
    assert_eq!(error.chain().count(), 1);
    assert!(!path.exists());
}

fn input(variable: &str) -> Result<PathBuf> {
    std::env::var_os(variable)
        .map(PathBuf::from)
        .ok_or_else(|| anyhow!("missing input: set {variable}"))
}

#[test]
#[ignore = "requires fresh ConstructorPreflight artifacts and pinned K9 parameters"]
fn constructor_deployment_bytes_match_both_targets() -> Result<()> {
    check_constructor_deployments(None)
}

#[test]
#[ignore = "needs ConstructorPreflight output, the K9 parameters and the frames of constructor-frames.mjs"]
fn constructor_deployment_bytes_match_the_sdk_frames() -> Result<()> {
    let frames = fs::read_to_string(input("NOCTIUM_CONSTRUCTOR_SDK_FRAMES")?)?;
    let output = input("NOCTIUM_CONSTRUCTOR_DEPLOY_ACTIONS")?;
    check_constructor_deployments(Some((&frames, &output)))
}

fn check_constructor_deployments(sdk: Option<(&str, &Path)>) -> Result<()> {
    use crate::{artifacts::digest, proof::TrustedParameters};
    use base_crypto::fab::AlignedValue;
    use onchain_runtime::state::{ChargedState, StateValue};
    use storage::arena::Sp;

    let seeds = [0u64, 19, 65535];
    let corpus_path = sdk.and_then(|_| std::env::var_os("NOCTIUM_CONSTRUCTOR_DEPLOY_CORPUS"));
    let mut rows = sdk.map_or("", |(frames, _)| frames).split_inclusive('\n');

    let dir = input("NOCTIUM_CONSTRUCTOR_PREFLIGHT_DIR")?;
    let impact = fs::read(dir.join("ConstructorPreflight.inspect.impact.json"))?;
    let circuit = fs::read(dir.join("ConstructorPreflight.inspect.zkir"))?;
    assert_eq!(
        digest(&impact),
        "25afc511782450e97bd0bae1c6f48a656cd4d537408cd210960326409c2f0466"
    );
    assert_eq!(
        digest(&circuit),
        "74ffd144ea778c893ddbd5168957931fd49a319eeb81a1e3350fa5994bc5f522"
    );
    let plan: Plan = serde_json::from_slice(&impact)?;
    let circuit = crate::load_circuit(circuit.as_slice())?;
    let params = TrustedParameters::from_bytes(
        &fs::read(input("NOCTIUM_CONSTRUCTOR_PROOF_SRS")?)?,
        circuit.k(),
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )?;
    let (_, vk) = futures::executor::block_on(circuit.keygen(&params))?;
    assert_eq!(
        digest(&bytes(&vk)?),
        "6947f823f5085f4b5dd02b705dba3f62a0f1e945820504bab3f4f6bc6395f553"
    );

    // Only test data uses fixed entropy. Compare both production paths
    // against the source layout and a single independently named operation.
    let verifier = CircuitVerifier::for_test(vk);
    let operation = verifier.operation();
    let mut corpus = Sha256::new();
    let mut actions = Vec::new();
    let ttl = 2_000_000_000;
    let mut stream = corpus_path
        .map(fs::File::create_new)
        .transpose()?
        .map(std::io::BufWriter::new);
    for value in 0..=u16::MAX {
        let seed = u64::from(value);
        let sample = seeds.contains(&seed);
        let args = if sdk.is_some() {
            let row = rows
                .next()
                .ok_or_else(|| anyhow!("missing SDK constructor frame {seed}"))?;
            ensure!(
                row == format!("{{\"seedValue\":\"{seed}\"}}\n"),
                "noncanonical SDK constructor frame {seed}"
            );
            if !sample && stream.is_none() {
                continue;
            }
            let config = format!(r#"{{"inputs":{{}},"state":{row}}}"#);
            crate::parse_private_config(config.as_bytes())?.state
        } else {
            if !sample {
                continue;
            }
            BTreeMap::from([("seedValue".into(), json!(seed.to_string()))])
        };
        let single =
            prepare_deployment_target(&plan, &args, &verifier, ttl, &mut ConstantRng(1, 0))?;
        let mapped = prepare_operation_map_deployment_target(
            &plan,
            "ConstructorPreflight",
            &args,
            &["inspect".into()],
            vec![("inspect".into(), operation.clone())],
            ttl,
            &mut ConstantRng(1, 0),
        )?;
        let reference = |amount: u16, keyed: bool, nonce: u8| {
            let cells = [amount.into(), false.into()]
                .map(|cell: AlignedValue| StateValue::Cell(Sp::new(cell)));
            let mut state = ContractState::<Db> {
                data: ChargedState::new(StateValue::Array(cells.to_vec().into())),
                ..Default::default()
            };
            let inspect = if keyed {
                operation.clone()
            } else {
                ContractOperation::new(None, None)
            };
            state.operations = state
                .operations
                .insert(EntryPointBuf(b"inspect".to_vec()), inspect);
            ContractDeploy::new(&mut ConstantRng(nonce, 0), state)
        };
        let expected = reference(value, true, 1);
        let raw = bytes(&expected)?;
        let address = digest(&raw);
        assert_eq!(single.address, address);
        assert_eq!(mapped.address, address);
        let check_action = |intent: &NativeIntent| -> Result<Vec<u8>> {
            assert_eq!(intent.ttl.to_secs(), ttl);
            let mut entries = intent.actions.iter_deref();
            let Some(ContractAction::Deploy(actual)) = entries.next() else {
                panic!("missing constructor deployment");
            };
            assert!(entries.next().is_none());
            let actual_bytes = bytes(actual)?;
            assert_eq!(actual_bytes, raw);
            let decoded: ContractDeploy<Db> = decode(&actual_bytes)?;
            assert_eq!(bytes(&decoded)?, actual_bytes);
            assert_eq!(hex::encode(actual.address().0.0), address);
            assert_eq!(decoded.address(), actual.address());
            Ok(actual_bytes)
        };
        let single_bytes = check_action(&single.intent)?;
        assert_eq!(check_action(&mapped.intent)?, single_bytes);
        if let Some(writer) = stream.as_mut() {
            writer.write_all(&value.to_le_bytes())?;
            writer.write_all(&u32::try_from(single_bytes.len())?.to_le_bytes())?;
            writer.write_all(&single_bytes)?;
        }
        if !sample {
            continue;
        }
        actions.push((seed, single_bytes));
        assert_ne!(expected.address(), reference(value ^ 1, true, 1).address());
        assert_ne!(expected.address(), reference(value, false, 1).address());
        assert_ne!(expected.address(), reference(value, true, 2).address());
        corpus.update(expected.address().0.0);
    }
    ensure!(rows.next().is_none(), "extra SDK constructor frame");
    if let Some(mut writer) = stream {
        writer.flush()?;
    }
    assert_eq!(
        hex::encode(corpus.finalize()),
        "d4ec7815aeec61fc0b01a48324073d9015070583df22d543ef614716dd0fc9e9"
    );
    if let Some((_, path)) = sdk {
        let mut directory = OutputDirectory::new(path)?;
        for (seed, action) in actions {
            directory.write(&format!("{seed}.deploy.bin"), &action)?;
        }
        directory.keep = true;
    }
    Ok(())
}

#[test]
fn operation_map_deployment_requires_complete_unique_bounded_valid_names() {
    let (plan, config, _) = sample();
    let names = vec!["apply".to_owned(), "alias".to_owned()];
    let mut rng = ConstantRng(1, 0);
    let target = prepare_operation_map_deployment_target(
        &plan,
        "BoundedScalars",
        &config.state,
        &names,
        operation_entries(&["apply", "alias"]),
        2_000_000_000,
        &mut rng,
    )
    .unwrap();
    let Some(ContractAction::Deploy(deployment)) = target.intent.actions.iter_deref().next() else {
        panic!("operation map target should retain one deployment");
    };
    assert_eq!(deployment.initial_state.operations.iter().count(), 2);
    assert!(
        deployment
            .initial_state
            .operations
            .get(&EntryPointBuf(b"apply".to_vec()))
            .is_some()
    );

    for (names, entries, reason) in [
        (
            vec!["apply".to_owned(), "apply".to_owned()],
            operation_entries(&["apply", "apply"]),
            "duplicate operation name",
        ),
        (
            vec!["apply".to_owned(), "alias".to_owned()],
            operation_entries(&["apply", "apply"]),
            "duplicate operation name",
        ),
        (
            vec!["apply".to_owned(), "alias".to_owned()],
            operation_entries(&["apply"]),
            "operation map does not match the complete operation list",
        ),
        (
            vec!["apply".to_owned(), "bad-name".to_owned()],
            operation_entries(&["apply", "bad-name"]),
            "invalid entrypoint",
        ),
        (
            vec!["alias".to_owned()],
            operation_entries(&["alias"]),
            "selected operation missing from contract",
        ),
    ] {
        crate::refusal::refused_in(
            format_args!("{names:?}"),
            prepare_operation_map_deployment_target(
                &plan,
                "BoundedScalars",
                &config.state,
                &names,
                entries,
                2_000_000_000,
                &mut rng,
            ),
            reason,
        );
    }

    let too_many: Vec<_> = (0..=crate::artifacts::MAX_ENTRIES)
        .map(|index| format!("op{index}"))
        .collect();
    refused(
        prepare_operation_map_deployment_target(
            &plan,
            "BoundedScalars",
            &config.state,
            &too_many,
            too_many
                .iter()
                .map(|name| (name.clone(), ContractOperation::new(None, None)))
                .collect(),
            2_000_000_000,
            &mut rng,
        ),
        "invalid operation count",
    );
}

#[test]
fn current_state_call_keeps_original_deployment_and_uses_current_data() {
    let (mut plan, config, circuit) = sample();
    plan.state.push(crate::StateDecl {
        name: "unused".into(),
        kind: json!({"cell":"UIntRange<511>"}),
        sealed: false,
    });
    let names = vec!["apply".to_owned(), "alias".to_owned()];
    let entries = operation_entries(&["apply", "alias"]);
    let mut rng = ConstantRng(1, 0);
    let target = prepare_operation_map_deployment_target(
        &plan,
        "BoundedScalars",
        &config.state,
        &names,
        entries,
        2_000_000_000,
        &mut rng,
    )
    .unwrap();
    let retained_bytes = bytes(&target.intent).unwrap();
    let Some(ContractAction::Deploy(deployment)) = target.intent.actions.iter_deref().next() else {
        panic!("operation map target should retain one deployment");
    };
    let initial_state = deployment.initial_state.clone();
    let original_address = target.address.clone();
    let operation = ContractOperation::new(None, None);

    let mut changed_state = BTreeMap::from([("total".into(), json!("0"))]);
    changed_state.insert("unused".into(), json!("7"));
    let mut current = initial_state.clone();
    current.data = create_state(&plan, &changed_state).unwrap();
    let mut call_rng = ConstantRng(1, 0);
    let (call, predicted) = prepare_call_for_current_state(
        &plan,
        "BoundedScalars",
        "apply",
        &config,
        &ledger::structure::INITIAL_PARAMETERS,
        operation,
        &circuit,
        2_000_000_000,
        &target,
        &current,
        &mut call_rng,
    )
    .unwrap();
    let Some(ContractAction::Call(call_action)) = call.actions.iter_deref().next() else {
        panic!("current state intent should contain one call");
    };
    assert_eq!(hex::encode(call_action.address.0.0), original_address);
    assert_eq!(predicted.operations, current.operations);
    assert_ne!(
        bytes(&predicted.data).unwrap(),
        bytes(&initial_state.data).unwrap()
    );
    assert_eq!(
        crate::native_state::read::read_state_cell(
            &plan,
            &QueryContext::new(predicted.data.clone(), deployment.address()),
            1,
            &[],
            "UIntRange<511>",
            "bytes:2"
        )
        .unwrap(),
        crate::value::input_value("UIntRange<511>", &json!("7")).unwrap()
    );
    assert_eq!(bytes(&target.intent).unwrap(), retained_bytes);
    assert_eq!(target.address, original_address);
}

#[test]
fn current_state_call_rejects_wrong_selection_and_changed_operation_revision() {
    use rand::{Rng, rngs::OsRng};

    let (plan, config, circuit) = sample();
    let mut key_rng = OsRng;
    // Synthetic uninitialized keys test binding equality only, never proof verification.
    let verifier: VerifierKey = key_rng.r#gen();
    let names = vec!["apply".to_owned(), "alias".to_owned()];
    let entries = vec![
        (
            "apply".to_owned(),
            ContractOperation::new(Some(verifier.clone()), None),
        ),
        ("alias".to_owned(), ContractOperation::new(None, None)),
    ];
    let mut rng = ConstantRng(1, 0);
    let target = prepare_operation_map_deployment_target(
        &plan,
        "BoundedScalars",
        &config.state,
        &names,
        entries,
        2_000_000_000,
        &mut rng,
    )
    .unwrap();
    let Some(ContractAction::Deploy(deployment)) = target.intent.actions.iter_deref().next() else {
        panic!("operation map target should retain one deployment");
    };
    let current = deployment.initial_state.clone();

    refused(
        prepare_call_for_current_state(
            &plan,
            "BoundedScalars",
            "alias",
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractOperation::new(Some(verifier.clone()), None),
            &circuit,
            2_000_000_000,
            &target,
            &current,
            &mut rng,
        ),
        "selected operation does not match plan",
    );
    refused(
        prepare_call_for_current_state(
            &plan,
            "BoundedScalars",
            "apply",
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractOperation::new(None, None),
            &circuit,
            2_000_000_000,
            &target,
            &current,
            &mut rng,
        ),
        "selected operation verifier differs from ready state",
    );

    let mut changed = current.clone();
    changed.operations = changed.operations.insert(
        EntryPointBuf(b"apply".to_vec()),
        ContractOperation::new(None, None),
    );
    refused(
        prepare_call_for_current_state(
            &plan,
            "BoundedScalars",
            "apply",
            &config,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractOperation::new(Some(verifier), None),
            &circuit,
            2_000_000_000,
            &target,
            &changed,
            &mut rng,
        ),
        "current contract operation revision or authority differs from ready state",
    );
}

#[test]
fn legacy_single_entrypoint_target_keeps_its_retained_address() {
    use rand::{Rng, rngs::OsRng};

    let (plan, config, circuit) = sample();
    let verifier: VerifierKey = OsRng.r#gen();
    let mut rng = ConstantRng(1, 0);
    let target = prepare_deployment_target(
        &plan,
        &config.state,
        &CircuitVerifier::for_test(verifier.clone()),
        2_000_000_000,
        &mut rng,
    )
    .unwrap();
    let retained = bytes(&target.intent).unwrap();
    let call = prepare_call_for_target(
        &plan,
        &config,
        &ledger::structure::INITIAL_PARAMETERS,
        verifier,
        &circuit,
        2_000_000_000,
        &target,
        &mut rng,
    )
    .unwrap();
    let Some(ContractAction::Call(call)) = call.actions.iter_deref().next() else {
        panic!("legacy target helper should return a call");
    };
    assert_eq!(hex::encode(call.address.0.0), target.address);
    assert_eq!(bytes(&target.intent).unwrap(), retained);
}

#[test]
fn build_for_deployment_baseline_record() {
    use rand::{SeedableRng, rngs::StdRng};

    let (plan, config, circuit) = sample();
    let operation = ContractOperation::new(None, None);
    let make = |config: &Config, ttl: u64, randomness: Fr| {
        let (initial, entry) = contract_initial_state(&plan, &config.state, &operation)?;
        let mut rng = StdRng::seed_from_u64(232);
        let deployment = ContractDeploy::new(&mut rng, initial.clone());
        build_for_deployment(
            &plan,
            config,
            &ledger::structure::INITIAL_PARAMETERS,
            operation.clone(),
            &circuit,
            ttl,
            initial,
            entry,
            deployment,
            None,
            None,
            Caller::Absent,
            Some(randomness),
            &mut rng,
        )
    };

    let built = make(&config, 2_000_000_000, Fr::from(232u64)).unwrap();
    let mut record = Vec::new();
    for value in [&built.deploy, &built.call] {
        let (_, encoded) = roundtrip(value).unwrap();
        record.extend_from_slice(&(encoded.len() as u64).to_le_bytes());
        record.extend_from_slice(&encoded);
    }
    for value in [&built.initial, &built.predicted] {
        let (_, encoded) = roundtrip(value).unwrap();
        record.extend_from_slice(&(encoded.len() as u64).to_le_bytes());
        record.extend_from_slice(&encoded);
    }
    let call_preimage = bytes(real_preimage(&built.call).unwrap()).unwrap();
    record.extend_from_slice(&(call_preimage.len() as u64).to_le_bytes());
    record.extend_from_slice(&call_preimage);
    for count in [built.operations, built.guaranteed, built.fallible] {
        record.extend_from_slice(&(count as u64).to_le_bytes());
    }
    assert_eq!(
        digest(&record),
        "846270d9fbd5d0667250dd6c24012675ad12ed2110a25f84125eb23025c2c254"
    );
    assert_eq!(built.operations, 8);
    assert_eq!(built.guaranteed, 8);
    assert_eq!(built.fallible, 0);
    assert_ne!(built.communication_commitment_rand, Fr::from(0u64));

    let zero_ttl = make(&config, 0, Fr::from(0u64)).err().unwrap();
    assert_eq!(zero_ttl.to_string(), "TTL must be explicit Unix seconds");
    let zero_randomness = make(&config, 2_000_000_000, Fr::from(0u64)).err().unwrap();
    assert_eq!(
        zero_randomness.to_string(),
        "native call commitment randomness must be nonzero"
    );
}
