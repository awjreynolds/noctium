use super::*;

/// Validate and assemble before creating the private output directory. Never overwrites.
/// Output intents contain witness material and require private storage.
pub fn assemble(
    inputs: Inputs<'_>,
    parameters: &impl ParamsProverProvider,
    output: &Path,
) -> Result<Json> {
    assemble_with_keys(inputs, output, |entry, circuit| {
        CircuitKeys::derive(entry, circuit, parameters)
    })
}

fn assemble_with_keys(
    inputs: Inputs<'_>,
    output: &Path,
    make_keys: impl FnOnce(&str, &CheckedCircuit) -> Result<CircuitKeys>,
) -> Result<Json> {
    ensure!(
        inputs.metadata.len() <= 4_194_304
            && inputs.plan.len() <= 1_048_576
            && inputs.config.len() <= 1_048_576
            && inputs.circuit.len() <= 4_194_304
            && inputs.chain_parameters.len() <= 1_048_576,
        "assembly input limit exceeded"
    );
    ensure!(!output.exists(), "output directory already exists");
    let (plan, circuit) =
        crate::compiler_record::load_files(inputs.metadata, inputs.plan, inputs.circuit)?;
    ensure!(
        crate::profile::validate_plan(plan.target.as_deref(), plan.target_profile.as_ref()),
        "plan target differs from linked native profile"
    );
    let config = crate::parse_private_config(inputs.config)?;
    let parameters = crate::chain_parameters::decode_chain_parameters(inputs.chain_parameters)?;
    ensure!(
        circuit.do_communications_commitment,
        "circuit must bind communication commitment"
    );
    let keys = make_keys(&plan.entrypoint, &circuit)?;
    let operation = keys.verifier_key.operation();
    let operation_bytes = bytes(&operation)?;
    let built = build(
        &plan,
        &config,
        &parameters,
        operation,
        &circuit,
        inputs.ttl_unix,
    )?;
    let (deploy, deploy_bytes) = roundtrip(&built.deploy)?;
    let (call, call_bytes) = roundtrip(&built.call)?;
    let (initial, initial_bytes) = roundtrip(&built.initial)?;
    let (_, predicted_bytes) = roundtrip(&built.predicted)?;
    ensure!(
        real_preimage(&call)?
            .check(circuit.as_ir())
            .map_err(|_| anyhow!("serialized constructor preimage rejected"))?
            .len()
            == built.operations,
        "serialized activity metadata mismatch"
    );
    ensure!(
        deploy.ttl.to_secs() == inputs.ttl_unix && call.ttl.to_secs() == inputs.ttl_unix,
        "serialized TTL mismatch"
    );
    let Some(ContractAction::Deploy(deployment)) = deploy.actions.iter_deref().next() else {
        return Err(anyhow!("serialized deployment missing"));
    };
    ensure!(
        bytes(&deployment.initial_state)? == bytes(&initial)?
            && hex::encode(deployment.address().0.0) == built.address,
        "serialized deployment state mismatch"
    );
    let summary = json!({"qualification":"native Rust constructor preimage checked; no proof or ledger acceptance","runtime":"native Rust","nodeInvoked":false,"address":built.address,"entrypoint":plan.entrypoint,"k":circuit.k(),"operationBytes":operation_bytes.len(),"operations":built.operations,"guaranteedOps":built.guaranteed,"fallibleOps":built.fallible,"ttlUnix":inputs.ttl_unix,"sourcePlanSha256":digest(inputs.plan),"nativeCircuitSha256":digest(inputs.circuit),"ledgerParametersSha256":digest(inputs.chain_parameters),"initialStateSha256":digest(&initial_bytes),"predictedStateSha256":digest(&predicted_bytes),"ledgerRevision":LEDGER_REVISION,"zkirRevision":ZKIR_REVISION,"zkirRelease":crate::profile::RELEASE,"runtimeProfile":crate::profile::ABI,"officialConstructorPreimageChecked":true,"nativeSerializationRoundtrip":true,"freshCryptographicRandomness":true,"keysMadeFromCircuit":true,"cryptographicProofGenerated":false,"transactionSubmitted":false});
    let mut directory = OutputDirectory::new(output)?;
    directory.directory("keys")?;
    directory.directory("zkir")?;
    for (name, value) in [
        (format!("keys/{}.prover", plan.entrypoint), keys.prover),
        (format!("keys/{}.verifier", plan.entrypoint), keys.verifier),
        (
            format!("zkir/{}.zkir", plan.entrypoint),
            inputs.circuit.to_vec(),
        ),
        (
            format!("zkir/{}.bzkir", plan.entrypoint),
            bytes(circuit.as_ir())?,
        ),
        ("initial-state.bin".into(), initial_bytes),
        ("predicted-state.bin".into(), predicted_bytes),
        ("deploy-intent.bin".into(), deploy_bytes),
        ("call-intent.bin".into(), call_bytes),
        (
            "constructor-preimage.bin".into(),
            bytes(real_preimage(&call)?)?,
        ),
        ("noctium.json".into(), inputs.metadata.to_vec()),
        ("source-plan.json".into(), inputs.plan.to_vec()),
        ("runtime-config.json".into(), inputs.config.to_vec()),
        ("ledger.params".into(), inputs.chain_parameters.to_vec()),
        (
            "native-contract.json".into(),
            serde_json::to_vec_pretty(&summary)?,
        ),
    ] {
        directory.write(&name, &value)?;
    }
    directory.keep = true;
    Ok(summary)
}

/// Check that the files a deployment submits belong to an already checked plan and circuit.
///
/// `read` returns the bytes of a file in an assembled directory. The keys, the binary circuit
/// and both intents reach the ledger or the prover. The plan and circuit text do not.
pub fn check_submitted_files(
    plan: &Plan,
    circuit: &CheckedCircuit,
    arguments: &BTreeMap<String, Json>,
    address: &str,
    parameters: &impl ParamsProverProvider,
    read: impl Fn(&str) -> Result<Vec<u8>>,
) -> Result<()> {
    let entrypoint = &plan.entrypoint;
    ensure!(
        read(&format!("zkir/{entrypoint}.bzkir"))? == bytes(circuit.as_ir())?,
        "binary circuit differs from the checked circuit"
    );
    let keys = CircuitKeys::derive(entrypoint, circuit, parameters)?;
    keys.check(
        &read(&format!("keys/{entrypoint}.prover"))?,
        &read(&format!("keys/{entrypoint}.verifier"))?,
    )?;

    let operation = keys.verifier_key.operation();
    let (expected, _) = contract_initial_state(plan, arguments, &operation)?;
    let deploy: NativeIntent =
        decode(&read("deploy-intent.bin")?).context("invalid deployment intent")?;
    let mut actions = deploy.actions.iter_deref();
    let (Some(ContractAction::Deploy(deployment)), None) = (actions.next(), actions.next()) else {
        return Err(anyhow!(
            "deployment intent must hold exactly one deployment"
        ));
    };
    ensure!(
        bytes(&deployment.initial_state)? == bytes(&expected)?,
        "deployment intent holds another initial state or verifier key than the checked circuit"
    );
    ensure!(
        hex::encode(deployment.address().0.0) == address,
        "deployment intent has another contract address"
    );

    let call: NativeIntent = decode(&read("call-intent.bin")?).context("invalid call intent")?;
    let preimage = real_preimage(&call)?;
    preimage
        .check(circuit.as_ir())
        .map_err(|_| anyhow!("call intent does not satisfy the checked circuit"))?;
    let Some(ContractAction::Call(call)) = call.actions.iter_deref().next() else {
        return Err(anyhow!("call intent must hold exactly one call"));
    };
    ensure!(
        hex::encode(call.address.0.0) == address && call.entry_point.0 == entrypoint.as_bytes(),
        "call intent names another contract or entrypoint"
    );
    Ok(())
}

/// Assemble exclusively from retained, verified public payloads and separate private inputs.
/// Callers authenticate the bundle with an external trusted manifest digest at verification.
/// The bundle's own keys must be the ones that its circuit yields.
pub fn assemble_verified(
    bundle: &VerifiedBundle,
    private_config: &[u8],
    chain_parameters: &[u8],
    ttl_unix: u64,
    parameters: &impl ParamsProverProvider,
    output: &Path,
) -> Result<Json> {
    assemble_with_keys(
        Inputs {
            metadata: bundle.file(Role::Metadata)?,
            plan: bundle.file(Role::Plan)?,
            circuit: bundle.file(Role::Circuit)?,
            chain_parameters,
            config: private_config,
            ttl_unix,
        },
        output,
        |_, _| Ok(bundle.derive_checked_keys(parameters)?),
    )
}
