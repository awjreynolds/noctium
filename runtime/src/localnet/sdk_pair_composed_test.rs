fn composed_pair_value(amount: &str, okay: bool) -> Json {
    json!({
        "kind": "struct",
        "id": "TypedWitness.Pair",
        "fields": [
            {"name": "amount", "value": {"kind": "uint", "maximum": "255", "value": amount}},
            {"name": "okay", "value": {"kind": "bool", "value": okay}}
        ]
    })
}

fn composed_pair_witness(
    bundle: &crate::artifacts::VerifiedBundle,
    address: &str,
    attempt_id: &str,
    amount: &str,
    request_okay: bool,
    expected: &str,
    reply_value: Json,
) -> anyhow::Result<crate::control::CompletedInvocation> {
    use crate::control::{AuthenticatedNativeTarget, Session};

    ensure!(
        bundle.authenticated_manifest_sha256().is_some(),
        "pair witness requires a manifest-pinned bundle"
    );
    let context_id = 1;
    let entrypoint = ARGUMENTS.entrypoint;
    let control_bytes = bundle.file(Role::WitnessControl)?;
    let control: Json = serde_json::from_slice(control_bytes)?;
    let binding = bundle.file(Role::WitnessBinding)?;
    let relation: Json = serde_json::from_slice(bundle.file(Role::Circuit)?)?;
    let target = AuthenticatedNativeTarget {
        context_id,
        contract_address: address.into(),
        entrypoint: entrypoint.into(),
        control_plan: control.clone(),
        control_plan_bytes: control_bytes.to_vec(),
        binding_bytes: binding.to_vec(),
        relation: relation.clone(),
    };
    let request_value = composed_pair_value(amount, request_okay);
    let context = serde_json::from_value(json!({
        "protocolVersion": 1,
        "namespace": "noctium",
        "baseRevision": "r0",
        "attemptId": attempt_id,
        "commitCapability": "commit",
        "capabilities": [
            {"id": "pair", "namespace": "noctium", "keyPrefix": "lookup/", "operations": ["noctium.pair.v1"]},
            {"id": "private", "namespace": "noctium", "keyPrefix": "cache/", "operations": [crate::host::STAGE]},
            {"id": "commit", "namespace": "noctium", "keyPrefix": "cache/", "operations": [crate::host::CAS]}
        ],
        "operations": [{
            "operation": "noctium.pair.v1",
            "argumentSchema": {"request": "Aggregate:t0"},
            "resultSchema": "Aggregate:t0"
        }],
        "providers": [{"input": "pair", "operation": "noctium.pair.v1", "capability": "pair", "arguments": {}}]
    }))?;
    let mut session = Session::from_authenticated_native_target(
        control_bytes,
        BTreeMap::from([
            ("expected".into(), json!(expected)),
            ("request".into(), request_value.clone()),
        ]),
        context,
        target,
    )?;
    let pending = session.advance()?;
    let request = &pending["request"];
    ensure!(
        pending["status"] == "need_host"
            && request["name"] == "pair"
            && request["arguments"] == json!([{"name": "request", "type": "Aggregate:t0"}])
            && session.private_request()?["arguments"] == json!({"request": request_value}),
        "unexpected pair witness request"
    );
    session.resume_typed(serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": request["attemptId"],
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "outcome": "value",
        "value": reply_value
    }))?)?;
    let completed = session.advance()?;
    ensure!(
        completed["status"] == "completed" && completed["result"] == reply_value,
        "pair witness did not complete"
    );
    let inputs = session.peek_completed_invocation(
        context_id, address, entrypoint, &control, binding, &relation,
    )?;
    session.take_completed_invocation(
        context_id, &control, binding, &relation, &inputs, address, entrypoint,
    )
}

#[test]
#[ignore = "requires authenticated WitnessSource bundles, without a node"]
fn sdk_pair_funded_witness_preflight() -> anyhow::Result<()> {
    use crate::{
        assembly::{CheckedNativeCall, assemble_checked_calls},
        zkir::IrSource,
    };
    use onchain_runtime::context::QueryContext;
    use transient_crypto::curve::Fr;

    let config: DeploymentConfig =
        serde_json::from_slice(&fs::read(env::var("NOCTIUM_SDK_PAIR_DEPLOY_CONFIG")?)?)?;
    let [_, arguments, caller] = verified_bundles(&config)?;
    let bundle = arguments
        .bundles
        .operation(ARGUMENTS.entrypoint)
        .context("missing claim bundle")?;
    let address = "a1".repeat(32);
    let attempt_id = "f".repeat(64);
    let reply = composed_pair_value("14", true);
    let mut completed = composed_pair_witness(
        bundle,
        &address,
        &attempt_id,
        "7",
        true,
        "14",
        reply.clone(),
    )?;
    assert_eq!(
        completed.inputs.values,
        BTreeMap::from([
            ("expected".into(), json!("14")),
            ("request.amount".into(), json!("7")),
            ("request.okay".into(), json!("1")),
            ("$helper7".into(), json!("14")),
            ("$helper8".into(), json!("1")),
        ])
    );
    let transaction_id = "e".repeat(64);
    assert!(!completed.runtime.notify(crate::host::Notice {
        abi_version: 1,
        event: "bind".into(),
        attempt_id: attempt_id.clone(),
        transaction_id: transaction_id.clone(),
    })?);
    let journal = completed.runtime.private_journal()?;
    assert_eq!(journal["attemptId"], attempt_id);
    assert_eq!(journal["transactionId"], transaction_id);
    assert_eq!(journal["contractAddress"], address);
    assert_eq!(journal["entrypoint"], ARGUMENTS.entrypoint);
    assert_eq!(
        journal["writes"],
        json!({"cache/last": {"type": "UIntRange<256>", "value": "14"}})
    );

    assert!(
        composed_pair_witness(
            bundle,
            &address,
            &"d".repeat(64),
            "7",
            true,
            "14",
            composed_pair_value("13", true)
        )
        .is_err()
    );

    let caller_bundle = caller
        .bundles
        .operation(CALLER.entrypoint)
        .context("missing forward bundle")?;
    let claim_circuit = IrSource::load(bundle.file(Role::Circuit)?)?;
    let forward_circuit = IrSource::load(caller_bundle.file(Role::Circuit)?)?;
    let parameters = LedgerState::<Db>::new("undeployed").parameters;
    let claim_address = ContractAddress(HashOutput(canonical_address(&address)?));
    let forward_address = ContractAddress(HashOutput([0xb2; 32]));
    let claim_state = crate::create_state(
        &arguments.plan,
        &BTreeMap::from([("total".into(), json!("0"))]),
    )?;
    let prepare_claim = |inputs| {
        crate::prepare(
            &arguments.plan,
            inputs,
            &claim_state,
            &parameters,
            claim_address,
        )
    };
    let claim = prepare_claim(&completed.inputs.values)?;
    let crossed_request =
        composed_pair_witness(bundle, &address, &"c".repeat(64), "7", false, "14", reply)?;
    let crossed_claim = prepare_claim(&crossed_request.inputs.values)?;
    assert_eq!(
        claim.returns_json(),
        BTreeMap::from([("amount".into(), json!("14"))])
    );
    assert_eq!(crossed_claim.returns_json(), claim.returns_json());
    assert_eq!(crossed_claim.after.state, claim.after.state);

    let opening = 101u64;
    let forward_inputs = BTreeMap::from([
        ("opening".into(), json!(opening.to_string())),
        ("requestAmount".into(), json!("7")),
        ("requestOkay".into(), json!(true)),
        ("expected".into(), json!("14")),
    ]);
    let prepare_forward = |route: &str| -> anyhow::Result<_> {
        let state = crate::create_state(&caller.plan, &caller_state(route)?)?;
        let execution = crate::prepare(
            &caller.plan,
            &forward_inputs,
            &state,
            &parameters,
            forward_address,
        )?;
        Ok((execution, QueryContext::new(state, forward_address)))
    };
    let (forward, context) = prepare_forward(&address)?;
    let (crossed_forward, crossed_context) = prepare_forward(&"c3".repeat(32))?;
    let mut calls = [
        CheckedNativeCall {
            execution: &forward,
            circuit: &forward_circuit,
            initial_context: context,
            entry_point: EntryPointBuf(CALLER.entrypoint.as_bytes().to_vec()),
            communication_commitment_rand: Fr::from(53u64),
        },
        CheckedNativeCall {
            execution: &claim,
            circuit: &claim_circuit,
            initial_context: QueryContext::new(claim_state, claim_address),
            entry_point: EntryPointBuf(ARGUMENTS.entrypoint.as_bytes().to_vec()),
            communication_commitment_rand: Fr::from(opening),
        },
    ];
    let assemble = |calls: &[CheckedNativeCall<'_>]| {
        assemble_checked_calls(
            calls,
            &parameters,
            1_800_000_000,
            &mut StdRng::seed_from_u64(11),
        )
    };
    let intent = assemble(&calls)?;
    let mut linked = intent.calls();
    let first = linked.next().context("intent omitted forward")?;
    let second = linked.next().context("intent omitted claim")?;
    assert_eq!(first.address, forward_address);
    assert_eq!(second.address, claim_address);
    assert!(first.calls(second) && linked.next().is_none());

    let reject_unlinked = |case, calls: &[CheckedNativeCall<'_>]| -> anyhow::Result<()> {
        // Each call must pass native checking on its own. The failure is joining them.
        for call in calls {
            call.composition_offer(&parameters)
                .with_context(|| format!("{case}: invalid individual composition offer"))?;
        }
        let Err(error) = assemble(calls) else {
            anyhow::bail!("{case}: assembly accepted a mismatched call");
        };
        assert!(
            matches!(
                error.to_string().as_str(),
                "official native call forest partition failed"
                    | "contract claim has no matching later call in this intent"
            ),
            "{case}: unexpected rejection: {error}"
        );
        Ok(())
    };

    calls[1].execution = &crossed_claim;
    reject_unlinked("changed requestOkay", &calls)?;
    calls[1].execution = &claim;

    calls[1].communication_commitment_rand = Fr::from(opening + 1);
    reject_unlinked("wrong opening", &calls)?;
    calls[1].communication_commitment_rand = Fr::from(opening);

    calls.swap(0, 1);
    reject_unlinked("callee before caller", &calls)?;
    calls.swap(0, 1);

    calls[0].execution = &crossed_forward;
    calls[0].initial_context = crossed_context;
    reject_unlinked("wrong route", &calls)?;
    Ok(())
}

#[test]
#[ignore = "finalizes a composed call on an explicitly supplied disposable development ledger"]
fn sdk_pair_funded_composition() -> anyhow::Result<()> {
    run_funded_composition(None)
}

const PRIVATE_CALLER: Operation = Operation {
    name: "TypedWitness.PairPrivateCaller.forward",
    contract: "TypedWitness.PairPrivateCaller",
    entrypoint: "forward",
};

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PrivatePairConfig {
    #[serde(rename = "TypedWitness.PairPrivateCaller.forward")]
    caller: BundlePin,
}

fn private_caller_pin() -> anyhow::Result<BundlePin> {
    let path = env::var("NOCTIUM_PRIVATE_PAIR_CONFIG")?;
    let config: PrivatePairConfig = serde_json::from_slice(&fs::read(path)?)?;
    Ok(config.caller)
}

#[test]
#[ignore = "requires the authenticated private caller bundle, without a node"]
fn sdk_pair_dual_preflight() -> anyhow::Result<()> {
    use transient_crypto::proofs::Zkir;
    let caller = BoundBundle::open(&private_caller_pin()?, &PRIVATE_CALLER)?;
    let bundle = caller
        .bundles
        .operation(PRIVATE_CALLER.entrypoint)
        .context("caller operation")?;
    ensure!(
        crate::zkir::IrSource::load(bundle.file(Role::Circuit)?)?.k() == 8,
        "private caller K"
    );
    check_private_caller_witness(bundle)
}

#[test]
#[ignore = "requires two staged witnesses and a disposable development ledger"]
fn sdk_pair_funded_dual_composition() -> anyhow::Result<()> {
    run_funded_composition(Some(private_caller_pin()?))
}

fn run_funded_composition(private: Option<BundlePin>) -> anyhow::Result<()> {
    use crate::{
        assembly::{CheckedNativeCall, assemble_checked_calls},
        proof::{CompositionMaterial, PreparedComposition},
        zkir::IrSource,
    };
    use futures::future::pending;
    use onchain_runtime::context::QueryContext;
    use transient_crypto::{curve::Fr, proofs::Zkir};

    block_on(async {
        let setting = |name| env::var(name).with_context(|| format!("missing {name}"));
        let endpoint = setting("NOCTIUM_SDK_PAIR_DEPLOY_NODE")?;
        require_loopback(&endpoint)?;
        let config: DeploymentConfig =
            serde_json::from_slice(&fs::read(setting("NOCTIUM_SDK_PAIR_DEPLOY_CONFIG")?)?)?;
        let evidence = setting("NOCTIUM_SDK_PAIR_DEPLOY_EVIDENCE")?;
        ensure!(
            !Path::new(&evidence).exists(),
            "composition evidence path already exists"
        );
        let [_, arguments, original] = verified_bundles(&config)?;
        let (caller_operation, caller_pin, caller) = match &private {
            None => (&CALLER, &config.caller, original),
            Some(pin) => (
                &PRIVATE_CALLER,
                pin,
                BoundBundle::open(pin, &PRIVATE_CALLER)?,
            ),
        };
        let cache = ProofCache::new(
            setting("NOCTIUM_SDK_PAIR_DEPLOY_CACHE")?.into(),
            endpoint.parse()?,
        )?;
        let caller_parameters = cache.parameters(8).await?;
        let arguments_parameters = cache.parameters(7).await?;
        ensure!(
            caller_parameters.sha256()
                == "909b707551eaaea79828e883cde6fc46ab15986c3b1d791bed462c9e2805c933"
                && arguments_parameters.sha256()
                    == "e82ae890c080188355f37feaffe91372584cd810615082d9143d4dec0453fd9d",
            "wrong pair composition parameters"
        );
        let funded = FundedLedgerTest::connect(&endpoint, &cache).await?;
        let (code, metadata) = funded.node.runtime_fingerprint();
        ensure!(
            code == RUNTIME_CODE && metadata == RUNTIME_METADATA,
            "unexpected development runtime"
        );

        let zero = BTreeMap::from([("total".into(), json!("0"))]);
        let (arguments_deploy, arguments_evidence) =
            deploy(&funded, arguments, &ARGUMENTS, &zero, json!(zero)).await?;
        let route = caller_state(&arguments_deploy.contract_address)?;
        let route_summary = json!({"route": arguments_deploy.contract_address});
        let (caller_deploy, caller_evidence) = deploy(
            &funded,
            caller,
            caller_operation,
            &route,
            route_summary.clone(),
        )
        .await?;
        ensure!(
            arguments_deploy.finalized_height < caller_deploy.height
                && arguments_deploy.contract_address != caller_deploy.contract_address,
            "crossed pair deployment receipts"
        );
        let arguments_address = ContractAddress(HashOutput(canonical_address(
            &arguments_deploy.contract_address,
        )?));
        let caller_address = ContractAddress(HashOutput(canonical_address(
            &caller_deploy.contract_address,
        )?));

        let arguments = BoundBundle::open(&config.arguments, &ARGUMENTS)?;
        let caller = BoundBundle::open(caller_pin, caller_operation)?;
        let arguments_bundle = arguments
            .bundles
            .operation(ARGUMENTS.entrypoint)
            .context("missing claim bundle")?;
        let caller_bundle = caller
            .bundles
            .operation(caller_operation.entrypoint)
            .context("missing forward bundle")?;
        let arguments_circuit = IrSource::load(arguments_bundle.file(Role::Circuit)?)?;
        let caller_circuit = IrSource::load(caller_bundle.file(Role::Circuit)?)?;
        ensure!(
            arguments_circuit.k() == 7 && caller_circuit.k() == 8,
            "wrong pair composition circuits"
        );

        let snapshot = funded.node.sync()?;
        let ttl = snapshot
            .block
            .tblock
            .to_secs()
            .checked_add(1800)
            .context("pair intent expiry")?;
        let arguments_before = snapshot
            .state
            .contract
            .get(&arguments_address)
            .context("missing deployed claim state")?;
        let caller_before = snapshot
            .state
            .contract
            .get(&caller_address)
            .context("missing deployed forward state")?;
        ensure!(
            encode(&*arguments_before)? == arguments_deploy.contract_state
                && encode(&*caller_before)? == caller_deploy.contract_state,
            "composition snapshot differs from finalized deployments"
        );
        let amount = "7";
        let expected = "14";
        let opening = 101u64;
        let attempt_id = hex::encode(rand::random::<[u8; 32]>());
        let completed = composed_pair_witness(
            arguments_bundle,
            &arguments_deploy.contract_address,
            &attempt_id,
            amount,
            true,
            expected,
            composed_pair_value(expected, true),
        )?;
        let claim = crate::prepare(
            &arguments.plan,
            &completed.inputs.values,
            &arguments_before.data,
            &snapshot.state.parameters,
            arguments_address,
        )?;
        ensure!(
            claim.returns_json() == BTreeMap::from([("amount".into(), json!(expected))]),
            "claim returned the wrong amount"
        );
        let caller_id = hex::encode(rand::random::<[u8; 32]>());
        let caller_completion = if private.is_some() {
            Some(private_caller_witness(
                caller_bundle,
                &caller_deploy.contract_address,
                &caller_id,
                opening,
                amount,
                true,
                expected,
                amount,
            )?)
        } else {
            None
        };
        let direct_inputs;
        let caller_inputs = match &caller_completion {
            Some(invocation) => &invocation.inputs.values,
            None => {
                direct_inputs = BTreeMap::from([
                    ("opening".into(), json!(opening.to_string())),
                    ("requestAmount".into(), json!(amount)),
                    ("requestOkay".into(), json!(true)),
                    ("expected".into(), json!(expected)),
                ]);
                &direct_inputs
            }
        };
        let forward = crate::prepare(
            &caller.plan,
            caller_inputs,
            &caller_before.data,
            &snapshot.state.parameters,
            caller_address,
        )?;
        let entry = |operation: &Operation| EntryPointBuf(operation.entrypoint.as_bytes().to_vec());
        let intent = assemble_checked_calls(
            &[
                CheckedNativeCall {
                    execution: &forward,
                    circuit: &caller_circuit,
                    initial_context: QueryContext::new(caller_before.data.clone(), caller_address),
                    entry_point: entry(caller_operation),
                    communication_commitment_rand: Fr::from(53u64),
                },
                CheckedNativeCall {
                    execution: &claim,
                    circuit: &arguments_circuit,
                    initial_context: QueryContext::new(
                        arguments_before.data.clone(),
                        arguments_address,
                    ),
                    entry_point: entry(&ARGUMENTS),
                    communication_commitment_rand: Fr::from(opening),
                },
            ],
            &snapshot.state.parameters,
            ttl,
            &mut StdRng::from_entropy(),
        )?;
        {
            let mut calls = intent.calls();
            let first = calls.next().context("intent omitted forward")?;
            let second = calls.next().context("intent omitted claim")?;
            ensure!(
                first.address == caller_address
                    && first.entry_point == entry(caller_operation)
                    && second.address == arguments_address
                    && second.entry_point == entry(&ARGUMENTS)
                    && first.calls(second)
                    && calls.next().is_none(),
                "intent did not link forward to the deployed claim"
            );
        }
        let binding = intent.binding_commitment;
        let proved = PreparedComposition::from_intent(
            intent,
            &snapshot.state,
            &[
                CompositionMaterial {
                    bundle: &caller.bundles,
                    parameters: &caller_parameters,
                },
                CompositionMaterial {
                    bundle: &arguments.bundles,
                    parameters: &arguments_parameters,
                },
            ],
        )?
        .prove_locally(StdRng::from_entropy(), pending())
        .await
        .context("prove the funded pair composition")?;
        ensure!(
            proved.native().binding_commitment == binding && proved.native().calls().count() == 2,
            "proof attachment changed the composed intent"
        );

        let (bound, receipt) = match caller_completion {
            Some(writer) => {
                finalize_dual_pair(
                    &funded,
                    proved.native(),
                    writer.runtime,
                    &caller_id,
                    completed.runtime,
                    &attempt_id,
                )
                .await
            }
            None => {
                finalize_journaled_pair(&funded, proved.native(), completed.runtime, &attempt_id)
                    .await
            }
        }
        .context("finalize the funded pair composition")?;
        bound.check_receipt(&receipt)?;
        ensure!(
            receipt.event == ContractEvent::Call
                && receipt.contract_address == caller_deploy.contract_address
                && caller_deploy.finalized_height < receipt.height
                && bound.contract_event_counts()
                    == BTreeMap::from([
                        (caller_deploy.contract_address.clone(), 1),
                        (arguments_deploy.contract_address.clone(), 1),
                    ]),
            "wrong finalized composition identity or call counts"
        );
        let arguments_bytes = receipt
            .secondary_states
            .get(&arguments_deploy.contract_address)
            .context("finalized claim state missing")?;
        ensure!(
            receipt.secondary_states.len() == 1,
            "unexpected secondary states"
        );
        let caller_after: ContractState<Db> = native_decode(&receipt.contract_state)?;
        let arguments_after: ContractState<Db> = native_decode(arguments_bytes)?;
        check_initial_cell(&caller_after, &route_summary)?;
        check_cells(
            &arguments_after,
            &arguments.plan,
            &BTreeMap::from([("total".into(), json!("14"))]),
        )?;
        check_installed_operation(
            &caller_after,
            caller_operation.entrypoint,
            caller_bundle.file(Role::VerifierKey)?,
        )?;
        check_installed_operation(
            &arguments_after,
            ARGUMENTS.entrypoint,
            arguments_bundle.file(Role::VerifierKey)?,
        )?;
        ensure!(
            funded
                .node
                .finalized_contract_state(&receipt.contract_address)?
                .bytes
                == receipt.contract_state
                && &funded
                    .node
                    .finalized_contract_state(&arguments_deploy.contract_address)?
                    .bytes
                    == arguments_bytes,
            "finalized head differs from the composition receipt"
        );

        let report = json!({
            "schemaVersion": 1,
            "profile": funded.node.policy.profile,
            "genesis": funded.node.policy.genesis,
            "networkId": funded.node.policy.network_id,
            "runtimeCodeFingerprint": code,
            "runtimeMetadataFingerprint": metadata,
            "releaseCredit": false,
            "deployments": [arguments_evidence, caller_evidence],
            "call": {
                "height": receipt.height.to_string(),
                "blockHash": receipt.block_hash,
                "finalizedHeight": receipt.finalized_height.to_string(),
                "finalizedHash": receipt.finalized_hash,
                "transactionId": receipt.transaction_id,
                "intentId": receipt.intent_id,
                "contractAddress": receipt.contract_address,
                "event": receipt.event,
                "extrinsicHash": receipt.extrinsic_hash,
                "extrinsicIndex": receipt.extrinsic_index,
                "contractStateBytes": receipt.contract_state.len(),
                "contractStateSha256": artifacts::digest(&receipt.contract_state),
            },
            "callee": {
                "contractAddress": arguments_deploy.contract_address,
                "contractStateBytes": arguments_bytes.len(),
                "contractStateSha256": artifacts::digest(arguments_bytes),
            },
            "result": {"total": "14", "route": arguments_deploy.contract_address},
        });
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(evidence)?;
        file.write_all(&serde_json::to_vec_pretty(&report)?)?;
        file.write_all(b"\n")?;
        Ok(())
    })
}
