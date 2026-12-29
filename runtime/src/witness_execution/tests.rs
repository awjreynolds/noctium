use super::*;
use crate::{
    artifacts::{self, ContractBundleSet},
    control::TypedResponse,
    host::{Capability, Context, Limits, Operation, Provider},
};
use rand::rngs::OsRng;
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

const TTL: u64 = 2_000_000_000;

fn fixture_env(name: &str) -> String {
    std::env::var(format!("NOCTIUM_WITNESS_PUBLIC_{name}"))
        .unwrap_or_else(|_| panic!("missing NOCTIUM_WITNESS_PUBLIC_{name}"))
}

fn block_time_fixture_env(name: &str) -> String {
    std::env::var(format!("NOCTIUM_BLOCK_TIME_WITNESS_{name}"))
        .unwrap_or_else(|_| panic!("missing NOCTIUM_BLOCK_TIME_WITNESS_{name}"))
}

fn test_context(plan: &Json, attempt_id: &str) -> host::Context {
    let mut operations = BTreeMap::<String, Operation>::new();
    let mut providers = Vec::new();
    let mut capability_map = BTreeMap::<String, (String, BTreeSet<String>)>::new();
    for signature in plan["witnesses"].as_array().unwrap() {
        let name = signature["name"].as_str().unwrap().to_owned();
        let operation = signature["operation"].as_str().unwrap().to_owned();
        let capability = signature["capability"].as_str().unwrap().to_owned();
        let private_key = signature["privateKey"].as_str().map(str::to_owned);
        let parameters = signature["parameters"].as_array().unwrap();
        let mut argument_schema = parameters
            .iter()
            .map(|parameter| {
                (
                    parameter["name"].as_str().unwrap().to_owned(),
                    parameter["type"].as_str().unwrap().to_owned(),
                )
            })
            .collect::<BTreeMap<_, _>>();
        if operation == host::READ {
            argument_schema.insert("key".into(), "Key".into());
        }
        operations.insert(
            operation.clone(),
            Operation {
                operation: operation.clone(),
                argument_schema,
                result_schema: signature["resultType"].as_str().unwrap().to_owned(),
            },
        );
        let prefix = private_key
            .as_deref()
            .map(|key| {
                key.rsplit_once('/')
                    .map(|(root, _)| format!("{root}/"))
                    .unwrap_or_else(|| key.to_owned())
            })
            .unwrap_or_else(|| "lookup/".into());
        let entry = capability_map
            .entry(capability.clone())
            .or_insert_with(|| (prefix.clone(), BTreeSet::new()));
        assert_eq!(entry.0, prefix);
        entry.1.insert(operation.clone());
        if private_key.is_some() {
            entry.1.insert(host::STAGE.into());
        }
        providers.push(Provider {
            input: name,
            operation,
            capability,
            arguments: private_key
                .map(|key| BTreeMap::from([("key".into(), json!(key))]))
                .unwrap_or_default(),
        });
    }
    let private = capability_map
        .entry("private".into())
        .or_insert_with(|| ("cache/".into(), BTreeSet::new()));
    private.1.insert(host::STAGE.into());
    let mut capabilities = capability_map
        .into_iter()
        .map(|(id, (key_prefix, operations))| Capability {
            id,
            namespace: "noctium".into(),
            key_prefix,
            operations: operations.into_iter().collect(),
        })
        .collect::<Vec<_>>();
    capabilities.push(Capability {
        id: "commit".into(),
        namespace: "noctium".into(),
        key_prefix: "cache/".into(),
        operations: vec![host::CAS.into()],
    });
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "preview-r0".into(),
        attempt_id: attempt_id.into(),
        capabilities,
        operations: operations.into_values().collect(),
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn source_inputs(expected: &str) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("expected".into(), json!(expected)),
        ("seed".into(), json!("7")),
    ])
}

fn complete_source(execution: &mut WitnessExecution, attempt_id: &str) -> bool {
    for _ in 0..64 {
        let status = execution.advance().unwrap();
        match status["status"].as_str().unwrap() {
            "completed" => return true,
            "failed" => return false,
            "need_host" => {
                let request = &status["request"];
                let value = match request["name"].as_str().unwrap() {
                    "cache" => json!("1"),
                    "lookup" => json!("14"),
                    other => panic!("unexpected provider {other}"),
                };
                let response: TypedResponse = serde_json::from_value(json!({
                    "protocolVersion": 2,
                    "requestId": request["requestId"],
                    "attemptId": attempt_id,
                    "outcome": "value",
                    "operation": request["operation"],
                    "capability": request["capability"],
                    "schema": request["schema"],
                    "value": value,
                }))
                .unwrap();
                execution.resume_typed(response).unwrap();
            }
            other => panic!("unexpected source status {other}"),
        }
    }
    panic!("source witness exceeded the request bound")
}

fn deployment_state_context(
    target: &WitnessContractTarget,
    operation: &str,
    chain: Option<&client::ChainIdentity>,
) -> CurrentStateContext {
    use ledger::structure::ContractAction;

    let binding = target.deployment_binding(operation).unwrap();
    assert_eq!(
        target.deployment_intent().err(),
        Some(crate::proof::Error::KeysNotChecked)
    );
    let ContractAction::Deploy(deployment) = target
        .deployment_intent_for_test()
        .actions
        .iter_deref()
        .next()
        .unwrap()
    else {
        unreachable!()
    };
    let mut state_bytes = Vec::new();
    serialize::tagged_serialize(&deployment.initial_state, &mut state_bytes).unwrap();
    let checkpoint = "f".repeat(64);
    match chain {
        Some(chain) => binding.admit_committed_state_on_chain(
            &state_bytes,
            &state_bytes,
            &checkpoint,
            true,
            chain,
        ),
        None => binding.admit_committed_state(&state_bytes, &state_bytes, &checkpoint, true),
    }
    .unwrap()
}

#[test]
#[ignore = "requires the complete authenticated ConfidentialToken bundle set and official SRS"]
fn mint_failure_release_keeps_the_admitted_host_state() {
    use base_crypto::fab::AlignedValue;
    use onchain_runtime::state::StateValue;
    use sha2::{Digest, Sha256};
    use transient_crypto::{
        curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
        fab::AlignedValueExt,
        proofs::Zkir,
    };

    fn bytes(value: &[u8; 32]) -> Json {
        json!({"kind":"bytes","values":value})
    }

    fn drive(
        execution: &mut WitnessExecution,
        attempt: &str,
        account_secret: &[u8; 32],
        encryption_secret: &[u8; 32],
        seed: &[u8; 32],
    ) -> (Json, Vec<String>) {
        let mut requests = Vec::new();
        for _ in 0..64 {
            let status = execution.advance().unwrap();
            match status["status"].as_str().unwrap() {
                "completed" | "failed" => return (status.as_json().clone(), requests),
                "need_host" => {
                    let request = &status["request"];
                    let operation = request["operation"].as_str().unwrap();
                    assert_ne!(operation, host::STAGE);
                    assert_ne!(operation, host::CAS);
                    let value = if operation == host::READ {
                        let private = execution.private_request().unwrap();
                        let key = private["arguments"]["key"].as_str().unwrap();
                        assert!(key.starts_with("noctium/OpenZeppelinPort.Wallet/"));
                        match key.rsplit('/').next().unwrap() {
                            "accountSecret" => bytes(account_secret),
                            "encryptionSecret" => bytes(encryption_secret),
                            _ => panic!("unexpected wallet key"),
                        }
                    } else {
                        assert_eq!(request["name"], "OpenZeppelinPort.freshSeed");
                        bytes(seed)
                    };
                    requests.push(request["name"].as_str().unwrap().to_owned());
                    let response: TypedResponse = serde_json::from_value(json!({
                        "protocolVersion": 2,
                        "requestId": request["requestId"],
                        "attemptId": attempt,
                        "outcome": "value",
                        "operation": request["operation"],
                        "capability": request["capability"],
                        "schema": request["schema"],
                        "value": value,
                    }))
                    .unwrap();
                    execution.resume_typed(response).unwrap();
                }
                other => panic!("unexpected source status {other}"),
            }
        }
        panic!("source exceeded callback bound")
    }

    fn pending_fields(
        plan: &crate::Plan,
        state: &CurrentStateContext,
        recipient: &[u8; 32],
    ) -> Vec<Fr> {
        let slot = plan
            .state
            .iter()
            .position(|field| field.name == "pending")
            .unwrap();
        let StateValue::Array(root) = state.data_for_test().get_ref() else {
            panic!("missing root state")
        };
        let StateValue::Map(map) = root.get(slot).unwrap() else {
            panic!("missing pending map")
        };
        let key: AlignedValue = (*recipient).into();
        let record = map.get(&key).unwrap();
        let StateValue::Cell(record) = &*record else {
            panic!("missing pending record")
        };
        let mut fields = Vec::new();
        record.value_only_field_repr(&mut fields);
        assert_eq!(fields.len(), 4);
        fields
    }

    let bundle_root = std::path::PathBuf::from(
        std::env::var("NOCTIUM_MINT_FAILURE_BUNDLES").expect("set complete mint bundle root"),
    );
    let pins_bytes =
        std::fs::read(std::env::var("NOCTIUM_MINT_FAILURE_PINS").expect("set bundle pin file"))
            .unwrap();
    let pins: Json = serde_json::from_slice(&pins_bytes).unwrap();
    assert_eq!(
        pins["sourceSha256"],
        "505da74751bf46c35cbb46c694b7f956fa691380201217639ec94637ab91b153"
    );
    assert_eq!(
        pins["profileSha256"],
        "3fbf0838a7af4a60eed2ec47f8148c789ab5d3ab76f281a688ac38abe54be871"
    );
    let operations = pins["operations"].as_object().unwrap();
    assert_eq!(operations.len(), 16);
    assert_eq!(
        operations["registerWithKey"]["verifierKeySha256"],
        "a6cb7949a73503a01c71d78260fcf37a4435e125515369173c81dba608c3cdd7"
    );
    assert_eq!(
        operations["mint"]["verifierKeySha256"],
        "1554ffa150762a2cb616184a5f014af4cba965457776a7a1d0dc2ea834dee1a6"
    );
    assert_eq!(
        artifacts::digest(include_bytes!(
            "../../../examples/openzeppelin/ConfidentialToken.lean"
        )),
        pins["sourceSha256"].as_str().unwrap()
    );
    assert_eq!(
        artifacts::digest(include_bytes!(
            "../../../profiles/midnight-ledger-10-zkir-4.0.0-rc.2-target.json"
        )),
        pins["profileSha256"].as_str().unwrap()
    );
    let bundles = operations
        .iter()
        .map(|(name, record)| {
            let pin = record["manifestSha256"].as_str().unwrap();
            let bundle = artifacts::verify(&bundle_root.join(name), Some(pin)).unwrap();
            assert_eq!(
                artifacts::digest(
                    bundle
                        .source("examples/openzeppelin/ConfidentialToken.lean")
                        .unwrap()
                ),
                pins["sourceSha256"].as_str().unwrap()
            );
            assert_eq!(
                artifacts::digest(bundle.file(crate::artifacts::Role::Profile).unwrap()),
                pins["profileSha256"].as_str().unwrap()
            );
            assert_eq!(
                artifacts::digest(bundle.file(crate::artifacts::Role::VerifierKey).unwrap()),
                record["verifierKeySha256"].as_str().unwrap()
            );
            bundle
        })
        .collect();
    let set = ContractBundleSet::new(bundles).unwrap();
    let register = set.operation("registerWithKey").unwrap();
    let mint = set.operation("mint").unwrap();
    let mint_plan: crate::Plan =
        serde_json::from_slice(mint.file(crate::artifacts::Role::Plan).unwrap()).unwrap();
    let mint_control: Json =
        serde_json::from_slice(mint.file(crate::artifacts::Role::WitnessControl).unwrap()).unwrap();
    let srs_root = std::path::PathBuf::from(
        std::env::var("NOCTIUM_MINT_FAILURE_SRS").expect("set official SRS root"),
    );
    let parameters = |bundle: &crate::artifacts::VerifiedBundle| {
        let circuit =
            crate::load_circuit(bundle.file(crate::artifacts::Role::Circuit).unwrap()).unwrap();
        let k = circuit.k();
        let bytes = std::fs::read(srs_root.join(format!("bls_midnight_2p{k}"))).unwrap();
        let digest = match k {
            13 => "d3324910969c4cc54143b8045b649e5c3a4bd5fb7b8f85fe1b770f640ce1c803",
            15 => "724c7c3d779148bb113c7ee9c034b2f27db16e6bdf315fde90105a9bad00b1de",
            _ => panic!("unexpected mint or registration circuit degree {k}"),
        };
        assert_eq!(pins["srsSha256"][k.to_string()], digest);
        crate::proof::TrustedParameters::from_bytes(&bytes, k, digest).unwrap()
    };
    let register_parameters = parameters(register);
    let mint_parameters = parameters(mint);
    let target = WitnessContractTarget::from_state_config(
        set,
        br#"{"state":{"name_":"Noctium Token","symbol_":"NOC","decimals_":"6"}}"#,
        TTL,
        &mut OsRng,
    )
    .unwrap();
    let register_operation = target
        .operation("registerWithKey", &register_parameters, TTL)
        .unwrap();
    let mint_operation = target.operation("mint", &mint_parameters, TTL).unwrap();

    let account_secret = [17u8; 32];
    let encryption_secret = [7u8; 32];
    let recipient: [u8; 32] = Sha256::digest(account_secret).into();
    let mut tag = [0u8; 32];
    tag[..22].copy_from_slice(b"ElGamal:secretToScalar");
    let digest = Sha256::digest([tag.as_slice(), encryption_secret.as_slice()].concat());
    let secret = EmbeddedFr::from_le_bytes(&digest[..31]).unwrap();
    let key = EmbeddedGroupAffine::generator() * secret;
    let point = json!({
        "kind":"jubjubPoint",
        "x": crate::field_decimal(key.x().unwrap()),
        "y": crate::field_decimal(key.y().unwrap()),
    });
    let seed = [0x31u8; 32];
    let mut current = Some(deployment_state_context(&target, "registerWithKey", None));
    let register_attempt = "1".repeat(64);
    let register_control: Json = serde_json::from_slice(
        register_operation
            .bundle()
            .unwrap()
            .file(crate::artifacts::Role::WitnessControl)
            .unwrap(),
    )
    .unwrap();
    let mut registration = WitnessExecution::begin_contract_operation(
        &register_operation,
        &mut current,
        BTreeMap::from([
            ("accountId".into(), bytes(&recipient)),
            ("pk".into(), point.clone()),
        ]),
        test_context(&register_control, &register_attempt),
        &register_parameters,
        &ledger::structure::INITIAL_PARAMETERS,
    )
    .unwrap();
    let (registered, reads) = drive(
        &mut registration,
        &register_attempt,
        &account_secret,
        &encryption_secret,
        &seed,
    );
    assert_eq!(registered["status"], "completed");
    assert_eq!(reads.len(), 2);
    let registration_proof = registration.prepare_contract_proof(&mut OsRng).unwrap();
    current = Some(
        registration_proof
            .prepared
            .as_ref()
            .unwrap()
            .admit_predicted_state_for_test()
            .unwrap(),
    );

    let mint_inputs =
        |state: &CurrentStateContext, value: &str, epoch: &str, changed_read: bool| {
            let mut fields = pending_fields(&mint_plan, state, &recipient);
            if changed_read {
                fields[0] = fields[0] + Fr::from(1u64);
            }
            BTreeMap::from([
                ("recipient".into(), bytes(&recipient)),
                ("value".into(), json!(value)),
                ("recipientPk".into(), point.clone()),
                ("previousC1X".into(), json!(crate::field_decimal(fields[0]))),
                ("previousC1Y".into(), json!(crate::field_decimal(fields[1]))),
                ("previousC2X".into(), json!(crate::field_decimal(fields[2]))),
                ("previousC2Y".into(), json!(crate::field_decimal(fields[3]))),
                ("epoch".into(), json!(epoch)),
            ])
        };
    let first_attempt = "2".repeat(64);
    let first_inputs = mint_inputs(
        current.as_ref().unwrap(),
        &(u128::MAX - 1).to_string(),
        "1",
        false,
    );
    let mut first = WitnessExecution::begin_contract_operation(
        &mint_operation,
        &mut current,
        first_inputs,
        test_context(&mint_control, &first_attempt),
        &mint_parameters,
        &ledger::structure::INITIAL_PARAMETERS,
    )
    .unwrap();
    let (first_status, first_callbacks) = drive(
        &mut first,
        &first_attempt,
        &account_secret,
        &encryption_secret,
        &seed,
    );
    assert_eq!(first_status["status"], "completed");
    assert_eq!(first_callbacks, ["OpenZeppelinPort.freshSeed"]);
    let first_proof = first.prepare_contract_proof(&mut OsRng).unwrap();
    current = Some(
        first_proof
            .prepared
            .as_ref()
            .unwrap()
            .admit_predicted_state_for_test()
            .unwrap(),
    );
    let expected_state = current.as_ref().unwrap().data_for_test().clone();

    for (case, (attempt, value, epoch, changed_read)) in [
        ("3".repeat(64), "2", "2", false),
        ("4".repeat(64), "1", "1", false),
        ("5".repeat(64), "1", "2", true),
    ]
    .into_iter()
    .enumerate()
    {
        let inputs = mint_inputs(current.as_ref().unwrap(), value, epoch, changed_read);
        let mut failed = WitnessExecution::begin_contract_operation(
            &mint_operation,
            &mut current,
            inputs,
            test_context(&mint_control, &attempt),
            &mint_parameters,
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();
        let (status, callbacks) = drive(
            &mut failed,
            &attempt,
            &account_secret,
            &encryption_secret,
            &seed,
        );
        assert!(callbacks.len() <= 1);
        if case < 2 {
            assert_eq!(status["status"], "completed");
            assert!(matches!(
                failed.prepare_contract_proof(&mut OsRng),
                Err(Error::Proof(proof::Error::InvalidPrivateInput))
            ));
        } else {
            assert_eq!(status["status"], "failed", "case {case}");
            assert_eq!(status["error"]["code"], "execution_rejected");
            assert!(status["error"]["message"].is_null());
            assert!(matches!(
                failed.prepare_contract_proof(&mut OsRng),
                Err(Error::InvalidSource)
            ));
        }
        let (cancelled, restored) = failed.cancel_contract_operation().unwrap();
        assert_eq!(cancelled["status"], "cancelled");
        assert_eq!(restored.data_for_test(), &expected_state);
        current = Some(restored);
    }

    let retry_attempt = "6".repeat(64);
    let inputs = mint_inputs(current.as_ref().unwrap(), "1", "2", false);
    let mut retry = WitnessExecution::begin_contract_operation(
        &mint_operation,
        &mut current,
        inputs,
        test_context(&mint_control, &retry_attempt),
        &mint_parameters,
        &ledger::structure::INITIAL_PARAMETERS,
    )
    .unwrap();
    let (status, callbacks) = drive(
        &mut retry,
        &retry_attempt,
        &account_secret,
        &encryption_secret,
        &seed,
    );
    assert_eq!(status["status"], "completed");
    assert_eq!(callbacks, ["OpenZeppelinPort.freshSeed"]);
    assert!(retry.prepare_contract_proof(&mut OsRng).is_ok());
}

fn deployment_snapshot(
    target: &WitnessContractTarget,
    policy: &client::NetworkPolicy,
) -> client::Snapshot {
    use coin_structure::contract::ContractAddress;
    use ledger::structure::{ContractAction, LedgerState};
    use onchain_runtime::context::BlockContext;

    let ContractAction::Deploy(deployment) = target
        .deployment_intent_for_test()
        .actions
        .iter_deref()
        .next()
        .unwrap()
    else {
        unreachable!()
    };
    let address = ContractAddress(base_crypto::hash::HashOutput(
        hex::decode(target.contract_address())
            .unwrap()
            .try_into()
            .unwrap(),
    ));
    let mut state = LedgerState::<crate::Db>::new(policy.network_id.clone());
    state.contract = state
        .contract
        .insert(address, deployment.initial_state.clone());
    client::Snapshot {
        chain: client::ChainIdentity {
            network_id: policy.network_id.clone(),
            genesis: policy.genesis.clone(),
            spec_version: policy.spec_version,
            transaction_version: policy.transaction_version,
            profile: policy.profile.clone(),
        },
        finalized_hash: "f".repeat(64),
        height: 1,
        state,
        block: BlockContext::default(),
    }
}

#[test]
#[ignore = "requires the TypedWitnessBlockTime bundle and the K9 parameters"]
fn block_time_missing_snapshot_and_wrong_chain_keep_completed_source() {
    let bundle = artifacts::verify(
        std::path::Path::new(&block_time_fixture_env("BUNDLE")),
        Some(&block_time_fixture_env("MANIFEST_SHA256")),
    )
    .unwrap();
    let parameters_bytes = std::fs::read(block_time_fixture_env("PARAMETERS")).unwrap();
    let parameters_digest = block_time_fixture_env("PARAMETERS_SHA256");
    let parameters =
        TrustedParameters::from_bytes(&parameters_bytes, 9, &parameters_digest).unwrap();
    let control_plan: Json =
        serde_json::from_slice(bundle.file(Role::WitnessControl).unwrap()).unwrap();
    let entrypoint =
        serde_json::from_slice::<Json>(bundle.file(Role::Plan).unwrap()).unwrap()["entrypoint"]
            .as_str()
            .unwrap()
            .to_owned();
    let bundles = ContractBundleSet::new(vec![bundle]).unwrap();
    let contract =
        WitnessContractTarget::from_state_config(bundles, br#"{"state":{}}"#, TTL, &mut OsRng)
            .unwrap();
    let operation = contract.operation(&entrypoint, &parameters, TTL).unwrap();
    let policy = client::NetworkPolicy {
        network_id: "noctium-test".into(),
        genesis: "a".repeat(64),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 10u128.pow(22),
    };
    let snapshot = deployment_snapshot(&contract, &policy);
    let mut checkpoint = Some(deployment_state_context(
        &contract,
        &entrypoint,
        Some(&snapshot.chain),
    ));
    let attempt = "d".repeat(64);
    let mut execution = WitnessExecution::begin_contract_operation(
        &operation,
        &mut checkpoint,
        BTreeMap::from([
            ("expected".into(), json!("14")),
            ("seed".into(), json!("7")),
            ("cutoff".into(), json!("2000000000")),
            ("enabled".into(), json!(true)),
        ]),
        test_context(&control_plan, &attempt),
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
    )
    .unwrap();
    assert!(complete_source(&mut execution, &attempt));

    assert!(matches!(
        execution.prepare_contract_proof(&mut OsRng),
        Err(Error::Proof(proof::Error::InvalidPrivateInput))
    ));
    assert!(execution.session.is_some());
    assert!(execution.current_state.is_some());

    let mut wrong_policy = policy.clone();
    wrong_policy.genesis = "b".repeat(64);
    assert!(matches!(
        execution.prepare_contract_proof_with_snapshot(&snapshot, &wrong_policy, &mut OsRng),
        Err(Error::Proof(proof::Error::BindingMismatch))
    ));
    assert!(execution.session.is_some());
    assert!(execution.current_state.is_some());

    let mut other_chain_policy = policy.clone();
    other_chain_policy.genesis = "b".repeat(64);
    let other_chain_snapshot = deployment_snapshot(&contract, &other_chain_policy);
    other_chain_snapshot.validate(&other_chain_policy).unwrap();
    assert!(matches!(
        execution.prepare_contract_proof_with_snapshot(
            &other_chain_snapshot,
            &other_chain_policy,
            &mut OsRng
        ),
        Err(Error::Proof(proof::Error::BindingMismatch))
    ));
    assert!(execution.session.is_some());
    assert!(execution.current_state.is_some());

    let mut wrong_state = client::Snapshot {
        chain: snapshot.chain.clone(),
        finalized_hash: snapshot.finalized_hash.clone(),
        height: snapshot.height,
        state: snapshot.state.clone(),
        block: snapshot.block.clone(),
    };
    let address = coin_structure::contract::ContractAddress(base_crypto::hash::HashOutput(
        hex::decode(operation.contract_address())
            .unwrap()
            .try_into()
            .unwrap(),
    ));
    wrong_state.state.contract = wrong_state
        .state
        .contract
        .insert(address, Default::default());
    assert!(matches!(
        execution.prepare_contract_proof_with_snapshot(&wrong_state, &policy, &mut OsRng),
        Err(Error::Proof(proof::Error::BindingMismatch))
    ));
    assert!(execution.session.is_some());
    assert!(execution.current_state.is_some());

    let mut repriced = client::Snapshot {
        chain: snapshot.chain.clone(),
        finalized_hash: snapshot.finalized_hash.clone(),
        height: snapshot.height,
        state: snapshot.state.clone(),
        block: snapshot.block.clone(),
    };
    let mut changed = (*repriced.state.parameters).clone();
    changed.limits.transaction_byte_limit += 1;
    repriced.state.parameters = storage::arena::Sp::new(changed);
    assert!(matches!(
        execution.prepare_contract_proof_with_snapshot(&repriced, &policy, &mut OsRng),
        Err(Error::Proof(proof::Error::ChainParametersChanged))
    ));
    assert!(execution.session.is_some());
    assert!(execution.current_state.is_some());

    let proof = execution
        .prepare_contract_proof_with_snapshot(&snapshot, &policy, &mut OsRng)
        .unwrap();
    assert!(execution.session.is_none());
    assert!(execution.current_state.is_none());
    drop(proof);
}

#[test]
#[ignore = "requires authenticated witness bundle and pinned public SRS fixtures"]
fn cancelled_contract_source_returns_checkpoint_for_corrected_retry() {
    let bundle = artifacts::verify(
        std::path::Path::new(&fixture_env("BUNDLE")),
        Some(&fixture_env("MANIFEST_SHA256")),
    )
    .unwrap();
    let parameters_bytes = std::fs::read(fixture_env("PARAMETERS")).unwrap();
    let parameters_digest = fixture_env("PARAMETERS_SHA256");
    let parameters =
        TrustedParameters::from_bytes(&parameters_bytes, 9, &parameters_digest).unwrap();
    let control_plan: Json =
        serde_json::from_slice(bundle.file(Role::WitnessControl).unwrap()).unwrap();
    let entrypoint =
        serde_json::from_slice::<Json>(bundle.file(Role::Plan).unwrap()).unwrap()["entrypoint"]
            .as_str()
            .unwrap()
            .to_owned();
    let bundles = ContractBundleSet::new(vec![bundle]).unwrap();
    let contract =
        WitnessContractTarget::from_state_config(bundles, br#"{"state":{}}"#, TTL, &mut OsRng)
            .unwrap();
    let operation = contract.operation(&entrypoint, &parameters, TTL).unwrap();
    let checkpoint = deployment_state_context(&contract, &entrypoint, None);

    let mut available = Some(checkpoint);
    let mut rejected_inputs = source_inputs("15");
    rejected_inputs.insert("unexpected".into(), Json::Null);
    assert!(matches!(
        WitnessExecution::begin_contract_operation(
            &operation,
            &mut available,
            rejected_inputs,
            test_context(&control_plan, &"a".repeat(64)),
            &parameters,
            &ledger::structure::INITIAL_PARAMETERS,
        ),
        Err(Error::InvalidSource)
    ));
    assert!(available.is_some(), "constructor rejection keeps the token");

    let failed_attempt = "b".repeat(64);
    let mut failed = WitnessExecution::begin_contract_operation(
        &operation,
        &mut available,
        source_inputs("15"),
        test_context(&control_plan, &failed_attempt),
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
    )
    .unwrap();
    assert!(
        available.is_none(),
        "successful construction consumes the token"
    );
    assert!(!complete_source(&mut failed, &failed_attempt));
    let (cancelled, checkpoint) = failed.cancel_contract_operation().unwrap();
    assert_eq!(cancelled["status"], "cancelled");
    assert!(
        failed.session.is_none(),
        "cancellation drops the source Runtime"
    );
    assert!(failed.current_state.is_none());
    assert!(matches!(failed.advance(), Err(Error::State)));

    let retry_attempt = "c".repeat(64);
    let mut retry_state = Some(checkpoint);
    let mut retry = WitnessExecution::begin_contract_operation(
        &operation,
        &mut retry_state,
        source_inputs("14"),
        test_context(&control_plan, &retry_attempt),
        &parameters,
        &ledger::structure::INITIAL_PARAMETERS,
    )
    .unwrap();
    assert!(retry_state.is_none());
    assert!(complete_source(&mut retry, &retry_attempt));
    let proof = retry.prepare_contract_proof(&mut OsRng).unwrap();
    assert!(retry.current_state.is_none());
    assert!(matches!(
        retry.cancel_contract_operation(),
        Err(Error::State)
    ));
    drop(proof);
}
