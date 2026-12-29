use super::*;
use crate::refusal::refused;
use futures::{executor::block_on, future::pending};
use rand::rngs::StdRng;
use rand::{SeedableRng, rngs::OsRng};

fn bounded_scalars_call(parameters: &LedgerParameters) -> (NativeIntent, ContractState<Db>) {
    let mut plan_value: Json =
        serde_json::from_str(include_str!("../../tests/fixtures/unsigned/plan.json")).unwrap();
    plan_value["target"] = Json::String(crate::profile::NAME.into());
    plan_value["targetProfile"] = crate::profile::target_json();
    let plan: Plan = serde_json::from_value(plan_value).unwrap();
    let circuit =
        crate::load_circuit(&include_bytes!("../../tests/fixtures/unsigned/circuit.zkir")[..])
            .unwrap();
    let config: crate::Config = serde_json::from_value(serde_json::json!({
        "inputs": {"left":"255","right":"255","expected":"510"},
        "state":{}
    }))
    .unwrap();
    let ttl = 2_000_000_000;
    let target = crate::assembly::prepare_operation_map_deployment_target(
        &plan,
        "BoundedScalars",
        &config.state,
        &["apply".into()],
        vec![("apply".into(), ContractOperation::new(None, None))],
        ttl,
        &mut StdRng::seed_from_u64(41),
    )
    .unwrap();
    let ready = target.ready_state().unwrap();
    let (intent, _, _) = crate::assembly::prepare_call_for_ready_state(
        &plan,
        "BoundedScalars",
        "apply",
        &config,
        parameters,
        ContractOperation::new(None, None),
        &circuit,
        ttl,
        &target,
        &ready,
        &ready,
        None,
        None,
        &mut StdRng::seed_from_u64(42),
    )
    .unwrap();
    assert_eq!(intent.ttl.to_secs(), ttl);
    (intent, ready)
}

#[test]
fn a_skipped_operation_gets_the_gas_that_the_ledger_charges_for_it() {
    use onchain_runtime::{ops::Op, result_mode::ResultModeVerify, state::StateValue};

    let chain: LedgerParameters = decode(include_bytes!(
        "../../tests/fixtures/ledger-parameters/development.params"
    ))
    .unwrap();
    let mut cost_model = chain.cost_model.runtime_cost_model.clone();
    cost_model.noop_coeff_arg = CostDuration::from_picoseconds(7);
    let context = onchain_runtime::context::QueryContext::<Db>::new(
        onchain_runtime::state::ChargedState::new(StateValue::Null),
        Default::default(),
    );
    let gas = |program: &[Op<ResultModeVerify, Db>]| {
        let result = context.query(program, None, &cost_model).unwrap();
        result.gas_cost.compute_time.into_picoseconds()
    };
    for n in [1, 2, 40] {
        let charged = gas(&[Op::Noop { n }]) - gas(&[]);
        assert_eq!(noop_gas(&cost_model, n), Ok(charged), "{n}");
    }

    let mut old = onchain_runtime::transcript::Transcript::<Db> {
        gas: Default::default(),
        effects: Default::default(),
        program: vec![Op::Ckpt].into(),
        version: None,
    };
    old.gas.compute_time = CostDuration::from_picoseconds(1_000);
    let charged = gas(&[Op::Noop { n: 3 }]) - gas(&[]);
    let before = [Op::Noop { n: 3 }, Op::Ckpt];
    let after = [Op::Ckpt, Op::Noop { n: 3 }];
    for (activity, program) in [
        (vec![Some(3), None], &before),
        (vec![Some(1), Some(2), None], &before),
        (vec![None, Some(3)], &after),
    ] {
        let transcript = preview_transcript_activity(&old, &activity, &mut 0, &cost_model).unwrap();
        let found: Vec<_> = transcript.program.iter_deref().cloned().collect();
        assert_eq!(found, program, "{activity:?}");
        let grown = transcript.gas.compute_time.into_picoseconds() - 1_000;
        assert_eq!(grown, charged, "{activity:?}");
    }
}

#[test]
fn skipped_fields_are_bounded_and_coalesced_within_each_partition() {
    use onchain_runtime::ops::Op;
    let model = &ledger::structure::INITIAL_PARAMETERS
        .cost_model
        .runtime_cost_model;
    let old = onchain_runtime::transcript::Transcript::<Db> {
        gas: Default::default(),
        effects: Default::default(),
        program: vec![Op::Ckpt].into(),
        version: None,
    };
    let activity = [Some(0), None, Some(2), Some(3), None, Some(4)];
    let mut cursor = 0;
    for n in [5, 4] {
        let next = preview_transcript_activity(&old, &activity, &mut cursor, model).unwrap();
        assert_eq!(
            next.program.iter_deref().cloned().collect::<Vec<_>>(),
            [Op::Ckpt, Op::Noop { n }]
        );
    }
    assert_eq!(cursor, activity.len());
    for activity in [
        [Some(u32::MAX as usize), Some(1), None],
        [None, Some(u32::MAX as usize), Some(1)],
    ] {
        assert_eq!(
            preview_transcript_activity(&old, &activity, &mut 0, model).unwrap_err(),
            Error::UnsupportedActivity
        );
    }
}

#[test]
fn preview_rejects_an_extra_active_operation() {
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let (intent, _) = bounded_scalars_call(parameters);
    let call = intent.calls().next().unwrap();
    let preview = |activity: &[Option<usize>]| {
        preview_call_activity(
            call,
            activity,
            intent.binding_commitment.into(),
            &parameters.cost_model.runtime_cost_model,
        )
    };
    preview(&[None; 8]).unwrap();
    assert_eq!(preview(&[None; 9]).err(), Some(Error::UnsupportedActivity));
}

#[test]
fn deployment_arguments_reject_repeated_names() {
    let error =
        serde_json::from_str::<DeploymentArguments>(r#"{"state":{"seed":"1","s\u0065ed":"2"}}"#)
            .err()
            .expect("duplicate argument accepted");
    assert!(error.to_string().contains("duplicate"));
}

#[test]
fn live_fee_price_drift_keeps_the_native_call_statement() {
    use base_crypto::cost_model::FixedPoint;

    let prepared = ledger::structure::INITIAL_PARAMETERS.clone();
    let mut live = prepared.clone();
    live.fee_prices.overall_price = FixedPoint::from_u64_div(11, 1);
    let statement = |parameters: &LedgerParameters| {
        let (intent, _) = bounded_scalars_call(parameters);
        let call = intent.calls().next().unwrap();
        call.public_inputs(intent.binding_commitment.into())
            .unwrap()
    };
    assert_eq!(statement(&prepared), statement(&live));
}

#[test]
#[expect(
    clippy::result_large_err,
    reason = "Match the exact upstream transcript rejection in the test"
)]
fn a_call_carries_the_gas_of_the_chain_and_not_of_the_ledger_constant() {
    let chain: LedgerParameters = decode(include_bytes!(
        "../../tests/fixtures/ledger-parameters/development.params"
    ))
    .unwrap();
    let runs_on_the_chain = |parameters: &LedgerParameters| {
        let (intent, state) = bounded_scalars_call(parameters);
        let call = intent.calls().next().unwrap();
        let transcript = call.guaranteed_transcript.as_ref().unwrap();
        let program: Vec<_> = transcript.program.iter_deref().cloned().collect();
        onchain_runtime::context::QueryContext::new(state.data.clone(), call.address)
            .query(
                &program,
                Some(transcript.gas),
                &chain.cost_model.runtime_cost_model,
            )
            .map(|result| result.gas_cost.compute_time <= transcript.gas.compute_time)
    };
    assert!(runs_on_the_chain(&chain).unwrap());
    assert!(matches!(
        runs_on_the_chain(&ledger::structure::INITIAL_PARAMETERS),
        Err(onchain_runtime::error::TranscriptRejected::Execution(
            onchain_runtime::vm_error::OnchainProgramError::OutOfGas
        ))
    ));
}

#[test]
fn authority_rotation_abi_fixture() {
    let signer = base_crypto::schnorr::SigningKey::from_bytes(&[29; 32]).unwrap();
    let replacement = base_crypto::schnorr::SigningKey::from_bytes(&[30; 32]).unwrap();
    let address_hex = "181c38c2de305c3b00e899c2bd417448bb245dffe130f6b734f34687087f336d";
    let address = coin_structure::contract::ContractAddress(base_crypto::hash::HashOutput(
        hex::decode(address_hex).unwrap().try_into().unwrap(),
    ));
    let next_authority = ContractMaintenanceAuthority {
        committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
            replacement.verifying_key(),
        )],
        threshold: 1,
        counter: 2,
    };
    let update = signed_authority_rotation(
        address,
        1,
        next_authority.clone(),
        &signer,
        &mut rand::rngs::StdRng::seed_from_u64(1660),
    );
    assert_eq!(update.counter, 1);
    assert_eq!(update.updates.len(), 1);
    assert!(matches!(
        update.updates.iter_deref().next(),
        Some(ledger::structure::SingleUpdate::ReplaceAuthority(authority))
            if authority == &next_authority
    ));
    let signed = update.data_to_sign();
    let signed_by = update.signatures.iter_deref().next().unwrap();
    assert_eq!(signed_by.0, 0);
    let Signature::Schnorr(signature) = &signed_by.1 else {
        panic!("expected Schnorr signature");
    };
    assert!(signer.verifying_key().verify(&signed, signature));
    assert!(!replacement.verifying_key().verify(&signed, signature));
    let mut signature_bytes = Vec::new();
    signature.serialize(&mut signature_bytes).unwrap();
    let mut signer_key_bytes = Vec::new();
    signer
        .verifying_key()
        .serialize(&mut signer_key_bytes)
        .unwrap();
    let mut next_key_bytes = Vec::new();
    replacement
        .verifying_key()
        .serialize(&mut next_key_bytes)
        .unwrap();
    println!(
        "{}",
        serde_json::json!({
            "authorityRotationAbiFixture": {
                "address": address_hex,
                "counter": update.counter,
                "nextCounter": next_authority.counter,
                "threshold": next_authority.threshold,
                "tag": "ReplaceAuthority",
                "signerKeyHex": hex::encode(signer_key_bytes),
                "nextKeyHex": hex::encode(next_key_bytes),
                "dataToSignHex": hex::encode(signed),
                "signatureHex": hex::encode(signature_bytes),
            }
        })
    );
}

#[test]
#[ignore = "requires the externally pinned confidential-token bundle index"]
fn staged_installation_and_authority_rotation_bind_current_state() {
    let index = std::fs::read(std::env::var("NOCTIUM_STAGED_BUNDLE_INDEX").unwrap()).unwrap();
    assert_eq!(
        crate::artifacts::digest(&index),
        std::env::var("NOCTIUM_STAGED_BUNDLE_INDEX_SHA256").unwrap()
    );
    let locations: Json = serde_json::from_slice(&index).unwrap();
    let locations = locations.as_array().unwrap();
    let names: Vec<_> = locations
        .iter()
        .map(|entry| entry["name"].as_str().unwrap().to_owned())
        .collect();
    let bundles = ContractBundleSet::new(
        locations
            .iter()
            .map(|entry| {
                crate::artifacts::verify(
                    std::path::Path::new(entry["directory"].as_str().unwrap()),
                    Some(entry["manifestSha256"].as_str().unwrap()),
                )
                .unwrap()
            })
            .collect(),
    )
    .unwrap();
    let owner = base_crypto::schnorr::SigningKey::sample(OsRng);
    let foreign = base_crypto::schnorr::SigningKey::sample(OsRng);
    let target = WitnessContractTarget::from_staged_state_config(
        bundles,
        br#"{"state":{"name_":"Noctium Token","symbol_":"NOC","decimals_":"6"}}"#,
        &names[..8],
        owner.verifying_key(),
        2_000_000_000,
        &mut OsRng,
    )
    .unwrap();
    let initial = target.inner.deployment.ready_state().unwrap();
    assert_eq!(initial.maintenance_authority.counter, 0);
    let bytes = encode(&initial).unwrap();
    let current = target
        .deployment_binding("registerWithKey")
        .unwrap()
        .admit_committed_state(&bytes, &bytes, &"a".repeat(64), true)
        .unwrap();
    assert_eq!(initial.operations.size(), 8);
    assert_eq!(
        target
            .prepare_installation(
                &current,
                &names[8..],
                &owner,
                true,
                2_000_000_000,
                &mut OsRng,
            )
            .err(),
        Some(Error::KeysNotChecked)
    );
    target
        .check_keys(&crate::circuit_keys::local_parameters().unwrap())
        .unwrap();
    assert!(
        target
            .prepare_installation(
                &current,
                &names[8..],
                &foreign,
                true,
                2_000_000_000,
                &mut OsRng
            )
            .is_err()
    );
    assert!(
        target
            .prepare_installation(
                &current,
                &names[..1],
                &owner,
                false,
                2_000_000_000,
                &mut OsRng
            )
            .is_err()
    );
    assert!(
        target
            .prepare_installation(
                &current,
                &names[8..9],
                &owner,
                true,
                2_000_000_000,
                &mut OsRng
            )
            .is_err()
    );
    let (intent, binding) = target
        .prepare_installation(
            &current,
            &names[8..],
            &owner,
            true,
            2_000_000_000,
            &mut OsRng,
        )
        .unwrap();
    let expected: ContractState<Db> = decode(&binding.expected_state).unwrap();
    let mut ready = target.inner.ready_state.clone();
    ready.maintenance_authority.counter = 1;
    assert!(expected == ready);
    assert_eq!(expected.operations.size(), 16);
    assert!(expected.maintenance_authority.committee.is_empty());
    let Some(ContractAction::Maintain(update)) = intent.actions.iter_deref().next() else {
        panic!("expected native maintenance")
    };
    assert_eq!(update.counter, 0);
    let signature = update.signatures.iter_deref().next().unwrap();
    let Signature::Schnorr(signature) = &signature.1 else {
        panic!("expected Schnorr signature")
    };
    assert!(
        owner
            .verifying_key()
            .verify(&update.data_to_sign(), signature)
    );
    let proved = crate::native_client::proofless_maintenance(&intent).unwrap();
    assert_eq!(proved.actions.len(), 1);
    let admitted = binding
        .admit_committed_state(
            &binding.expected_state,
            &binding.expected_state,
            &"b".repeat(64),
            false,
        )
        .unwrap();
    assert!(admitted.state.operations == target.inner.ready_state.operations);
    assert!(admitted.state.maintenance_authority == ready.maintenance_authority);

    let next_owner = base_crypto::schnorr::SigningKey::sample(OsRng);
    let (install_intent, install_binding) = target
        .prepare_installation(
            &current,
            &names[8..],
            &owner,
            false,
            2_000_000_000,
            &mut OsRng,
        )
        .unwrap();
    let installed_state: ContractState<Db> = decode(&install_binding.expected_state).unwrap();
    assert_eq!(
        installed_state.operations,
        target.inner.ready_state.operations
    );
    assert_eq!(installed_state.maintenance_authority.counter, 1);
    assert_eq!(
        installed_state.maintenance_authority.committee,
        vec![ContractMaintenanceVerifyingKey::Schnorr(
            owner.verifying_key()
        )]
    );
    assert!(matches!(
        install_intent.actions.iter_deref().next(),
        Some(ContractAction::Maintain(_))
    ));
    let call_target = ContractOperationTarget {
        inner: target.inner.clone(),
        operation: names[0].clone(),
        manifest: String::new(),
        k: 1,
        proof_parameters_sha256: String::new(),
        ttl: 1,
    };
    let installed = install_binding
        .admit_committed_state(
            &install_binding.expected_state,
            &install_binding.expected_state,
            &"c".repeat(64),
            false,
        )
        .unwrap();
    assert!(
        !call_target.context_matches(&installed),
        "calls must stay blocked until the maintenance authority is locked"
    );

    assert!(
        target
            .prepare_authority_rotation(
                &installed,
                &foreign,
                next_owner.verifying_key(),
                2_000_000_000,
                &mut OsRng,
            )
            .is_err()
    );
    let (rotation, binding) = target
        .prepare_authority_rotation(
            &installed,
            &owner,
            next_owner.verifying_key(),
            2_000_000_000,
            &mut OsRng,
        )
        .unwrap();
    let expected: ContractState<Db> = decode(&binding.expected_state).unwrap();
    assert_eq!(expected.operations, installed.state.operations);
    assert_eq!(expected.data, installed.state.data);
    assert_eq!(expected.balance, installed.state.balance);
    assert_eq!(expected.maintenance_authority.counter, 2);
    assert_eq!(
        expected.maintenance_authority.committee,
        vec![ContractMaintenanceVerifyingKey::Schnorr(
            next_owner.verifying_key()
        )]
    );
    let Some(ContractAction::Maintain(update)) = rotation.actions.iter_deref().next() else {
        panic!("expected signed authority rotation")
    };
    assert_eq!(update.counter, 1);
    assert_eq!(update.updates.len(), 1);
    let Some(ledger::structure::SingleUpdate::ReplaceAuthority(authority)) =
        update.updates.iter_deref().next()
    else {
        panic!("rotation must replace only the maintenance authority")
    };
    assert_eq!(authority, &expected.maintenance_authority);
    let signature = update.signatures.iter_deref().next().unwrap();
    let Signature::Schnorr(signature) = &signature.1 else {
        panic!("expected a Schnorr maintenance signature")
    };
    assert!(
        owner
            .verifying_key()
            .verify(&update.data_to_sign(), signature)
    );
    assert!(crate::native_client::proofless_maintenance(&rotation).is_ok());

    let rotated = binding
        .admit_committed_state(
            &binding.expected_state,
            &binding.expected_state,
            &"d".repeat(64),
            false,
        )
        .unwrap();
    assert!(target.maintenance_context_matches(&rotated));
    assert!(!call_target.context_matches(&rotated));
    assert!(
        target
            .prepare_authority_rotation(
                &rotated,
                &owner,
                foreign.verifying_key(),
                2_000_000_000,
                &mut OsRng,
            )
            .is_err()
    );

    let unbound = CurrentStateContext {
        #[cfg(feature = "localnet")]
        inclusion: None,
        chain_identity: None,
        contract_set_identity: "different contract set".into(),
        deployment_identity: rotated.deployment_identity.clone(),
        state_schema_sha256: rotated.state_schema_sha256.clone(),
        address: rotated.address.clone(),
        identity: rotated.identity.clone(),
        state_bytes: rotated.state_bytes.clone(),
        state: rotated.state.clone(),
    };
    assert!(
        target
            .prepare_authority_rotation(
                &unbound,
                &next_owner,
                foreign.verifying_key(),
                2_000_000_000,
                &mut OsRng,
            )
            .is_err()
    );

    let (next_rotation, _) = target
        .prepare_authority_rotation(
            &rotated,
            &next_owner,
            foreign.verifying_key(),
            2_000_000_000,
            &mut OsRng,
        )
        .unwrap();
    let Some(ContractAction::Maintain(update)) = next_rotation.actions.iter_deref().next() else {
        panic!("new authority must be able to rotate the next key")
    };
    assert_eq!(update.counter, 2);

    let mut altered = expected;
    altered.maintenance_authority.counter += 1;
    let altered_bytes = encode(&altered).unwrap();
    assert!(
        binding
            .admit_committed_state(&altered_bytes, &altered_bytes, &"e".repeat(64), false)
            .is_err()
    );

    let (lock, lock_binding) = target
        .prepare_installation(&rotated, &[], &next_owner, true, 2_000_000_000, &mut OsRng)
        .unwrap();
    assert!(matches!(
        lock.actions.iter_deref().next(),
        Some(ContractAction::Maintain(_))
    ));
    let locked_state: ContractState<Db> = decode(&lock_binding.expected_state).unwrap();
    assert_eq!(locked_state.operations, target.inner.ready_state.operations);
    assert_eq!(locked_state.operations.size(), 16);
    assert_eq!(locked_state.maintenance_authority.counter, 3);
    assert!(locked_state.maintenance_authority.committee.is_empty());
    assert_eq!(locked_state.maintenance_authority.threshold, 1);
    let locked = lock_binding
        .admit_committed_state(
            &lock_binding.expected_state,
            &lock_binding.expected_state,
            &"f".repeat(64),
            false,
        )
        .unwrap();
    assert!(call_target.context_matches(&locked));
}

fn issue67_supply_fixture(name: &str) -> String {
    std::env::var(format!("NOCTIUM_ISSUE67_SUPPLY_{name}"))
        .unwrap_or_else(|_| panic!("missing NOCTIUM_ISSUE67_SUPPLY_{name}"))
}

fn issue67_supply_total(state_bytes: &[u8]) -> String {
    use onchain_runtime::state::StateValue;
    use transient_crypto::fab::AlignedValueExt;

    let state: ContractState<Db> = decode(state_bytes).unwrap();
    let StateValue::Array(array) = state.data.get_ref() else {
        panic!("expected contract state array")
    };
    let StateValue::Cell(value) = array.get(0).unwrap() else {
        panic!("expected totalSupply cell")
    };
    let mut fields = Vec::new();
    value.value_only_field_repr(&mut fields);
    assert_eq!(fields.len(), 1);
    crate::field_decimal(fields[0])
}

fn issue67_supply_bundles() -> ContractBundleSet {
    macro_rules! committed {
        ($operation:literal, $extension:literal) => {
            include_bytes!(concat!(
                "../../tests/fixtures/openzeppelin-supply/321/OpenZeppelinPort.PublicSupply.",
                $operation,
                $extension
            ))
            .as_slice()
        };
    }
    // The committed plan also names its circuit file. The bundled plan does not.
    let without_file_name = |plan: &[u8]| {
        let mut plan: Json = serde_json::from_slice(plan).unwrap();
        plan["circuit"].as_object_mut().unwrap().remove("file");
        plan
    };
    let bundle = |tag: &str, plan: &[u8], circuit: &[u8]| {
        let bundle = crate::artifacts::verify(
            std::path::Path::new(&issue67_supply_fixture(&format!("{tag}_BUNDLE"))),
            Some(&issue67_supply_fixture(&format!("{tag}_MANIFEST_SHA256"))),
        )
        .unwrap();
        assert_eq!(
            without_file_name(bundle.file(Role::Plan).unwrap()),
            without_file_name(plan)
        );
        assert_eq!(bundle.file(Role::Circuit).unwrap(), circuit);
        bundle
    };
    ContractBundleSet::new(vec![
        bundle(
            "ADD",
            committed!("addSupply", ".impact.json"),
            committed!("addSupply", ".zkir"),
        ),
        bundle(
            "SUB",
            committed!("subSupply", ".impact.json"),
            committed!("subSupply", ".zkir"),
        ),
    ])
    .unwrap()
}

fn issue67_supply_parameters(name: &str, k: u8, digest: &str) -> TrustedParameters {
    let bytes = std::fs::read(issue67_supply_fixture(name)).unwrap();
    TrustedParameters::from_bytes(&bytes, k, digest).unwrap()
}

fn issue67_client_descriptor() -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({
        "abiVersion": 1,
        "policy": {
            "networkId": "noctium-test",
            "genesis": "8".repeat(64),
            "specVersion": 1,
            "transactionVersion": 4,
            "profile": crate::profile::NAME,
            "maxDust": "1"
        },
        "capabilities": {
            "chain": "chain",
            "funding": "wallet",
            "signing": "signer",
            "journal": "store"
        }
    }))
    .unwrap()
}

fn issue67_client_setup() -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({
        "hostContext": {
            "protocolVersion": 1,
            "namespace": "noctium-test",
            "baseRevision": "r0",
            "attemptId": "c".repeat(64),
            "capabilities": [{
                "id": "commit",
                "namespace": "noctium-test",
                "keyPrefix": "cache/",
                "operations": [crate::host::CAS]
            }],
            "operations": [],
            "providers": [],
            "commitCapability": "commit"
        },
        "stages": []
    }))
    .unwrap()
}

fn issue43_fixture(name: &str) -> String {
    std::env::var(format!("NOCTIUM_ISSUE43_{name}"))
        .unwrap_or_else(|_| panic!("missing NOCTIUM_ISSUE43_{name}"))
}

fn issue43_empty_activity_fixture(name: &str) -> String {
    std::env::var(format!("NOCTIUM_ISSUE43_EMPTY_{name}"))
        .unwrap_or_else(|_| panic!("missing NOCTIUM_ISSUE43_EMPTY_{name}"))
}

#[test]
fn contract_state_binding_rejects_wrong_operation_and_successor() {
    let state = ContractState::<Db>::default();
    let expected = encode(&state).unwrap();
    let binding = ContractStateBinding {
        contract_set_identity: "11".repeat(32),
        deployment_identity: "22".repeat(32),
        state_schema_sha256: "33".repeat(32),
        address: "44".repeat(32),
        operation: "apply".into(),
        context_identity: "55".repeat(32),
        current_state_sha256: Some(hex::encode(Sha256::digest(&expected))),
        current_state: Some(expected.clone()),
        expected_state: expected.clone(),
        deployment: false,
    };
    assert!(binding.matches_target("44".repeat(32).as_str(), "apply"));
    assert!(!binding.matches_target("44".repeat(32).as_str(), "claim"));
    let token = binding
        .admit_committed_state(&expected, &expected, &"aa".repeat(32), false)
        .unwrap();
    assert_eq!(token.state_bytes, expected);
    let mut wrong_successor = expected.clone();
    wrong_successor.push(0);
    refused(
        binding.admit_committed_state(&wrong_successor, &wrong_successor, &"aa".repeat(32), false),
        "BindingMismatch",
    );
}

#[test]
#[ignore = "requires authenticated PublicSupply operation bundles and trusted K9 and K10 SRS fixtures"]
fn public_supply_scalar_handoff_binds_operation_and_current_state() {
    let bundles = issue67_supply_bundles();
    let state_config = br#"{"state":{}}"#;
    let ttl = 2_000_000_000;
    let contract =
        WitnessContractTarget::from_state_config(bundles, state_config, ttl, &mut OsRng).unwrap();
    let params9 = issue67_supply_parameters(
        "PARAMETERS_K9",
        9,
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    );
    let params10 = issue67_supply_parameters(
        "PARAMETERS_K10",
        10,
        "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42",
    );
    let add = contract.operation("addSupply", &params9, ttl).unwrap();
    let sub = contract.operation("subSupply", &params9, ttl).unwrap();
    assert_eq!(add.contract_address(), sub.contract_address());
    assert_eq!(add.k(), 9);
    assert_eq!(sub.k(), 9);

    // This test-only admission stands in for the later native client receipt/checkpoint
    // owner. It does not claim finalized-ledger evidence.
    let deployment_binding = contract.deployment_binding("addSupply").unwrap();
    let initial_bytes = deployment_binding.expected_state.clone();
    let mut current = Some(
        deployment_binding
            .admit_committed_state(&initial_bytes, &initial_bytes, &"a".repeat(64), true)
            .unwrap(),
    );
    assert_eq!(issue67_supply_total(&initial_bytes), "0");

    let amount5 = BTreeMap::from([("amount".to_owned(), serde_json::json!("5"))]);
    assert!(matches!(
        add.prepare_call(
            &mut current,
            &params10,
            amount5.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
            &mut OsRng
        ),
        Err(Error::InvalidParameters)
    ));
    assert!(current.is_some(), "bad SRS must preserve the state token");
    let prepared_add = add
        .prepare_call(
            &mut current,
            &params9,
            amount5,
            &ledger::structure::INITIAL_PARAMETERS,
            &mut OsRng,
        )
        .unwrap();
    assert!(
        current.is_none(),
        "successful preparation consumes the token"
    );
    let add_binding = prepared_add.contract_binding.as_ref().unwrap();
    assert!(add_binding.matches_operation_target(&add));
    let state5_bytes = add_binding.expected_state.clone();
    assert_eq!(issue67_supply_total(&state5_bytes), "5");

    // One local proof exercises the public typed client handoff. A wrong selected operation
    // is rejected first and leaves the proved value available for the correct operation.
    let proved =
        block_on(prepared_add.prove(&LocalProver::new(OsRng), &params9, MAX_RESPONSE, pending()))
            .unwrap();
    let mut proved = Some(proved);
    let descriptor = issue67_client_descriptor();
    let setup = issue67_client_setup();
    assert!(matches!(
        contract.start_call_client(&sub, &mut proved, &descriptor, &setup),
        Err(crate::witness_execution::Error::Proof(
            Error::BindingMismatch
        ))
    ));
    assert!(
        proved.is_some(),
        "wrong operation must preserve the proved value"
    );
    let client = contract
        .start_call_client(&add, &mut proved, &descriptor, &setup)
        .unwrap();
    assert_eq!(client.status()["status"], "ready");
    assert!(
        proved.is_none(),
        "successful startup consumes the proved value"
    );

    let mut current5 = Some(
        add_binding
            .admit_committed_state(&state5_bytes, &state5_bytes, &"b".repeat(64), false)
            .unwrap(),
    );
    let amount2 = BTreeMap::from([("amount".to_owned(), serde_json::json!("2"))]);
    assert!(matches!(
        sub.prepare_call(
            &mut current5,
            &params10,
            amount2.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
            &mut OsRng
        ),
        Err(Error::InvalidParameters)
    ));
    assert!(
        current5.is_some(),
        "bad per-operation SRS must preserve state"
    );

    // A fresh deployment over the same immutable bundle set has a different retained
    // address/deployment identity, so its test token cannot satisfy this selected CALL.
    let other = WitnessContractTarget::from_state_config(
        issue67_supply_bundles(),
        state_config,
        ttl,
        &mut OsRng,
    )
    .unwrap();
    let other_binding = other.deployment_binding("subSupply").unwrap();
    let other_initial = other_binding.expected_state.clone();
    let mut wrong_state = Some(
        other_binding
            .admit_committed_state(&other_initial, &other_initial, &"d".repeat(64), true)
            .unwrap(),
    );
    assert!(matches!(
        sub.prepare_call(
            &mut wrong_state,
            &params9,
            amount2.clone(),
            &ledger::structure::INITIAL_PARAMETERS,
            &mut OsRng
        ),
        Err(Error::BindingMismatch)
    ));
    assert!(
        wrong_state.is_some(),
        "foreign deployment token must remain owned"
    );

    let prepared_sub = sub
        .prepare_call(
            &mut current5,
            &params9,
            amount2,
            &ledger::structure::INITIAL_PARAMETERS,
            &mut OsRng,
        )
        .unwrap();
    assert!(current5.is_none());
    let sub_binding = prepared_sub.contract_binding.as_ref().unwrap();
    assert!(sub_binding.matches_operation_target(&sub));
    assert_eq!(sub_binding.address, add_binding.address);
    assert_eq!(
        sub_binding.deployment_identity,
        add_binding.deployment_identity
    );
    assert_eq!(issue67_supply_total(&sub_binding.expected_state), "3");
}

#[test]
#[ignore = "requires authenticated conditional-write bundle, private config and trusted SRS"]
fn inactive_guarded_write_matches_native_noop_preview_and_binds_skipped_fields() {
    let bundle_dir = issue43_fixture("BUNDLE");
    let manifest_digest = issue43_fixture("MANIFEST_SHA256");
    let bundle =
        crate::artifacts::verify(std::path::Path::new(&bundle_dir), Some(&manifest_digest))
            .unwrap();
    let config_bytes = std::fs::read(issue43_fixture("PRIVATE_CONFIG")).unwrap();
    let parameters_bytes = std::fs::read(issue43_fixture("PROOF_PARAMETERS")).unwrap();
    let parameters_digest = issue43_fixture("PROOF_PARAMETERS_SHA256");
    let ttl = 2_000_000_000;
    bundle
        .check_keys(&crate::circuit_keys::local_parameters().unwrap())
        .unwrap();
    let mut prepared = PreparedProof::from_config(
        &bundle,
        &config_bytes,
        &ledger::structure::INITIAL_PARAMETERS,
        ttl,
        &mut OsRng,
    )
    .unwrap();
    let parameters =
        TrustedParameters::from_bytes(&parameters_bytes, prepared.k(), &parameters_digest).unwrap();
    assert_eq!(
        prepared.activity,
        [
            None,
            None,
            Some(5),
            Some(5),
            Some(1),
            Some(4),
            Some(5),
            Some(5),
            Some(1),
        ]
    );
    let ContractAction::Call(source_call) = prepared.intent.actions.iter_deref().next().unwrap()
    else {
        unreachable!()
    };
    let preview = preview_call_activity(
        source_call,
        &prepared.activity,
        prepared.intent.binding_commitment.into(),
        &prepared.chain_parameters.cost_model.runtime_cost_model,
    )
    .unwrap();
    assert_eq!(preview.statement, prepared.statement);

    let cost_model = &prepared.chain_parameters.cost_model.runtime_cost_model;
    let noop_charge = |count: u32| {
        u128::from(cost_model.noop_constant.into_picoseconds())
            + u128::from(cost_model.noop_coeff_arg.into_picoseconds()) * u128::from(count)
    };
    for (source, previewed) in [
        (
            source_call.guaranteed_transcript.as_deref(),
            preview.call.guaranteed_transcript.as_deref(),
        ),
        (
            source_call.fallible_transcript.as_deref(),
            preview.call.fallible_transcript.as_deref(),
        ),
    ] {
        match (source, previewed) {
            (Some(source), Some(previewed)) => {
                let added_noop_gas: u128 = previewed
                    .program
                    .iter_deref()
                    .filter_map(|op| match op {
                        onchain_runtime::ops::Op::Noop { n } => Some(noop_charge(*n)),
                        _ => None,
                    })
                    .sum();
                assert_eq!(
                    u128::from(previewed.gas.compute_time.into_picoseconds()),
                    u128::from(source.gas.compute_time.into_picoseconds()) + added_noop_gas,
                    "each present partition charges its own inserted Noops"
                );
            }
            (None, None) => {}
            _ => panic!("preview changed transcript partition presence"),
        }
    }

    let mut bad_active_count = prepared.activity.clone();
    bad_active_count.push(None);
    assert_eq!(
        preview_call_activity(
            source_call,
            &bad_active_count,
            prepared.intent.binding_commitment.into(),
            cost_model,
        )
        .err(),
        Some(Error::UnsupportedActivity)
    );

    let proved = block_on(prepared.prove(
        &LocalProver::new(OsRng),
        &parameters,
        MAX_RESPONSE,
        pending(),
    ))
    .unwrap();
    let ContractAction::Call(actual) = proved.native().actions.iter_deref().next().unwrap() else {
        unreachable!()
    };
    assert_eq!(
        actual.guaranteed_transcript,
        preview.call.guaranteed_transcript
    );
    assert_eq!(actual.fallible_transcript, preview.call.fallible_transcript);
    assert_eq!(
        actual
            .public_inputs(proved.native().binding_commitment.into())
            .unwrap(),
        prepared.statement
    );
    let noop_fields = actual
        .guaranteed_transcript
        .iter()
        .chain(actual.fallible_transcript.iter())
        .flat_map(|transcript| transcript.program.iter_deref())
        .filter_map(|op| match op {
            onchain_runtime::ops::Op::Noop { n } => Some(*n),
            _ => None,
        })
        .try_fold(0u32, u32::checked_add)
        .unwrap();
    assert_eq!(noop_fields, 26);

    let ContractAction::Call(call) = proved.native().actions.iter_deref().next().unwrap() else {
        unreachable!()
    };
    let ProofVersioned::V4(proof) = &call.proof else {
        unreachable!()
    };
    let response = encode(&ProofVersioned::V4(proof.clone())).unwrap();
    assert_eq!(
        prepared.verify_response(&parameters, &response, MAX_RESPONSE),
        Ok(())
    );
    let skipped_field = prepared
        .statement
        .iter()
        .enumerate()
        .skip(2)
        .find_map(|(index, field)| (*field == Fr::from(0u64)).then_some(index))
        .expect("skipped Noop fields are public zero elements");
    prepared.statement[skipped_field] = Fr::from(1u64);
    assert_eq!(
        prepared.verify_response(&parameters, &response, MAX_RESPONSE),
        Err(Error::InvalidProof)
    );

    let bundle_dir = issue43_empty_activity_fixture("BUNDLE");
    let manifest_digest = issue43_empty_activity_fixture("MANIFEST_SHA256");
    let bundle =
        crate::artifacts::verify(std::path::Path::new(&bundle_dir), Some(&manifest_digest))
            .unwrap();
    let config_bytes = std::fs::read(issue43_empty_activity_fixture("PRIVATE_CONFIG")).unwrap();
    let parameters_bytes =
        std::fs::read(issue43_empty_activity_fixture("PROOF_PARAMETERS")).unwrap();
    let parameters_digest = issue43_empty_activity_fixture("PROOF_PARAMETERS_SHA256");
    bundle
        .check_keys(&crate::circuit_keys::local_parameters().unwrap())
        .unwrap();
    let empty_prepared = PreparedProof::from_config(
        &bundle,
        &config_bytes,
        &ledger::structure::INITIAL_PARAMETERS,
        ttl,
        &mut OsRng,
    )
    .unwrap();
    assert!(empty_prepared.activity.iter().all(Option::is_some));
    assert_eq!(empty_prepared.activity.iter().flatten().sum::<usize>(), 26);
    let ContractAction::Call(empty_source_call) =
        empty_prepared.intent.actions.iter_deref().next().unwrap()
    else {
        unreachable!()
    };
    let empty_source_transcript = empty_source_call
        .guaranteed_transcript
        .as_ref()
        .expect("all-inactive source retains an empty transcript container");
    assert_eq!(empty_source_transcript.program.len(), 0);
    assert!(empty_source_call.fallible_transcript.is_none());
    let empty_cost = &ledger::structure::INITIAL_PARAMETERS
        .cost_model
        .runtime_cost_model;
    let empty_preview = preview_call_activity(
        empty_source_call,
        &empty_prepared.activity,
        empty_prepared.intent.binding_commitment.into(),
        empty_cost,
    )
    .unwrap();
    assert_eq!(empty_preview.statement, empty_prepared.statement);
    assert!(empty_preview.call.fallible_transcript.is_none());
    let empty_preview_transcript = empty_preview
        .call
        .guaranteed_transcript
        .as_ref()
        .expect("preview keeps the empty guaranteed partition");
    assert_eq!(
        empty_preview_transcript
            .program
            .iter_deref()
            .filter_map(|op| match op {
                onchain_runtime::ops::Op::Noop { n } => Some(*n),
                _ => None,
            })
            .collect::<Vec<_>>(),
        [26]
    );
    assert_eq!(
        u128::from(empty_preview_transcript.gas.compute_time.into_picoseconds()),
        u128::from(empty_source_transcript.gas.compute_time.into_picoseconds())
            + u128::from(empty_cost.noop_constant.into_picoseconds())
            + 26 * u128::from(empty_cost.noop_coeff_arg.into_picoseconds()),
        "the empty partition charges its trailing Noop"
    );
    let empty_parameters =
        TrustedParameters::from_bytes(&parameters_bytes, empty_prepared.k(), &parameters_digest)
            .unwrap();
    let empty_proved = block_on(empty_prepared.prove(
        &LocalProver::new(OsRng),
        &empty_parameters,
        MAX_RESPONSE,
        pending(),
    ))
    .unwrap();
    let ContractAction::Call(empty_actual) =
        empty_proved.native().actions.iter_deref().next().unwrap()
    else {
        unreachable!()
    };
    assert_eq!(
        empty_actual.guaranteed_transcript,
        empty_preview.call.guaranteed_transcript
    );
    assert_eq!(
        empty_actual.fallible_transcript,
        empty_preview.call.fallible_transcript
    );
    assert_eq!(
        empty_actual
            .public_inputs(empty_proved.native().binding_commitment.into())
            .unwrap(),
        empty_prepared.statement
    );
    let empty_noop_fields = empty_actual
        .guaranteed_transcript
        .iter()
        .chain(empty_actual.fallible_transcript.iter())
        .flat_map(|transcript| transcript.program.iter_deref())
        .filter_map(|op| match op {
            onchain_runtime::ops::Op::Noop { n } => Some(*n),
            _ => None,
        })
        .try_fold(0u32, u32::checked_add)
        .unwrap();
    assert_eq!(empty_noop_fields, 26);
    assert_eq!(
        empty_actual
            .guaranteed_transcript
            .as_ref()
            .unwrap()
            .program
            .iter_deref()
            .filter(|op| !matches!(op, onchain_runtime::ops::Op::Noop { .. }))
            .count(),
        0
    );
}

#[test]
#[ignore = "requires the NativeCaller bundle, its private inputs, the K9 parameters and another verifier key"]
fn real_crypto_rejects_each_statement_field_and_wrong_key() {
    let root = std::env::var("NOCTIUM_TEST_BUNDLE").unwrap();
    let digest = std::env::var("NOCTIUM_TEST_MANIFEST_SHA256").unwrap();
    let config = std::fs::read(std::env::var("NOCTIUM_TEST_PRIVATE_CONFIG").unwrap()).unwrap();
    let parameters =
        std::fs::read(std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS").unwrap()).unwrap();
    let parameter_digest = std::env::var("NOCTIUM_TEST_PROOF_PARAMETERS_SHA256").unwrap();
    let bundle = crate::artifacts::verify(root.as_ref(), Some(&digest)).unwrap();
    bundle
        .check_keys(&crate::circuit_keys::local_parameters().unwrap())
        .unwrap();
    let mut prepared = PreparedProof::from_config(
        &bundle,
        &config,
        &ledger::structure::INITIAL_PARAMETERS,
        2_000_000_000,
        &mut OsRng,
    )
    .unwrap();
    let params =
        TrustedParameters::from_bytes(&parameters, prepared.k(), &parameter_digest).unwrap();
    let proved =
        block_on(prepared.prove(&LocalProver::new(OsRng), &params, MAX_RESPONSE, pending()))
            .unwrap();
    let ContractAction::Call(call) = proved.native().actions.iter_deref().next().unwrap() else {
        unreachable!()
    };
    let ProofVersioned::V4(proof) = &call.proof else {
        unreachable!()
    };
    let response = encode(&ProofVersioned::V4(proof.clone())).unwrap();
    prepared
        .verify_response(&params, &response, MAX_RESPONSE)
        .unwrap();
    // Binding, communication commitment and every public statement field receive independent tests.
    for index in 0..prepared.statement.len() {
        let old = prepared.statement[index];
        prepared.statement[index] = old + Fr::from(1u64);
        assert_eq!(
            prepared.verify_response(&params, &response, MAX_RESPONSE),
            Err(Error::InvalidProof),
            "statement index {index}"
        );
        prepared.statement[index] = old;
    }
    let other = std::fs::read(std::env::var("NOCTIUM_TEST_OTHER_VERIFIER").unwrap()).unwrap();
    let other: VerifierKey = decode(&other).unwrap();
    other.init().unwrap();
    prepared.material.verifier = other;
    assert_eq!(
        prepared.verify_response(&params, &response, MAX_RESPONSE),
        Err(Error::InvalidProof)
    );
}
