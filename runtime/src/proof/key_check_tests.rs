use super::{
    CompositionMaterial, CurrentStateContext, Error, LayoutMigration, MaintenanceRequest,
    PreparedProof, TrustedParameters, WitnessContractTarget, composition,
    maintenance_proposal::KeyUpdate, refuse_oversized_request,
};
use crate::{
    CheckedCircuit, Db, Plan,
    artifacts::{self, ContractBundleSet, Role, VerifiedBundle},
    assembly::{CheckedNativeCall, assemble_checked_calls},
    bundles::{Fixture, circuit_with_hashes, parameters::TestParameters, verifier_with_conditions},
    circuit_keys::while_too_large,
    native_ffi::{
        INVALID_ARGUMENT, INVALID_RESPONSE, LIMIT, MAX_BYTES, OK, noctium_native_advance,
        noctium_native_begin, noctium_native_composition_owner_begin,
        noctium_native_composition_owner_free, noctium_native_contract_target_begin,
        noctium_native_contract_target_check_keys, noctium_native_contract_target_free,
        noctium_native_free, noctium_native_private_free, noctium_native_private_length,
        noctium_native_private_request, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length, noctium_native_resume, request_payload,
        tests::turn_with_the_work_slots,
    },
    profile,
    proof_parameters::parameter_bytes,
};
use base_crypto::schnorr::SigningKey;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use ledger::structure::{INITIAL_PARAMETERS, LedgerState};
use midnight_proofs::utils::SerdeFormat;
use onchain_runtime::{
    context::QueryContext,
    state::{ContractOperation, ContractState, EntryPointBuf},
};
use rand::{
    Rng, SeedableRng,
    rngs::{OsRng, StdRng},
};
use serde_json::{Value, json};
use std::collections::BTreeMap;
use transient_crypto::proofs::ParamsProverProvider;

pub(super) const TTL: u64 = 2_000_000_000;
const MAX_RESPONSE: usize = 1_048_576;

fn trusted_parameters(k: u8) -> (Vec<u8>, TrustedParameters) {
    let mut bytes = Vec::new();
    let parameters = block_on(TestParameters.get_params(k)).unwrap();
    parameters
        .0
        .write(&mut bytes, SerdeFormat::RawBytes)
        .unwrap();
    let digest = crate::artifacts::digest(&bytes);
    let trusted = TrustedParameters::from_bytes(&bytes, k, &digest).unwrap();
    (bytes, trusted)
}

pub(crate) fn k9() -> (Vec<u8>, TrustedParameters) {
    trusted_parameters(9)
}

fn operation_with_conditions(conditions: usize) -> ContractOperation {
    let bytes = verifier_with_conditions(conditions);
    let verifier = serialize::tagged_deserialize(bytes.as_slice()).unwrap();
    ContractOperation::new(Some(verifier), None)
}

fn other_operations(own: &ContractOperation) -> [(&'static str, ContractOperation); 4] {
    let mut rng = StdRng::seed_from_u64(1);
    let mut beside = own.clone();
    beside.v3 = Some(rng.r#gen()); // old ledger form, refused
    let mut second = own.clone();
    second.v2 = Some(rng.r#gen()); // old ledger form, refused
    let mut alone = beside.clone();
    alone.v4 = None;
    [
        (
            "the key of a circuit with one condition less",
            operation_with_conditions(1),
        ),
        ("an older key beside the own key", beside),
        ("the oldest key beside the own key", second),
        ("only an older key", alone),
    ]
}

fn plan(bundle: &VerifiedBundle) -> Plan {
    serde_json::from_slice(bundle.file(Role::Plan).unwrap()).unwrap()
}

fn contract(
    bundle: &VerifiedBundle,
    operations: &[(&str, &ContractOperation)],
) -> ContractState<Db> {
    let mut state = ContractState::<Db> {
        data: crate::create_state(&plan(bundle), &BTreeMap::new()).unwrap(),
        ..Default::default()
    };
    for (name, operation) in operations {
        let entry = EntryPointBuf(name.as_bytes().to_vec());
        state.operations = state.operations.insert(entry, (*operation).clone());
    }
    state
}

fn replacement_target(
    fixture: &Fixture,
    operations: &[&str],
    prior: &VerifiedBundle,
) -> WitnessContractTarget {
    WitnessContractTarget::from_staged_verifier_replacement_config(
        module(fixture, operations),
        prior,
        br#"{"state":{}}"#,
        SigningKey::sample(OsRng).verifying_key(),
        TTL,
        &mut OsRng,
    )
    .unwrap()
}

fn module(fixture: &Fixture, operations: &[&str]) -> ContractBundleSet {
    let bundles = operations.iter().map(|name| fixture.verified(name));
    ContractBundleSet::new(bundles.collect()).unwrap()
}

pub(super) fn deployed(target: &WitnessContractTarget, operation: &str) -> CurrentStateContext {
    let binding = target.deployment_binding(operation).unwrap();
    let raw = binding.expected_state().to_vec();
    binding
        .admit_committed_state(&raw, &raw, &"f".repeat(64), true)
        .unwrap()
}

fn replacement_of_call() -> MaintenanceRequest {
    let request = json!({"abiVersion": 1, "ttl": TTL,
        "action": {"kind": "replaceVerifier", "operation": "call"}});
    MaintenanceRequest::parse(request.to_string().as_bytes()).unwrap()
}

fn refusal(checked: crate::artifacts::Result<()>) -> Option<&'static str> {
    checked.err().map(|error| error.code)
}

#[test]
fn a_replacement_and_its_first_deployment_need_checked_keys() {
    let prior_fixture = Fixture::new();
    prior_fixture.assemble_with_conditions(&[("call", 0), ("other", 3)]);
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2), ("other", 3)]);
    for conditions in [2, 1] {
        fixture.use_verifier_of("call", conditions);
        for prior_is_checked in [false, true] {
            let prior = prior_fixture.verified("call");
            if prior_is_checked {
                prior.check_keys(&TestParameters).unwrap();
            }
            let target = replacement_target(&fixture, &["call", "other"], &prior);
            let current = deployed(&target, "call");
            let replace = || {
                target
                    .propose_maintenance(&current, &replacement_of_call())
                    .err()
            };
            let deploy = || target.deployment_intent().err();
            let refused = Some(Error::KeysNotChecked);
            assert_eq!((replace(), deploy()), (refused.clone(), refused.clone()));
            let checked = refusal(target.check_keys(&TestParameters));
            if conditions == 1 {
                assert_eq!(checked, Some("key_mismatch"));
                assert_eq!((replace(), deploy()), (refused.clone(), refused));
            } else {
                assert_eq!(checked, None);
                assert_eq!(replace(), None);
                assert_eq!(deploy(), if prior_is_checked { None } else { refused });
            }
        }
    }
}

#[test]
fn one_wrong_key_refuses_every_replacement_of_the_contract() {
    let prior_fixture = Fixture::new();
    prior_fixture.assemble_with_conditions(&[("call", 0), ("other", 3)]);
    let prior = prior_fixture.verified("call");
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2), ("other", 3)]);
    fixture.use_verifier_of("other", 1);
    let target = replacement_target(&fixture, &["call", "other"], &prior);
    let current = deployed(&target, "call");
    let checked = refusal(target.check_keys(&TestParameters));
    assert_eq!(checked, Some("key_mismatch"));
    let proposal = target.propose_maintenance(&current, &replacement_of_call());
    assert_eq!(proposal.err(), Some(Error::KeysNotChecked));
}

#[test]
fn an_installation_needs_checked_keys() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2), ("other", 3)]);
    let owner = SigningKey::sample(OsRng);
    for conditions in [3, 1] {
        fixture.use_verifier_of("other", conditions);
        let target = WitnessContractTarget::from_staged_state_config(
            module(&fixture, &["call", "other"]),
            br#"{"state":{}}"#,
            &["call".into()],
            owner.verifying_key(),
            TTL,
            &mut OsRng,
        )
        .unwrap();
        let current = deployed(&target, "call");
        let names = ["other".into()];
        let install = || {
            target
                .prepare_installation(&current, &names, &owner, true, TTL, &mut OsRng)
                .err()
        };
        let refused = Some(Error::KeysNotChecked);
        assert_eq!(install(), refused);
        let checked = refusal(target.check_keys(&TestParameters));
        if conditions == 1 {
            assert_eq!((checked, install()), (Some("key_mismatch"), refused));
        } else {
            assert_eq!((checked, install()), (None, None));
        }
    }
}

#[test]
fn a_proposal_refuses_updates_that_do_not_give_the_state_it_shows() {
    let prior_fixture = Fixture::new();
    prior_fixture.assemble_with_conditions(&[("call", 0), ("other", 3)]);
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2), ("other", 3)]);
    let prior = prior_fixture.verified("call");
    let target = replacement_target(&fixture, &["call", "other"], &prior);
    target.check_keys(&TestParameters).unwrap();
    prior.check_keys(&TestParameters).unwrap();
    let current = deployed(&target, "call");
    let entry = |name: &str| EntryPointBuf(name.as_bytes().to_vec());
    let verifier = |name| target.circuit_verifier(name).unwrap();
    let insert = |name, verifier| KeyUpdate::Insert(entry(name), verifier);
    let mut shown = current.state.clone();
    shown.maintenance_authority.counter += 1;
    let mut later = shown.maintenance_authority.clone();
    later.counter += 1;
    let operation = verifier("call").operation();
    shown.operations = shown.operations.insert(entry("call"), operation);
    let propose = |updates| {
        target
            .maintenance_proposal(&current, &shown, updates, TTL)
            .err()
    };
    let replace = |verifier| vec![KeyUpdate::Remove(entry("call")), insert("call", verifier)];
    assert_eq!(propose(replace(verifier("call"))), None);
    let refused = Some(Error::BindingMismatch);
    let old = prior.circuit_verifier().unwrap().clone();
    assert_eq!(propose(replace(verifier("other"))), refused);
    assert_eq!(propose(replace(old)), refused);
    assert_eq!(propose(vec![]), refused);
    let right = || replace(verifier("call"));
    for extra in [
        KeyUpdate::Remove(entry("other")),
        insert("third", verifier("other")),
        KeyUpdate::ReplaceAuthority(later),
    ] {
        let updates = right().into_iter().chain([extra]).collect();
        assert_eq!(propose(updates), refused);
    }
}

pub(super) fn byte_total(
    cells: &Value,
    prior: Option<&Value>,
    constructor: Option<Value>,
) -> Fixture {
    let fixture = Fixture::of("ByteTotal");
    let mut plan = fixture.json("entry.impact.json");
    let mut metadata = fixture.json("noctium.json");
    plan["state"] = cells.clone();
    if let Some(prior) = prior {
        metadata["contracts"][0]["priorState"] = prior.clone();
        plan["priorState"] = prior.clone();
    }
    if let Some(constructor) = constructor {
        metadata["contracts"][0]["constructor"] = constructor.clone();
        plan["constructor"] = constructor;
    }
    for (name, value) in [("entry.impact.json", plan), ("noctium.json", metadata)] {
        std::fs::write(fixture.path(name), value.to_string()).unwrap();
    }
    fixture
}

fn byte_total_versions() -> [Fixture; 3] {
    let cell = |name, bound| json!({"name": name, "kind": {"cell": format!("UIntRange<{bound}>")}});
    let mut layout = cell("layout", 65536);
    let old = json!([cell("low", 256), cell("high", 256)]);
    let step = byte_total(&json!([cell("sum", 65536), layout]), Some(&old), None);
    layout["sealed"] = json!(true);
    let version = json!({"tag": "uint", "value": "512", "maximum": "512"});
    let version = json!({"tag": "cast", "type": "UIntRange<65536>", "value": version});
    let constructor = json!({"parameters": [], "initializers": [{
        "state": "layout", "type": "UIntRange<65536>",
        "value": {"kind": "scalarExpression", "expression": version}}]});
    let next = byte_total(
        &json!([cell("sum", 65536), layout]),
        None,
        Some(constructor),
    );
    let prior = byte_total(&old, None, None);
    prior.assemble_with_conditions(&[("store", 0), ("total", 1)]);
    step.assemble_with_conditions(&[("migrate", 2)]);
    next.assemble_with_conditions(&[("increase", 3), ("total", 4)]);
    [prior, step, next]
}

#[test]
fn a_layout_upgrade_needs_the_checked_keys_of_both_new_versions() {
    let [prior, step, next] = byte_total_versions();
    for (migrate, total) in [(2, 4), (1, 4), (2, 1)] {
        step.use_verifier_of("migrate", migrate);
        next.use_verifier_of("total", total);
        let migration = LayoutMigration::new(
            module(&prior, &["store", "total"]),
            module(&step, &["migrate"]),
            module(&next, &["increase", "total"]),
            br#"{"state":{}}"#,
            SigningKey::sample(OsRng).verifying_key(),
            TTL,
            &mut OsRng,
        )
        .unwrap();
        let current = deployed(migration.prior(), "store");
        let upgrade = || {
            migration
                .propose_upgrade(
                    &current,
                    TTL,
                    &ledger::structure::INITIAL_PARAMETERS,
                    &mut OsRng,
                )
                .err()
        };
        let deploy = |version: &WitnessContractTarget| version.deployment_intent().err();
        let refused = Some(Error::KeysNotChecked);
        assert_eq!(deploy(migration.prior()), refused);
        migration.prior().check_keys(&TestParameters).unwrap();
        assert_eq!(deploy(migration.prior()), None);
        assert_eq!(upgrade(), refused);
        let checked = refusal(migration.migration().check_keys(&TestParameters));
        assert_eq!(checked, (migrate == 1).then_some("key_mismatch"));
        assert_eq!(upgrade(), refused);
        let checked = refusal(migration.next().check_keys(&TestParameters));
        assert_eq!(checked, (total == 1).then_some("key_mismatch"));
        let all_checked = (migrate, total) == (2, 4);
        let empty_step = Some(Error::LayoutMismatch);
        let expected = if all_checked { &empty_step } else { &refused };
        assert_eq!(&upgrade(), expected);
        assert_eq!(deploy(migration.migration()), refused);
        assert_eq!(deploy(migration.next()), refused);
    }
}

#[test]
fn a_composed_call_needs_the_key_of_its_bundle_on_the_chain() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2), ("other", 3)]);
    let bundles = ["call", "other"].map(|name| fixture.verified(name));
    let module = ContractBundleSet::new(bundles.into()).unwrap();
    let (_, parameters) = k9();
    let bundle = module.operation("call").unwrap();
    let (own, sibling) = (operation_with_conditions(2), operation_with_conditions(3));
    let address = ContractAddress(base_crypto::hash::HashOutput([7; 32]));
    let circuit = crate::load_circuit(bundle.file(Role::Circuit).unwrap()).unwrap();
    let data = contract(bundle, &[]).data;
    let execution = crate::prepare(
        &plan(bundle),
        &BTreeMap::new(),
        &data,
        &INITIAL_PARAMETERS,
        address,
    )
    .unwrap();
    let call = CheckedNativeCall {
        execution: &execution,
        circuit: &circuit,
        initial_context: QueryContext::new(data, address),
        entry_point: EntryPointBuf(b"call".to_vec()),
        communication_commitment_rand: OsRng.r#gen(),
    };
    let intent = assemble_checked_calls(&[call], &INITIAL_PARAMETERS, TTL, &mut OsRng).unwrap();
    let call = intent.calls().next().unwrap();
    let material = |operations: &[(&str, &ContractOperation)], is_callee| {
        let mut snapshot = LedgerState::<Db>::new("local-test");
        let state = contract(bundle, operations);
        snapshot.contract = snapshot.contract.insert(address, state);
        let selection = CompositionMaterial {
            bundle: &module,
            parameters: &parameters,
        };
        composition::material_for_call(call, &snapshot, &selection, is_callee).err()
    };
    let refused = Some(Error::BindingMismatch);
    for is_callee in [false, true] {
        assert_eq!(
            material(&[("call", &own), ("other", &sibling)], is_callee),
            None
        );
        assert_eq!(material(&[("call", &own)], is_callee), None);
        assert_eq!(material(&[("other", &sibling)], is_callee), refused);
        for (case, operation) in other_operations(&own) {
            let found = material(&[("call", &operation), ("other", &sibling)], is_callee);
            assert_eq!(found, refused, "{case}");
        }
    }
    for (case, operation) in other_operations(&sibling) {
        let operations = [("call", &own), ("other", &operation)];
        assert_eq!(material(&operations, false), None, "{case}");
        assert_eq!(material(&operations, true), refused, "{case}");
    }
}

fn owner_begin(descriptor: &Value, state: &[u8], ledger: &[u8], srs: &[u8]) -> i32 {
    let _turn = turn_with_the_work_slots();
    let descriptor = descriptor.to_string();
    let entropy: [u8; 32] = OsRng.r#gen();
    let (mut owner, mut offer) = (0, 0);
    let status = unsafe {
        noctium_native_composition_owner_begin(
            descriptor.as_ptr(),
            descriptor.len(),
            b"{}".as_ptr(),
            2,
            state.as_ptr(),
            state.len(),
            ledger.as_ptr(),
            ledger.len(),
            srs.as_ptr(),
            srs.len(),
            entropy.as_ptr(),
            entropy.len(),
            &mut owner,
            &mut offer,
        )
    };
    if status == OK {
        assert_eq!(noctium_native_result_free(offer), OK);
        assert_eq!(noctium_native_composition_owner_free(owner), OK);
    }
    status
}

#[test]
fn a_bundle_of_more_than_16_mebibytes_opens_through_the_c_interface() {
    let fixture = Fixture::new();
    let sixteen_mebibytes = 16 * 1024 * 1024;
    std::fs::write(
        fixture.path("Contract.lean"),
        vec![b' '; sixteen_mebibytes + 1],
    )
    .unwrap();
    fixture.assemble_with_conditions(&[("call", 2)]);
    assert_eq!(owner_on_chain(&fixture, &operation_with_conditions(2)), OK);
}

#[test]
fn a_proof_request_through_the_c_interface_carries_a_key_above_the_message_limit() {
    let fixture = Fixture::new();
    std::fs::write(fixture.path("entry.zkir"), circuit_with_hashes(1)).unwrap();
    fixture.record("call", "entry.impact.json", "entry.zkir");
    fixture.assemble("call");
    let bundle = fixture.verified("call");
    let key = bundle.file(Role::ProverKey).unwrap().len();
    assert!(key > MAX_BYTES);
    let (srs, parameters) = trusted_parameters(bundle.key_size().unwrap().k);
    let descriptor = json!({
        "abiVersion": 1, "profile": profile::NAME, "bundleDirectory": fixture.path("call"),
        "trustedManifestSha256": bundle.authenticated_manifest_sha256(),
        "proofParametersSha256": parameters.sha256(), "k": parameters.k(), "ttl": TTL,
        "proofServiceCapability": "proof", "maxResponseBytes": MAX_BYTES,
    })
    .to_string();
    let config = br#"{"inputs":{},"state":{}}"#;
    let mut chain = Vec::new();
    serialize::tagged_serialize(&INITIAL_PARAMETERS, &mut chain).unwrap();
    let _turn = turn_with_the_work_slots();
    let entropy: [u8; 32] = OsRng.r#gen();
    let (mut session, mut request, mut length) = (0, 0, 0);
    let status = unsafe {
        noctium_native_begin(
            descriptor.as_ptr(),
            descriptor.len(),
            config.as_ptr(),
            config.len(),
            chain.as_ptr(),
            chain.len(),
            srs.as_ptr(),
            srs.len(),
            entropy.as_ptr(),
            entropy.len(),
            &mut session,
        )
    };
    assert_eq!(status, OK);
    unsafe {
        assert_eq!(noctium_native_private_request(session, &mut request), OK);
        assert_eq!(noctium_native_private_length(request, &mut length), OK);
    }
    assert!(length > key);
    assert_eq!(noctium_native_private_free(request), OK);
    assert_eq!(noctium_native_free(session), OK);
}

#[test]
fn a_proof_request_above_the_address_space_or_a_length_field_is_refused() {
    let address_space_of_32_bits = i32::MAX as u64;
    let half = 1 << 30;
    let request = |parts: &[usize]| refuse_oversized_request(parts, address_space_of_32_bits);
    assert_eq!(request(&[half, half - 1]), Ok(()));
    assert_eq!(request(&[half, half]), Err(Error::Limit));
    let wraps_to_a_small_number = [1 << 31, 1 << 31, 5];
    assert_eq!(request(&wraps_to_a_small_number), Err(Error::Limit));
    let largest_part = u32::MAX as usize;
    let of_a_64_bit_host = |parts: &[usize]| refuse_oversized_request(parts, i64::MAX as u64);
    assert_eq!(of_a_64_bit_host(&[largest_part, largest_part]), Ok(()));
    assert_eq!(of_a_64_bit_host(&[largest_part + 1]), Err(Error::Limit));
}

#[test]
fn a_private_proof_request_has_its_exact_size_or_is_a_limit() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    let (_, parameters) = k9();
    let bundle = fixture.verified("call");
    bundle.check_keys(&parameters).unwrap();
    let config = br#"{"inputs":{},"state":{}}"#;
    let prepared =
        PreparedProof::from_config(&bundle, config, &INITIAL_PARAMETERS, TTL, &mut OsRng).unwrap();
    let request = request_payload(&prepared, &parameters, MAX_BYTES).unwrap();
    assert_eq!(request.capacity(), request.len());
    let mut preimage = prepared.preimage().unwrap().clone();
    preimage.binding_input = prepared.statement[0];
    let mut material = prepared.material.native.clone();
    material.ir_source = super::encode(
        crate::load_circuit(material.ir_source.as_slice())
            .unwrap()
            .as_ir(),
    )
    .unwrap();
    let original = super::encode(&(
        super::ProofPreimageVersioned::V2(std::sync::Arc::new(preimage)),
        Some(material),
        Option::<super::Fr>::None,
    ))
    .unwrap();
    assert!(request.as_slice() == original.as_slice());
    let too_large = request_payload(&prepared, &parameters, MAX_BYTES + 1);
    assert_eq!(too_large.err(), Some(LIMIT));
}

fn open_and_check_target(fixture: &Fixture, too_large: Option<&CheckedCircuit>) -> [i32; 2] {
    let _turn = turn_with_the_work_slots();
    let bundle = fixture.verified("call");
    let (srs, parameters) = k9();
    let descriptor = json!({
        "abiVersion": 1, "profile": profile::NAME, "ttl": TTL,
        "journalDirectory": fixture.path("journal"),
        "operations": [{
            "bundleDirectory": fixture.path("call"),
            "trustedManifestSha256": bundle.authenticated_manifest_sha256(),
        }],
    })
    .to_string();
    let state = br#"{"state":{}}"#;
    let entropy: [u8; 32] = OsRng.r#gen();
    let (mut target, mut metadata) = (0, 0);
    let opened = unsafe {
        noctium_native_contract_target_begin(
            descriptor.as_ptr(),
            descriptor.len(),
            state.as_ptr(),
            state.len(),
            entropy.as_ptr(),
            entropy.len(),
            &mut target,
            &mut metadata,
        )
    };
    if opened != OK {
        return [opened, opened];
    }
    let check = json!({
        "abiVersion": 1, "k": 9, "proofParametersSha256": parameters.sha256(),
    })
    .to_string();
    let checked = || unsafe {
        noctium_native_contract_target_check_keys(
            target,
            check.as_ptr(),
            check.len(),
            srs.as_ptr(),
            srs.len(),
        )
    };
    let checked = match too_large {
        Some(circuit) => while_too_large(circuit, checked),
        None => checked(),
    };
    assert_eq!(noctium_native_result_free(metadata), OK);
    assert_eq!(noctium_native_contract_target_free(target), OK);
    [opened, checked]
}

#[test]
fn the_c_interface_reports_a_circuit_above_the_largest_k_as_a_limit() {
    let conditions_of_no_other_test = 7;
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", conditions_of_no_other_test)]);
    let own = operation_with_conditions(conditions_of_no_other_test);
    let circuit = fixture.verified("call");
    let circuit = crate::load_circuit(circuit.file(Role::Circuit).unwrap()).unwrap();
    let malformed_state = b"state";
    assert_eq!(owner_on_chain(&fixture, &own), OK);
    assert_eq!(owner_in_state(&fixture, malformed_state), INVALID_ARGUMENT);
    assert_eq!(proof_session(&fixture, "call"), OK);
    assert_eq!(open_and_check_target(&fixture, None), [OK, OK]);
    assert_eq!(open_and_check_target(&fixture, Some(&circuit)), [OK, LIMIT]);
    while_too_large(&circuit, || {
        assert_eq!(owner_on_chain(&fixture, &own), LIMIT);
        assert_eq!(owner_in_state(&fixture, malformed_state), LIMIT);
        assert_eq!(proof_session(&fixture, "call"), LIMIT);
        assert_eq!(open_and_check_target(&fixture, None), [LIMIT, LIMIT]);
    });
}

#[test]
fn public_parameters_have_the_sizes_that_midnight_publishes() {
    let published = [(9, 98_692), (17, 25_166_212), (18, 50_332_036)];
    for (k, bytes) in published {
        assert_eq!(parameter_bytes(k), bytes);
    }
    assert_eq!(TrustedParameters::MAX_BYTES as u64, parameter_bytes(25));
}

fn owner_on_chain(fixture: &Fixture, operation: &ContractOperation) -> i32 {
    let contract = contract(&fixture.verified("call"), &[("call", operation)]);
    let mut state = Vec::new();
    serialize::tagged_serialize(&contract, &mut state).unwrap();
    owner_in_state(fixture, &state)
}

fn owner_in_state(fixture: &Fixture, state: &[u8]) -> i32 {
    let bundle = fixture.verified("call");
    let (srs, parameters) = k9();
    let descriptor = json!({
        "abiVersion": 1, "profile": profile::NAME, "bundleDirectory": fixture.path("call"),
        "trustedManifestSha256": bundle.authenticated_manifest_sha256(),
        "proofParametersSha256": parameters.sha256(), "k": 9, "ttl": TTL,
        "networkId": "local-test", "contractAddress": "07".repeat(32),
    });
    let mut chain = Vec::new();
    serialize::tagged_serialize(&INITIAL_PARAMETERS, &mut chain).unwrap();
    owner_begin(&descriptor, state, &chain, &srs)
}

#[test]
fn a_c_composition_owner_needs_the_key_of_its_bundle_on_the_chain() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    let own = operation_with_conditions(2);
    assert_eq!(owner_on_chain(&fixture, &own), OK);
    for (case, operation) in other_operations(&own) {
        assert_eq!(
            owner_on_chain(&fixture, &operation),
            INVALID_ARGUMENT,
            "{case}"
        );
    }
}

#[test]
fn a_c_composition_owner_needs_the_keys_of_its_own_circuit() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    for (conditions, status) in [(2, OK), (1, INVALID_ARGUMENT)] {
        fixture.use_verifier_of("call", conditions);
        let installed = operation_with_conditions(conditions);
        assert_eq!(owner_on_chain(&fixture, &installed), status, "{conditions}");
    }
}

fn begin_proof(fixture: &Fixture, bundle: &str, profile: &str) -> (i32, u64) {
    let (srs, parameters) = k9();
    let manifest = std::fs::read(fixture.path(bundle).join("manifest.json")).unwrap();
    let descriptor = json!({
        "abiVersion": 1, "profile": profile, "bundleDirectory": fixture.path(bundle),
        "trustedManifestSha256": artifacts::digest(&manifest),
        "proofParametersSha256": parameters.sha256(), "k": 9, "ttl": TTL,
        "proofServiceCapability": "host.prover", "maxResponseBytes": MAX_RESPONSE,
    })
    .to_string();
    let config = r#"{"inputs":{},"state":{}}"#;
    let mut chain = Vec::new();
    serialize::tagged_serialize(&INITIAL_PARAMETERS, &mut chain).unwrap();
    let entropy: [u8; 32] = OsRng.r#gen();
    let mut session = 99;
    let status = unsafe {
        noctium_native_begin(
            descriptor.as_ptr(),
            descriptor.len(),
            config.as_ptr(),
            config.len(),
            chain.as_ptr(),
            chain.len(),
            srs.as_ptr(),
            srs.len(),
            entropy.as_ptr(),
            entropy.len(),
            &mut session,
        )
    };
    (status, session)
}

fn proof_session(fixture: &Fixture, bundle: &str) -> i32 {
    let _turn = turn_with_the_work_slots();
    let (status, session) = begin_proof(fixture, bundle, profile::NAME);
    if status == OK {
        assert_eq!(noctium_native_free(session), OK);
    } else {
        assert_eq!(session, 0);
    }
    status
}

fn pending_request(session: u64) -> Value {
    let (mut token, mut length, mut written) = (0, 0, 0);
    assert_eq!(unsafe { noctium_native_advance(session, &mut token) }, OK);
    assert_eq!(
        unsafe { noctium_native_result_length(token, &mut length) },
        OK
    );
    let mut bytes = vec![0; length];
    let copied =
        unsafe { noctium_native_result_copy(token, bytes.as_mut_ptr(), length, &mut written) };
    assert_eq!((copied, written), (OK, length));
    assert_eq!(noctium_native_result_free(token), OK);
    serde_json::from_slice(&bytes).unwrap()
}

#[test]
fn a_c_proof_session_and_its_reply_need_the_profile_of_the_library() {
    let _turn = turn_with_the_work_slots();
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    let (status, session) = begin_proof(&fixture, "call", profile::NAME);
    assert_eq!(status, OK);
    let other = begin_proof(&fixture, "call", "other-profile");
    assert_eq!(other, (INVALID_ARGUMENT, 0));

    let request = pending_request(session);
    let oversized = vec![0; MAX_RESPONSE + 1];
    for (name, refusal) in [(profile::NAME, LIMIT), ("other-profile", INVALID_RESPONSE)] {
        let reply = json!({
            "abiVersion": 1, "requestId": request["requestId"],
            "operation": request["operation"], "capability": request["capability"],
            "profile": name,
        })
        .to_string();
        let mut result = 99;
        let status = unsafe {
            noctium_native_resume(
                session,
                reply.as_ptr(),
                reply.len(),
                oversized.as_ptr(),
                oversized.len(),
                &mut result,
            )
        };
        assert_eq!((status, result), (refusal, 0), "{name}");
    }
    assert_eq!(noctium_native_free(session), OK);
}

#[test]
fn a_c_proof_session_refuses_a_changed_circuit_by_its_digest_and_by_its_keys() {
    let fixture = Fixture::new();
    fixture.assemble_with_conditions(&[("call", 2)]);
    let circuit = fixture.path("call").join("circuit/entrypoint.zkir");
    let own = std::fs::read(&circuit).unwrap();
    assert_eq!(proof_session(&fixture, "call"), OK);
    std::fs::write(&circuit, crate::bundles::circuit_with_conditions(1)).unwrap();
    let changed = artifacts::verify(&fixture.path("call"), None).map(|_| ());
    assert_eq!(changed.unwrap_err().code, "digest_mismatch");
    assert_eq!(proof_session(&fixture, "call"), INVALID_ARGUMENT);
    std::fs::write(&circuit, own).unwrap();
    assert_eq!(proof_session(&fixture, "call"), OK);

    let bundle = fixture.verified("call");
    for replaced in [
        &[Role::ProverKey, Role::VerifierKey][..],
        &[Role::ProverKey],
        &[Role::VerifierKey],
    ] {
        let weaker = Fixture::new();
        weaker.assemble_with_conditions(&[("call", 1)]);
        assert_eq!(proof_session(&weaker, "call"), OK);
        for role in replaced {
            weaker.use_key("call", *role, bundle.file(*role).unwrap());
        }
        let refused = weaker.verified("call").check_keys(&TestParameters);
        assert_eq!(refused.unwrap_err().code, "key_mismatch", "{replaced:?}");
        let status = proof_session(&weaker, "call");
        assert_eq!(status, INVALID_ARGUMENT, "{replaced:?}");
    }
}
