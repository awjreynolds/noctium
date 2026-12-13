use super::*;
use crate::artifacts;
use base_crypto::{schnorr::SigningKey, time::Timestamp};
use futures::executor::block_on;
use ledger::{
    error::MalformedTransaction,
    structure::{ContractOperationVersion, ContractOperationVersionedVerifierKey},
};
use std::{env, future::pending, path::PathBuf};

const UPDATE: &str = "updateValue";
const SIBLING: &str = "readValue";
const TTL: u64 = 1800;

fn entry(name: &str) -> EntryPointBuf {
    EntryPointBuf(name.as_bytes().to_vec())
}

fn assert_frame(before: &ContractState<Db>, after: &ContractState<Db>) {
    assert_eq!(after.data, before.data);
    assert_eq!(after.balance, before.balance);
    assert_eq!(after.operations.size(), 2);
    assert_eq!(
        after.operations.get(&entry(SIBLING)),
        before.operations.get(&entry(SIBLING))
    );
    assert_eq!(after.maintenance_authority.threshold, 1);
    assert_eq!(
        after.maintenance_authority.counter,
        before.maintenance_authority.counter + 1
    );
}

#[test]
fn both_finalized_rotations_bind_predecessor_keys_and_exact_envelopes() {
    let record: Json = serde_json::from_str(include_str!(
        "../../../../../tests/native-second-authority-rotation-state-fixture.json"
    ))
    .unwrap();
    let r = &record["authorityStateFixture"];
    assert_eq!(r["entrypoint"], UPDATE);
    assert_eq!(r["sibling"], SIBLING);
    let address =
        parse_contract_address(r["deployment"]["contractAddress"].as_str().unwrap()).unwrap();
    let state = |key: &str| {
        let receipt = &r[key];
        assert_eq!(
            receipt["contractAddress"],
            r["deployment"]["contractAddress"]
        );
        assert_eq!(receipt["blockHash"], receipt["finalizedHash"]);
        assert_eq!(receipt["height"], receipt["finalizedHeight"]);
        let raw = hex::decode(receipt["contractStateHex"].as_str().unwrap()).unwrap();
        let state: ContractState<Db> = decode(&raw).unwrap();
        assert_eq!(encode(&state).unwrap(), raw);
        state
    };
    let mut before = state("installed");
    let retained: Json = serde_json::from_str(include_str!(
        "../../../../../tests/native-verifier-key-replacement-localnet-evidence.json"
    ))
    .unwrap();
    for (name, pin) in [
        (UPDATE, "replacementVerifierSha256"),
        (SIBLING, "siblingVerifierSha256"),
    ] {
        let operation = before.operations.get(&entry(name)).unwrap();
        let verifier = operation.v3.as_ref().unwrap();
        assert_eq!(
            artifacts::digest(&encode(verifier).unwrap()),
            retained["result"][pin]
        );
    }
    assert_eq!(before.maintenance_authority.counter, 1);
    for (next, message, signature) in [
        ("rotation", "dataToSignHex", "signatureHex"),
        (
            "secondRotation",
            "secondDataToSignHex",
            "secondSignatureHex",
        ),
    ] {
        let after = state(next);
        assert_frame(&before, &after);
        assert_eq!(before.operations, after.operations);
        let [ContractMaintenanceVerifyingKey::Schnorr(signer)] =
            before.maintenance_authority.committee.as_slice()
        else {
            panic!("expected prior authority")
        };
        let [ContractMaintenanceVerifyingKey::Schnorr(successor)] =
            after.maintenance_authority.committee.as_slice()
        else {
            panic!("expected successor")
        };
        assert_ne!(signer, successor);
        let mut update = MaintenanceUpdate::<Db>::new(
            address,
            vec![SingleUpdate::ReplaceAuthority(
                after.maintenance_authority.clone(),
            )],
            before.maintenance_authority.counter,
        );
        let bytes = update.data_to_sign();
        assert_eq!(hex::encode(&bytes), r[message]);
        let raw = hex::decode(r[signature].as_str().unwrap()).unwrap();
        let mut reader = &raw[..];
        let sig = base_crypto::schnorr::Signature::deserialize(&mut reader, 0).unwrap();
        assert!(reader.is_empty());
        assert!(signer.verify(&bytes, &sig));
        assert!(!successor.verify(&bytes, &sig));
        update.counter += 1;
        assert!(!signer.verify(&update.data_to_sign(), &sig));
        before = after;
    }
    assert_ne!(
        before.maintenance_authority.committee,
        state("installed").maintenance_authority.committee
    );
}

fn applied(
    ledger: &mut LedgerState<Db>,
    before: &CurrentStateContext,
    change: (NativeIntent, ContractStateBinding),
    owner: &SigningKey,
) -> CurrentStateContext {
    let (intent, binding) = change;
    let Some(ContractAction::Maintain(update)) = intent.actions.iter_deref().next() else {
        panic!("missing maintenance")
    };
    assert_eq!(intent.actions.len(), 1);
    assert_eq!(update.counter, before.state.maintenance_authority.counter);
    assert_eq!(update.signatures.len(), 1);
    let signature = update.signatures.iter_deref().next().unwrap();
    assert_eq!(signature.0, 0);
    let Signature::Schnorr(sig) = &signature.1 else {
        panic!("missing signature")
    };
    assert!(owner.verifying_key().verify(&update.data_to_sign(), sig));
    let address = update.address;
    *ledger = apply(ledger, &transaction(intent));
    let after = ledger.index(address).unwrap();
    assert_frame(&before.state, &after);
    let bytes = encode(&after).unwrap();
    assert_eq!(bytes, binding.expected_state);
    assert!(
        binding
            .admit_committed_state(
                &before.state_bytes,
                &before.state_bytes,
                &"b".repeat(64),
                false
            )
            .is_err()
    );
    binding
        .admit_committed_state(&bytes, &bytes, &artifacts::digest(&bytes), false)
        .unwrap()
}

fn rejects_changed_signature(
    ledger: &LedgerState<Db>,
    update: MaintenanceUpdate<Db>,
    rng: &mut StdRng,
) {
    let tx = transaction(
        NativeIntent::empty(rng, Timestamp::from_secs(TTL)).add_maintenance_update(update),
    );
    assert!(matches!(
        tx.well_formed(ledger, strictness(), Timestamp::from_secs(0)),
        Err(MalformedTransaction::InvalidCommitteeSignature { key_id: 0, .. })
    ));
}

fn stale_counter_preserves_contract(
    ledger: &LedgerState<Db>,
    update: MaintenanceUpdate<Db>,
    rng: &mut StdRng,
) {
    let address = update.address;
    let tx = transaction(
        NativeIntent::empty(rng, Timestamp::from_secs(TTL - 1)).add_maintenance_update(update),
    );
    let verified = tx
        .well_formed(ledger, strictness(), Timestamp::from_secs(0))
        .unwrap();
    let context = TransactionContext {
        ref_state: ledger.clone(),
        block_context: BlockContext::default(),
        whitelist: None,
    };
    let (after, result) = ledger.apply(&verified, &context);
    assert!(
        matches!(&result, TransactionResult::PartialSuccess(segments, events) if events.is_empty() &&
        matches!(segments.get(&1),Some(Err(ledger::error::TransactionInvalid::ReplayCounterMismatch(a))) if *a == address)),
        "{result:?}"
    );
    assert_eq!(after.index(address), ledger.index(address));
}

fn signed_update(intent: &NativeIntent) -> MaintenanceUpdate<Db> {
    let Some(ContractAction::Maintain(update)) = intent.actions.iter_deref().next() else {
        panic!("missing update")
    };
    update.clone()
}

fn proved_call(
    target: &WitnessContractTarget,
    context: &CurrentStateContext,
    bundle: &VerifiedBundle,
    params: &TrustedParameters,
    value: &str,
    rng: &mut StdRng,
) -> funding::UnsealedTransaction {
    let prepared = target
        .prepare_unlocked_verifier_fixture_call(
            context,
            bundle,
            BTreeMap::from([("value".into(), Json::from(value))]),
            TTL,
            rng,
        )
        .unwrap();
    let proof = block_on(prepared.prove(
        &LocalProver::new(StdRng::from_rng(rng).unwrap()),
        params,
        MAX_RESPONSE,
        pending(),
    ))
    .unwrap();
    funding::one_intent(
        "local-test",
        funding::CONTRACT_SEGMENT,
        proof.native().clone(),
    )
}

#[test]
#[ignore = "requires three externally pinned VerifierMaintenance bundles and public K6 parameters"]
fn replace_rotate_insert_remove_and_lock_on_one_native_deployment() {
    let root = PathBuf::from(env::var_os("NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES").unwrap());
    let pins: BTreeMap<String, String> =
        serde_json::from_str(&env::var("NOCTIUM_VERIFIER_MAINTENANCE_PINS").unwrap()).unwrap();
    let load = |name: &str| artifacts::verify(&root.join(name), Some(&pins[name])).unwrap();
    let retained: Json = serde_json::from_str(include_str!(
        "../../../../../tests/native-verifier-key-replacement-localnet-evidence.json"
    ))
    .unwrap();
    let record = &retained["result"];
    for name in ["prior", "replacement", "sibling"] {
        assert_eq!(
            artifacts::digest(load(name).file(Role::VerifierKey).unwrap()),
            record[format!("{name}VerifierSha256")]
        );
    }
    let params = TrustedParameters::from_bytes(
        &std::fs::read(PathBuf::from(env::var_os("MIDNIGHT_PP").unwrap()).join("bls_midnight_2p6"))
            .unwrap(),
        6,
        "cf2ad6be7d0fedf5bec2aaa35f6be4aca33053d74268fdf5aa54fcb2891ea6df",
    )
    .unwrap();
    let mut rng = StdRng::seed_from_u64(2641);
    let [a, b, c] = std::array::from_fn(|_| SigningKey::sample(&mut rng));
    let prior = load("prior");
    let target = WitnessContractTarget::from_staged_verifier_replacement_config(
        ContractBundleSet::new(vec![load("replacement"), load("sibling")]).unwrap(),
        &prior,
        br#"{"state":{"saved":"0"}}"#,
        a.verifying_key(),
        TTL,
        &mut rng,
    )
    .unwrap();
    let address = parse_contract_address(target.contract_address()).unwrap();
    let mut ledger = apply(
        &LedgerState::<Db>::new("local-test"),
        &transaction(target.deployment_intent().clone()),
    );
    let raw = encode(&ledger.index(address).unwrap()).unwrap();
    let initial = target
        .deployment_binding(UPDATE)
        .unwrap()
        .admit_committed_state(&raw, &raw, &artifacts::digest(&raw), true)
        .unwrap();
    let now = Timestamp::from_secs(0);
    let old = proved_call(&target, &initial, &prior, &params, "14", &mut rng);
    old.well_formed(&ledger, strictness(), now).unwrap();
    for (op, signer) in [(UPDATE, &b), (SIBLING, &a)] {
        assert!(
            target
                .prepare_verifier_key_replacement(&initial, op, signer, TTL, &mut rng)
                .is_err()
        );
    }
    let change = target
        .prepare_verifier_key_replacement(&initial, UPDATE, &a, TTL, &mut rng)
        .unwrap();
    let update = signed_update(&change.0);
    let mut steps = update.updates.iter_deref();
    assert!(
        matches!(steps.next(),Some(SingleUpdate::VerifierKeyRemove(op,ContractOperationVersion::V4)) if *op == entry(UPDATE))
    );
    assert!(
        matches!(steps.next(),Some(SingleUpdate::VerifierKeyInsert(op,ContractOperationVersionedVerifierKey::V4(_))) if *op == entry(UPDATE))
    );
    assert!(steps.next().is_none());
    drop(steps);
    let mut historical = update.clone();
    historical.address =
        parse_contract_address(record["contractAddress"].as_str().unwrap()).unwrap();
    assert_eq!(
        artifacts::digest(&historical.data_to_sign()),
        record["signedUpdateSha256"]
    );
    // Preserve both actions, their order, versions, key bytes and signature.
    // Challenge each occurrence of the operation name as well as a full retargeting.
    for (remove, insert) in [(SIBLING, UPDATE), (UPDATE, SIBLING), (SIBLING, SIBLING)] {
        let mut wrong = update.clone();
        let mut actions = Vec::from(&update.updates);
        let [
            SingleUpdate::VerifierKeyRemove(old, _),
            SingleUpdate::VerifierKeyInsert(new, _),
        ] = actions.as_mut_slice()
        else {
            panic!("expected an atomic verifier replacement");
        };
        *old = entry(remove);
        *new = entry(insert);
        wrong.updates = actions.into();
        rejects_changed_signature(&ledger, wrong, &mut rng);
    }
    let mut current = applied(&mut ledger, &initial, change, &a);
    assert_eq!(
        current.state.operations,
        target.inner.ready_state.operations
    );
    assert_eq!(
        current.state.maintenance_authority.committee,
        initial.state.maintenance_authority.committee
    );
    stale_counter_preserves_contract(&ledger, update, &mut rng);
    assert!(matches!(
        old.well_formed(&ledger, strictness(), now),
        Err(MalformedTransaction::InvalidProof(_))
    ));
    let fresh = proved_call(
        &target,
        &current,
        &load("replacement"),
        &params,
        "15",
        &mut rng,
    );
    fresh.well_formed(&ledger, strictness(), now).unwrap();
    for (owner, next, retired) in [(&a, &b, &c), (&b, &c, &a)] {
        assert!(
            target
                .prepare_authority_rotation(&current, retired, next.verifying_key(), TTL, &mut rng)
                .is_err()
        );
        let rotation = target
            .prepare_authority_rotation(&current, owner, next.verifying_key(), TTL, &mut rng)
            .unwrap();
        current = applied(&mut ledger, &current, rotation, owner);
        assert_eq!(
            current.state.operations,
            target.inner.ready_state.operations
        );
        assert_eq!(
            current.state.maintenance_authority.committee,
            vec![ContractMaintenanceVerifyingKey::Schnorr(
                next.verifying_key()
            )]
        );
    }
    assert_eq!(current.state.maintenance_authority.counter, 3);
    for retired in [&a, &b] {
        assert!(
            target
                .prepare_ir_insert(&current, UPDATE, retired, TTL, &mut rng)
                .is_err()
        );
    }
    assert!(
        target
            .prepare_ir_remove(&current, UPDATE, &c, TTL, &mut rng)
            .is_err()
    );
    let insert = target
        .prepare_ir_insert(&current, UPDATE, &c, TTL, &mut rng)
        .unwrap();
    let mut wrong = signed_update(&insert.0);
    wrong.updates = vec![SingleUpdate::IrInsert(
        entry(UPDATE),
        prior.file(Role::Circuit).unwrap().to_vec().into(),
    )]
    .into();
    rejects_changed_signature(&ledger, wrong, &mut rng);
    current = applied(&mut ledger, &current, insert, &c);
    let installed = current.state.operations.get(&entry(UPDATE)).unwrap();
    assert_eq!(
        installed.ir.as_deref(),
        Some(&IrBuf::from(
            load("replacement").file(Role::Circuit).unwrap().to_vec()
        ))
    );
    assert_eq!(
        installed.v3,
        target
            .inner
            .ready_state
            .operations
            .get(&entry(UPDATE))
            .unwrap()
            .v3
    );
    assert!(
        target
            .prepare_ir_insert(&current, UPDATE, &c, TTL, &mut rng)
            .is_err()
    );
    assert!(
        target
            .prepare_ir_remove(&current, SIBLING, &c, TTL, &mut rng)
            .is_err()
    );
    let remove = target
        .prepare_ir_remove(&current, UPDATE, &c, TTL, &mut rng)
        .unwrap();
    current = applied(&mut ledger, &current, remove, &c);
    assert_eq!(
        current.state.operations,
        target.inner.ready_state.operations
    );
    let lock = target
        .prepare_installation(&current, &[], &c, true, TTL, &mut rng)
        .unwrap();
    let signed_lock = signed_update(&lock.0);
    let locked = applied(&mut ledger, &current, lock, &c);
    let post_lock = transaction(
        NativeIntent::empty(&mut rng, Timestamp::from_secs(TTL - 1))
            .add_maintenance_update(signed_lock),
    );
    assert!(matches!(
        post_lock.well_formed(&ledger, strictness(), now),
        Err(MalformedTransaction::KeyNotInCommittee { key_id: 0, .. })
    ));
    assert_eq!(locked.state.maintenance_authority.counter, 6);
    assert!(locked.state.maintenance_authority.committee.is_empty());
    assert_eq!(locked.state.operations, target.inner.ready_state.operations);
    assert!(
        target
            .prepare_authority_rotation(&locked, &c, a.verifying_key(), TTL, &mut rng)
            .is_err()
    );
    assert!(
        target
            .prepare_ir_insert(&locked, UPDATE, &c, TTL, &mut rng)
            .is_err()
    );
    assert!(
        target
            .prepare_verifier_key_replacement(&locked, UPDATE, &c, TTL, &mut rng)
            .is_err()
    );
    fresh.well_formed(&ledger, strictness(), now).unwrap();
}
