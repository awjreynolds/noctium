mod layouts;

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

fn recorded_run(path: &str) -> Json {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    serde_json::from_slice(&std::fs::read(root.join(path)).unwrap()).unwrap()
}

#[test]
fn both_finalized_rotations_bind_predecessor_keys_and_exact_envelopes() {
    let record = recorded_run("tests/native-second-authority-rotation-state-fixture.json");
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
    let mut before = state("replacement");
    let retained = recorded_run("tests/native-verifier-key-replacement-localnet-evidence.json");
    for (name, pin) in [
        (UPDATE, "replacementVerifierSha256"),
        (SIBLING, "siblingVerifierSha256"),
    ] {
        let operation = before.operations.get(&entry(name)).unwrap();
        let verifier = operation.v4.as_ref().unwrap();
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
        state("replacement").maintenance_authority.committee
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

fn request(action: Json) -> MaintenanceRequest {
    let body = serde_json::json!({"abiVersion": 1, "ttl": TTL, "action": action});
    MaintenanceRequest::parse(&serde_json::to_vec(&body).unwrap()).unwrap()
}

fn client_inputs(attempt: &str) -> (Vec<u8>, Vec<u8>) {
    let descriptor = serde_json::json!({
        "abiVersion": 1,
        "policy": {
            "networkId": "local-test", "genesis": "1".repeat(64), "specVersion": 3_000_000,
            "transactionVersion": 4, "profile": crate::profile::NAME, "maxDust": "1"
        },
        "capabilities": {
            "chain": "chain", "funding": "wallet", "signing": "signer", "journal": "store"
        }
    });
    let setup = serde_json::json!({"stages": [], "hostContext": {
        "protocolVersion": 1, "namespace": "test", "baseRevision": "r0",
        "attemptId": attempt, "capabilities": [{
            "id": "store", "namespace": "test", "keyPrefix": "maintenance/",
            "operations": [host::CAS]
        }], "operations": [], "providers": [], "commitCapability": "store"
    }});
    (
        serde_json::to_vec(&descriptor).unwrap(),
        serde_json::to_vec(&setup).unwrap(),
    )
}

/// Propose without a key, sign only the published bytes, and refuse every other authorization.
fn authorized_change(
    target: &WitnessContractTarget,
    current: &CurrentStateContext,
    action: Json,
    owner: &SigningKey,
    foreign: &SigningKey,
    rng: &mut StdRng,
) -> (NativeIntent, ContractStateBinding) {
    let locks = action["kind"] == "lock";
    let request = request(action);
    let proposal = target.propose_maintenance(current, &request).unwrap();
    let summary = proposal.summary().unwrap();
    let message = hex::decode(summary["signingBytesHex"].as_str().unwrap()).unwrap();
    let signed =
        |key: &SigningKey, bytes: &[u8], rng: &mut StdRng| encode(&key.sign(rng, bytes)).unwrap();
    let signature = signed(owner, &message, rng);
    let (intent, binding) = proposal.authorize(&signature, rng).unwrap();

    // The summary describes the update that would actually be submitted.
    let update = signed_update(&intent);
    let digest = |bytes: &[u8]| Json::from(artifacts::digest(bytes));
    assert_eq!(update.data_to_sign(), message);
    assert_eq!(summary["signingBytesSha256"], digest(&message));
    assert_eq!(summary["contractAddress"], target.contract_address());
    assert_eq!(summary["counter"], update.counter);
    assert_eq!(summary["ttl"], TTL.to_string());
    assert_eq!(summary["profile"], crate::profile::NAME);
    assert_eq!(summary["locksContract"], locks);
    assert_eq!(
        summary["authorityKeyHex"],
        hex::encode(encode(&owner.verifying_key()).unwrap())
    );
    assert_eq!(summary["currentStateSha256"], digest(&current.state_bytes));
    assert_eq!(
        summary["expectedStateSha256"],
        digest(binding.expected_state())
    );
    let verifier = |state: &ContractState<Db>| {
        let operation = state.operations.get(&entry(UPDATE)).unwrap();
        digest(&encode(operation.v4.as_ref().unwrap()).unwrap())
    };
    let changes = if locks {
        serde_json::json!([])
    } else {
        serde_json::json!([{
            "operation": UPDATE,
            "priorVerifierSha256": verifier(&current.state),
            "nextVerifierSha256": verifier(&target.inner.ready_state),
        }])
    };
    assert_eq!(summary["verifierChanges"], changes);

    let mut other = update.clone();
    other.counter += 1;
    let mut trailing = signature.clone();
    trailing.push(0);
    let refused = [
        signed(foreign, &message, rng),
        signed(owner, &other.data_to_sign(), rng),
        trailing,
        signature[..signature.len() - 1].to_vec(),
        Vec::new(),
    ];
    let (descriptor, setup) = client_inputs(&"a".repeat(64));
    let mut held = Some(copied(current));
    for signature in refused {
        assert!(proposal.authorize(&signature, rng).is_err());
        assert!(
            target
                .start_authorized_maintenance_client(
                    &mut held,
                    &request,
                    &signature,
                    &descriptor,
                    &setup,
                    rng,
                )
                .is_err()
        );
        assert!(
            held.is_some(),
            "a refused signature must keep the state token"
        );
    }
    // The counter moved after signing, so the same signature no longer applies.
    let mut advanced = copied(current);
    advanced.state.maintenance_authority.counter += 1;
    advanced.state_bytes = encode(&advanced.state).unwrap();
    let mut advanced = Some(advanced);
    assert!(
        target
            .start_authorized_maintenance_client(
                &mut advanced,
                &request,
                &signature,
                &descriptor,
                &setup,
                rng,
            )
            .is_err()
    );
    assert!(advanced.is_some());
    if locks {
        // Rust can still draft this lock, so only the counter in the signature refuses it.
        let moved = target
            .propose_maintenance(advanced.as_ref().unwrap(), &request)
            .unwrap();
        assert_ne!(moved.signing_bytes(), message);
        assert!(moved.authorize(&signature, rng).is_err());
    }
    target
        .start_authorized_maintenance_client(
            &mut held,
            &request,
            &signature,
            &descriptor,
            &setup,
            rng,
        )
        .unwrap();
    assert!(
        held.is_none(),
        "an accepted signature consumes the state token"
    );
    (intent, binding)
}

/// A host without a local store reloads one maintenance attempt through its journal service.
/// Only the checkpointed maintenance transaction opens, and it can never be submitted again.
fn recovers_through_the_journal_service(
    target: &WitnessContractTarget,
    (intent, binding): &(NativeIntent, ContractStateBinding),
) {
    use crate::witness_execution::{
        WitnessClient, WitnessClientCommand as Command, WitnessClientReply,
    };
    let proved = crate::native_client::proofless_maintenance(intent).unwrap();
    let sealed = funding::one_intent("local-test", funding::CONTRACT_SEGMENT, proved)
        .seal(StdRng::seed_from_u64(15));
    let attempt_id = "a".repeat(64);
    let (descriptor, setup) = client_inputs(&attempt_id);
    let setup: Json = serde_json::from_slice(&setup).unwrap();
    let mut runtime = host::Runtime::new(
        serde_json::from_value(setup["hostContext"].clone()).unwrap(),
        &BTreeMap::new(),
        target.contract_address().into(),
        "__noctium_maintenance".into(),
    )
    .unwrap();
    runtime.execution_finished(true).unwrap();
    let context = serde_json::to_vec(&setup["hostContext"]).unwrap();
    let policy = NetworkPolicy {
        network_id: "local-test".into(),
        genesis: "1".repeat(64),
        spec_version: 3_000_000,
        transaction_version: 4,
        profile: crate::profile::NAME.into(),
        max_dust: 1,
    };
    let bound = client::PublicTransactionReference::from_bytes(
        policy,
        &encode(&sealed).unwrap(),
        20,
        binding.expected_state(),
    )
    .unwrap()
    .bound_view();
    let transaction_id = bound.transaction_id().to_owned();
    let attempt = client::SubmissionAttempt::new(bound, &attempt_id, &mut runtime).unwrap();
    // A host that lost the acknowledgement holds the record in its submitted phase.
    let mut record: Json =
        serde_json::from_slice(&attempt.record().private_bytes().unwrap()).unwrap();
    assert_eq!(record["phase"], "Prepared");
    record["phase"] = "Submitted".into();
    let record = serde_json::to_vec(&record).unwrap();
    let load = |mut opened: WitnessClient| {
        opened.poll().unwrap();
        let request = opened.request().unwrap().unwrap();
        assert_eq!(request.metadata["operation"], "journal.load.v1");
        assert_eq!(request.private_payload(), Some(attempt_id.as_bytes()));
        opened
            .complete(
                request.id,
                WitnessClientReply::Loaded(client::StoredRecord {
                    private_bytes: record.clone().into(),
                    revision: 2,
                }),
            )
            .unwrap();
        let status = opened.poll().unwrap();
        assert!(opened.request().unwrap().is_none());
        (opened, status)
    };
    let recover =
        |id: &str| target.recover_maintenance_client_via_service(id, &descriptor, &context);
    assert!(recover(&transaction_id.to_uppercase()).is_err());
    assert!(
        target
            .recover_maintenance_client_via_service(&transaction_id, b"{}", &context)
            .is_err()
    );
    let crossed = recover(&"0".repeat(64)).unwrap();
    let as_call = target
        .recover_client_via_service(&transaction_id, &descriptor, &context)
        .unwrap();
    for opened in [crossed, as_call] {
        let (_, status) = load(opened);
        assert_eq!(status["error"], client::Error::Identity.to_string());
        assert!(status["transactionId"].is_null());
    }
    let (mut recovered, status) = load(recover(&transaction_id).unwrap());
    assert_eq!(status["status"], "step_done");
    assert_eq!(status["phase"], "Submitted");
    assert_eq!(status["event"], "Maintain");
    assert_eq!(status["transactionId"], transaction_id);
    for command in [Command::Prepare, Command::Submit, Command::Cancel] {
        assert!(recovered.command(command).is_err());
        assert!(recovered.request().unwrap().is_none());
    }
    recovered.command(Command::Observe).unwrap();
    let request = recovered.request().unwrap().unwrap();
    assert_eq!(request.metadata["operation"], "chain.observe.v1");
}

fn copied(current: &CurrentStateContext) -> CurrentStateContext {
    CurrentStateContext {
        #[cfg(feature = "localnet")]
        inclusion: current.inclusion.clone(),
        chain_identity: current.chain_identity.clone(),
        contract_set_identity: current.contract_set_identity.clone(),
        deployment_identity: current.deployment_identity.clone(),
        state_schema_sha256: current.state_schema_sha256.clone(),
        address: current.address.clone(),
        identity: current.identity.clone(),
        state_bytes: current.state_bytes.clone(),
        state: current.state.clone(),
    }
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

pub(super) fn stale_counter_preserves_contract(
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

pub(super) fn signed_update(intent: &NativeIntent) -> MaintenanceUpdate<Db> {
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
            &ledger::structure::INITIAL_PARAMETERS,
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
#[ignore = "requires the three VerifierMaintenance bundles and the K9 parameters"]
fn replace_rotate_insert_remove_and_lock_on_one_native_deployment() {
    let root = PathBuf::from(env::var_os("NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES").unwrap());
    let pins: BTreeMap<String, String> =
        serde_json::from_str(&env::var("NOCTIUM_VERIFIER_MAINTENANCE_PINS").unwrap()).unwrap();
    let load = |name: &str| artifacts::verify(&root.join(name), Some(&pins[name])).unwrap();
    let retained = recorded_run("tests/native-verifier-key-replacement-localnet-evidence.json");
    let record = &retained["result"];
    for name in ["prior", "replacement", "sibling"] {
        assert_eq!(
            artifacts::digest(load(name).file(Role::VerifierKey).unwrap()),
            record[format!("{name}VerifierSha256")]
        );
    }
    let params = TrustedParameters::from_bytes(
        &std::fs::read(PathBuf::from(env::var_os("MIDNIGHT_PP").unwrap()).join("bls_midnight_2p9"))
            .unwrap(),
        9,
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )
    .unwrap();
    let mut rng = StdRng::seed_from_u64(2641);
    let [a, b, c] = std::array::from_fn(|_| SigningKey::sample(&mut rng));
    let prior = load("prior");
    prior.check_keys(&params).unwrap();
    let target = WitnessContractTarget::from_staged_verifier_replacement_config(
        ContractBundleSet::new(vec![load("replacement"), load("sibling")]).unwrap(),
        &prior,
        br#"{"state":{}}"#,
        a.verifying_key(),
        TTL,
        &mut rng,
    )
    .unwrap();
    target.check_keys(&params).unwrap();
    let address = parse_contract_address(target.contract_address()).unwrap();
    let mut ledger = apply(
        &LedgerState::<Db>::new("local-test"),
        &transaction(target.deployment_intent().unwrap().clone()),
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
        matches!(steps.next(),Some(SingleUpdate::VerifierKeyRemove(op,ContractOperationVersion::V5)) if *op == entry(UPDATE))
    );
    assert!(
        matches!(steps.next(),Some(SingleUpdate::VerifierKeyInsert(op,ContractOperationVersionedVerifierKey::V5(_))) if *op == entry(UPDATE))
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
        installed.v4,
        target
            .inner
            .ready_state
            .operations
            .get(&entry(UPDATE))
            .unwrap()
            .v4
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

#[test]
#[ignore = "requires the three VerifierMaintenance bundles and the K9 parameters"]
fn post_call_replacement_preserves_storage_and_accepts_successor() {
    let root = PathBuf::from(env::var_os("NOCTIUM_VERIFIER_MAINTENANCE_BUNDLES").unwrap());
    let pins: BTreeMap<String, String> =
        serde_json::from_str(&env::var("NOCTIUM_VERIFIER_MAINTENANCE_PINS").unwrap()).unwrap();
    let load = |name: &str| artifacts::verify(&root.join(name), Some(&pins[name])).unwrap();
    let params = TrustedParameters::from_bytes(
        &std::fs::read(PathBuf::from(env::var_os("MIDNIGHT_PP").unwrap()).join("bls_midnight_2p9"))
            .unwrap(),
        9,
        "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd",
    )
    .unwrap();
    let mut rng = StdRng::seed_from_u64(2685);
    let owner = SigningKey::sample(&mut rng);
    let foreign = SigningKey::sample(&mut rng);
    let prior = load("prior");
    let next = load("replacement");
    prior.check_keys(&params).unwrap();
    let target = WitnessContractTarget::from_staged_verifier_replacement_config(
        ContractBundleSet::new(vec![load("replacement"), load("sibling")]).unwrap(),
        &prior,
        br#"{"state":{}}"#,
        owner.verifying_key(),
        TTL,
        &mut rng,
    )
    .unwrap();
    target.check_keys(&params).unwrap();
    let address = parse_contract_address(target.contract_address()).unwrap();
    let mut ledger = apply(
        &LedgerState::<Db>::new("local-test"),
        &transaction(target.deployment_intent().unwrap().clone()),
    );
    let raw = encode(&ledger.index(address).unwrap()).unwrap();
    let initial = target
        .deployment_binding(UPDATE)
        .unwrap()
        .admit_committed_state(&raw, &raw, &artifacts::digest(&raw), true)
        .unwrap();
    let op = target.operation(UPDATE, &params, TTL).unwrap();
    let inputs = |value| BTreeMap::from([("value".into(), Json::from(value))]);
    let plan: Plan = serde_json::from_slice(prior.file(Role::Plan).unwrap()).unwrap();
    let expected = |value| {
        crate::create_state(
            &plan,
            &BTreeMap::from([("saved".into(), Json::from(value))]),
        )
        .unwrap()
    };
    let mut wider: Json = serde_json::from_slice(prior.file(Role::Plan).unwrap()).unwrap();
    wider["state"][0]["kind"]["cell"] = Json::from("UIntRange<65536>");
    let wider: Plan = serde_json::from_value(wider).unwrap();
    let out_of_range = crate::create_state(
        &wider,
        &BTreeMap::from([("saved".into(), Json::from("256"))]),
    )
    .unwrap();
    let replacement = request(serde_json::json!({"kind": "replaceVerifier", "operation": UPDATE}));
    let early = target.propose_maintenance(&initial, &replacement).unwrap();
    let early_signature = encode(&owner.sign(&mut rng, &early.signing_bytes())).unwrap();
    let mut current = Some(initial);
    for (bundle, wrong, value) in [(&prior, &next, "14"), (&next, &prior, "15")] {
        assert!(
            op.prepare_call(
                &mut current,
                &params,
                inputs(value),
                &ledger::structure::INITIAL_PARAMETERS,
                &mut rng
            )
            .is_err()
        );
        assert!(
            op.prepare_staged_verifier_call(
                &mut current,
                wrong,
                &params,
                inputs(value),
                &ledger::structure::INITIAL_PARAMETERS,
                &mut rng
            )
            .is_err()
        );
        assert!(
            op.prepare_staged_verifier_call(
                &mut current,
                bundle,
                &params,
                inputs("12"),
                &ledger::structure::INITIAL_PARAMETERS,
                &mut rng
            )
            .is_err()
        );
        let before = current.as_ref().unwrap().state.clone();
        let prepared = op
            .prepare_staged_verifier_call(
                &mut current,
                bundle,
                &params,
                inputs(value),
                &ledger::structure::INITIAL_PARAMETERS,
                &mut rng,
            )
            .unwrap();
        assert!(current.is_none());
        let proof = block_on(prepared.prove(
            &LocalProver::new(StdRng::from_rng(&mut rng).unwrap()),
            &params,
            MAX_RESPONSE,
            pending(),
        ))
        .unwrap();
        let binding = proof.contract_binding().unwrap();
        assert!(binding.matches_operation_target(&op));
        let tx = funding::one_intent(
            "local-test",
            funding::CONTRACT_SEGMENT,
            proof.native().clone(),
        );
        let verified = tx
            .well_formed(&ledger, strictness(), Timestamp::from_secs(0))
            .unwrap();
        let context = TransactionContext {
            ref_state: ledger.clone(),
            block_context: BlockContext::default(),
            whitelist: None,
        };
        let (after, result) = ledger.apply(&verified, &context);
        assert!(
            matches!(result, TransactionResult::Success(_)),
            "{result:?}"
        );
        ledger = after;
        let saved = ledger.index(address).unwrap();
        assert_eq!(saved.data, expected(value));
        assert_eq!(saved.operations, before.operations);
        assert_eq!(saved.balance, before.balance);
        assert_eq!(saved.maintenance_authority, before.maintenance_authority);
        let bytes = encode(&saved).unwrap();
        let sealed = tx.seal(StdRng::seed_from_u64(144));
        let policy = NetworkPolicy {
            network_id: "local-test".into(),
            genesis: "1".repeat(64),
            spec_version: 3_000_000,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
            max_dust: 10u128.pow(22),
        };
        let bound = client::PublicTransactionReference::from_bytes(
            policy,
            &encode(&sealed).unwrap(),
            20,
            &bytes,
        )
        .unwrap()
        .bound_view();
        let setup = serde_json::from_value(serde_json::json!({
            "protocolVersion": 1, "namespace": "test", "baseRevision": "r0",
            "attemptId": "a".repeat(64), "capabilities": [{
                "id":"store","namespace":"test","keyPrefix":"cache/","operations":[host::STAGE,host::CAS]
            }], "operations": [], "providers": [], "commitCapability": "store"
        })).unwrap();
        let mut runtime = host::Runtime::new(
            setup,
            &BTreeMap::new(),
            target.contract_address().into(),
            UPDATE.into(),
        )
        .unwrap();
        runtime.execution_finished(true).unwrap();
        let attempt = client::SubmissionAttempt::new(bound, &"a".repeat(64), &mut runtime).unwrap();
        let recovered = target.recovery_binding(&attempt).unwrap();
        assert_eq!(recovered.expected_state(), binding.expected_state());
        let called = recovered
            .admit_committed_state(&bytes, &bytes, &artifacts::digest(&bytes), false)
            .unwrap();
        if value == "14" {
            assert!(
                target
                    .prepare_verifier_key_replacement(&called, UPDATE, &foreign, TTL, &mut rng)
                    .is_err()
            );
            assert!(
                target
                    .prepare_verifier_key_replacement(&called, SIBLING, &owner, TTL, &mut rng)
                    .is_err()
            );
            assert!(
                target
                    .prepare_installation(&called, &[], &owner, true, TTL, &mut rng)
                    .is_err()
            );
            let mut invalid = called.state.clone();
            invalid.data = out_of_range.clone();
            assert!(!target.inner.matches_staged_state(&invalid, UPDATE, false));
            let mut drift = called.state.clone();
            drift.maintenance_authority.counter += 1;
            assert!(!target.inner.matches_staged_state(&drift, UPDATE, false));
            // The finalized call changed the data at counter 0. The ledger still accepts a
            // replacement signed before that call, and keeps the newer data.
            let later = target.propose_maintenance(&called, &replacement).unwrap();
            assert_eq!(later.signing_bytes(), early.signing_bytes());
            let (before, after) = (early.summary().unwrap(), later.summary().unwrap());
            assert_eq!(before["verifierChanges"], after["verifierChanges"]);
            for field in ["currentStateSha256", "expectedStateSha256"] {
                assert_ne!(before[field], after[field]);
            }
            let reused = later.authorize(&early_signature, &mut rng).unwrap();
            let reused = applied(&mut ledger.clone(), &called, reused, &owner);
            assert_eq!(reused.state.data, expected("14"));
            let change = authorized_change(
                &target,
                &called,
                serde_json::json!({"kind": "replaceVerifier", "operation": UPDATE}),
                &owner,
                &foreign,
                &mut rng,
            );
            recovers_through_the_journal_service(&target, &change);
            let upgraded = applied(&mut ledger, &called, change, &owner);
            assert_eq!(upgraded.state.data, expected("14"));
            let admits =
                |state: &ContractState<Db>| target.inner.admits_maintenance_successor(state);
            assert!(admits(&upgraded.state));
            let mut crossed = upgraded.state.clone();
            crossed.maintenance_authority.counter = 0;
            assert!(!admits(&crossed));
            crossed.maintenance_authority.counter = 1;
            crossed.maintenance_authority.committee.clear();
            assert!(!admits(&crossed));
            let mut bad_storage = upgraded.state.clone();
            bad_storage.data = invalid.data;
            assert!(!admits(&bad_storage));
            assert_eq!(
                upgraded.state.operations,
                target.inner.ready_state.operations
            );
            assert!(
                target
                    .prepare_verifier_key_replacement(&upgraded, UPDATE, &owner, TTL, &mut rng)
                    .is_err()
            );
            current = Some(upgraded);
        } else {
            assert_eq!(called.state.maintenance_authority.counter, 1);
            // Fork the same committed state to exercise a handoff before retirement.
            let mut fork = ledger.clone();
            let rotation = target
                .prepare_authority_rotation(&called, &owner, foreign.verifying_key(), TTL, &mut rng)
                .unwrap();
            let rotated = applied(&mut fork, &called, rotation, &owner);
            assert!(
                target
                    .prepare_installation(&rotated, &[], &owner, true, TTL, &mut rng)
                    .is_err()
            );
            let retire = target
                .prepare_installation(&rotated, &[], &foreign, true, TTL, &mut rng)
                .expect("new owner must be able to lock after an update");
            let retired = applied(&mut fork, &rotated, retire, &foreign);
            assert_eq!(retired.state.maintenance_authority.counter, 3);
            let admits =
                |state: &ContractState<Db>| target.inner.admits_maintenance_successor(state);
            assert!(admits(&rotated.state));
            assert!(admits(&retired.state));
            let mut incomplete = rotated.state.clone();
            incomplete.operations = incomplete.operations.remove(&entry(SIBLING));
            assert!(!admits(&incomplete));
            let mut drift = retired.state.clone();
            drift.data = out_of_range.clone();
            assert!(!admits(&drift));
            assert!(retired.state.maintenance_authority.committee.is_empty());
            assert_eq!(retired.state.data, expected("15"));
            assert!(op.context_matches(&retired));
            let lock = authorized_change(
                &target,
                &called,
                serde_json::json!({"kind": "lock"}),
                &owner,
                &foreign,
                &mut rng,
            );
            recovers_through_the_journal_service(&target, &lock);
            let locked = applied(&mut ledger, &called, lock, &owner);
            assert!(
                target
                    .propose_maintenance(&locked, &request(serde_json::json!({"kind": "lock"})))
                    .is_err()
            );
            assert!(locked.state.maintenance_authority.committee.is_empty());
            assert_eq!(locked.state.data, expected("15"));
            assert!(op.context_matches(&locked));
            assert!(
                target
                    .prepare_verifier_key_replacement(&locked, UPDATE, &owner, TTL, &mut rng)
                    .is_err()
            );
            let mut locked = Some(locked);
            assert!(
                op.prepare_staged_verifier_call(
                    &mut locked,
                    &next,
                    &params,
                    inputs("15"),
                    &ledger::structure::INITIAL_PARAMETERS,
                    &mut rng
                )
                .is_err()
            );
            op.prepare_call(
                &mut locked,
                &params,
                inputs("15"),
                &ledger::structure::INITIAL_PARAMETERS,
                &mut rng,
            )
            .unwrap();
        }
    }
}
