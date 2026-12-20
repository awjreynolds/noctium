use super::*;
use ledger::structure::{MaintenanceUpdate, SingleUpdate};
use onchain_runtime::state::IrBuf;
use storage::arena::Sp;

#[derive(Clone, Copy)]
pub(crate) enum IrMaintenanceAction {
    Insert,
    Remove,
}

/// An inserted IR is recoverable only when it is the authenticated circuit for
/// one existing operation. The verifier map and every sibling stay unchanged.
pub(crate) fn recoverable_operations(
    ready: &ContractState<Db>,
    expected: &ContractState<Db>,
    authenticated_circuit: impl Fn(&str) -> Option<Vec<u8>>,
) -> bool {
    let mut insertions = 0;
    for pair in expected.operations.iter() {
        let (name, value) = &*pair;
        let Some(prior) = ready.operations.get(&**name) else {
            return false;
        };
        if &*prior == &**value {
            continue;
        }
        let Ok(operation) = std::str::from_utf8(&**name) else {
            return false;
        };
        let Some(circuit) = authenticated_circuit(operation) else {
            return false;
        };
        let mut without_ir = (**value).clone();
        let inserted_ir = without_ir.ir.take();
        if insertions > 0
            || prior.ir.is_some()
            || without_ir != *prior
            || inserted_ir.as_deref() != Some(&IrBuf::from(circuit))
        {
            return false;
        }
        insertions += 1;
    }
    insertions == 0 || expected.operations.size() == ready.operations.size()
}

impl WitnessContractTarget {
    pub(crate) fn prepare_ir_insert(
        &self,
        current: &CurrentStateContext,
        operation: &str,
        signer: &base_crypto::schnorr::SigningKey,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        self.prepare_ir_maintenance(
            current,
            operation,
            signer,
            IrMaintenanceAction::Insert,
            ttl,
            rng,
        )
    }

    pub(crate) fn prepare_ir_remove(
        &self,
        current: &CurrentStateContext,
        operation: &str,
        signer: &base_crypto::schnorr::SigningKey,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        self.prepare_ir_maintenance(
            current,
            operation,
            signer,
            IrMaintenanceAction::Remove,
            ttl,
            rng,
        )
    }

    fn prepare_ir_maintenance(
        &self,
        current: &CurrentStateContext,
        operation: &str,
        signer: &base_crypto::schnorr::SigningKey,
        action: IrMaintenanceAction,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<(NativeIntent, ContractStateBinding)> {
        if current.contract_set_identity != self.identity()
            || current.deployment_identity != self.inner.deployment_identity
            || current.state_schema_sha256 != self.inner.state_schema_sha256
            || current.address != self.contract_address()
            || encode(&current.state)? != current.state_bytes
        {
            return Err(Error::BindingMismatch);
        }
        let ir = self
            .inner
            .bundles
            .operation(operation)
            .ok_or(Error::BindingMismatch)?
            .file(Role::Circuit)
            .map_err(|_| Error::InvalidArtifacts)?;
        let (intent, expected) = build_ir_update(
            &self.inner.ready_state,
            &current.state,
            self.contract_address(),
            operation,
            ir,
            signer,
            action,
            ttl,
            rng,
        )?;
        Ok((
            intent,
            ContractStateBinding {
                contract_set_identity: self.identity().to_owned(),
                deployment_identity: self.inner.deployment_identity.clone(),
                state_schema_sha256: self.inner.state_schema_sha256.clone(),
                address: self.contract_address().to_owned(),
                operation: "__noctium_maintenance".into(),
                context_identity: current.identity.clone(),
                current_state_sha256: Some(hex::encode(Sha256::digest(&current.state_bytes))),
                current_state: Some(current.state_bytes.clone()),
                expected_state: encode(&expected)?,
                deployment: false,
            },
        ))
    }
}

pub(crate) fn build_ir_update(
    ready: &ContractState<Db>,
    current: &ContractState<Db>,
    address: &str,
    operation: &str,
    ir_bytes: &[u8],
    signer: &base_crypto::schnorr::SigningKey,
    action: IrMaintenanceAction,
    ttl: u64,
    rng: &mut (impl Rng + CryptoRng),
) -> Result<(NativeIntent, ContractState<Db>)> {
    let entry = EntryPointBuf(operation.as_bytes().to_vec());
    let ready_operation = ready.operations.get(&entry).ok_or(Error::BindingMismatch)?;
    let current_operation = current
        .operations
        .get(&entry)
        .ok_or(Error::BindingMismatch)?;
    let mut without_ir = (*current_operation).clone();
    without_ir.ir = None;
    let authority = &current.maintenance_authority;
    if ttl == 0
        || ir_bytes.is_empty()
        || ready_operation.ir.is_some()
        || without_ir != *ready_operation
        || current.operations.remove(&entry) != ready.operations.remove(&entry)
        || authority.threshold != 1
        || authority.committee
            != vec![ContractMaintenanceVerifyingKey::Schnorr(
                signer.verifying_key(),
            )]
    {
        return Err(Error::BindingMismatch);
    }
    let next_counter = authority
        .counter
        .checked_add(1)
        .ok_or(Error::BindingMismatch)?;
    let ir: IrBuf = ir_bytes.to_vec().into();
    let mut next_operation = (*current_operation).clone();
    let single_update = match action {
        IrMaintenanceAction::Insert if current_operation.ir.is_none() => {
            next_operation.ir = Some(Sp::new(ir.clone()));
            SingleUpdate::IrInsert(entry.clone(), ir)
        }
        IrMaintenanceAction::Remove if current_operation.ir.as_deref() == Some(&ir) => {
            next_operation.ir = None;
            SingleUpdate::IrRemove(entry.clone())
        }
        _ => return Err(Error::BindingMismatch),
    };
    let mut expected = current.clone();
    expected.operations = expected.operations.insert(entry, next_operation);
    expected.maintenance_authority.counter = next_counter;

    let update = MaintenanceUpdate::<Db>::new(
        parse_contract_address(address)?,
        vec![single_update],
        authority.counter,
    );
    let signature = Signature::Schnorr(signer.sign(rng, &update.data_to_sign()));
    let intent = NativeIntent::empty(rng, base_crypto::time::Timestamp::from_secs(ttl))
        .add_maintenance_update(update.add_signature(0, signature));
    Ok((intent, expected))
}

#[cfg(test)]
mod tests {
    #[cfg(any(feature = "zkir-321", feature = "zkir-330"))]
    mod sequence;

    use super::*;
    use crate::{client, funding, host};
    use ledger::{
        semantics::{TransactionContext, TransactionResult},
        structure::{ContractDeploy, LedgerState, ProofPreimageMarker, Transaction},
        verify::WellFormedStrictness,
    };
    use onchain_runtime::context::BlockContext;
    use rand::{SeedableRng, rngs::StdRng};
    use storage::storage::HashMap;
    use transient_crypto::commitment::PedersenRandomness;

    fn transaction(
        intent: NativeIntent,
    ) -> Transaction<Signature, ProofPreimageMarker, PedersenRandomness, Db> {
        Transaction::new(
            "local-test",
            HashMap::new().insert(1, intent),
            None,
            HashMap::new(),
        )
    }

    fn strictness() -> WellFormedStrictness {
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        strictness
    }

    fn apply(
        state: &LedgerState<Db>,
        transaction: &Transaction<Signature, ProofPreimageMarker, PedersenRandomness, Db>,
    ) -> LedgerState<Db> {
        let verified = transaction
            .well_formed(
                state,
                strictness(),
                base_crypto::time::Timestamp::from_secs(0),
            )
            .unwrap();
        let context = TransactionContext {
            ref_state: state.clone(),
            block_context: BlockContext::default(),
            whitelist: None,
        };
        let (next, result) = state.apply(&verified, &context);
        assert!(
            matches!(result, TransactionResult::Success(_)),
            "{result:?}"
        );
        next
    }

    #[test]
    fn insert_and_remove_one_authenticated_ir() {
        let ir = include_bytes!("../../../tests/zkir321/boolean-deserialization-contract.zkir");
        assert!(IrSource::load(&ir[..]).is_ok());
        let mut rng = StdRng::seed_from_u64(1659);
        let signer = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let foreign = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let entry = EntryPointBuf(b"knownOperation".to_vec());
        let sibling = EntryPointBuf(b"sibling".to_vec());
        let verifier: VerifierKey = rng.r#gen();
        let mut ready = ContractState::<Db>::default();
        ready.operations = ready
            .operations
            .insert(
                entry.clone(),
                ContractOperation::new(Some(verifier.clone()), None),
            )
            .insert(
                sibling.clone(),
                ContractOperation::new(Some(verifier), None),
            );
        ready.maintenance_authority = ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
                signer.verifying_key(),
            )],
            threshold: 1,
            counter: 0,
        };
        let deploy = ContractDeploy::new(&mut rng, ready.clone());
        let contract_address = deploy.address();
        let address = hex::encode(contract_address.0.0);
        let deployment = transaction(
            NativeIntent::empty(&mut rng, base_crypto::time::Timestamp::from_secs(1_800))
                .add_deploy(deploy),
        );
        let mut state = apply(&LedgerState::<Db>::new("local-test"), &deployment);
        let (insert, inserted) = build_ir_update(
            &ready,
            &ready,
            &address,
            "knownOperation",
            ir,
            &signer,
            IrMaintenanceAction::Insert,
            1_800,
            &mut rng,
        )
        .unwrap();
        assert_eq!(inserted.maintenance_authority.counter, 1);
        assert_eq!(
            inserted.operations.get(&entry).unwrap().ir.as_deref(),
            Some(&ir.to_vec().into())
        );
        assert_eq!(
            inserted.operations.get(&sibling),
            ready.operations.get(&sibling)
        );
        assert_eq!(inserted.data, ready.data);
        assert_eq!(inserted.balance, ready.balance);
        let authorized = |name: &str| (name == "knownOperation").then(|| ir.to_vec());
        assert!(recoverable_operations(&ready, &inserted, authorized));
        assert!(recoverable_operations(&ready, &ready, authorized));
        let mut installation = ready.clone();
        installation.operations = installation.operations.remove(&sibling);
        assert!(recoverable_operations(&ready, &installation, authorized));
        let mut incomplete_insert = inserted.clone();
        incomplete_insert.operations = incomplete_insert.operations.remove(&sibling);
        assert!(!recoverable_operations(
            &ready,
            &incomplete_insert,
            authorized
        ));
        let mut changed_ir = inserted.clone();
        let mut operation = (*changed_ir.operations.get(&entry).unwrap()).clone();
        operation.ir = Some(Sp::new(vec![1, 2, 3].into()));
        changed_ir.operations = changed_ir.operations.insert(entry.clone(), operation);
        assert!(!recoverable_operations(&ready, &changed_ir, authorized));
        let mut changed_sibling = inserted.clone();
        let mut operation = (*changed_sibling.operations.get(&sibling).unwrap()).clone();
        operation.ir = Some(Sp::new(vec![4, 5, 6].into()));
        changed_sibling.operations = changed_sibling
            .operations
            .insert(sibling.clone(), operation);
        assert!(!recoverable_operations(
            &ready,
            &changed_sibling,
            authorized
        ));
        assert!(
            build_ir_update(
                &ready,
                &ready,
                &address,
                "knownOperation",
                ir,
                &foreign,
                IrMaintenanceAction::Insert,
                1_800,
                &mut rng,
            )
            .is_err()
        );
        assert!(
            build_ir_update(
                &ready,
                &ready,
                &address,
                "missingOperation",
                ir,
                &signer,
                IrMaintenanceAction::Insert,
                1_800,
                &mut rng,
            )
            .is_err()
        );
        assert!(
            build_ir_update(
                &ready,
                &inserted,
                &address,
                "knownOperation",
                ir,
                &signer,
                IrMaintenanceAction::Insert,
                1_800,
                &mut rng,
            )
            .is_err()
        );
        assert!(
            build_ir_update(
                &ready,
                &ready,
                &address,
                "knownOperation",
                ir,
                &signer,
                IrMaintenanceAction::Remove,
                1_800,
                &mut rng,
            )
            .is_err()
        );

        let insert_transaction = transaction(insert.clone());
        state = apply(&state, &insert_transaction);
        assert_eq!(state.index(contract_address).unwrap(), inserted);
        let stale = insert_transaction.well_formed(
            &state,
            strictness(),
            base_crypto::time::Timestamp::from_secs(0),
        );
        if let Ok(verified) = stale {
            let context = TransactionContext {
                ref_state: state.clone(),
                block_context: BlockContext::default(),
                whitelist: None,
            };
            let (_, result) = state.apply(&verified, &context);
            assert!(
                !matches!(result, TransactionResult::Success(_)),
                "stale counter accepted"
            );
        }

        let (remove, restored) = build_ir_update(
            &ready,
            &inserted,
            &address,
            "knownOperation",
            ir,
            &signer,
            IrMaintenanceAction::Remove,
            1_800,
            &mut rng,
        )
        .unwrap();
        assert_eq!(restored.maintenance_authority.counter, 2);
        assert_eq!(restored.operations, ready.operations);
        let remove_transaction = transaction(remove.clone());
        state = apply(&state, &remove_transaction);
        assert_eq!(state.index(contract_address).unwrap(), restored);
        for (intent, expected_counter, insertion) in [(&insert, 0, true), (&remove, 1, false)] {
            let Some(ContractAction::Maintain(update)) = intent.actions.iter_deref().next() else {
                panic!("expected one maintenance action")
            };
            assert_eq!(update.counter, expected_counter);
            assert_eq!(update.updates.len(), 1);
            let step = update.updates.iter_deref().next().unwrap();
            assert!(
                matches!(
                    (insertion, step),
                    (true, SingleUpdate::IrInsert(name, bytes)) if name == &entry && bytes == &ir.to_vec().into()
                ) || matches!(
                    (insertion, step),
                    (false, SingleUpdate::IrRemove(name)) if name == &entry
                )
            );
            let signature = update.signatures.iter_deref().next().unwrap();
            let Signature::Schnorr(signature) = &signature.1 else {
                panic!("missing signature")
            };
            assert!(
                signer
                    .verifying_key()
                    .verify(&update.data_to_sign(), signature)
            );
        }
        let bind = |intent: &NativeIntent, successor: &ContractState<Db>| {
            let proved = crate::native_client::prove_maintenance(
                intent,
                &ledger::structure::INITIAL_PARAMETERS,
            )
            .unwrap();
            let sealed = funding::one_intent("local-test", funding::CONTRACT_SEGMENT, proved)
                .seal(StdRng::seed_from_u64(1660));
            let policy = NetworkPolicy {
                network_id: "local-test".into(),
                genesis: "1".repeat(64),
                spec_version: 2_001_100,
                transaction_version: 4,
                profile: crate::profile::NAME.into(),
                max_dust: 10u128.pow(22),
            };
            client::PublicTransactionReference::from_bytes(
                policy,
                &encode(&sealed).unwrap(),
                20,
                &encode(successor).unwrap(),
            )
            .unwrap()
            .bound_view()
        };
        let insertion = bind(&insert, &inserted);
        let removal = bind(&remove, &restored);
        assert_ne!(insertion.transaction_id(), removal.transaction_id());
        crate::native_client::RecoveryScope::maintenance(insertion.transaction_id())
            .unwrap()
            .validate_transaction(&insertion)
            .unwrap();
        assert_eq!(
            crate::native_client::RecoveryScope::maintenance(removal.transaction_id())
                .unwrap()
                .validate_transaction(&insertion),
            Err(client::Error::Identity)
        );
        let signed_bytes = |intent: &NativeIntent| {
            let Some(ContractAction::Maintain(update)) = intent.actions.iter_deref().next() else {
                panic!("expected maintenance action")
            };
            hex::encode(update.data_to_sign())
        };
        println!(
            "{}",
            serde_json::json!({
                "irMaintenanceAbiFixture": {
                    "address": address,
                    "operation": "knownOperation",
                    "sibling": "sibling",
                    "irHex": hex::encode(ir),
                    "statesHex": [hex::encode(encode(&ready).unwrap()), hex::encode(encode(&inserted).unwrap()), hex::encode(encode(&restored).unwrap())],
                    "insertDataToSignHex": signed_bytes(&insert),
                    "removeDataToSignHex": signed_bytes(&remove),
                    "staleCounterRejected": true
                }
            })
        );
    }

    #[test]
    #[ignore = "requires an authenticated K7 claim bundle for maintenance recovery"]
    fn ir_insert_recovery_binding_accepts_only_authenticated_state() {
        let directory = std::env::var("NOCTIUM_IR_RECOVERY_BUNDLE").unwrap();
        let manifest = std::env::var("NOCTIUM_IR_RECOVERY_MANIFEST_SHA256").unwrap();
        let bundle =
            crate::artifacts::verify(std::path::Path::new(&directory), Some(&manifest)).unwrap();
        let bundles = ContractBundleSet::new(vec![bundle]).unwrap();
        let mut rng = StdRng::seed_from_u64(1659);
        let signer = base_crypto::schnorr::SigningKey::sample(&mut rng);
        let target = WitnessContractTarget::from_state_config(
            bundles,
            br#"{"state":{"total":"0"}}"#,
            2_000_000_000,
            &mut rng,
        )
        .unwrap();
        let ready = target.inner.ready_state.clone();
        let mut current = ready.clone();
        current.maintenance_authority = ContractMaintenanceAuthority {
            committee: vec![ContractMaintenanceVerifyingKey::Schnorr(
                signer.verifying_key(),
            )],
            threshold: 1,
            counter: 0,
        };
        let ir = target
            .inner
            .bundles
            .operation("claim")
            .unwrap()
            .file(Role::Circuit)
            .unwrap();
        let (intent, expected) = build_ir_update(
            &ready,
            &current,
            target.contract_address(),
            "claim",
            ir,
            &signer,
            IrMaintenanceAction::Insert,
            2_000_000_000,
            &mut rng,
        )
        .unwrap();
        let proved = crate::native_client::prove_maintenance(
            &intent,
            &ledger::structure::INITIAL_PARAMETERS,
        )
        .unwrap();
        let sealed = funding::one_intent("undeployed", funding::CONTRACT_SEGMENT, proved)
            .seal(StdRng::seed_from_u64(1660));
        let transaction = encode(&sealed).unwrap();
        let policy = NetworkPolicy {
            network_id: "undeployed".into(),
            genesis: "823383ec0302be8417cfcbcc62f21df08f4047bca37aaea89e3f54b550ebae1d".into(),
            spec_version: 2_001_100,
            transaction_version: 4,
            profile: crate::profile::NAME.into(),
            max_dust: 10u128.pow(22),
        };
        let attempt = |state: &ContractState<Db>| {
            let bound = client::PublicTransactionReference::from_bytes(
                policy.clone(),
                &transaction,
                20,
                &encode(state).unwrap(),
            )
            .unwrap()
            .bound_view();
            let context = serde_json::from_value(serde_json::json!({
                "protocolVersion": 1,
                "namespace": "test",
                "baseRevision": "r0",
                "attemptId": "a".repeat(64),
                "capabilities": [{"id":"store","namespace":"test","keyPrefix":"cache/","operations":[host::STAGE,host::CAS]}],
                "operations": [],
                "providers": [],
                "commitCapability": "store"
            }))
            .unwrap();
            let mut runtime = host::Runtime::new(
                context,
                &BTreeMap::new(),
                target.contract_address().into(),
                "__noctium_maintenance".into(),
            )
            .unwrap();
            runtime.execution_finished(true).unwrap();
            client::SubmissionAttempt::new(bound, &"a".repeat(64), &mut runtime).unwrap()
        };
        assert!(target.recovery_binding(&attempt(&expected)).is_ok());
        let mut changed_ir = expected.clone();
        let entry = EntryPointBuf(b"claim".to_vec());
        let mut operation = (*changed_ir.operations.get(&entry).unwrap()).clone();
        operation.ir = Some(Sp::new(vec![1, 2, 3].into()));
        changed_ir.operations = changed_ir.operations.insert(entry.clone(), operation);
        assert!(matches!(
            target.recovery_binding(&attempt(&changed_ir)),
            Err(Error::BindingMismatch)
        ));
        let mut changed_verifier = expected;
        let mut operation = (*changed_verifier.operations.get(&entry).unwrap()).clone();
        operation.v3 = Some(rng.r#gen());
        changed_verifier.operations = changed_verifier.operations.insert(entry, operation);
        assert!(matches!(
            target.recovery_binding(&attempt(&changed_verifier)),
            Err(Error::BindingMismatch)
        ));
    }
}
