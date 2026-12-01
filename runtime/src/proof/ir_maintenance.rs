use super::*;
use ledger::structure::{MaintenanceUpdate, SingleUpdate};
use onchain_runtime::state::IrBuf;
use storage::arena::Sp;

#[derive(Clone, Copy)]
pub(crate) enum IrMaintenanceAction {
    Insert,
    Remove,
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
    use super::*;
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
}
