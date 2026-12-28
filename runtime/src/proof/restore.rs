use super::*;

impl WitnessContractTarget {
    /// Authenticate the original deployment from a trusted durable attempt.
    /// Receipt and private-CAS recovery remain necessary before state admission.
    pub fn restore_deployment(
        self,
        attempt: &crate::client::SubmissionAttempt,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        if attempt.transaction().event() != crate::client::ContractEvent::Deploy
            || attempt.transaction().policy().profile != crate::profile::NAME
        {
            return Err(Error::BindingMismatch);
        }
        let transaction: crate::funding::SealedTransaction = decode(attempt.transaction().bytes())?;
        let ledger::structure::Transaction::Standard(transaction) = transaction else {
            return Err(Error::BindingMismatch);
        };
        let intent = transaction
            .intents
            .get(&crate::funding::CONTRACT_SEGMENT)
            .ok_or(Error::BindingMismatch)?;
        if intent.actions.len() != 1 {
            return Err(Error::BindingMismatch);
        }
        let Some(ContractAction::Deploy(deployment)) = intent.actions.iter_deref().next() else {
            return Err(Error::BindingMismatch);
        };
        let mut inner = Arc::try_unwrap(self.inner).map_err(|_| Error::BindingMismatch)?;
        inner.deployment = inner
            .deployment
            .with_retained_deployment((**deployment).clone(), ttl, rng)
            .map_err(|_| Error::BindingMismatch)?;
        if inner.deployment.address() != attempt.transaction().contract_address()
            || encode(
                &inner
                    .deployment
                    .ready_state()
                    .map_err(|_| Error::BindingMismatch)?,
            )? != attempt.transaction().expected_state()
        {
            return Err(Error::BindingMismatch);
        }
        inner.deployment_identity = deployment_identity(inner.deployment.intent())?;
        Ok(Self {
            inner: Arc::new(inner),
        })
    }

    pub(crate) fn recovery_binding(
        &self,
        attempt: &crate::client::SubmissionAttempt,
    ) -> Result<ContractStateBinding> {
        use crate::client::ContractEvent;
        let transaction = attempt.transaction();
        if transaction.contract_address() != self.contract_address()
            || transaction.policy().profile != crate::profile::NAME
        {
            return Err(Error::BindingMismatch);
        }
        let journal: Json = serde_json::from_slice(attempt.record().journal_bytes())
            .map_err(|_| Error::BindingMismatch)?;
        let operation = journal["entrypoint"]
            .as_str()
            .ok_or(Error::BindingMismatch)?;
        let state: ContractState<Db> = decode(transaction.expected_state())?;
        if encode(&state)? != transaction.expected_state() {
            return Err(Error::BindingMismatch);
        }
        match transaction.event() {
            ContractEvent::Deploy => {
                let expected = self
                    .inner
                    .deployment
                    .ready_state()
                    .map_err(|_| Error::BindingMismatch)?;
                if state != expected || self.inner.bundles.operation(operation).is_none() {
                    return Err(Error::BindingMismatch);
                }
            }
            ContractEvent::Maintain => {
                if operation != "__noctium_maintenance"
                    || !supported_maintenance_authority(&state.maintenance_authority)
                    || !self.inner.admits_maintenance_successor(&state)
                    || !ir_maintenance::recoverable_operations(
                        &self.inner.ready_state,
                        &state,
                        |name| {
                            self.inner
                                .bundles
                                .operation(name)
                                .and_then(|bundle| bundle.file(Role::Circuit).ok())
                                .map(|bytes| bytes.to_vec())
                        },
                    )
                {
                    return Err(Error::BindingMismatch);
                }
            }
            ContractEvent::Call => {
                let locked = state.operations == self.inner.ready_state.operations
                    && state.maintenance_authority.committee
                        == self.inner.ready_state.maintenance_authority.committee
                    && state.maintenance_authority.threshold
                        == self.inner.ready_state.maintenance_authority.threshold;
                if self.inner.bundles.operation(operation).is_none()
                    || !(locked
                        || self.inner.matches_staged_state(&state, operation, false)
                        || self.inner.matches_staged_state(&state, operation, true))
                {
                    return Err(Error::BindingMismatch);
                }
                let plan: Plan = serde_json::from_slice(
                    self.deployment_bundle()?
                        .file(Role::Plan)
                        .map_err(|_| Error::InvalidArtifacts)?,
                )
                .map_err(|_| Error::InvalidArtifacts)?;
                crate::constructor::check_sealed_state(
                    &plan,
                    &self.inner.ready_state.data,
                    &state.data,
                )
                .map_err(|_| Error::BindingMismatch)?;
            }
        }
        self.recovered_binding(attempt, operation)
    }

    /// Bind a journaled attempt after its operation and expected state have been checked.
    pub(super) fn recovered_binding(
        &self,
        attempt: &crate::client::SubmissionAttempt,
        operation: &str,
    ) -> Result<ContractStateBinding> {
        use crate::client::ContractEvent;
        let transaction = attempt.transaction();
        let checkpoint = attempt
            .record()
            .immutable_digest()
            .map_err(|_| Error::BindingMismatch)?;
        // Recovery admits a verified post-state, not an unexecuted source pre-state.
        let previous = (transaction.event() != ContractEvent::Deploy)
            .then(|| transaction.expected_state().to_vec());
        Ok(ContractStateBinding {
            contract_set_identity: self.identity().to_owned(),
            deployment_identity: self.inner.deployment_identity.clone(),
            state_schema_sha256: self.inner.state_schema_sha256.clone(),
            address: self.contract_address().to_owned(),
            operation: operation.to_owned(),
            context_identity: checkpoint,
            current_state_sha256: previous
                .as_ref()
                .map(|bytes| hex::encode(Sha256::digest(bytes))),
            current_state: previous,
            expected_state: transaction.expected_state().to_vec(),
            deployment: transaction.event() == ContractEvent::Deploy,
        })
    }
}

mod committed {
    #[cfg(feature = "localnet")]
    use crate::{
        client::ContractEvent,
        client_error::{Error, Result, require},
        lifecycle::Phase,
    };
    impl crate::client::SubmissionAttempt {
        #[cfg(feature = "localnet")]
        pub fn committed_contract_state(
            &self,
            target: &crate::proof::WitnessContractTarget,
            receipt: &crate::observed::ObservedInclusion,
        ) -> Result<crate::proof::CurrentStateContext> {
            self.check_observed_inclusion(receipt)?;
            let cas = self.record().cas_receipt().ok_or(Error::State)?;
            require(
                self.phase()? == Phase::Committed
                    && cas.committed
                    && &cas.identity == self.record().identity(),
                Error::State,
            )?;
            let binding = target.recovery_binding(self).map_err(|_| Error::Receipt)?;
            let mut context = binding
                .admit_committed_state_on_chain(
                    &receipt.contract_state,
                    self.transaction().expected_state(),
                    &receipt.finalized_hash,
                    self.transaction().event() == ContractEvent::Deploy,
                    &receipt.chain,
                )
                .map_err(|_| Error::Receipt)?;
            context.inclusion = Some(receipt.clone());
            Ok(context)
        }
    }
}
