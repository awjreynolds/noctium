use super::*;

impl WitnessContractTarget {
    /// Restore the retained deployment identity from its SDK60 journal after a host restart.
    pub async fn restore_deployment_from_journal(
        self,
        store: &impl client::JournalStore,
        deployment_attempt_id: &str,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let attempt = client::SubmissionAttempt::recover(store, deployment_attempt_id)
            .await
            .map_err(Error::Client)?;
        self.restore_deployment(&attempt, ttl, rng)
            .map_err(Error::Proof)
    }

    /// Rebind a trusted durable attempt to authenticated artifacts, then reobserve finality and CAS.
    pub async fn recover_client(
        &self,
        store: &impl client::JournalStore,
        attempt_id: &str,
        descriptor_json: &[u8],
        context_json: &[u8],
    ) -> Result<WitnessClient> {
        self.recover_client_from_store(
            store,
            attempt_id,
            descriptor_json,
            context_json,
            RecoveryScope::Contract,
        )
        .await
    }

    /// Recover only the checkpointed maintenance transaction on this deployment.
    /// Reload and observe finality before committing a recovered journal.
    pub async fn recover_maintenance_client(
        &self,
        store: &impl client::JournalStore,
        attempt_id: &str,
        transaction_id: &str,
        descriptor_json: &[u8],
        context_json: &[u8],
    ) -> Result<WitnessClient> {
        let scope = RecoveryScope::maintenance(transaction_id).map_err(Error::Client)?;
        self.recover_client_from_store(store, attempt_id, descriptor_json, context_json, scope)
            .await
    }

    /// Open a checkpointed maintenance transaction for a single submission.
    /// Reload the trusted Prepared journal before submitting through this client.
    pub async fn submit_prepared_maintenance_client(
        &self,
        store: &impl client::JournalStore,
        attempt_id: &str,
        transaction_id: &str,
        descriptor_json: &[u8],
        context_json: &[u8],
    ) -> Result<WitnessClient> {
        let scope = RecoveryScope::prepared_maintenance(transaction_id).map_err(Error::Client)?;
        self.recover_client_from_store(store, attempt_id, descriptor_json, context_json, scope)
            .await
    }

    #[cfg(feature = "localnet")]
    pub(crate) async fn recover_call_client(
        &self,
        store: &impl client::JournalStore,
        attempt_id: &str,
        transaction_id: &str,
        descriptor_json: &[u8],
        context_json: &[u8],
    ) -> Result<WitnessClient> {
        let scope = RecoveryScope::call(transaction_id).map_err(Error::Client)?;
        self.recover_client_from_store(store, attempt_id, descriptor_json, context_json, scope)
            .await
    }

    async fn recover_client_from_store(
        &self,
        store: &impl client::JournalStore,
        attempt_id: &str,
        descriptor_json: &[u8],
        context_json: &[u8],
        scope: RecoveryScope,
    ) -> Result<WitnessClient> {
        let recovery_context =
            native_client::recovery_host_context(context_json).map_err(Error::Client)?;
        if recovery_context.attempt_id != attempt_id {
            return Err(Error::Client(client::Error::Identity));
        }
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        Driver::validate_descriptor(&descriptor).map_err(Error::Client)?;
        let attempt = client::SubmissionAttempt::recover(store, attempt_id)
            .await
            .map_err(Error::Client)?;
        let transaction = attempt.transaction();
        if transaction.policy() != &descriptor.policy {
            return Err(Error::Client(client::Error::Network));
        }
        scope
            .validate_transaction(&transaction)
            .map_err(Error::Client)?;
        if transaction.contract_address() != self.contract_address() {
            return Err(Error::Proof(proof::Error::BindingMismatch));
        }
        scope.validate_phase(&attempt).map_err(Error::Client)?;
        if scope.requires_prepared() {
            self.recovery_binding(&attempt).map_err(Error::Proof)?;
        }
        // The native host service independently checks the immutable attempt and its phase.
        let digest = attempt.record().immutable_digest().map_err(Error::Client)?;
        let driver =
            Driver::recover_with_target(descriptor, context_json, self, scope, Some(digest))
                .map_err(Error::Client)?;
        Ok(WitnessClient { driver })
    }

    /// Recover a checkpointed call through the client's trusted journal service.
    /// The first reload verifies the attempt and transaction IDs before installing the binding.
    pub fn recover_client_via_service(
        &self,
        transaction_id: &str,
        descriptor_json: &[u8],
        context_json: &[u8],
    ) -> Result<WitnessClient> {
        let scope = RecoveryScope::call(transaction_id).map_err(Error::Client)?;
        self.recover_scope_via_service(scope, descriptor_json, context_json)
    }

    /// Recover a checkpointed maintenance transaction through the client's trusted journal
    /// service. The client only reloads, observes finality and commits.
    pub fn recover_maintenance_client_via_service(
        &self,
        transaction_id: &str,
        descriptor_json: &[u8],
        context_json: &[u8],
    ) -> Result<WitnessClient> {
        let scope = RecoveryScope::maintenance(transaction_id).map_err(Error::Client)?;
        self.recover_scope_via_service(scope, descriptor_json, context_json)
    }

    fn recover_scope_via_service(
        &self,
        scope: RecoveryScope,
        descriptor_json: &[u8],
        context_json: &[u8],
    ) -> Result<WitnessClient> {
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        let driver = Driver::recover_with_target(descriptor, context_json, self, scope, None)
            .map_err(Error::Client)?;
        Ok(WitnessClient { driver })
    }

    /// Prove and start the one retained operation-map deployment. The setup Runtime belongs to
    /// this deployment client, while each later source CALL gets its own Runtime and journal.
    pub fn start_deployment_client(
        &self,
        operation: &str,
        descriptor_json: &[u8],
        setup_json: &[u8],
    ) -> Result<WitnessClient> {
        let binding = self.deployment_binding(operation).map_err(Error::Proof)?;
        let intent = self.deployment_intent().map_err(Error::Proof)?;
        let intent = native_client::proofless_deployment(intent).map_err(Error::Client)?;
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        let driver = Driver::start_with_state_binding(
            descriptor,
            setup_json,
            Contract::Deployment {
                intent,
                entrypoint: operation.to_owned(),
            },
            binding,
        )
        .map_err(Error::Client)?;
        Ok(WitnessClient { driver })
    }

    /// Append authenticated verifiers during bootstrap and optionally lock the authority.
    /// The caller retains the current token if construction or client startup fails.
    #[expect(
        clippy::too_many_arguments,
        reason = "Mirror the host request fields at the witness entry point"
    )]
    pub fn start_installation_client(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        operations: &[String],
        signer: &base_crypto::schnorr::SigningKey,
        lock: bool,
        ttl: u64,
        descriptor_json: &[u8],
        setup_json: &[u8],
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessClient> {
        let current = current_state.as_ref().ok_or(Error::State)?;
        let (intent, binding) = self
            .prepare_installation(current, operations, signer, lock, ttl, rng)
            .map_err(Error::Proof)?;
        self.start_maintenance_client(current_state, intent, binding, descriptor_json, setup_json)
    }

    /// Replace the active single-key maintenance authority after all authenticated verifiers
    /// have been installed. The current token stays with the caller on any startup failure.
    #[expect(
        clippy::too_many_arguments,
        reason = "Mirror the host request fields at the witness entry point"
    )]
    pub fn start_authority_rotation_client(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        current_signer: &base_crypto::schnorr::SigningKey,
        next_key: base_crypto::schnorr::VerifyingKey,
        ttl: u64,
        descriptor_json: &[u8],
        setup_json: &[u8],
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessClient> {
        let current = current_state.as_ref().ok_or(Error::State)?;
        let (intent, binding) = self
            .prepare_authority_rotation(current, current_signer, next_key, ttl, rng)
            .map_err(Error::Proof)?;
        self.start_maintenance_client(current_state, intent, binding, descriptor_json, setup_json)
    }

    /// Replace one prior verifier with the authenticated verifier selected at staged deployment.
    /// The signed update removes and inserts the V4 key together, leaving the authority active.
    #[expect(
        clippy::too_many_arguments,
        reason = "Mirror the host request fields at the witness entry point"
    )]
    pub fn start_verifier_key_replacement_client(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        operation: &str,
        signer: &base_crypto::schnorr::SigningKey,
        ttl: u64,
        descriptor_json: &[u8],
        setup_json: &[u8],
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessClient> {
        let current = current_state.as_ref().ok_or(Error::State)?;
        let (intent, binding) = self
            .prepare_verifier_key_replacement(current, operation, signer, ttl, rng)
            .map_err(Error::Proof)?;
        self.start_maintenance_client(current_state, intent, binding, descriptor_json, setup_json)
    }

    /// Insert the authenticated circuit bytes for one known operation into an unlocked
    /// development contract. The current token stays with the caller on startup failure.
    #[expect(
        clippy::too_many_arguments,
        reason = "Mirror the host request fields at the witness entry point"
    )]
    pub fn start_ir_insert_client(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        operation: &str,
        signer: &base_crypto::schnorr::SigningKey,
        ttl: u64,
        descriptor_json: &[u8],
        setup_json: &[u8],
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessClient> {
        let current = current_state.as_ref().ok_or(Error::State)?;
        let (intent, binding) = self
            .prepare_ir_insert(current, operation, signer, ttl, rng)
            .map_err(Error::Proof)?;
        self.start_maintenance_client(current_state, intent, binding, descriptor_json, setup_json)
    }

    /// Remove that same circuit metadata while retaining the operation's verifier key.
    /// The current token stays with the caller on startup failure.
    #[expect(
        clippy::too_many_arguments,
        reason = "Mirror the host request fields at the witness entry point"
    )]
    pub fn start_ir_remove_client(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        operation: &str,
        signer: &base_crypto::schnorr::SigningKey,
        ttl: u64,
        descriptor_json: &[u8],
        setup_json: &[u8],
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessClient> {
        let current = current_state.as_ref().ok_or(Error::State)?;
        let (intent, binding) = self
            .prepare_ir_remove(current, operation, signer, ttl, rng)
            .map_err(Error::Proof)?;
        self.start_maintenance_client(current_state, intent, binding, descriptor_json, setup_json)
    }

    /// Start a maintenance client from an owner signature made outside this process.
    /// The update is derived again from the held state. A signature over another address,
    /// update or counter is refused and the caller keeps the current token.
    ///
    /// The signature does not bind the held state. Calls change contract data without moving
    /// the counter, so a signature made earlier at the same counter still applies. It does
    /// not bind the TTL either, and stays usable with a new TTL until the counter moves.
    pub fn start_authorized_maintenance_client(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        request: &proof::MaintenanceRequest,
        signature: &[u8],
        descriptor_json: &[u8],
        setup_json: &[u8],
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<WitnessClient> {
        let current = current_state.as_ref().ok_or(Error::State)?;
        let (intent, binding) = self
            .propose_maintenance(current, request)
            .and_then(|proposal| proposal.authorize(signature, rng))
            .map_err(Error::Proof)?;
        self.start_maintenance_client(current_state, intent, binding, descriptor_json, setup_json)
    }

    fn start_maintenance_client(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        intent: crate::assembly::NativeIntent,
        binding: proof::ContractStateBinding,
        descriptor_json: &[u8],
        setup_json: &[u8],
    ) -> Result<WitnessClient> {
        let intent = native_client::proofless_maintenance(&intent).map_err(Error::Client)?;
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        let driver = Driver::start_with_state_binding(
            descriptor,
            setup_json,
            Contract::Maintenance {
                intent,
                entrypoint: "__noctium_maintenance".into(),
            },
            binding,
        )
        .map_err(Error::Client)?;
        current_state.take().ok_or(Error::State)?;
        Ok(WitnessClient { driver })
    }

    /// Start a CALL client without a witness-control sidecar from a bound proof and explicit host setup.
    /// This handoff accepts no witness Runtime or synthetic control plan. It checks the retained
    /// contract deployment, selected operation, and exact prepared-state binding before the host
    /// setup Runtime is created. The proved value moves only after client startup succeeds.
    pub fn start_call_client(
        &self,
        operation: &ContractOperationTarget,
        proved: &mut Option<ProvedIntent>,
        descriptor_json: &[u8],
        setup_json: &[u8],
    ) -> Result<WitnessClient> {
        if !operation.belongs_to(self) {
            return Err(Error::Proof(proof::Error::BindingMismatch));
        }
        let proved_ref = proved.as_ref().ok_or(Error::State)?;
        let binding = proved_ref
            .contract_binding()
            .filter(|binding| binding.matches_operation_target(operation))
            .cloned()
            .ok_or(Error::Proof(proof::Error::BindingMismatch))?;
        let descriptor: Descriptor =
            serde_json::from_slice(descriptor_json).map_err(|_| Error::InvalidClientDescriptor)?;
        let driver = Driver::start_with_state_binding(
            descriptor,
            setup_json,
            Contract::call(proved_ref),
            binding,
        )
        .map_err(Error::Client)?;
        proved.take();
        Ok(WitnessClient { driver })
    }
}
