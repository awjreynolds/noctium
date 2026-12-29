use super::*;

use super::proving::{prove_intent, verify_service_response};
/// Frozen intent and exact native statement. No private preimage accessor or Debug implementation.
pub struct PreparedProof {
    pub(super) intent: NativeIntent,
    pub(super) deployment: Option<NativeIntent>,
    pub(super) material: Material,
    pub(super) chain_parameters: LedgerParameters,
    pub(super) statement: Vec<Fr>,
    pub(super) activity: Vec<Option<usize>>,
    required_parameters_sha256: Option<String>,
    // Only the retained contract path has the checked execution that built this call.
    call_result: Option<PrivateCallResult>,
    pub(super) contract_binding: Option<ContractStateBinding>,
    #[cfg(feature = "localnet")]
    shielded_actions: Vec<crate::ShieldedAction>,
}

#[cfg(test)]
impl PreparedProof {
    /// Admit the predicted state only inside host-control tests. No receipt is observed.
    pub(crate) fn admit_predicted_state_for_test(&self) -> Result<CurrentStateContext> {
        let binding = self
            .contract_binding
            .as_ref()
            .ok_or(Error::BindingMismatch)?;
        binding.admit_committed_state(
            binding.expected_state(),
            binding.expected_state(),
            &"e".repeat(64),
            false,
        )
    }
}
impl PreparedProof {
    pub(crate) fn take_call_result(&mut self) -> Option<PrivateCallResult> {
        self.call_result.take()
    }

    /// Construct the source-selected call in memory using host-owned cryptographic entropy.
    /// `chain_parameters` are the current parameters of the chain that will run the call.
    /// Authentication and public material validation precede private input parsing.
    pub fn from_config(
        bundle: &VerifiedBundle,
        private_config: &[u8],
        chain_parameters: &LedgerParameters,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        Self::from_config_with_context(bundle, private_config, chain_parameters, ttl, None, rng)
    }

    /// Prepare using an explicit prospective block context from the host.
    /// Ledger execution rechecks any clock predicate in the resulting transcript.
    pub fn from_config_in_block(
        bundle: &VerifiedBundle,
        private_config: &[u8],
        chain_parameters: &LedgerParameters,
        ttl: u64,
        block: &BlockContext,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let block = Some(block);
        Self::from_config_with_context(bundle, private_config, chain_parameters, ttl, block, rng)
    }

    fn from_config_with_context(
        bundle: &VerifiedBundle,
        private_config: &[u8],
        chain_parameters: &LedgerParameters,
        ttl: u64,
        block: Option<&BlockContext>,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let material = Material::retained(bundle)?;
        let verifier = bundle.circuit_verifier().ok_or(Error::KeysNotChecked)?;
        if private_config.len() > 1_048_576 {
            return Err(Error::Limit);
        }
        let config =
            crate::parse_private_config(private_config).map_err(|_| Error::InvalidPrivateInput)?;
        let plan: Plan = serde_json::from_slice(
            bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        let (deploy, intent) = crate::assembly::prepare_call(
            &plan,
            &config,
            chain_parameters,
            verifier,
            &material.circuit,
            ttl,
            block,
            rng,
        )
        .map_err(|_| Error::InvalidPrivateInput)?;
        let mut prepared = Self::freeze(material, intent, chain_parameters)?;
        prepared.deployment = Some(deploy);
        Ok(prepared)
    }

    /// Prepare a proof from the exact native source input map and retained deployment target.
    /// Callers must obtain `inputs` from a completed authenticated Control invocation.
    pub fn from_witness_inputs(
        bundle: &VerifiedBundle,
        target: &WitnessTarget,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        ttl: u64,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let mut inputs = SecretInputs(inputs);
        if !target.context_matches(
            bundle.authenticated_manifest_sha256().unwrap_or_default(),
            crate::profile::NAME,
            ttl,
        ) {
            return Err(Error::BindingMismatch);
        }
        target.authenticated_control_target(0, bundle)?;
        let material = Material::retained(bundle)?;
        if material.circuit.k() != target.k {
            return Err(Error::InvalidParameters);
        }
        let plan: Plan = serde_json::from_slice(
            bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        let config = SecretConfig(crate::Config {
            inputs: std::mem::take(&mut inputs.0),
            state: BTreeMap::new(),
            negative_cases: Vec::new(),
            replay_reason: Default::default(),
        });
        let call = crate::assembly::prepare_call_for_target(
            &plan,
            &config.0,
            chain_parameters,
            material.verifier.clone(),
            &material.circuit,
            ttl,
            &target.deployment,
            rng,
        );
        let call = call.map_err(|_| Error::InvalidPrivateInput)?;
        let mut prepared = Self::freeze(material, call, chain_parameters)?;
        prepared.deployment = Some(target.deployment.intent.clone());
        prepared.required_parameters_sha256 = Some(target.proof_parameters_sha256.clone());
        let (address, entrypoint) = prepared.call_target()?;
        if address != target.contract_address() || entrypoint != target.entrypoint() {
            return Err(Error::BindingMismatch);
        }
        Ok(prepared)
    }

    pub(crate) fn from_contract_witness_inputs(
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        Self::from_contract_witness_inputs_with_context(
            target,
            current,
            inputs,
            chain_parameters,
            None,
            None,
            None,
            rng,
        )
    }

    #[cfg(any(test, feature = "localnet"))]
    pub(crate) fn from_contract_witness_inputs_at_snapshot(
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Json>,
        snapshot: &Snapshot,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        Self::from_contract_witness_inputs_with_context(
            target,
            current,
            inputs,
            &snapshot.state.parameters,
            Some(&snapshot.block),
            Some(&snapshot.state),
            None,
            rng,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Preserve the native proof call signature and its separate state and signing inputs"
    )]
    pub(super) fn from_contract_witness_inputs_with_context(
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        block: Option<&BlockContext>,
        snapshot: Option<&LedgerState<Db>>,
        unshielded_scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let inputs = SecretInputs(inputs);
        if !target.context_matches(current) {
            return Err(Error::BindingMismatch);
        }
        let material = target.selected_material()?;
        if let Some(snapshot) = snapshot {
            ensure_current_state_matches_snapshot(target, current, snapshot)?;
        }
        let bundle = target.bundle()?;
        if bundle.authenticated_manifest_sha256() != Some(target.manifest.as_str()) {
            return Err(Error::BindingMismatch);
        }
        Self::from_checked_contract_call(
            target,
            current,
            inputs,
            material,
            bundle,
            &target.inner.ready_state,
            chain_parameters,
            block,
            unshielded_scope,
            rng,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Preserve the native proof call signature and its separate state and signing inputs"
    )]
    pub(super) fn from_checked_contract_call(
        target: &ContractOperationTarget,
        current: &CurrentStateContext,
        mut inputs: SecretInputs,
        material: Material,
        bundle: &VerifiedBundle,
        ready: &ContractState<Db>,
        chain_parameters: &LedgerParameters,
        block: Option<&BlockContext>,
        unshielded_scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<Self> {
        let plan: Plan = serde_json::from_slice(
            bundle
                .file(Role::Plan)
                .map_err(|_| Error::InvalidArtifacts)?,
        )
        .map_err(|_| Error::InvalidArtifacts)?;
        let config = SecretConfig(crate::Config {
            inputs: std::mem::take(&mut inputs.0),
            state: BTreeMap::new(),
            negative_cases: Vec::new(),
            replay_reason: Default::default(),
        });
        let (call, predicted, execution) = crate::assembly::prepare_call_for_ready_state(
            &plan,
            target.inner.bundles.contract_name(),
            &target.operation,
            &config.0,
            chain_parameters,
            ContractOperation::new(Some(material.verifier.clone()), None),
            &material.circuit,
            target.ttl,
            &target.inner.deployment,
            ready,
            &current.state,
            block,
            unshielded_scope,
            rng,
        )
        .map_err(|_| Error::InvalidPrivateInput)?;
        let expected_state = encode(&predicted)?;
        let mut prepared =
            Self::freeze_with_unshielded_scope(material, call, chain_parameters, unshielded_scope)?;
        prepared.required_parameters_sha256 = Some(target.proof_parameters_sha256.clone());
        let (address, entrypoint) = prepared.call_target()?;
        if address != target.contract_address() || entrypoint != target.operation {
            return Err(Error::BindingMismatch);
        }
        // Use only the explicit return layout from the same execution whose
        // aligned output was committed in the verified call preimage.
        prepared.call_result = Some(PrivateCallResult(SecretInputs(execution.returns_json())));
        #[cfg(feature = "localnet")]
        {
            prepared.shielded_actions = execution.shielded_actions().to_vec();
        }
        prepared.contract_binding = Some(ContractStateBinding {
            contract_set_identity: target.contract_set_identity().to_owned(),
            deployment_identity: target.deployment_identity().to_owned(),
            state_schema_sha256: target.state_schema_sha256().to_owned(),
            address,
            operation: entrypoint,
            context_identity: current.identity.clone(),
            current_state_sha256: Some(hex::encode(Sha256::digest(&current.state_bytes))),
            current_state: Some(current.state_bytes.clone()),
            expected_state,
            deployment: false,
        });
        Ok(prepared)
    }

    pub(super) fn freeze(
        material: Material,
        intent: NativeIntent,
        chain_parameters: &LedgerParameters,
    ) -> Result<Self> {
        Self::freeze_with_unshielded_scope(material, intent, chain_parameters, None)
    }

    fn freeze_with_unshielded_scope(
        material: Material,
        mut intent: NativeIntent,
        chain_parameters: &LedgerParameters,
        scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
    ) -> Result<Self> {
        if intent.actions.len() != 1
            || intent.dust_actions.is_some()
            || intent.guaranteed_unshielded_offer.is_some()
            || intent.fallible_unshielded_offer.is_some()
        {
            return Err(Error::InvalidIntent);
        }
        intent.guaranteed_unshielded_offer = scope
            .map(SnapshotUnshieldedSpendScope::guaranteed_offer)
            .map(storage::arena::Sp::new);
        let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        if call.entry_point.0 != material.entrypoint.as_bytes() {
            return Err(Error::InvalidIntent);
        }
        let ProofPreimageVersioned::V2(preimage) = &call.proof else {
            return Err(Error::InvalidIntent);
        };
        if preimage.key_location.0.as_ref() != material.entrypoint {
            return Err(Error::InvalidIntent);
        }
        let activity = preimage
            .check(material.circuit.as_ir())
            .map_err(|_| Error::InvalidIntent)?;
        let preview = preview_call_activity(
            call,
            &activity,
            intent.binding_commitment.into(),
            &chain_parameters.cost_model.runtime_cost_model,
        )?;
        let statement = preview.statement;
        if statement.get(1) != Some(&call.communication_commitment)
            || preimage
                .communications_commitment
                .map(|(commitment, _)| commitment)
                != Some(call.communication_commitment)
        {
            return Err(Error::BindingMismatch);
        }
        let result = Self {
            intent,
            deployment: None,
            material,
            chain_parameters: chain_parameters.clone(),
            statement,
            activity,
            required_parameters_sha256: None,
            call_result: None,
            contract_binding: None,
            #[cfg(feature = "localnet")]
            shielded_actions: Vec::new(),
        };
        result.validate_statement_preimage()?;
        Ok(result)
    }
    pub(super) fn preimage(&self) -> Result<&ProofPreimage> {
        let Some(ContractAction::Call(call)) = self.intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        let ProofPreimageVersioned::V2(preimage) = &call.proof else {
            return Err(Error::InvalidIntent);
        };
        Ok(preimage)
    }
    fn validate_statement_preimage(&self) -> Result<()> {
        let mut preimage = self.preimage()?.clone();
        preimage.binding_input = self.statement[0];
        // The selected IR checks exact input/output packing and communication binding.
        let activity = preimage
            .check(self.material.circuit.as_ir())
            .map_err(|_| Error::BindingMismatch)?;
        if activity != self.activity {
            return Err(Error::UnsupportedActivity);
        }
        let Some(ContractAction::Call(call)) = self.intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        let preview = preview_call_activity(
            call,
            &activity,
            self.intent.binding_commitment.into(),
            &self.chain_parameters.cost_model.runtime_cost_model,
        )?;
        if preview.statement != self.statement {
            return Err(Error::BindingMismatch);
        }
        Ok(())
    }
    pub fn deployment_intent(&self) -> Option<&NativeIntent> {
        self.deployment.as_ref()
    }
    #[cfg(feature = "localnet")]
    pub(crate) fn coins(&self) -> Result<crate::CallCoins<'_>> {
        let Some(ContractAction::Call(call)) = self.intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        Ok(call_coins(call, &self.shielded_actions))
    }

    pub(crate) fn call_target(&self) -> Result<(String, String)> {
        let Some(ContractAction::Call(call)) = self.intent.actions.iter_deref().next() else {
            return Err(Error::InvalidIntent);
        };
        let entrypoint =
            String::from_utf8(call.entry_point.0.clone()).map_err(|_| Error::InvalidIntent)?;
        Ok((hex::encode(call.address.0.0), entrypoint))
    }
    pub fn k(&self) -> u8 {
        self.material.circuit.k()
    }
    pub fn profile(&self) -> &'static str {
        crate::profile::NAME
    }
    fn validate_parameters(&self, params: &TrustedParameters) -> Result<()> {
        if params.k() != self.k()
            || self
                .required_parameters_sha256
                .as_deref()
                .is_some_and(|digest| digest != params.sha256())
        {
            return Err(Error::InvalidParameters);
        }
        Ok(())
    }
    /// Explicit private serialization for durable retries. Re-proving requires fresh entropy.
    pub fn private_intent_bytes(&self) -> Result<Vec<u8>> {
        encode(&self.intent)
    }
    /// Retain an explicit private service request without retaining a future or callback.
    /// The preimage uses the same frozen binding checked by the native intent prover.
    pub fn private_request_payload(
        &self,
        params: &TrustedParameters,
        max_response_bytes: usize,
    ) -> Result<zeroize::Zeroizing<Vec<u8>>> {
        if max_response_bytes == 0 || max_response_bytes > MAX_RESPONSE {
            return Err(Error::Limit);
        }
        self.validate_parameters(params)?;
        self.validate_statement_preimage()?;
        let mut preimage = self.preimage()?.clone();
        preimage.binding_input = self.statement[0];
        ProofRequest {
            preimage: &preimage,
            material: &self.material.native,
            prover: &self.material.prover,
            parameters: params,
            max_response_bytes,
            expected_statement: &self.statement,
            expected_activity: &self.activity,
        }
        .private_wire_payload()
    }
    /// Resume a pulled service request through the same verifier and native attachment path.
    pub async fn attach_response(
        &self,
        params: &TrustedParameters,
        response: &[u8],
        max_response_bytes: usize,
    ) -> Result<ProvedIntent> {
        struct Supplied<'a>(&'a [u8]);
        impl ProofService for Supplied<'_> {
            async fn prove(
                &self,
                _: ProofRequest<'_>,
            ) -> std::result::Result<Vec<u8>, ServiceError> {
                Ok(self.0.to_vec())
            }
        }
        if response.is_empty() || response.len() > max_response_bytes {
            return Err(Error::Limit);
        }
        self.prove(
            &Supplied(response),
            params,
            max_response_bytes,
            futures::future::pending(),
        )
        .await
    }
    /// Explicit local service adapter for a host worker with fresh host-owned entropy.
    /// Returns the verified proof in the encoding of the proof server.
    pub async fn local_response(
        &self,
        params: &TrustedParameters,
        max_response_bytes: usize,
        rng: impl Rng + CryptoRng,
    ) -> Result<Vec<u8>> {
        let proved = self
            .prove(
                &LocalProver::new(rng),
                params,
                max_response_bytes,
                futures::future::pending(),
            )
            .await?;
        let Some(ContractAction::Call(call)) = proved.native().actions.iter_deref().next() else {
            return Err(Error::Attachment);
        };
        if !matches!(call.proof, ProofVersioned::V4(_)) {
            return Err(Error::Attachment);
        }
        encode(&call.proof)
    }
    /// Verify a versioned service response against this frozen call, retained key and trusted SRS.
    /// This does not attach, sign or submit anything.
    pub fn verify_response(
        &self,
        params: &TrustedParameters,
        response: &[u8],
        max_response_bytes: usize,
    ) -> Result<()> {
        self.verified_response(params, response, max_response_bytes)
            .map(|_| ())
    }
    fn verified_response(
        &self,
        params: &TrustedParameters,
        response: &[u8],
        max_response_bytes: usize,
    ) -> Result<Proof> {
        self.validate_parameters(params)?;
        verify_service_response(
            &self.material.verifier,
            params,
            &self.statement,
            response,
            max_response_bytes,
        )
    }
    /// Race proof construction against a host timer/cancellation future. Dropping this future
    /// drops the provider future. CPU-only native proving requires a host worker for hard stop.
    pub async fn prove<S: ProofService>(
        &self,
        service: &S,
        params: &TrustedParameters,
        max_response_bytes: usize,
        stop: impl Future<Output = Abort>,
    ) -> Result<ProvedIntent> {
        if max_response_bytes == 0 || max_response_bytes > MAX_RESPONSE {
            return Err(Error::Limit);
        }
        self.validate_parameters(params)?;
        let preimage = self.preimage()?;
        let calls = [SelectedProof {
            key: &preimage.key_location,
            material: &self.material,
            statement: &self.statement,
            activity: &self.activity,
            parameters: params,
        }];
        let intent = prove_intent(
            &self.intent,
            &calls,
            &self.chain_parameters,
            service,
            max_response_bytes,
            stop,
        )
        .await?;
        if intent.guaranteed_unshielded_offer != self.intent.guaranteed_unshielded_offer
            || intent.fallible_unshielded_offer != self.intent.fallible_unshielded_offer
        {
            return Err(Error::BindingMismatch);
        }
        let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
            return Err(Error::Attachment);
        };
        if call
            .public_inputs(intent.binding_commitment.into())
            .map_err(|_| Error::Attachment)?
            != self.statement
        {
            return Err(Error::BindingMismatch);
        }
        let ProofVersioned::V4(proof) = &call.proof else {
            return Err(Error::Attachment);
        };
        self.material
            .verifier
            .verify(params.verifier(), proof, self.statement.iter().copied())
            .map_err(|_| Error::InvalidProof)?;
        let mut proved = ProvedIntent::checked_encoding(
            intent,
            self.contract_binding.clone(),
            &self.chain_parameters,
        )?;
        if let Some(binding) = &self.contract_binding {
            proved.proved_from.insert(
                parse_contract_address(&binding.address)?,
                binding
                    .current_state_bytes()
                    .ok_or(Error::BindingMismatch)?
                    .to_vec(),
            );
        } else if let Some(deployment) = &self.deployment {
            let Some(ContractAction::Deploy(deploy)) = deployment.actions.iter_deref().next()
            else {
                return Err(Error::InvalidIntent);
            };
            proved
                .proved_from
                .insert(deploy.address(), encode(&deploy.initial_state)?);
        }
        Ok(proved)
    }
}
