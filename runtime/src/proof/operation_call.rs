use super::*;

impl ContractOperationTarget {
    /// Prepare a contract CALL without a witness-control sidecar from scalar inputs and one admitted current-state
    /// token. The selected operation target pins its own SRS identity and call TTL. Public
    /// target and state checks run before the token moves, and any preparation error preserves
    /// the token for a corrected attempt. Contracts without a witness-control sidecar use this
    /// path directly. `chain_parameters` are the current parameters of the chain.
    pub fn prepare_call(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        self.prepare_call_with_context(
            current_state,
            parameters,
            inputs,
            chain_parameters,
            None,
            None,
            rng,
        )
    }

    /// Prepare a call using the explicit prospective block context supplied by the host.
    /// Ledger execution rechecks any clock predicate in the resulting transcript.
    pub fn prepare_call_in_block(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        block: &BlockContext,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        self.prepare_call_with_context(
            current_state,
            parameters,
            inputs,
            chain_parameters,
            Some(block),
            None,
            rng,
        )
    }

    /// Derive a top-level user caller from one selected unshielded coin in the snapshot.
    /// The proof attaches an exact balanced return offer for later approval and signing.
    #[expect(
        clippy::too_many_arguments,
        reason = "Preserve the native proof call signature and its separate state and signing inputs"
    )]
    pub fn prepare_call_with_unshielded_caller(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        snapshot: &Snapshot,
        policy: &NetworkPolicy,
        spend: &UtxoSpend,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        let mut inputs = SecretInputs(inputs);
        snapshot
            .validate(policy)
            .map_err(|_| Error::BindingMismatch)?;
        let scope = check_snapshot_spend(snapshot, spend).map_err(|_| Error::InvalidIntent)?;
        self.prepare_call_with_context(
            current_state,
            parameters,
            std::mem::take(&mut inputs.0),
            &snapshot.state.parameters,
            Some(&snapshot.block),
            Some(&scope),
            rng,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "Preserve the native proof call signature and its separate state and signing inputs"
    )]
    fn prepare_call_with_context(
        &self,
        current_state: &mut Option<CurrentStateContext>,
        parameters: &TrustedParameters,
        inputs: BTreeMap<String, Json>,
        chain_parameters: &LedgerParameters,
        block: Option<&BlockContext>,
        unshielded_scope: Option<&SnapshotUnshieldedSpendScope<'_>>,
        rng: &mut (impl Rng + CryptoRng),
    ) -> Result<PreparedProof> {
        let mut inputs = SecretInputs(inputs);
        if parameters.k() != self.k || parameters.sha256() != self.proof_parameters_sha256 {
            return Err(Error::InvalidParameters);
        }
        let state = current_state.as_ref().ok_or(Error::BindingMismatch)?;
        if !self.context_matches(state) {
            return Err(Error::BindingMismatch);
        }
        let prepared = PreparedProof::from_contract_witness_inputs_with_context(
            self,
            state,
            std::mem::take(&mut inputs.0),
            chain_parameters,
            block,
            unshielded_scope.map(|scope| &scope.snapshot().state),
            unshielded_scope,
            rng,
        )?;
        current_state.take().ok_or(Error::BindingMismatch)?;
        Ok(prepared)
    }
}
