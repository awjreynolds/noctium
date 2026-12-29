use super::*;

impl ContractStateBinding {
    #[cfg(test)]
    pub(crate) fn test_deployment(address: String, expected_state: Vec<u8>) -> Self {
        Self {
            contract_set_identity: "11".repeat(32),
            deployment_identity: "22".repeat(32),
            state_schema_sha256: "33".repeat(32),
            address,
            operation: "claim".into(),
            context_identity: "44".repeat(32),
            current_state_sha256: None,
            current_state: None,
            expected_state,
            deployment: true,
        }
    }

    #[cfg(test)]
    pub(crate) fn test_call(
        address: String,
        current_state: Vec<u8>,
        expected_state: Vec<u8>,
    ) -> Self {
        Self {
            current_state_sha256: Some(crate::artifacts::digest(&current_state)),
            current_state: Some(current_state),
            deployment: false,
            ..Self::test_deployment(address, expected_state)
        }
    }

    /// Native client calls this only after BoundTransaction receipt validation, exact state
    /// comparison, finality, and the required private journal commit.
    pub(crate) fn admit_committed_state(
        &self,
        state_bytes: &[u8],
        expected_state: &[u8],
        checkpoint_identity: &str,
        deployment: bool,
    ) -> Result<CurrentStateContext> {
        let current_state_sha256 = self
            .current_state
            .as_deref()
            .map(|current| hex::encode(Sha256::digest(current)));
        if state_bytes.len() > MAX_NATIVE_STATE
            || state_bytes != expected_state
            || state_bytes != self.expected_state
            || deployment != self.deployment
            || checkpoint_identity.len() != 64
            || (!self.deployment
                && current_state_sha256.as_deref() != self.current_state_sha256.as_deref())
            || !checkpoint_identity
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte))
        {
            return Err(Error::BindingMismatch);
        }
        let state: ContractState<Db> = decode(state_bytes)?;
        if encode(&state)? != state_bytes {
            return Err(Error::BindingMismatch);
        }
        let state_sha256 = hex::encode(Sha256::digest(state_bytes));
        let identity = digest_parts(&[
            self.contract_set_identity.as_bytes(),
            self.deployment_identity.as_bytes(),
            self.address.as_bytes(),
            self.state_schema_sha256.as_bytes(),
            state_sha256.as_bytes(),
            checkpoint_identity.as_bytes(),
        ]);
        Ok(CurrentStateContext {
            #[cfg(feature = "localnet")]
            inclusion: None,
            chain_identity: None,
            contract_set_identity: self.contract_set_identity.clone(),
            deployment_identity: self.deployment_identity.clone(),
            state_schema_sha256: self.state_schema_sha256.clone(),
            address: self.address.clone(),
            identity,
            state_bytes: state_bytes.to_vec(),
            state,
        })
    }

    pub(crate) fn admit_committed_state_on_chain(
        &self,
        state_bytes: &[u8],
        expected_state: &[u8],
        checkpoint_identity: &str,
        deployment: bool,
        chain_identity: &ChainIdentity,
    ) -> Result<CurrentStateContext> {
        let mut context = self.admit_committed_state(
            state_bytes,
            expected_state,
            checkpoint_identity,
            deployment,
        )?;
        context.chain_identity = Some(chain_identity.clone());
        Ok(context)
    }

    pub(crate) fn current_state_bytes(&self) -> Option<&[u8]> {
        self.current_state.as_deref()
    }

    pub(crate) fn expected_state(&self) -> &[u8] {
        &self.expected_state
    }

    pub(crate) fn context_identity(&self) -> &str {
        &self.context_identity
    }

    pub(crate) fn matches_event(&self, deployment: bool) -> bool {
        self.deployment == deployment
    }

    pub(crate) fn matches_target(&self, address: &str, operation: &str) -> bool {
        self.address == address && self.operation == operation
    }
}
