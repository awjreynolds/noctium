use super::*;

impl WitnessExecution {
    pub(crate) fn refused_assertion(&self, snapshot: &client::Snapshot) -> Option<String> {
        let target = self.contract_target.as_ref()?;
        let current = self.current_state.as_ref()?;
        let authenticated = target.authenticated_control_target(self.context_id).ok()?;
        let inputs = self
            .session
            .as_ref()?
            .peek_completed_invocation(
                self.context_id,
                &authenticated.contract_address,
                &authenticated.entrypoint,
                &authenticated.control_plan,
                &authenticated.binding_bytes,
                &authenticated.relation,
            )
            .ok()?;
        target.refused_assertion(current, &inputs.values, snapshot)
    }
}

impl WitnessProvedCall {
    pub(crate) fn into_session_parts(self) -> Result<(ProvedIntent, host::Runtime)> {
        Ok((self.proved, self.runtime.ok_or(Error::State)?))
    }
}

impl WitnessProof {
    pub(crate) fn public_transition(&self) -> Option<(&[u8], &[u8])> {
        self.prepared.as_ref()?.public_transition()
    }
}
