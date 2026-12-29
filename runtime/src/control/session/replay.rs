use super::{Phase, Session};
use anyhow::{Context, Result, ensure};

impl Session {
    pub fn pending_native_ordinal(&self) -> Result<usize> {
        ensure!(matches!(self.phase, Phase::Waiting), "no pending request");
        let invocation = self
            .pending
            .as_ref()
            .and_then(|pending| pending.typed.as_ref())
            .context("missing typed invocation")?;
        ensure!(
            self.plan.bound_calls.get(invocation.ordinal).is_some(),
            "missing native call binding"
        );
        Ok(invocation.ordinal)
    }
}
