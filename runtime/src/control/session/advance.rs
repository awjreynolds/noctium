use super::super::assertion::AuthoredAssertionFailure;
use super::super::budget::{AccountedJson, AggregateReservation};
use super::{Phase, Session};
use anyhow::{Result, anyhow};
use serde_json::{Value as Json, json};

impl Session {
    /// Compatibility API for callers that own the returned snapshot outside the session budget.
    /// Use `advance_accounted` for bounded source-execution and C ABI paths.
    pub fn advance(&mut self) -> Result<Json> {
        Ok(self.advance_accounted()?.into_parts().0)
    }
    /// Returns the next control result with aggregate materialization charged until drop.
    pub fn advance_accounted(&mut self) -> Result<AccountedJson> {
        match &self.phase {
            Phase::Waiting => {
                if self.pending_ledger_call()?.is_some() {
                    return Ok(AccountedJson::new(
                        json!({"abiVersion":1,"status":"need_ledger"}),
                        Vec::new(),
                    ));
                }
                return Ok(AccountedJson::new(
                    json!({"abiVersion":1,"status":"need_host","request":self.pending.as_ref().ok_or_else(||anyhow!("invalid control pending state"))?.request}),
                    Vec::new(),
                ));
            }
            Phase::Complete(v) => {
                let reservations = self
                    .completed_result_charge
                    .map(|charge| AggregateReservation::new(&self.aggregate_budget, charge))
                    .transpose()?
                    .into_iter()
                    .collect();
                return Ok(AccountedJson::new(v.clone(), reservations));
            }
            Phase::Failed(message) => {
                let mut error = json!({"code":"execution_rejected"});
                if let Some(message) = message {
                    error["message"] = json!(message.message);
                    if let Some(span) = &message.span {
                        error["span"] = json!(span);
                    }
                }
                return Ok(AccountedJson::new(
                    json!({"abiVersion":1,"status":"failed","error":error}),
                    Vec::new(),
                ));
            }
            Phase::Cancelled => {
                return Ok(AccountedJson::new(
                    json!({"abiVersion":1,"status":"cancelled"}),
                    Vec::new(),
                ));
            }
            Phase::Ready => {}
        }
        while let Some(task) = self.tasks.pop() {
            if self.remaining == 0 {
                self.reject();
                return self.advance_accounted();
            }
            self.remaining -= 1;
            if let Err(error) = self.step(task) {
                let message = error.downcast_ref::<AuthoredAssertionFailure>().cloned();
                self.reject_with_message(message);
                return self.advance_accounted();
            }
            if !matches!(self.phase, Phase::Ready) {
                return self.advance_accounted();
            }
        }
        self.reject();
        self.advance_accounted()
    }
}
