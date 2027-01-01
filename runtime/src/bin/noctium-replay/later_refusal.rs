use super::{Call, PreparationRefusal, RefusalSite, hosted, refusal_site};
use anyhow::Error;
use noctium_runtime::{Db, Plan};
use onchain_runtime::state::ChargedState;
use serde::Deserialize;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct LaterRefusal {
    reason: String,
    #[serde(rename = "preparationRefusal")]
    kind: Option<PreparationRefusal>,
    #[serde(rename = "refusalSite")]
    site: Option<RefusalSite>,
}

impl LaterRefusal {
    /// Returns whether preparation stops for this reason, and at its state read if it has one.
    fn stops(&self, plan: &Plan, error: &Error) -> bool {
        let Some(kind) = self.kind else {
            return hosted::same_cause(&self.reason, &error.root_cause().to_string());
        };
        let step = error.downcast_ref();
        error.downcast_ref() == Some(&kind)
            && self.site.is_some()
            && self.site == step.and_then(|step| refusal_site(plan, step, kind))
    }
}

impl Call {
    /// Returns whether preparation stops where the source stopped or at its recorded later stop.
    pub(super) fn stops_at_the_recorded_cause(
        &self,
        plan: &Plan,
        state: &ChargedState<Db>,
        error: &Error,
    ) -> bool {
        if let Some(later) = &self.later_refusal
            && later.stops(plan, error)
        {
            return true;
        }
        let Some(recorded) = self.source_reason.as_deref() else {
            return false;
        };
        let first = self.execution(plan, &self.inputs, state).err();
        first.is_some_and(|first| hosted::same_cause(recorded, &first.root_cause().to_string()))
    }
}
