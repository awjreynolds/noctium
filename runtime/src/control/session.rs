mod advance;
#[cfg(test)]
mod completed_invocation_tests;
mod completion;
mod constant_flow;
mod exchange;
mod native_inputs;
mod replay;
mod start;
mod step;
mod task;
mod tracked;

use super::LedgerCall;
use super::assertion::AuthoredAssertionFailure;
use super::budget::{AggregateBudget, AggregatePayload, AggregateReservation};
use super::descriptor::{field, text};
use super::native::native_binding_version;
use super::plan::Plan;
use super::target::InvocationTarget;
use crate::host;
use crate::host::private_json::wipe_json;
use anyhow::{Result, anyhow, ensure};
pub(crate) use completion::CompletedInvocation;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use std::sync::Arc;
use task::Task;
use tracked::Tracked;
use zeroize::Zeroize;

struct Pending {
    id: u64,
    name: String,
    ty: String,
    request: Json,
    typed: Option<TypedInvocation>,
}
#[derive(Clone)]
struct TypedInvocation {
    ordinal: usize,
    name: String,
    site: String,
    path: Vec<String>,
    argument_charge: usize,
}
enum WitnessValue {
    PublicScalarOrUnit(Json),
    Aggregate(Arc<AggregatePayload>),
}
impl WitnessValue {
    fn as_json(&self) -> &Json {
        match self {
            Self::PublicScalarOrUnit(value) => value,
            Self::Aggregate(payload) => &payload.value,
        }
    }
}
impl Drop for WitnessValue {
    fn drop(&mut self) {
        if let Self::PublicScalarOrUnit(value) = self {
            wipe_json(value);
        }
    }
}
struct WitnessRecord {
    invocation: TypedInvocation,
    result_type: String,
    value: WitnessValue,
}
struct SecretInputs(BTreeMap<String, Json>, Arc<AggregateBudget>, usize);
impl Drop for SecretInputs {
    fn drop(&mut self) {
        for value in self.0.values_mut() {
            wipe_json(value);
        }
        self.1.release(self.2);
    }
}
enum Phase {
    Ready,
    Waiting,
    Complete(Json),
    Failed(Option<AuthoredAssertionFailure>),
    Cancelled,
}

/// A source-only invocation. No acceptance/commit notices or native proof API is exposed.
pub struct Session {
    plan: Plan,
    source_plan: Json,
    invocation_target: Option<InvocationTarget>,
    native_target_context_id: Option<u64>,
    host: Option<host::Runtime>,
    tasks: Vec<Task>,
    values: Vec<Tracked>,
    pending: Option<Pending>,
    phase: Phase,
    stop_cause: Option<String>,
    next_id: u64,
    remaining: usize,
    analysis_remaining: usize,
    trace: Vec<String>,
    invocation_writes: BTreeMap<String, Json>,
    completed_phase_reservation: Option<AggregateReservation>,
    continuation_taint: bool,
    function_path: Vec<String>,
    witness_records: Vec<WitnessRecord>,
    bound_call_cursor: usize,
    native_guard_values: Option<BTreeMap<String, Json>>,
    native_guard_reservations: Vec<AggregateReservation>,
    source_inputs: SecretInputs,
    aggregate_budget: Arc<AggregateBudget>,
    invocation_write_reservations: BTreeMap<String, AggregateReservation>,
    completed_result_charge: Option<usize>,
    runtime_consumed: bool,
}

impl Session {
    pub(crate) fn validate_public_witness_artifacts(
        &self,
        control_plan: &Json,
        binding_bytes: &[u8],
        actual_relation: &Json,
    ) -> Result<()> {
        ensure!(
            self.plan.schema_version == 2 && self.plan.mode.as_deref() == Some("native"),
            "native witness handoff requires a bound v2 plan"
        );
        ensure!(
            self.source_plan == *control_plan,
            "control plan differs from authenticated bundle"
        );
        let embedded_binding = self.source_plan["binding"]
            .as_str()
            .ok_or_else(|| anyhow!("missing native witness binding"))?;
        ensure!(
            embedded_binding.as_bytes() == binding_bytes,
            "witness binding bytes differ from authenticated bundle"
        );
        ensure!(
            self.plan.native_relation.as_ref() == Some(actual_relation),
            "native witness relation mismatch"
        );
        let invocation_target = self
            .invocation_target
            .as_ref()
            .ok_or_else(|| anyhow!("missing frozen native invocation target"))?;
        let binding_target = field(
            self.plan
                .binding
                .as_ref()
                .ok_or_else(|| anyhow!("missing native witness binding"))?,
            "target",
        )?;
        if text(binding_target, "kind")? == "entrypoint" {
            ensure!(
                text(binding_target, "entrypoint")? == invocation_target.entrypoint,
                "frozen invocation entrypoint differs from source binding"
            );
        }
        Ok(())
    }
    pub(crate) fn has_ledger_calls(&self) -> bool {
        !self.plan.ledger_calls.is_empty()
    }
    pub(crate) fn pending_ledger_call(&self) -> Result<Option<LedgerCall>> {
        if !matches!(self.phase, Phase::Waiting) {
            return Ok(None);
        }
        let pending = self
            .pending
            .as_ref()
            .ok_or_else(|| anyhow!("invalid control pending state"))?;
        let Some(invocation) = pending.typed.as_ref() else {
            return Ok(None);
        };
        let Some(call) = self.plan.ledger_calls.get(&invocation.ordinal) else {
            return Ok(None);
        };
        ensure!(
            self.native_target_context_id.is_some()
                && pending.name == invocation.name
                && self
                    .plan
                    .bound_calls
                    .get(invocation.ordinal)
                    .is_some_and(|bound| {
                        text(bound, "name").ok() == Some(invocation.name.as_str())
                            && text(bound, "site").ok() == Some(invocation.site.as_str())
                    }),
            "native ledger callback lacks its authenticated source binding"
        );
        Ok(Some(call.clone()))
    }

    fn pop(&mut self) -> Result<Tracked> {
        self.values
            .pop()
            .ok_or_else(|| anyhow!("invalid control machine state"))
    }
    fn clear_writes(&mut self) {
        for (mut key, mut value) in std::mem::take(&mut self.invocation_writes) {
            key.zeroize();
            wipe_json(&mut value);
        }
        self.invocation_write_reservations.clear();
    }
    fn guarded_native_binding(&self) -> bool {
        self.plan
            .binding
            .as_ref()
            .is_some_and(|binding| native_binding_version(binding).ok() == Some(2))
    }

    fn clear_native_guard_values(&mut self) {
        if let Some(values) = &mut self.native_guard_values {
            for value in values.values_mut() {
                wipe_json(value);
            }
        }
        self.native_guard_values = None;
        self.native_guard_reservations.clear();
    }
    fn reject(&mut self) {
        self.reject_with_message(None);
    }
    fn reject_with_message(&mut self, message: Option<AuthoredAssertionFailure>) {
        self.clear_writes();
        self.clear_native_guard_values();
        self.tasks.clear();
        self.values.clear();
        self.pending = None;
        for value in self.source_inputs.0.values_mut() {
            wipe_json(value);
        }
        self.witness_records.clear();
        if let Some(mut host) = self.host.take() {
            let _ = host.cancel();
        }
        self.phase = Phase::Failed(message);
    }
    pub fn private_trace(&self) -> Json {
        json!({"protocolVersion":1,"events":self.trace})
    }

    pub fn stage(&mut self, stage: host::Stage) -> Result<()> {
        ensure!(
            self.plan.schema_version == 1,
            "manual writes are disabled for source-bound v2 plans"
        );
        self.stage_from_source(stage, None)
    }
    fn stage_from_source(
        &mut self,
        stage: host::Stage,
        reservation: Option<AggregateReservation>,
    ) -> Result<()> {
        ensure!(
            matches!(self.phase, Phase::Ready | Phase::Waiting),
            "invalid control lifecycle state"
        );
        let key = stage.key.clone();
        let reservation_key = key.clone();
        let mut value = json!({"type":stage.ty,"value":stage.value});
        let staged = if self.plan.schema_version == 1 {
            self.host
                .as_mut()
                .ok_or_else(|| anyhow!("invalid control lifecycle state"))?
                .stage(stage)
        } else {
            self.host
                .as_mut()
                .ok_or_else(|| anyhow!("invalid control lifecycle state"))?
                .stage_typed(stage, &self.plan.registry)
        };
        if let Err(error) = staged {
            wipe_json(&mut value);
            return Err(error.into());
        }
        if let Some(mut old) = self.invocation_writes.insert(key, value) {
            wipe_json(&mut old);
        }
        if let Some(reservation) = reservation {
            self.invocation_write_reservations
                .insert(reservation_key, reservation);
        }
        self.trace.push("stage".into());
        Ok(())
    }
    pub fn cancel(&mut self) -> Result<Json> {
        if !matches!(self.phase, Phase::Cancelled) {
            self.clear_writes();
            self.tasks.clear();
            self.values.clear();
            self.pending = None;
            if let Some(mut host) = self.host.take() {
                host.cancel()?;
            }
            for value in self.source_inputs.0.values_mut() {
                wipe_json(value);
            }
            self.witness_records.clear();
            self.clear_native_guard_values();
            self.phase = Phase::Cancelled;
        }
        Ok(json!({"abiVersion":1,"status":"cancelled"}))
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        self.clear_writes();
        self.clear_native_guard_values();
    }
}
