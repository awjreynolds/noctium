use super::super::budget::{
    AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD, AccountedJson, AggregatePayload,
    AggregateReservation, json_map_materialization_charge,
};
use super::super::descriptor::{canonical_u64, list, text};
use super::super::limits::MAX_BYTES;
use super::super::response::{Response, TypedResponse};
use super::super::types::{Type, parse_type};
use super::tracked::{Tracked, tracked_from_json};
use super::{Phase, Session, TypedInvocation, WitnessRecord, WitnessValue};
use crate::host::private_json::wipe_json;
use crate::ledger_cell::in_field;
use crate::value::input_value;
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::{Value as Json, json};

impl Session {
    /// Compatibility API for callers that own the returned snapshot outside the session budget.
    /// Use `private_request_accounted` when the caller needs the charge to live with the result.
    pub fn private_request(&mut self) -> Result<Json> {
        Ok(self.private_request_accounted()?.into_parts().0)
    }
    /// Returns a private request whose materialization charge follows the value until drop.
    pub fn private_request_accounted(&mut self) -> Result<AccountedJson> {
        ensure!(
            matches!(self.phase, Phase::Waiting),
            "invalid control lifecycle state"
        );
        let write_charge = json_map_materialization_charge(&self.invocation_writes)?;
        let argument_charge = self
            .pending
            .as_ref()
            .and_then(|pending| pending.typed.as_ref())
            .map(|invocation| invocation.argument_charge)
            .unwrap_or(0);
        let charge = write_charge
            .checked_add(argument_charge)
            .and_then(|total| total.checked_add(AGGREGATE_MATERIALIZATION_ENTRY_OVERHEAD * 2))
            .ok_or_else(|| anyhow!("control private request size overflow"))?;
        ensure!(
            charge <= MAX_BYTES,
            "control private request materialization limit exceeded"
        );
        let reservation = AggregateReservation::new(&self.aggregate_budget, charge)?;
        let mut request = self
            .host
            .as_ref()
            .ok_or_else(|| anyhow!("invalid control lifecycle state"))?
            .private_arguments()?;
        request["invocationWrites"] = json!(self.invocation_writes);
        Ok(AccountedJson::new(request, vec![reservation]))
    }

    pub fn resume(&mut self, response: Response) -> Result<Json> {
        ensure!(
            matches!(self.phase, Phase::Waiting),
            "invalid control lifecycle state"
        );
        let pending = self
            .pending
            .as_ref()
            .ok_or_else(|| anyhow!("invalid control lifecycle state"))?;
        ensure!(
            response.abi_version == 1 && response.request_id == pending.id,
            "invalid control host response"
        );
        let value = in_field(&pending.name, input_value(&pending.ty, &response.value))?;
        self.host
            .as_mut()
            .ok_or_else(|| anyhow!("invalid control lifecycle state"))?
            .finish_input(
                &pending.name,
                pending.id,
                Some(&response.operation),
                Some(&response.capability),
                Some(&response.schema),
                &response.value,
            )?;
        self.values.push(Tracked::scalar(value, true));
        self.pending = None;
        self.phase = Phase::Ready;
        Ok(json!({"abiVersion":1,"status":"ready"}))
    }
    pub fn resume_typed(&mut self, response: TypedResponse) -> Result<Json> {
        ensure!(
            matches!(self.phase, Phase::Waiting),
            "invalid control lifecycle state"
        );
        ensure!(
            self.pending_ledger_call()?.is_none(),
            "native ledger callback cannot be resumed by a host provider"
        );
        let (pending_id, invocation, expected_attempt) = {
            let pending = self
                .pending
                .as_ref()
                .ok_or_else(|| anyhow!("invalid control lifecycle state"))?;
            let invocation = pending
                .typed
                .as_ref()
                .ok_or_else(|| anyhow!("typed response for legacy control request"))?;
            (
                pending.id,
                invocation.clone(),
                text(&pending.request, "attemptId")?.to_owned(),
            )
        };
        let signature = self
            .plan
            .signatures
            .get(&invocation.name)
            .cloned()
            .ok_or_else(|| anyhow!("unknown pending typed witness"))?;
        let request_id = canonical_u64(&response.request_id)?;
        ensure!(
            request_id.to_string() == response.request_id
                && response.protocol_version == 2
                && request_id == pending_id
                && response.attempt_id == expected_attempt
                && response.operation == signature.operation
                && response.capability == signature.capability
                && response.schema == signature.result_type,
            "invalid typed control host response"
        );
        match response.outcome.as_str() {
            "error" => {
                ensure!(response.value.is_none(), "invalid typed provider failure");
                let error = response
                    .error
                    .as_ref()
                    .ok_or_else(|| anyhow!("missing typed provider error"))?;
                ensure!(
                    error.code == "provider_failed",
                    "invalid typed provider error"
                );
                self.reject();
                Ok(self.advance()?)
            }
            "value" => {
                ensure!(response.error.is_none(), "invalid typed provider result");
                let raw = response
                    .value
                    .as_ref()
                    .ok_or_else(|| anyhow!("missing typed provider value"))?;
                self.resume_typed_value(invocation, pending_id, raw, Some(&response))
            }
            _ => bail!("invalid typed control host outcome"),
        }
    }
    pub(crate) fn resume_ledger(&mut self, value: Json) -> Result<Json> {
        let call = self
            .pending_ledger_call()?
            .ok_or_else(|| anyhow!("no authenticated native ledger callback is pending"))?;
        let pending = self
            .pending
            .as_ref()
            .ok_or_else(|| anyhow!("invalid control pending state"))?;
        let invocation = pending
            .typed
            .as_ref()
            .ok_or_else(|| anyhow!("invalid native ledger callback state"))?
            .clone();
        ensure!(
            call.ordinal == invocation.ordinal,
            "native ledger callback order mismatch"
        );
        let pending_id = pending.id;
        let mut value = value;
        let result = self.resume_typed_value(invocation, pending_id, &value, None);
        wipe_json(&mut value);
        result
    }
    fn resume_typed_value(
        &mut self,
        invocation: TypedInvocation,
        pending_id: u64,
        raw: &Json,
        host_response: Option<&TypedResponse>,
    ) -> Result<Json> {
        if host_response.is_none() {
            let ledger_call = self
                .pending_ledger_call()?
                .ok_or_else(|| anyhow!("native ledger callback binding mismatch"))?;
            ensure!(
                ledger_call.ordinal == invocation.ordinal,
                "native ledger callback order mismatch"
            );
        }
        let signature = self
            .plan
            .signatures
            .get(&invocation.name)
            .cloned()
            .ok_or_else(|| anyhow!("unknown pending typed witness"))?;
        let result = tracked_from_json(
            &self.plan.registry,
            &signature.result_type,
            raw,
            true,
            &self.aggregate_budget,
        );
        let result = in_field(&invocation.name, result)?;
        if self.plan.mode.as_deref() == Some("native") {
            let bound = self
                .plan
                .bound_calls
                .get(invocation.ordinal)
                .ok_or_else(|| anyhow!("missing native witness call binding"))?;
            let leaf_values = self
                .plan
                .registry
                .flatten_leaves(&signature.result_type, raw)?;
            ensure!(
                list(bound, "inputs")?.len() == leaf_values.len(),
                "native witness response shape mismatch"
            );
        }
        let record_value = match parse_type(&signature.result_type, &self.plan.registry)? {
            Type::Aggregate(_) => WitnessValue::Aggregate(AggregatePayload::from_borrowed(
                raw,
                &self.aggregate_budget,
            )?),
            Type::Unit | Type::Scalar(_) => WitnessValue::PublicScalarOrUnit(raw.clone()),
        };
        let native_guard_additions = if self.guarded_native_binding() {
            Some(self.prepare_native_guard_additions(invocation.ordinal, Some(raw))?)
        } else {
            None
        };
        if let Some(response) = host_response {
            let completed = self
                .host
                .as_mut()
                .ok_or_else(|| anyhow!("invalid control host state"))?
                .finish_typed_input(
                    &invocation.name,
                    pending_id,
                    Some(&response.attempt_id),
                    Some(&response.operation),
                    Some(&response.capability),
                    Some(&response.schema),
                    raw,
                    &self.plan.registry,
                )?;
            let mut completed = completed;
            ensure!(
                completed == *raw,
                "typed host returned a different canonical witness value"
            );
            wipe_json(&mut completed);
        }
        self.witness_records.push(WitnessRecord {
            invocation,
            result_type: signature.result_type,
            value: record_value,
        });
        if let Some((additions, reservation)) = native_guard_additions {
            self.commit_native_guard_additions(additions, reservation);
        }
        self.values.push(result);
        self.pending = None;
        self.phase = Phase::Ready;
        Ok(json!({"abiVersion":2,"status":"ready"}))
    }
}
