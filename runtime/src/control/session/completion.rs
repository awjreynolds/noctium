use super::super::budget::{
    AccountedJson, AggregateReservation, CompletedInputMap, json_map_materialization_charge,
};
use super::super::descriptor::{field, text};
use super::super::types::Type;
use super::Session;
use crate::host::private_json::wipe_json;
use crate::{ScalarType, host};
use anyhow::{Result, anyhow, ensure};
use serde_json::{Value as Json, json};

pub(crate) struct CompletedInvocation {
    pub context_id: u64,
    pub inputs: CompletedInputMap,
    pub runtime: host::Runtime,
}

impl Session {
    pub(crate) fn peek_completed_invocation(
        &self,
        context_id: u64,
        target: &str,
        entrypoint: &str,
        control_plan: &Json,
        binding_bytes: &[u8],
        actual_relation: &Json,
    ) -> Result<CompletedInputMap> {
        self.validate_frozen_target(context_id, target, entrypoint)?;
        self.validate_public_witness_artifacts(control_plan, binding_bytes, actual_relation)?;
        self.completed_native_inputs(actual_relation)
    }
    #[expect(
        clippy::too_many_arguments,
        reason = "Check each supplied invocation field against its independent binding"
    )]
    pub(crate) fn take_completed_invocation(
        &mut self,
        context_id: u64,
        control_plan: &Json,
        binding_bytes: &[u8],
        actual_relation: &Json,
        expected_inputs: &CompletedInputMap,
        target: &str,
        entrypoint: &str,
    ) -> Result<CompletedInvocation> {
        self.validate_frozen_target(context_id, target, entrypoint)?;
        self.validate_public_witness_artifacts(control_plan, binding_bytes, actual_relation)?;
        let inputs = self.completed_native_inputs(actual_relation)?;
        ensure!(
            inputs.values == expected_inputs.values,
            "native witness input map changed after proof preparation"
        );
        let runtime = self.take_completed_host_runtime(actual_relation, target, entrypoint)?;
        Ok(CompletedInvocation {
            context_id,
            inputs,
            runtime,
        })
    }
    fn validate_frozen_target(
        &self,
        context_id: u64,
        target: &str,
        entrypoint: &str,
    ) -> Result<()> {
        ensure!(
            self.native_target_context_id == Some(context_id),
            "native target context mismatch"
        );
        let frozen = self
            .invocation_target
            .as_ref()
            .ok_or_else(|| anyhow!("missing frozen native invocation target"))?;
        ensure!(
            target == frozen.contract_address && entrypoint == frozen.entrypoint,
            "native witness invocation target changed"
        );
        Ok(())
    }
}

impl Session {
    /// Private host handoff data. The caller must treat the returned circuit inputs and writes as secret.
    /// Compatibility API for callers that own the returned snapshot outside the session budget.
    /// Use `private_completion_accounted` when the caller needs the materialization charge to live
    /// with the returned private value.
    pub fn private_completion(&mut self, actual_relation: &Json) -> Result<Json> {
        Ok(self
            .private_completion_accounted(actual_relation)?
            .into_parts()
            .0)
    }
    /// Returns private completion data with both copy charges held until drop.
    pub fn private_completion_accounted(
        &mut self,
        actual_relation: &Json,
    ) -> Result<AccountedJson> {
        let inputs = self.completed_native_inputs(actual_relation)?;
        let input_reservation =
            AggregateReservation::new(&self.aggregate_budget, inputs.reservation.charge)?;
        let write_charge = json_map_materialization_charge(&self.invocation_writes)?;
        let write_reservation = AggregateReservation::new(&self.aggregate_budget, write_charge)?;
        let completion = json!({
            "protocolVersion": 2,
            "kind": "typed-witness-inputs",
            "circuitName": field(self.plan.binding.as_ref().unwrap(), "circuitName")?,
            "target": field(self.plan.binding.as_ref().unwrap(), "target")?,
            "inputs": inputs.values,
            "hostWrites": self.invocation_writes,
        });
        Ok(AccountedJson::new(
            completion,
            vec![input_reservation, write_reservation],
        ))
    }
    pub(crate) fn validate_constructor(&self, result: ScalarType) -> Result<()> {
        ensure!(
            self.plan
                .binding
                .as_ref()
                .is_some_and(|binding| binding["target"]["kind"] == "standalone")
                && self.plan.functions[&self.plan.entry].signature.result == Type::Scalar(result),
            "constructor requires a standalone scalar witness with matching result type"
        );
        Ok(())
    }

    /// The deployment address first exists after the constructor has run. Never
    /// rebind an entrypoint session or a session with incomplete source execution.
    pub(crate) fn finish_constructor(mut self, address: String) -> Result<host::Runtime> {
        let binding = self
            .plan
            .binding
            .as_ref()
            .ok_or_else(|| anyhow!("missing constructor binding"))?;
        ensure!(
            binding["target"]["kind"] == "standalone",
            "invalid constructor target"
        );
        self.completed_native_inputs(&binding["nativeRelation"])?;
        let mut runtime = self
            .host
            .take()
            .ok_or_else(|| anyhow!("missing constructor host"))?;
        runtime.finish_constructor(address)?;
        Ok(runtime)
    }

    pub(crate) fn take_completed_host_runtime(
        &mut self,
        actual_relation: &Json,
        target: &str,
        entrypoint: &str,
    ) -> Result<host::Runtime> {
        ensure!(
            self.plan.native_relation.as_ref() == Some(actual_relation),
            "native witness relation mismatch"
        );
        let binding = self
            .plan
            .binding
            .as_ref()
            .ok_or_else(|| anyhow!("missing native witness binding"))?;
        let frozen = self
            .invocation_target
            .as_ref()
            .ok_or_else(|| anyhow!("missing frozen native invocation target"))?;
        ensure!(
            target == frozen.contract_address && entrypoint == frozen.entrypoint,
            "native witness invocation target changed"
        );
        ensure!(
            text(field(binding, "target")?, "kind")? == "entrypoint"
                && text(field(binding, "target")?, "entrypoint")? == entrypoint,
            "native witness entrypoint mismatch"
        );
        let runtime = self
            .host
            .as_mut()
            .ok_or_else(|| anyhow!("native witness runtime already consumed"))?;
        ensure!(
            runtime.has_target(target, entrypoint),
            "native witness runtime target changed"
        );
        runtime.execution_finished(true)?;
        let runtime = self
            .host
            .take()
            .ok_or_else(|| anyhow!("native witness runtime already consumed"))?;
        self.runtime_consumed = true;
        for value in self.source_inputs.0.values_mut() {
            wipe_json(value);
        }
        self.witness_records.clear();
        self.clear_native_guard_values();
        Ok(runtime)
    }
}
