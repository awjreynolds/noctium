use super::super::budget::{
    AggregateReservation, CompletedInputMap, MAX_COMPLETED_INPUT_BYTES,
    json_map_materialization_charge,
};
use super::super::descriptor::{list, text};
use super::super::native::evaluate_native_guard;
use super::super::types::{Type, parse_type};
use super::{Phase, Session};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};

fn native_leaf(input_types: &BTreeMap<String, String>, name: &str, value: Json) -> Result<Json> {
    let input_type = input_types
        .get(name)
        .ok_or_else(|| anyhow!("unknown native circuit input"))?;
    if input_type == "Native" {
        match value {
            Json::Bool(value) => Ok(Json::String(if value { "1" } else { "0" }.into())),
            Json::String(_) => Ok(value),
            _ => bail!("native circuit input is not a canonical field value"),
        }
    } else {
        Ok(value)
    }
}

impl Session {
    fn native_source_values(&self, binding: &Json) -> Result<BTreeMap<String, Json>> {
        let mut circuit_values = BTreeMap::new();
        for input_binding in list(binding, "inputBindings")? {
            let source_name = text(input_binding, "name")?;
            let source_type = text(input_binding, "type")?;
            let source_value = self
                .source_inputs
                .0
                .get(source_name)
                .ok_or_else(|| anyhow!("missing native source input"))?;
            let leaves = self
                .plan
                .registry
                .flatten_leaves(source_type, source_value)?;
            let output_names = list(input_binding, "inputs")?;
            ensure!(
                leaves.len() == output_names.len(),
                "native source input binding mismatch"
            );
            for (name, value) in output_names.iter().zip(leaves) {
                let name = name
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid native source input name"))?;
                ensure!(
                    circuit_values
                        .insert(
                            name.to_owned(),
                            native_leaf(&self.plan.native_input_types, name, value)?,
                        )
                        .is_none(),
                    "duplicate native circuit input value"
                );
            }
        }
        Ok(circuit_values)
    }
    fn ensure_native_guard_values(&mut self) -> Result<()> {
        if self.native_guard_values.is_some() {
            return Ok(());
        }
        let binding = self
            .plan
            .binding
            .as_ref()
            .ok_or_else(|| anyhow!("missing native witness binding"))?;
        let circuit_values = self.native_source_values(binding)?;
        let reservation = AggregateReservation::new(
            &self.aggregate_budget,
            json_map_materialization_charge(&circuit_values)?,
        )?;
        self.native_guard_reservations.push(reservation);
        self.native_guard_values = Some(circuit_values);
        Ok(())
    }
    pub(crate) fn partial_native_inputs(&mut self) -> Result<CompletedInputMap> {
        ensure!(
            self.native_target_context_id.is_some()
                && self.has_ledger_calls()
                && self.guarded_native_binding()
                && !matches!(self.phase, Phase::Failed(_) | Phase::Cancelled),
            "partial native inputs require an authenticated ledger witness invocation"
        );
        self.ensure_native_guard_values()?;
        let values = self
            .native_guard_values
            .as_ref()
            .ok_or_else(|| anyhow!("missing partial native input prefix"))?;
        let reservation = AggregateReservation::new(
            &self.aggregate_budget,
            json_map_materialization_charge(values)?,
        )?;
        Ok(CompletedInputMap {
            values: values.clone(),
            reservation,
        })
    }
    fn native_call_values(
        &self,
        ordinal: usize,
        value: Option<&Json>,
    ) -> Result<BTreeMap<String, Json>> {
        let call = self
            .plan
            .bound_calls
            .get(ordinal)
            .ok_or_else(|| anyhow!("missing native witness call binding"))?;
        let result_type = text(call, "resultType")?;
        let ty = parse_type(result_type, &self.plan.registry)?;
        let leaf_types = match &ty {
            Type::Unit => Vec::new(),
            Type::Scalar(_) => vec![result_type.to_owned()],
            Type::Aggregate(token) => self.plan.registry.leaf_types(token)?,
        };
        let leaves = match value {
            Some(value) => self.plan.registry.flatten_leaves(result_type, value)?,
            None => leaf_types
                .iter()
                .map(|ty| crate::value::inactive_read_value(ty).map(|value| value.public_json()))
                .collect::<Result<Vec<_>>>()?,
        };
        let output_names = list(call, "inputs")?;
        ensure!(
            leaves.len() == output_names.len() && leaves.len() == leaf_types.len(),
            "native witness result binding mismatch"
        );
        output_names
            .iter()
            .zip(leaves)
            .map(|(name, value)| {
                let name = name
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid native witness input name"))?;
                Ok((
                    name.to_owned(),
                    native_leaf(&self.plan.native_input_types, name, value)?,
                ))
            })
            .collect()
    }
    pub(super) fn prepare_native_guard_additions(
        &self,
        ordinal: usize,
        value: Option<&Json>,
    ) -> Result<(BTreeMap<String, Json>, Option<AggregateReservation>)> {
        let additions = self.native_call_values(ordinal, value)?;
        let current = self
            .native_guard_values
            .as_ref()
            .ok_or_else(|| anyhow!("missing native guard input prefix"))?;
        ensure!(
            additions.keys().all(|name| !current.contains_key(name)),
            "duplicate native circuit input value"
        );
        let reservation = if additions.is_empty() {
            None
        } else {
            Some(AggregateReservation::new(
                &self.aggregate_budget,
                json_map_materialization_charge(&additions)?,
            )?)
        };
        Ok((additions, reservation))
    }
    pub(super) fn commit_native_guard_additions(
        &mut self,
        additions: BTreeMap<String, Json>,
        reservation: Option<AggregateReservation>,
    ) {
        if !additions.is_empty() {
            self.native_guard_values
                .as_mut()
                .expect("native guard prefix initialized")
                .extend(additions);
            self.native_guard_reservations
                .push(reservation.expect("native guard additions are charged"));
        }
    }
    pub(super) fn next_native_active_call(&mut self) -> Result<Option<usize>> {
        if !self.guarded_native_binding() {
            return Ok((self.bound_call_cursor < self.plan.bound_calls.len())
                .then_some(self.bound_call_cursor));
        }
        self.ensure_native_guard_values()?;
        while self.bound_call_cursor < self.plan.bound_calls.len() {
            let ordinal = self.bound_call_cursor;
            let call = &self.plan.bound_calls[ordinal];
            let active = evaluate_native_guard(
                call,
                &self.plan.native_input_types,
                self.native_guard_values.as_ref().unwrap(),
            )?;
            if active {
                return Ok(Some(ordinal));
            }
            let (additions, reservation) = self.prepare_native_guard_additions(ordinal, None)?;
            self.commit_native_guard_additions(additions, reservation);
            self.bound_call_cursor += 1;
        }
        Ok(None)
    }
    pub(super) fn consume_trailing_inactive_native_calls(&mut self) -> Result<()> {
        if self.next_native_active_call()?.is_some() {
            bail!("required native witness call was not executed");
        }
        Ok(())
    }
}

impl Session {
    fn reserve_input_maps(
        &self,
        binding: &Json,
    ) -> Result<(AggregateReservation, AggregateReservation)> {
        let input_descriptors = list(binding, "circuitInputs")?;
        let mut output_bytes = 0usize;
        for input in input_descriptors {
            let name = text(input, "name")?;
            let ty = text(input, "type")?;
            let input_charge = name
                .len()
                .checked_mul(2)
                .and_then(|bytes| bytes.checked_add(ty.len()))
                .and_then(|bytes| bytes.checked_add(256))
                .ok_or_else(|| anyhow!("native witness input map size overflow"))?;
            output_bytes = output_bytes
                .checked_add(input_charge)
                .ok_or_else(|| anyhow!("native witness input map size overflow"))?;
            ensure!(
                output_bytes <= MAX_COMPLETED_INPUT_BYTES,
                "native witness input map size limit exceeded"
            );
        }
        let transient_charge = output_bytes
            .checked_mul(2)
            .ok_or_else(|| anyhow!("native witness input map size overflow"))?;
        let transient_reservation =
            AggregateReservation::new(&self.aggregate_budget, transient_charge)?;
        let retained_reservation = AggregateReservation::new(&self.aggregate_budget, output_bytes)?;
        Ok((transient_reservation, retained_reservation))
    }
    fn validate_completed_relation(&self, actual_relation: &Json) -> Result<()> {
        ensure!(
            matches!(self.phase, Phase::Complete(_))
                && self.plan.schema_version == 2
                && self.plan.mode.as_deref() == Some("native")
                && !self.runtime_consumed,
            "native witness inputs require a completed bound execution"
        );
        ensure!(
            self.plan.native_relation.as_ref() == Some(actual_relation),
            "native witness relation mismatch"
        );
        ensure!(
            self.bound_call_cursor == self.plan.bound_calls.len()
                && (self.guarded_native_binding()
                    || self.witness_records.len() == self.plan.bound_calls.len()),
            "native witness call sequence is incomplete"
        );
        Ok(())
    }
    pub(crate) fn completed_native_inputs(
        &self,
        actual_relation: &Json,
    ) -> Result<CompletedInputMap> {
        self.validate_completed_relation(actual_relation)?;
        let binding = self
            .plan
            .binding
            .as_ref()
            .ok_or_else(|| anyhow!("missing native witness binding"))?;
        let (transient_reservation, retained_reservation) = self.reserve_input_maps(binding)?;
        let circuit_input_types = &self.plan.native_input_types;
        let mut circuit_values = self.native_source_values(binding)?;
        let guarded_binding = self.guarded_native_binding();
        let mut previous_record_ordinal = None;
        for record in &self.witness_records {
            ensure!(
                record.invocation.ordinal < self.plan.bound_calls.len()
                    && previous_record_ordinal
                        .is_none_or(|previous| previous < record.invocation.ordinal),
                "native witness records are duplicated or reordered"
            );
            previous_record_ordinal = Some(record.invocation.ordinal);
        }
        let mut record_index = 0;
        for (index, call) in self.plan.bound_calls.iter().enumerate() {
            let record = self.witness_records.get(record_index);
            let active = if guarded_binding {
                evaluate_native_guard(call, circuit_input_types, &circuit_values)?
            } else {
                true
            };
            if !active {
                ensure!(
                    !record.is_some_and(|record| record.invocation.ordinal == index),
                    "native witness record exists for an inactive call"
                );
                for (name, value) in self.native_call_values(index, None)? {
                    ensure!(
                        circuit_values.insert(name, value).is_none(),
                        "duplicate native circuit input value"
                    );
                }
                continue;
            }
            let record = record.ok_or_else(|| anyhow!("required native witness record missing"))?;
            ensure!(
                record.invocation.ordinal == index
                    && text(call, "ordinal")? == index.to_string()
                    && text(call, "site")? == record.invocation.site
                    && text(call, "name")? == record.invocation.name
                    && list(call, "path")?
                        == &record
                            .invocation
                            .path
                            .iter()
                            .cloned()
                            .map(Json::String)
                            .collect::<Vec<_>>()
                    && text(call, "resultType")? == record.result_type,
                "native witness call binding mismatch"
            );
            for (name, value) in self.native_call_values(index, Some(record.value.as_json()))? {
                ensure!(
                    circuit_values.insert(name, value).is_none(),
                    "duplicate native circuit input value"
                );
            }
            record_index += 1;
        }
        ensure!(
            record_index == self.witness_records.len(),
            "native witness record ordinal is unknown"
        );
        let circuit_names = list(binding, "circuitInputs")?
            .iter()
            .map(|input| text(input, "name").map(str::to_owned))
            .collect::<Result<BTreeSet<_>>>()?;
        ensure!(
            circuit_values.len() == circuit_names.len()
                && circuit_values
                    .keys()
                    .all(|name| circuit_names.contains(name)),
            "native circuit input map is incomplete"
        );
        drop(transient_reservation);
        Ok(CompletedInputMap {
            values: circuit_values,
            reservation: retained_reservation,
        })
    }
}
