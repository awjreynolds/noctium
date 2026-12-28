mod advance;
mod finish;
pub(crate) mod ops;
mod probe;
pub(crate) mod reads;

use crate::call_inputs::validate_call_input_header_json;
use crate::environment::{parse_input_environment, plan_input_value, refresh_circuit_outputs};
use crate::expression::Environment;
use crate::expression::evaluate::evaluate;
use crate::ledger_schema::key_codec::validate_declared_opaque_bytes_state;
use crate::plan::{Input, Instruction, Plan};
use crate::preparation::probe::{probe_expression, probe_instruction, validate_guarded_shape};
use crate::preparation::reads::PreparationRead;
use crate::primitives::{Db, Program};
use crate::return_views::validate_return_environment;
use crate::value::Value;
use crate::value::encoding::aligned_call_returns;
use crate::{CallCoins, CheckedCircuit, ShieldedAction, transaction_shape};
use anyhow::{Context, Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use ledger::structure::LedgerParameters;
use onchain_runtime::context::QueryContext;
use onchain_runtime::ops::VersionedLogItem;
use onchain_runtime::state::ChargedState;
use onchain_runtime::transcript::Transcript;
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};
use transient_crypto::proofs::ProofPreimage;

pub struct Execution {
    failed_assertion: Option<String>,
    shielded_actions: Vec<ShieldedAction>,
    pub program: Program,
    /// Exact source schedule returned by the checked native Impact groups.
    pub activity_schedule: Vec<Option<usize>>,
    pub after: QueryContext<Db>,
    /// Public logs produced during local simulation, in execution order.
    pub logs: Vec<VersionedLogItem<Db>>,
    pub guaranteed: Option<Transcript<Db>>,
    pub fallible: Option<Transcript<Db>>,
    pub preimage: ProofPreimage,
    call_input: AlignedValue,
    call_input_header: Vec<(String, Json)>,
    return_values: Vec<(String, Value)>,
    logical_return_views: Vec<(String, Json)>,
    grouped_return_fields: BTreeSet<String>,
}
impl Execution {
    #[cfg(test)]
    pub(crate) fn failed_assertion(self) -> Option<String> {
        self.failed_assertion
    }

    /// Coins that the call spends and creates, in execution order.
    /// Check the execution before using them. Claims alone do not imply settlement.
    pub fn shielded_actions(&self) -> &[ShieldedAction] {
        &self.shielded_actions
    }

    /// The coins of the call and the part of the call that claims each, for `shielded_offers`.
    pub fn coins(&self) -> CallCoins<'_> {
        CallCoins {
            address: self.after.address,
            actions: &self.shielded_actions,
            guaranteed: self.guaranteed.as_ref().map(|part| &part.effects),
            fallible: self.fallible.as_ref().map(|part| &part.effects),
        }
    }

    /// Typed source-declared results. Call `check` before treating them as checked.
    pub fn returns(&self) -> &[(String, Value)] {
        &self.return_values
    }
    pub fn returns_json(&self) -> BTreeMap<String, Json> {
        let mut values: BTreeMap<_, _> = self
            .return_values
            .iter()
            .filter(|(name, _)| !self.grouped_return_fields.contains(name))
            .map(|(name, value)| (name.clone(), value.public_json()))
            .collect();
        values.extend(self.logical_return_views.iter().cloned());
        values
    }
    pub(crate) fn call_output(&self) -> Result<AlignedValue> {
        aligned_call_returns(&self.return_values)
    }
    pub(crate) fn call_input(&self) -> Result<AlignedValue> {
        Ok(self.call_input.clone())
    }
}
#[derive(Clone, Debug)]
pub enum PreparationStep {
    PendingInputs(Vec<Input>),
    Operation {
        index: usize,
        read: Option<PreparationRead>,
    },
    Complete,
}

/// Incremental owner of the same native preparation state used by `prepare`.
///
/// A cursor freezes its plan, parameters, address, and starting state. Missing private inputs
/// pause the next operation before its native state preparation starts.
pub struct PreparationCursor {
    shielded_actions: Vec<ShieldedAction>,
    plan: Plan,
    pub(crate) env: Environment,
    supplied_inputs: BTreeSet<String>,
    deferred_outputs: BTreeMap<String, Vec<Input>>,
    context: QueryContext<Db>,
    has_block_time: bool,
    params: LedgerParameters,
    user_offer: Option<transaction_shape::UserOffer>,
    prefix_context: QueryContext<Db>,
    materialized_prefix: usize,
    mutation_boundary: usize,
    program: Program,
    read_index: usize,
    previous_index: Option<(u32, Vec<AlignedValue>)>,
    member_result_pending: bool,
    has_written: bool,
    activity_schedule: Vec<Option<usize>>,
    pub(crate) next_operation: usize,
    poisoned: bool,
    completed: bool,
}
impl PreparationCursor {
    pub fn new(
        plan: &Plan,
        inputs: &BTreeMap<String, Json>,
        state: &ChargedState<Db>,
        params: &LedgerParameters,
        address: ContractAddress,
    ) -> Result<Self> {
        Self::from_context(
            plan,
            inputs,
            QueryContext::new(state.clone(), address),
            params,
            false,
        )
    }

    pub(crate) fn from_context(
        plan: &Plan,
        inputs: &BTreeMap<String, Json>,
        context: QueryContext<Db>,
        params: &LedgerParameters,
        has_block_time: bool,
    ) -> Result<Self> {
        validate_declared_opaque_bytes_state(plan, &context.state)?;
        let env = parse_input_environment(plan, inputs, true)?;
        let supplied_inputs = inputs.keys().cloned().collect();
        let prefix_context = context.clone();
        let mut cursor = Self {
            shielded_actions: Vec::new(),
            plan: plan.clone(),
            deferred_outputs: BTreeMap::new(),
            env,
            supplied_inputs,
            context,
            has_block_time,
            params: params.clone(),
            user_offer: None,
            prefix_context,
            materialized_prefix: 0,
            mutation_boundary: 0,
            program: Vec::new(),
            read_index: 0,
            previous_index: None,
            member_result_pending: false,
            has_written: false,
            activity_schedule: Vec::with_capacity(plan.operations.len()),
            next_operation: 0,
            poisoned: false,
            completed: false,
        };
        cursor.deferred_outputs = refresh_circuit_outputs(&cursor.plan, &mut cursor.env)?;
        Ok(cursor)
    }

    pub(crate) fn paid_by(mut self, user_offer: Option<transaction_shape::UserOffer>) -> Self {
        self.user_offer = user_offer;
        self
    }

    pub fn supply_inputs(&mut self, inputs: &BTreeMap<String, Json>) -> Result<()> {
        ensure!(!self.poisoned, "preparation cursor is poisoned");
        ensure!(!self.completed, "preparation cursor is complete");
        let mut additions = Vec::with_capacity(inputs.len());
        for (name, json) in inputs {
            let input = self
                .plan
                .circuit
                .inputs
                .iter()
                .find(|input| input.name == *name)
                .ok_or_else(|| anyhow!("input schema mismatch (missing or unknown input)"))?;
            ensure!(
                !self.supplied_inputs.contains(name) && !self.env.contains_key(name),
                "input '{}' was already supplied",
                name
            );
            ensure!(
                input.visibility == "private",
                "public inputs are required initially"
            );
            additions.push((
                name.clone(),
                plan_input_value(&self.plan, &input.ty, json)
                    .with_context(|| format!("invalid input '{}'", input.name))?,
            ));
        }

        let mut next_env = self.env.clone();
        let mut next_supplied = self.supplied_inputs.clone();
        for (name, value) in additions {
            next_env.insert(name.clone(), value);
            next_supplied.insert(name);
        }
        let next_deferred = refresh_circuit_outputs(&self.plan, &mut next_env)?;
        self.env = next_env;
        self.supplied_inputs = next_supplied;
        self.deferred_outputs = next_deferred;
        Ok(())
    }

    pub fn step(&mut self) -> Result<PreparationStep> {
        ensure!(!self.poisoned, "preparation cursor is poisoned");
        if self.completed {
            return Ok(PreparationStep::Complete);
        }
        self.step_inner().inspect_err(|_| self.poisoned = true)
    }

    fn step_inner(&mut self) -> Result<PreparationStep> {
        if self.next_operation == self.plan.operations.len() {
            let missing = self
                .plan
                .circuit
                .inputs
                .iter()
                .filter(|input| !self.supplied_inputs.contains(&input.name))
                .cloned()
                .collect::<Vec<_>>();
            if !missing.is_empty() {
                return Ok(PreparationStep::PendingInputs(missing));
            }
            ensure!(
                self.deferred_outputs.is_empty(),
                "circuit outputs are incomplete"
            );
            validate_return_environment(&self.plan, &self.env)?;
            ensure!(
                self.read_index == self.plan.reads.len(),
                "read schema mismatch"
            );
            ensure!(
                self.activity_schedule
                    .iter()
                    .filter(|entry| entry.is_none())
                    .count()
                    == self.program.len(),
                "native activity schedule does not match emitted operations"
            );
            self.completed = true;
            return Ok(PreparationStep::Complete);
        }

        // Complete-input callers need no speculative operand evaluation.
        if self.supplied_inputs.len() == self.plan.circuit.inputs.len() {
            return self.execute_next();
        }

        let instruction = &self.plan.operations[self.next_operation];
        let operation = if let Instruction::Guarded { guard, operation } = instruction {
            validate_guarded_shape(operation)?;
            if let Some(input) =
                probe_expression(guard, &self.plan, &self.env, &self.deferred_outputs)?
            {
                return Ok(PreparationStep::PendingInputs(vec![input]));
            }
            if !evaluate(guard, &self.env)?.boolean()? {
                None
            } else {
                Some(operation.as_ref())
            }
        } else {
            Some(instruction)
        };
        if let Some(operation) = operation
            && let Some(input) = probe_instruction(
                operation,
                &self.plan,
                &self.env,
                &self.deferred_outputs,
                self.previous_index.as_ref(),
            )?
        {
            return Ok(PreparationStep::PendingInputs(vec![input]));
        }
        self.execute_next()
    }
}
pub fn prepare(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    state: &ChargedState<Db>,
    params: &LedgerParameters,
    address: ContractAddress,
) -> Result<Execution> {
    finish_preparation(PreparationCursor::from_context(
        plan,
        inputs,
        QueryContext::new(state.clone(), address),
        params,
        false,
    )?)
}

/// Prepare a call using its prospective ledger query context. Composition assembly
/// checks the supplied contract parent against the call forest before returning an intent.
pub fn prepare_with_context(
    plan: &Plan,
    inputs: &BTreeMap<String, Json>,
    context: QueryContext<Db>,
    params: &LedgerParameters,
) -> Result<Execution> {
    finish_preparation(PreparationCursor::from_context(
        plan, inputs, context, params, true,
    )?)
}

pub(crate) fn finish_preparation(mut cursor: PreparationCursor) -> Result<Execution> {
    loop {
        match cursor.step()? {
            PreparationStep::PendingInputs(missing) => bail!(
                "complete preparation is missing circuit inputs: {}",
                missing
                    .iter()
                    .map(|input| input.name.as_str())
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            PreparationStep::Operation { .. } => {}
            PreparationStep::Complete => break,
        }
    }
    cursor.finish()
}
/// Check one execution against one circuit and return its activity schedule.
///
/// This does not show that the circuit belongs to the execution's plan. A host obtains
/// both from [`CompilerRecord::load`] or a verified bundle, which compare them first.
pub fn check(execution: &Execution, circuit: &CheckedCircuit) -> Result<Vec<Option<usize>>> {
    let (commitment, randomness) = execution
        .preimage
        .communications_commitment
        .ok_or_else(|| anyhow!("missing call output commitment"))?;
    let circuit_json = serde_json::to_value(circuit)?;
    validate_call_input_header_json(&execution.call_input_header, &circuit_json)?;
    ensure!(
        onchain_runtime::communication_commitment(
            execution.call_input()?,
            execution.call_output()?,
            randomness
        ) == commitment,
        "call arguments or returns differ from the committed communication"
    );
    let active = execution.preimage.check(circuit.as_ir()).map_err(|error| {
        let reason = "native circuit assertion or preimage check failed";
        if error
            .chain()
            .any(|cause| cause.to_string() == "Failed direct assertion")
            && let Some(diagnostic) = &execution.failed_assertion
        {
            return anyhow!(diagnostic.clone()).context(reason);
        }
        anyhow!(reason)
    })?;
    ensure!(
        active == execution.activity_schedule,
        "activity metadata does not match source operation guards"
    );
    ensure!(
        active.iter().filter(|skip| skip.is_none()).count() == execution.program.len(),
        "active activity groups do not match native operations"
    );
    Ok(active)
}
