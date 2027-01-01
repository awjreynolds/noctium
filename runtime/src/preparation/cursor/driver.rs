use super::{Execution, PreparationCursor, PreparationStep, RefusedCall};
use crate::environment::{parse_input_environment, plan_input_value, refresh_circuit_outputs};
use crate::expression::Environment;
use crate::expression::evaluate::evaluate;
use crate::ledger_schema::key_codec::validate_declared_opaque_bytes_state;
use crate::plan::{Instruction, Plan};
use crate::preparation::LedgerStep;
use crate::preparation::probe::{probe_expression, probe_instruction, validate_guarded_shape};
use crate::primitives::Db;
use crate::return_views::validate_return_environment;
use crate::transaction_shape;
use anyhow::{Context, Result, anyhow, bail, ensure};
use coin_structure::contract::ContractAddress;
use ledger::structure::LedgerParameters;
use onchain_runtime::context::QueryContext;
use onchain_runtime::state::ChargedState;
use serde_json::Value as Json;
use std::collections::BTreeMap;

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
        let env = parse_input_environment(plan, inputs, true)?;
        Self::from_environment(plan, inputs, env, context, params, has_block_time)
    }

    /// Starts the preparation of a call that the source refused.
    pub(crate) fn of_refused_call(
        plan: &Plan,
        inputs: &BTreeMap<String, Json>,
        context: QueryContext<Db>,
        params: &LedgerParameters,
        has_block_time: bool,
    ) -> Result<Self> {
        let env = parse_input_environment(plan, inputs, true)?.of_refused_call();
        let mut cursor =
            Self::from_environment(plan, inputs, env, context, params, has_block_time)?;
        cursor.replay = true;
        Ok(cursor)
    }

    fn from_environment(
        plan: &Plan,
        inputs: &BTreeMap<String, Json>,
        env: Environment,
        context: QueryContext<Db>,
        params: &LedgerParameters,
        has_block_time: bool,
    ) -> Result<Self> {
        validate_declared_opaque_bytes_state(plan, &context.state)?;
        let supplied_inputs = inputs.keys().cloned().collect();
        let prefix_context = context.clone();
        let mut cursor = Self {
            replay: false,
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

pub(crate) fn finish_preparation(mut cursor: PreparationCursor) -> Result<Execution> {
    while run_step(&mut cursor)? {}
    cursor.finish()
}

pub(crate) fn finish_refused(mut cursor: PreparationCursor) -> Result<RefusedCall> {
    while run_step(&mut cursor)? {}
    cursor.finish_refused()
}

/// Returns whether the VM refuses one step, or an error if the plan fails before that step.
pub(crate) fn refused_by_ledger(mut cursor: PreparationCursor, step: &LedgerStep) -> Result<bool> {
    while cursor.next_operation < step.index {
        ensure!(run_step(&mut cursor)?, "the plan has no such step");
    }
    cursor.assertions_hold_before(step.later_assertions)?;
    cursor.env.at_ledger_refusal();
    let start = cursor.program.len();
    run_step(&mut cursor)?;
    Ok(cursor.ledger_refuses_from(start))
}

/// Runs one step and returns false when the preparation is complete.
fn run_step(cursor: &mut PreparationCursor) -> Result<bool> {
    let index = cursor.next_operation;
    let step = cursor.step();
    let step = if cursor.replay && index < cursor.plan.operations.len() {
        step.context(crate::preparation_refusal::PreparationOperation::Step(
            index,
        ))?
    } else {
        step?
    };
    match step {
        PreparationStep::PendingInputs(missing) => bail!(
            "complete preparation is missing circuit inputs: {}",
            missing
                .iter()
                .map(|input| input.name.as_str())
                .collect::<Vec<_>>()
                .join(", ")
        ),
        PreparationStep::Operation { .. } => Ok(true),
        PreparationStep::Complete => Ok(false),
    }
}
