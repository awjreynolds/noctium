use super::{Db, Execution, NativeOp, PreparationCursor, RefusedCall};
use crate::call_inputs::call_input_header;
use crate::environment::aligned_call_inputs;

use crate::expression::evaluate::{InlineAssertionFailed, evaluate};
use crate::expression::{Environment, Expr};
use crate::ledger_schema::key_codec::validate_declared_opaque_bytes_state;
use crate::plan::Plan;
use crate::preparation_refusal::FailedAssertion;
use crate::return_views::{reconstruct_return_views, validate_return_views_specs};
use crate::value::Value;
use crate::value::encoding::{
    aligned, aligned_bytes, aligned_call_returns, aligned_opaque_bytes, aligned_opaque_string,
};
use crate::{ScalarType, constructor, jubjub, scalars, transaction_shape};
use anyhow::{Context, Result, anyhow, ensure};
use base_crypto::fab::AlignedValue;
use ledger::construct::PreTranscript;
use onchain_runtime::error::TranscriptRejected;
use onchain_runtime::ops::Op;
use onchain_runtime::vm_error::OnchainProgramError;
use std::borrow::Cow;
use std::collections::BTreeSet;
use std::ops::Range;
use transient_crypto::curve::Fr;
use transient_crypto::fab::{AlignedValueExt, ValueReprAlignedValue};
use transient_crypto::proofs::{KeyLocation, ProofPreimage};
use transient_crypto::repr::FieldRepr;

impl PreparationCursor {
    /// Returns an error unless every assertion holds except the given number at the end.
    pub(super) fn assertions_hold_before(&self, later: usize) -> Result<()> {
        const FALSE: &str = "an assertion does not hold";
        let circuit = &self.plan.circuit;
        let mut checks = Vec::new();
        for (expr, diagnostic) in &circuit.diagnostics {
            checks.push((
                expr.clone(),
                format!("{FALSE} at {}", diagnostic.describe()),
            ));
        }
        if checks.is_empty() {
            for condition in &circuit.unnamed_conditions {
                checks.push((serde_json::from_value(condition.clone())?, FALSE.to_owned()));
            }
        }
        let total = checks.len();
        let earlier = total.checked_sub(later).ok_or_else(|| {
            FailedAssertion(format!(
                "the plan has {total} assertions, the record names {later} after the step"
            ))
        })?;
        for (expr, text) in checks.into_iter().take(earlier) {
            let holds = evaluate(&expr, &self.env).and_then(|value| value.boolean());
            ensure!(
                holds.with_context(|| FailedAssertion(text.clone()))?,
                FailedAssertion(text)
            );
        }
        Ok(())
    }

    /// Returns whether the VM refuses the program in its last step, for the operands of that step.
    pub(super) fn ledger_refuses_from(&self, start: usize) -> bool {
        let cost = &self.params.cost_model.runtime_cost_model;
        self.ledger_refusal(start..self.program.len())
            .is_some_and(|expected| {
                matches!(self.context.query(&self.program, None, cost),
                    Err(TranscriptRejected::Execution(error)) if error == expected)
            })
    }

    /// Returns the first VM error only when the recorded instruction and operands explain the refusal.
    fn ledger_refusal(&self, mut target: Range<usize>) -> Option<OnchainProgramError<Db>> {
        use onchain_runtime::state::StateValue;
        use onchain_runtime::vm::run_program;
        use onchain_runtime::vm_error::OnchainProgramError::{ArithmeticOverflow, TypeError};

        let cost = &self.params.cost_model.runtime_cost_model;
        let stack = self.context.to_vm_stack();
        let index = target
            .find(|&i| matches!(self.program[i], Op::Addi { .. } | Op::Size | Op::Rem { .. }))?;
        let before = run_program(&stack, &self.program[..index], None, cost)
            .ok()?
            .stack;
        let error = run_program(&stack, &self.program[..=index], None, cost).err()?;
        let mut top = before.iter().rev().map(|item| &item.value);
        match (&self.program[index], &error) {
            (Op::Addi { .. }, ArithmeticOverflow) => Some(error),
            (Op::Size, TypeError(_)) if matches!(top.next(), Some(StateValue::Null)) => Some(error),
            (Op::Rem { .. }, TypeError(_)) if matches!(top.nth(1), Some(StateValue::Null)) => {
                Some(error)
            }
            _ => None,
        }
    }

    /// Prepares the refused call for the circuit.
    pub(super) fn finish_refused(self) -> Result<RefusedCall> {
        ensure!(!self.poisoned, "preparation cursor is poisoned");
        ensure!(self.completed, "preparation cursor is not complete");
        let (plan, env) = (&self.plan, &self.env);
        let (return_values, ..) = call_returns(plan, env)?;
        let call_input = aligned_call_inputs(plan, env)?;
        let commitment = communication(&call_input, &return_values)?;
        Ok(RefusedCall {
            preimage: preimage(plan, env, &call_input, commitment, self.program.iter())?,
            failed_assertions: failed_assertions(plan, env),
            fails_unnamed: fails_unnamed(plan, env),
            replaced_like_an_assertion: env.replaced_like_an_assertion(),
        })
    }

    /// Reject a poisoned or incomplete cursor and return an execution only after the ledger query succeeds.
    pub fn finish(self) -> Result<Execution> {
        ensure!(!self.poisoned, "preparation cursor is poisoned");
        ensure!(self.completed, "preparation cursor is not complete");
        let PreparationCursor {
            plan,
            env,
            context,
            params,
            user_offer,
            program,
            shielded_actions,
            activity_schedule,
            read_index,
            ..
        } = self;
        let cost = &params.cost_model.runtime_cost_model;
        ensure!(
            activity_schedule
                .iter()
                .filter(|entry| entry.is_none())
                .count()
                == program.len(),
            "native activity schedule does not match emitted operations"
        );
        ensure!(read_index == plan.reads.len(), "read schema mismatch");
        let queried = context.query(&program, None, cost).map_err(|_| {
            anyhow!("native state transcript rejected (spent nullifier or state mismatch)")
        })?;
        validate_declared_opaque_bytes_state(&plan, &queried.context.state)?;
        constructor::check_sealed_state(&plan, &context.state, &queried.context.state)?;
        let (return_values, grouped_return_fields, logical_return_views) =
            call_returns(&plan, &env)?;
        let call_input = aligned_call_inputs(&plan, &env)?;
        let comm = communication(&call_input, &return_values)?;
        let partition = transaction_shape::split_calls(
            &[PreTranscript {
                context: context.clone(),
                program: program.clone(),
                comm_comm: Some(comm),
            }],
            user_offer.as_ref(),
            &params,
        )
        .context("native transcript partitioning failed")?;
        let (guaranteed, fallible) = partition
            .into_iter()
            .next()
            .ok_or_else(|| anyhow!("missing transcript partition"))?;
        let mut after = context;
        if let Some(t) = &guaranteed {
            after = after
                .run_transcript(t, cost)
                .map_err(|error| anyhow!("{error}").context("guaranteed transcript failed"))?
                .context;
        }
        if let Some(t) = &fallible {
            after = after
                .run_transcript(t, cost)
                .map_err(|error| anyhow!("{error}").context("fallible transcript failed"))?
                .context;
        }
        let operations = guaranteed
            .iter()
            .chain(fallible.iter())
            .flat_map(|part| part.program.iter_deref());
        let preimage = preimage(&plan, &env, &call_input, comm, operations)?;
        let failed_assertion = failed_assertion(&plan, &env);
        Ok(Execution {
            failed_assertion,
            shielded_actions,
            program,
            activity_schedule,
            after,
            logs: queried.events,
            guaranteed,
            fallible,
            preimage,
            call_input,
            call_input_header: call_input_header(&plan.circuit.inputs, &plan.call_inputs)?,
            return_values,
            logical_return_views,
            grouped_return_fields,
        })
    }
}

fn communication(input: &AlignedValue, returns: &[(String, Value)]) -> Result<Fr> {
    let output = aligned_call_returns(returns)?;
    Ok(onchain_runtime::communication_commitment(
        input.clone(),
        output,
        Fr::from(0u64),
    ))
}

fn preimage<'a>(
    plan: &Plan,
    env: &Environment,
    call_input: &AlignedValue,
    commitment: Fr,
    operations: impl Iterator<Item = &'a NativeOp>,
) -> Result<ProofPreimage> {
    let (public_transcript_inputs, public_transcript_outputs) = public_fields(operations);
    Ok(ProofPreimage {
        inputs: ValueReprAlignedValue(call_input.clone()).field_vec(),
        private_transcript: private_inputs(plan, env)?,
        public_transcript_inputs,
        public_transcript_outputs,
        binding_input: Fr::from(0u64),
        communications_commitment: Some((commitment, Fr::from(0u64))),
        key_location: KeyLocation(Cow::Owned(plan.entrypoint.clone())),
        inner_proofs: vec![],
    })
}

fn failed_assertion(
    plan: &Plan,
    env: &Environment,
) -> Option<crate::plan::diagnostics::AssertionDiagnostic> {
    plan.circuit
        .diagnostics
        .iter()
        .map_while(|(expr, diagnostic)| {
            Some((evaluate(expr, env).ok()?.boolean().ok()?, diagnostic))
        })
        .find_map(|(passed, diagnostic)| (!passed).then(|| diagnostic.clone()))
}

/// Returns every assertion that is false without a replaced value.
fn failed_assertions(
    plan: &Plan,
    env: &Environment,
) -> Vec<crate::plan::diagnostics::AssertionDiagnostic> {
    let mut failed = Vec::new();
    for (expr, diagnostic) in &plan.circuit.diagnostics {
        if fails(expr, env) {
            failed.push(diagnostic.clone());
        }
    }
    failed
}

/// Returns whether a condition without a known text is false without a replaced value.
fn fails_unnamed(plan: &Plan, env: &Environment) -> bool {
    plan.circuit.unnamed_conditions.iter().any(|condition| {
        let condition = serde_json::from_value(condition.clone());
        condition.is_ok_and(|expr| fails(&expr, env))
    })
}

/// Returns whether a condition is false and does not rest on a replaced subtraction or cast.
fn fails(expr: &Expr, env: &Environment) -> bool {
    let (value, replaced) = env.traced(|| evaluate(expr, env));
    let failed = match value.and_then(|value| value.boolean()) {
        Ok(passed) => !passed,
        Err(error) => error.is::<InlineAssertionFailed>(),
    };
    failed && !replaced
}

fn private_inputs(plan: &Plan, env: &Environment) -> Result<Vec<Fr>> {
    let mut private_transcript = Vec::new();
    let call_input_names: BTreeSet<_> = plan.call_inputs.iter().map(String::as_str).collect();
    for input in plan
        .circuit
        .inputs
        .iter()
        .filter(|i| i.visibility == "private" && !call_input_names.contains(i.name.as_str()))
    {
        match &env[&input.name] {
            Value::Bytes(bytes) if bytes.len() > scalars::MAX_BYTEWISE_INPUT_LENGTH => {
                aligned_bytes(&env[&input.name])?.value_only_field_repr(&mut private_transcript)
            }
            Value::Bytes(bytes) => {
                private_transcript.extend(bytes.iter().map(|byte| Fr::from(*byte as u64)))
            }
            Value::OpaqueBytes(_) | Value::BinaryKey(_) => aligned_opaque_bytes(&env[&input.name])?
                .value_only_field_repr(&mut private_transcript),
            Value::OpaqueString(_) => aligned_opaque_string(&env[&input.name])?
                .value_only_field_repr(&mut private_transcript),
            Value::JubjubScalar(value) => private_transcript.push(jubjub::scalar_native(*value)?),
            Value::JubjubPoint(value) => private_transcript.extend(jubjub::coordinates(*value)?),
            Value::Foreign(value) => private_transcript.extend(value.encode()?),
            value => aligned(value, "field")?.value_only_field_repr(&mut private_transcript),
        }
    }
    Ok(private_transcript)
}

type CallReturns = (
    Vec<(String, Value)>,
    BTreeSet<String>,
    Vec<(String, serde_json::Value)>,
);

fn call_returns(plan: &Plan, env: &Environment) -> Result<CallReturns> {
    ensure!(plan.returns.len() <= 256, "too many call returns");
    let mut return_values = Vec::with_capacity(plan.returns.len());
    let mut return_names = BTreeSet::new();
    for output in &plan.returns {
        ensure!(
            output.visibility == "public"
                && !output.name.is_empty()
                && return_names.insert(output.name.as_str()),
            "invalid call return declaration"
        );
        let ty = ScalarType::parse(&output.ty)?;
        let value = evaluate(&output.expression, env)?;
        ensure!(value.scalar_type() == ty, "call return type mismatch");
        value.validate()?;
        return_values.push((output.name.clone(), value));
    }
    let grouped_return_fields = validate_return_views_specs(
        &plan.return_views,
        plan.returns.iter().map(|output| {
            (
                output.name.as_str(),
                output.ty.as_str(),
                output.visibility.as_str(),
            )
        }),
    )?;
    let logical_return_views = reconstruct_return_views(&plan.return_views, &return_values)?;
    Ok((return_values, grouped_return_fields, logical_return_views))
}

fn public_fields<'a>(operations: impl Iterator<Item = &'a NativeOp>) -> (Vec<Fr>, Vec<Fr>) {
    let mut public_transcript_inputs = Vec::new();
    let mut public_transcript_outputs = Vec::new();
    for op in operations {
        op.field_repr(&mut public_transcript_inputs);
        if let Op::Popeq { result, .. } = op {
            result.value_only_field_repr(&mut public_transcript_outputs);
        }
    }
    (public_transcript_inputs, public_transcript_outputs)
}
