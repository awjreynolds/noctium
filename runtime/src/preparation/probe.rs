use crate::environment::required_missing_input;
use crate::expression::evaluate::evaluate;
use crate::expression::{Environment, Expr};
use crate::impact_widths::event_payload_length;
use crate::ledger_schema::paths::validate_counter_adjustment_path;
use crate::plan::{BalanceComparison, ImmediateAmount, Input, Instruction, PathPart, Plan};
use anyhow::{Result, bail, ensure};
use base_crypto::fab::AlignedValue;
use std::collections::BTreeMap;

pub(super) fn probe_expression(
    expression: &Expr,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
) -> Result<Option<Input>> {
    match evaluate(expression, env) {
        Ok(_) => Ok(None),
        Err(error) => required_missing_input(error, plan, env, deferred_outputs).map(Some),
    }
}

fn probe_expressions<'a>(
    expressions: impl IntoIterator<Item = &'a Expr>,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
) -> Result<Option<Input>> {
    for expression in expressions {
        if let Some(input) = probe_expression(expression, plan, env, deferred_outputs)? {
            return Ok(Some(input));
        }
    }
    Ok(None)
}

fn probe_paths<'a>(
    keys: impl IntoIterator<Item = &'a PathPart>,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
) -> Result<Option<Input>> {
    probe_expressions(
        keys.into_iter().map(|part| &part.expression),
        plan,
        env,
        deferred_outputs,
    )
}

pub(super) fn probe_instruction(
    instruction: &Instruction,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
    previous_index: Option<&(u32, Vec<AlignedValue>)>,
) -> Result<Option<Input>> {
    match instruction {
        Instruction::Guarded { .. } => bail!("nested guarded native operation is unsupported"),
        Instruction::Index { key, .. } => key
            .as_ref()
            .map(|key| probe_expression(&key.expression, plan, env, deferred_outputs))
            .transpose()
            .map(Option::flatten),
        Instruction::IndexPath { keys, .. }
        | Instruction::ListPopFront { keys, .. }
        | Instruction::MapRemove { keys, .. }
        | Instruction::ListReset { keys, .. } => probe_paths(keys, plan, env, deferred_outputs),
        Instruction::ListLength { keys, .. } | Instruction::ListHead { keys, .. } => {
            probe_paths(keys, plan, env, deferred_outputs)
        }
        Instruction::MapSize { keys, .. } | Instruction::MapIsEmpty { keys, .. } => {
            probe_paths(keys, plan, env, deferred_outputs)
        }
        Instruction::MerkleTreeIsFull { keys, .. }
        | Instruction::MerkleTreeReset { keys, .. }
        | Instruction::MerkleTreeResetHistory { keys, .. } => {
            probe_paths(keys, plan, env, deferred_outputs)
        }
        Instruction::MerkleTreeInsertHash { keys, hash, .. }
        | Instruction::MerkleTreeCheckRoot {
            keys,
            expected: hash,
            ..
        } => probe_expressions(
            keys.iter().map(|part| &part.expression).chain([hash]),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::MerkleTreeInsertHashIndex {
            keys, hash, index, ..
        } => probe_expressions(
            keys.iter()
                .map(|part| &part.expression)
                .chain([hash, index]),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::ListPushFront {
            keys, expressions, ..
        } => {
            if let Some(input) = probe_paths(keys, plan, env, deferred_outputs)? {
                Ok(Some(input))
            } else {
                probe_expressions(expressions, plan, env, deferred_outputs)
            }
        }
        Instruction::Push { expression, .. } => {
            probe_expression(expression, plan, env, deferred_outputs)
        }
        Instruction::PushFields { expressions, .. } => {
            probe_expressions(expressions, plan, env, deferred_outputs)
        }
        Instruction::MapRemoveRecord {
            keys, expressions, ..
        } => probe_expressions(
            keys.iter()
                .map(|part| &part.expression)
                .chain(expressions.iter()),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::IndexRecordPath {
            expressions, keys, ..
        } => probe_expressions(
            keys.iter()
                .map(|part| &part.expression)
                .chain(expressions.iter()),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::ClaimContractCall {
            address,
            entry_point_hash,
            commitment,
        } => probe_expressions(
            [address, entry_point_hash, commitment],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::SpendShieldedInput {
            nonce,
            color,
            amount,
            nullifier,
            ..
        } => probe_expressions(
            [nonce, color, amount, nullifier],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::ClaimShielded { digest, .. } => {
            probe_expression(digest, plan, env, deferred_outputs)
        }
        Instruction::MintShielded { domain, amount }
        | Instruction::MintUnshielded { domain, amount } => {
            probe_expressions([domain, amount], plan, env, deferred_outputs)
        }
        Instruction::IncUnshieldedOutputs {
            color,
            amount,
            is_unshielded,
        }
        | Instruction::IncUnshieldedInputs {
            color,
            amount,
            is_unshielded,
        } => probe_expressions([color, amount, is_unshielded], plan, env, deferred_outputs),
        Instruction::ClaimUnshieldedCoinSpend {
            color,
            amount,
            is_unshielded,
            is_contract,
            recipient,
        } => probe_expressions(
            [color, amount, is_unshielded, is_contract, recipient],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::ReceiveShielded {
            nonce,
            color,
            amount,
            commitment,
        } => probe_expressions(
            [nonce, color, amount, commitment],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::OutputShielded {
            nonce,
            color,
            amount,
            is_contract,
            recipient,
            commitment,
        } => probe_expressions(
            [nonce, color, amount, is_contract, recipient, commitment],
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::RequireContractCaller { address } => {
            probe_expression(address, plan, env, deferred_outputs)
        }
        Instruction::ReadCaller { .. } => Ok(None),
        Instruction::ReadContractAddress { .. } => Ok(None),
        Instruction::ReadTokenBalance {
            color,
            is_unshielded,
            comparison,
            ..
        } => probe_expressions(
            std::iter::once(color)
                .chain(std::iter::once(is_unshielded))
                .chain(comparison.iter().map(BalanceComparison::limit)),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::EmitEvent { tag, payload } => {
            event_payload_length(*tag)?;
            probe_expression(payload, plan, env, deferred_outputs)
        }
        Instruction::BlockTimeCompare { deadline, .. } => {
            probe_expression(deadline, plan, env, deferred_outputs)
        }
        Instruction::NumberedInsert { key, .. } => {
            probe_expression(&key.expression, plan, env, deferred_outputs)
        }
        Instruction::CounterRaiseTo {
            keys, threshold, ..
        }
        | Instruction::CounterLowerTo {
            keys, threshold, ..
        }
        | Instruction::CounterLessThan {
            keys, threshold, ..
        } => probe_expressions(
            keys.iter().map(|part| &part.expression).chain([threshold]),
            plan,
            env,
            deferred_outputs,
        ),
        Instruction::AddImmediate { amount } | Instruction::SubImmediate { amount } => match amount
        {
            ImmediateAmount::Literal(_) => Ok(None),
            ImmediateAmount::Expression(expression) => {
                validate_counter_adjustment_path(plan, previous_index)?;
                probe_expression(expression, plan, env, deferred_outputs)
            }
        },
        // Read expressions bind values produced by the state read itself.
        Instruction::Popeq { .. }
        | Instruction::PopeqFields { .. }
        | Instruction::Dup
        | Instruction::Checkpoint
        | Instruction::New
        | Instruction::Member
        | Instruction::Insert { .. } => Ok(None),
    }
}
pub(super) fn validate_guarded_shape(operation: &Instruction) -> Result<()> {
    ensure!(
        matches!(
            operation,
            Instruction::Dup
                | Instruction::Checkpoint
                | Instruction::Index {
                    push_path: false,
                    ..
                }
                | Instruction::Push { storage: false, .. }
                | Instruction::Popeq { .. }
                | Instruction::Member
                | Instruction::Index {
                    push_path: true,
                    ..
                }
                | Instruction::Push { .. }
                | Instruction::Insert { .. }
                | Instruction::IndexPath { .. }
                | Instruction::IndexRecordPath { .. }
                | Instruction::New
                | Instruction::PushFields { .. }
                | Instruction::PopeqFields { .. }
                | Instruction::AddImmediate { .. }
                | Instruction::SubImmediate { .. }
                | Instruction::ListLength { .. }
                | Instruction::MapSize { .. }
                | Instruction::MapIsEmpty { .. }
                | Instruction::ListHead { .. }
                | Instruction::ListPushFront { .. }
                | Instruction::ListPopFront { .. }
                | Instruction::ListReset { .. }
                | Instruction::MapRemove { .. }
                | Instruction::MapRemoveRecord { .. }
                | Instruction::MerkleTreeIsFull { .. }
                | Instruction::MerkleTreeCheckRoot { .. }
                | Instruction::MerkleTreeInsertHash { .. }
                | Instruction::MerkleTreeInsertHashIndex { .. }
                | Instruction::MerkleTreeReset { .. }
                | Instruction::MerkleTreeResetHistory { .. }
                | Instruction::ClaimContractCall { .. }
                | Instruction::ClaimShielded { .. }
                | Instruction::ReceiveShielded { .. }
                | Instruction::SpendShieldedInput { .. }
                | Instruction::OutputShielded { .. }
                | Instruction::MintShielded { .. }
                | Instruction::MintUnshielded { .. }
                | Instruction::IncUnshieldedOutputs { .. }
                | Instruction::IncUnshieldedInputs { .. }
                | Instruction::ClaimUnshieldedCoinSpend { .. }
                | Instruction::RequireContractCaller { .. }
                | Instruction::ReadCaller { .. }
                | Instruction::ReadContractAddress { .. }
                | Instruction::ReadTokenBalance { .. }
                | Instruction::EmitEvent { .. }
                | Instruction::BlockTimeCompare { .. }
                | Instruction::CounterLessThan { .. }
                | Instruction::NumberedInsert { .. }
                | Instruction::CounterRaiseTo { .. }
                | Instruction::CounterLowerTo { .. }
        ),
        "guarded native operation has an unsupported shape"
    );
    Ok(())
}
