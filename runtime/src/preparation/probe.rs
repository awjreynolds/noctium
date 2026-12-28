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

struct InputProbe<'a> {
    plan: &'a Plan,
    env: &'a Environment,
    deferred_outputs: &'a BTreeMap<String, Vec<Input>>,
}
impl InputProbe<'_> {
    fn expression(&self, expr: &Expr) -> Result<Option<Input>> {
        probe_expression(expr, self.plan, self.env, self.deferred_outputs)
    }
    fn expressions<'a>(&self, exprs: impl IntoIterator<Item = &'a Expr>) -> Result<Option<Input>> {
        probe_expressions(exprs, self.plan, self.env, self.deferred_outputs)
    }
    fn path_then<'a>(
        &self,
        keys: &'a [PathPart],
        values: impl IntoIterator<Item = &'a Expr>,
    ) -> Result<Option<Input>> {
        self.expressions(keys.iter().map(|part| &part.expression).chain(values))
    }
    fn adjustment(
        &self,
        amount: &ImmediateAmount,
        previous_index: Option<&(u32, Vec<AlignedValue>)>,
    ) -> Result<Option<Input>> {
        match amount {
            ImmediateAmount::Literal(_) => Ok(None),
            ImmediateAmount::Expression(expression) => {
                validate_counter_adjustment_path(self.plan, previous_index)?;
                self.expression(expression)
            }
        }
    }
    fn balance(
        &self,
        color: &Expr,
        is_unshielded: &Expr,
        comparison: Option<&BalanceComparison>,
    ) -> Result<Option<Input>> {
        self.expressions(
            [color, is_unshielded]
                .into_iter()
                .chain(comparison.map(BalanceComparison::limit)),
        )
    }
}
pub(super) fn probe_instruction(
    instruction: &Instruction,
    plan: &Plan,
    env: &Environment,
    deferred_outputs: &BTreeMap<String, Vec<Input>>,
    previous_index: Option<&(u32, Vec<AlignedValue>)>,
) -> Result<Option<Input>> {
    let probe = InputProbe {
        plan,
        env,
        deferred_outputs,
    };
    macro_rules! probe_operands {
        ([$($variant:ident { $($operand:ident),+ },)+] $($pattern:pat => $result:expr,)*) => {
            match instruction {
                $(Instruction::$variant { $($operand),+, .. } => probe.expressions([$($operand),+]),)+
                $($pattern => $result,)*
            }
        };
    }
    probe_operands! { [
        ClaimContractCall { address, entry_point_hash, commitment },
        SpendShieldedInput { nonce, color, amount, nullifier },
        ClaimShielded { digest },
        MintShielded { domain, amount },
        MintUnshielded { domain, amount },
        IncUnshieldedOutputs { color, amount, is_unshielded },
        IncUnshieldedInputs { color, amount, is_unshielded },
        ClaimUnshieldedCoinSpend { color, amount, is_unshielded, is_contract, recipient },
        ReceiveShielded { nonce, color, amount, commitment },
        OutputShielded { nonce, color, amount, is_contract, recipient, commitment },
        ]
        Instruction::Guarded { .. } => bail!("nested guarded native operation is unsupported"),
        Instruction::Index { key, .. } => key
            .as_ref()
            .map(|key| probe.expression(&key.expression))
            .transpose()
            .map(Option::flatten),
        Instruction::IndexPath { keys, .. }
        | Instruction::ListPopFront { keys, .. }
        | Instruction::MapRemove { keys, .. }
        | Instruction::ListReset { keys, .. }
        | Instruction::ListLength { keys, .. }
        | Instruction::ListHead { keys, .. }
        | Instruction::MapSize { keys, .. }
        | Instruction::MapIsEmpty { keys, .. }
        | Instruction::MerkleTreeIsFull { keys, .. }
        | Instruction::MerkleTreeReset { keys, .. }
        | Instruction::MerkleTreeResetHistory { keys, .. } => {
            probe_paths(keys, plan, env, deferred_outputs)
        },
        Instruction::MerkleTreeInsertHash { keys, hash, .. }
        | Instruction::MerkleTreeCheckRoot { keys, expected: hash, .. } => probe.path_then(keys, [hash]),
        Instruction::MerkleTreeInsertHashIndex { keys, hash, index, .. } =>
            probe.path_then(keys, [hash, index]),
        Instruction::ListPushFront { keys, expressions, .. }
        | Instruction::MapRemoveRecord { keys, expressions, .. }
        | Instruction::IndexRecordPath { expressions, keys, .. } => probe.path_then(keys, expressions),
        Instruction::Push { expression, .. } => probe.expression(expression),
        Instruction::PushFields { expressions, .. } => probe.expressions(expressions),
        Instruction::RequireContractCaller { address } => probe.expression(address),
        Instruction::ReadCaller { .. } => Ok(None),
        Instruction::ReadContractAddress { .. } => Ok(None),
        Instruction::ReadTokenBalance {
            color,
            is_unshielded,
            comparison,
            ..
        } => probe.balance(color, is_unshielded, comparison.as_ref()),
        Instruction::EmitEvent { tag, payload } => {
            event_payload_length(*tag)?;
            probe.expression(payload)
        },
        Instruction::BlockTimeCompare { deadline, .. } => probe.expression(deadline),
        Instruction::NumberedInsert { key, .. } => probe.expression(&key.expression),
        Instruction::CounterRaiseTo {
            keys, threshold, ..
        }
        | Instruction::CounterLowerTo {
            keys, threshold, ..
        }
        | Instruction::CounterLessThan {
            keys, threshold, ..
        } => probe.path_then(keys, [threshold]),
        Instruction::AddImmediate { amount } | Instruction::SubImmediate { amount } => {
            probe.adjustment(amount, previous_index)
        },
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
