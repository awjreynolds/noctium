use super::{NativeOp, Operation};
use crate::amounts::{balance_amount, balance_limit, token_type};
use crate::expression::Expr;
use crate::expression::evaluate::{claim_hash_output, evaluate, evaluated_bytes};
use crate::impact_widths::event_payload_length;
use crate::plan::BalanceComparison;
use crate::preparation::ops::{
    append_balance_read, append_caller_read, list_index, push_native_state,
};
use crate::preparation::reads::{
    bind_caller_reads, bind_context_scalar, bind_contract_address, consume_contract_caller_reads,
};
use crate::primitives::field_value;
use crate::value::Value;
use crate::value::encoding::aligned_bytes;
use anyhow::{Result, bail, ensure};
use base_crypto::fab::AlignedValue;
use coin_structure::coin::PublicAddress;
use coin_structure::contract::ContractAddress;
use onchain_runtime::ops::{Key, Op};
use onchain_runtime::state::StateValue;
use storage::arena::Sp;

impl Operation<'_> {
    pub(super) fn claim_contract_call(
        &mut self,
        address: &Expr,
        entry_point_hash: &Expr,
        commitment: &Expr,
    ) -> Result<NativeOp> {
        let address = claim_hash_output(evaluate(address, self.env)?, "contract address")?;
        let entry_point_hash =
            claim_hash_output(evaluate(entry_point_hash, self.env)?, "entrypoint hash")?;
        let commitment = evaluate(commitment, self.env)?.field()?;
        let claim_ops = onchain_runtime::program_fragments::kernel_claim_contract_call!(
            (),
            (),
            AlignedValue::from(address),
            AlignedValue::from(entry_point_hash),
            field_value(commitment)
        );
        self.program.extend(claim_ops[..8].iter().cloned());
        Ok(claim_ops[8].clone())
    }

    pub(super) fn read_token_balance(
        &mut self,
        destination: &str,
        color: &Expr,
        is_unshielded: &Expr,
        comparison: &Option<BalanceComparison>,
    ) -> Result<NativeOp> {
        let color = claim_hash_output(evaluate(color, self.env)?, "balance token color")?;
        let token = token_type(color, evaluate(is_unshielded, self.env)?.boolean()?);
        let amount = self
            .context
            .call_context
            .balance
            .get(&token)
            .map(|value| *value)
            .unwrap_or(0);
        let (comparison, result, expected) = match comparison {
            None => (None, balance_amount(amount), AlignedValue::from(amount)),
            Some(comparison) => {
                let limit = balance_limit(comparison.limit(), self.env)?;
                ensure!(
                    amount <= u128::from(u64::MAX) && limit <= u128::from(u64::MAX),
                    "native balance comparisons require UInt64 operands"
                );
                let less = matches!(comparison, BalanceComparison::LessThan(_));
                let answer = if less { amount < limit } else { amount > limit };
                (Some((less, limit)), Value::Bool(answer), answer.into())
            }
        };
        append_balance_read(self.program, token, comparison)?;
        self.event = Some(bind_context_scalar(
            self.plan.reads.get(self.read_index),
            self.guard,
            destination,
            true,
            result,
            self.env,
        )?);
        self.read_index += 1;
        Ok(Op::Popeq {
            cached: false,
            result: expected,
        })
    }

    pub(super) fn require_contract_caller(&mut self, address: &Expr) -> Result<NativeOp> {
        consume_contract_caller_reads(self.plan, &mut self.read_index, self.guard)?;
        let expected = PublicAddress::Contract(ContractAddress(claim_hash_output(
            evaluate(address, self.env)?,
            "contract caller",
        )?));
        ensure!(
            self.context.call_context.caller == Some(expected),
            crate::preparation_refusal::PreparationRefusal::WrongCaller
        );
        self.program.extend([Op::Dup { n: 2 }, list_index(6)]);
        Ok(Op::Popeq {
            cached: false,
            result: AlignedValue::from(expected),
        })
    }

    pub(super) fn read_caller(
        &mut self,
        present: &str,
        is_contract: &str,
        contract_address: &str,
        user_address: &str,
    ) -> Result<NativeOp> {
        let caller = self.context.call_context.caller;
        self.event = Some(bind_caller_reads(
            self.plan,
            &mut self.read_index,
            self.guard,
            [present, is_contract, contract_address, user_address],
            true,
            caller,
            self.env,
        )?);
        append_caller_read(self.program, caller)
    }

    pub(super) fn read_contract_address(&mut self, destination: &str) -> Result<NativeOp> {
        let address = self.context.address;
        self.event = Some(bind_contract_address(
            self.plan.reads.get(self.read_index),
            self.guard,
            destination,
            Some(address),
            self.env,
        )?);
        self.read_index += 1;
        self.program.extend([Op::Dup { n: 2 }, list_index(0)]);
        Ok(Op::Popeq {
            cached: false,
            result: AlignedValue::from(address),
        })
    }

    pub(super) fn emit_event(&mut self, tag: &u8, payload: &Expr) -> Result<NativeOp> {
        let bytes = evaluated_bytes(payload, event_payload_length(*tag)?, self.env)?;
        let value = StateValue::Array(
            vec![
                StateValue::Cell(Sp::new(1u32.into())),
                StateValue::Cell(Sp::new((*tag).into())),
                StateValue::Cell(Sp::new(aligned_bytes(&Value::Bytes(bytes))?)),
            ]
            .into(),
        );
        self.program.push(push_native_state(value, false)?);
        Ok(Op::Log)
    }

    pub(super) fn block_time_compare(
        &mut self,
        destination: &str,
        before: &bool,
        deadline: &Expr,
    ) -> Result<NativeOp> {
        ensure!(
            self.has_block_time,
            "active time comparison requires explicit block context"
        );
        let Value::UInt { number, maximum } = evaluate(deadline, self.env)? else {
            bail!("block-time comparison requires a UInt64 deadline")
        };
        ensure!(
            maximum == u64::MAX.into(),
            "block-time deadline must be UInt64"
        );
        let seconds: u64 = number.try_into()?;
        let current = self.context.call_context.tblock.to_secs();
        let threshold = push_native_state(StateValue::Cell(Sp::new(seconds.into())), false)?;
        let result = if *before {
            self.program
                .extend([Op::Dup { n: 2 }, list_index(2), threshold]);
            current < seconds
        } else {
            self.program
                .extend([threshold, Op::Dup { n: 3 }, list_index(2)]);
            seconds < current
        };
        self.program.push(Op::Lt);
        self.event = Some(bind_context_scalar(
            self.plan.reads.get(self.read_index),
            self.guard,
            destination,
            true,
            Value::Bool(result),
            self.env,
        )?);
        self.read_index += 1;
        Ok(Op::Popeq {
            cached: false,
            result: result.into(),
        })
    }
}
