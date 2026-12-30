use super::{NativeOp, Operation};
use crate::amounts::evaluate_immediate_amount;
use crate::expression::Expr;
use crate::expression::evaluate::evaluate;
use crate::ledger_schema::paths::{counter_path_field_count, validate_counter_adjustment_path};
use crate::native_state::read::read_state_cell;
use crate::plan::{ImmediateAmount, PathPart};
use crate::preparation::ops::{native_index, push_native_state};
use crate::preparation::reads::bind_context_scalar;
use crate::root_layout::LogicalDepth;
use crate::value::Value;
use crate::value::encoding::aligned;
use anyhow::{Result, anyhow, bail, ensure};
use onchain_runtime::ops::Op;
use onchain_runtime::state::StateValue;
use storage::arena::Sp;

impl Operation<'_> {
    pub(super) fn counter_raise_to(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        threshold: &Expr,
    ) -> Result<NativeOp> {
        self.adjust_counter(slot, keys, threshold, (0, 2))
    }

    pub(super) fn counter_lower_to(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        threshold: &Expr,
    ) -> Result<NativeOp> {
        self.adjust_counter(slot, keys, threshold, (1, 1))
    }

    fn adjust_counter(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        threshold: &Expr,
        (left, right): (u8, u8),
    ) -> Result<NativeOp> {
        counter_path_field_count(self.plan, *slot, keys)?;
        let levels = LogicalDepth(keys.len() + 1).physical(self.root_depth)?;
        let (index, values) = native_index(self.plan, *slot, keys, true, self.env)?;
        let bound = aligned(&evaluate(threshold, self.env)?, "u64")?;
        read_state_cell(
            self.plan,
            self.read_context(),
            *slot,
            &values,
            "UIntRange<18446744073709551616>",
            "u64",
        )?;
        self.program.extend([
            index,
            push_native_state(StateValue::Cell(Sp::new(bound)), true)?,
            Op::Dup { n: left },
            Op::Dup { n: right },
            Op::Lt,
            Op::Branch { skip: 1 },
            Op::Swap { n: 0 },
            Op::Pop,
        ]);
        self.writes = true;
        Ok(Op::Ins {
            cached: false,
            n: levels.0,
        })
    }

    pub(super) fn counter_less_than(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        threshold: &Expr,
        destination: &str,
    ) -> Result<NativeOp> {
        counter_path_field_count(self.plan, *slot, keys)?;
        let (index, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        let Value::UInt {
            number: threshold_number,
            maximum: threshold_maximum,
        } = evaluate(threshold, self.env)?
        else {
            bail!("counter comparison threshold must be UInt64")
        };
        ensure!(
            threshold_maximum == u64::MAX.into(),
            "counter comparison threshold must be UInt64"
        );
        let threshold_number = u64::try_from(threshold_number)
            .map_err(|_| anyhow!("counter comparison threshold exceeds u64"))?;

        self.materialize()?;
        let read_context = self.read_context();
        let Value::UInt {
            number: counter_number,
            ..
        } = read_state_cell(
            self.plan,
            read_context,
            *slot,
            &values,
            "UIntRange<18446744073709551616>",
            "u64",
        )?
        else {
            bail!("counter comparison requires a UInt64 Counter")
        };
        let counter_number =
            u64::try_from(counter_number).map_err(|_| anyhow!("counter value exceeds u64"))?;
        let result = counter_number < threshold_number;
        self.program.extend([
            Op::Dup { n: 0 },
            index,
            push_native_state(StateValue::Cell(Sp::new(threshold_number.into())), false)?,
            Op::Lt,
        ]);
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

    pub(super) fn add_immediate(&mut self, amount: &ImmediateAmount) -> Result<NativeOp> {
        Ok(Op::Addi {
            immediate: self.adjustment(amount, false)?,
        })
    }

    pub(super) fn sub_immediate(&mut self, amount: &ImmediateAmount) -> Result<NativeOp> {
        Ok(Op::Subi {
            immediate: self.adjustment(amount, true)?,
        })
    }

    fn adjustment(&mut self, amount: &ImmediateAmount, subtract: bool) -> Result<u32> {
        let (slot, keys) = validate_counter_adjustment_path(self.plan, self.previous_index)?;
        let amount = evaluate_immediate_amount(amount, self.env)?;
        self.materialize()?;
        let read_context = self.read_context();
        let current = read_state_cell(
            self.plan,
            read_context,
            *slot,
            keys,
            "UIntRange<18446744073709551616>",
            "u64",
        )?;
        if self.replay
            && subtract
            && matches!(current, Value::UInt { number, .. } if number < amount.into())
        {
            return Err(anyhow!(
                crate::preparation_refusal::PreparationRefusal::CounterUnderflow
            ));
        }
        Ok(amount)
    }
}
