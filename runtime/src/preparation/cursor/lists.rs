use super::{NativeOp, Operation};
use crate::expression::Expr;
use crate::expression::evaluate::evaluate;
use crate::ledger_schema::paths::list_element_schema_at_path;
use crate::ledger_schema::record_values::{
    aligned_record_value, decode_record_value, record_values_from_expressions,
};
use crate::ledger_schema::records::checked_list_record_schema;
use crate::ledger_schema::trees::list_operation_scalar_type;
use crate::native_state::empty_native_list;
use crate::native_state::read::native_list_value;
use crate::plan::PathPart;
use crate::preparation::ops::{
    list_index, native_index, push_last_key, push_native_state, state_path,
};
use crate::preparation::reads::{
    bind_list_scalar_read, bind_record_values, inactive_record_values, read_event,
    record_component_names,
};
use crate::root_layout::LogicalDepth;
use crate::value::encoding::{aligned_storage_cell, decode_state_cell, stored_alignment};
use crate::value::{Value, inactive_read_value};
use anyhow::{Result, anyhow, ensure};
use onchain_runtime::ops::Op;
use onchain_runtime::state::StateValue;
use serde_json::Value as Json;
use storage::arena::Sp;

impl Operation<'_> {
    pub(super) fn list_length(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        expression: &Expr,
    ) -> Result<NativeOp> {
        let schema = list_element_schema_at_path(self.plan, *slot, keys.len())?;
        let (index, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing List length read"))?;
        ensure!(
            read.guard.as_ref() == self.guard && read.ty == "UIntRange<18446744073709551616>",
            "List length read schema mismatch"
        );
        ensure!(
            matches!(expression, Expr::Reference { name } if name == &read.name),
            "List length must bind its declared read"
        );
        let stored = native_list_value(self.plan, self.read_context(), *slot, &values, schema);
        let (length, _) = self.present_or(stored, || Ok((0, None)))?;
        ensure!(
            !self.env.contains_key(&read.name),
            "List length shadows an existing value"
        );
        self.env.insert(
            read.name.clone(),
            Value::UInt {
                number: length.into(),
                maximum: u64::MAX.into(),
            },
        );
        self.event = Some(read_event(read, true, self.env, vec![read.name.clone()]));
        self.read_index += 1;
        self.program
            .extend([Op::Dup { n: 0 }, index, list_index(2)]);
        Ok(Op::Popeq {
            cached: false,
            result: length.into(),
        })
    }

    pub(super) fn list_head(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        schema: &Json,
        expressions: &[Expr],
    ) -> Result<NativeOp> {
        let scalar_type = list_operation_scalar_type(self.plan, *slot, keys, schema)?;
        let (index, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing List head read"))?;
        ensure!(
            read.guard.as_ref() == self.guard,
            "List head guard mismatch"
        );
        let stored = native_list_value(
            self.plan,
            self.read_context(),
            *slot,
            &values,
            list_element_schema_at_path(self.plan, *slot, keys.len())?,
        );
        let (_, head) = self.present_or(stored, || {
            let head = if scalar_type.is_some() {
                let ty = schema
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid scalar List schema"))?;
                aligned_storage_cell(&inactive_read_value(ty)?)?
            } else {
                let checked = checked_list_record_schema(schema)?;
                aligned_record_value(&checked, &inactive_record_values(&checked)?)?
            };
            Ok((0, Some(head)))
        })?;
        let head =
            head.ok_or_else(|| anyhow!(crate::preparation_refusal::PreparationRefusal::EmptyList))?;
        if let Some(ty) = scalar_type {
            ensure!(
                expressions.len() == 1,
                "scalar List head requires one expression"
            );
            let ty_name = schema
                .as_str()
                .ok_or_else(|| anyhow!("invalid scalar List schema"))?;
            let value = decode_state_cell(&head, ty_name, &stored_alignment(&ty))?;
            self.event = Some(bind_list_scalar_read(
                read,
                &expressions[0],
                ty_name,
                self.guard,
                true,
                value,
                self.env,
            )?);
        } else {
            let checked = checked_list_record_schema(schema)?;
            record_component_names(read, expressions, schema, &checked)?;
            let values = decode_record_value(&checked, &head)?;
            let produced = bind_record_values(read, &checked, &values, self.env)?;
            self.event = Some(read_event(read, true, self.env, produced));
        }
        self.read_index += 1;
        self.program
            .extend([Op::Dup { n: 0 }, index, list_index(0)]);
        Ok(Op::Popeq {
            cached: false,
            result: head,
        })
    }

    pub(super) fn list_push_front(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        schema: &Json,
        expressions: &[Expr],
    ) -> Result<NativeOp> {
        let scalar_type = list_operation_scalar_type(self.plan, *slot, keys, schema)?;
        let (index, values) = native_index(self.plan, *slot, keys, true, self.env)?;
        let stored = native_list_value(
            self.plan,
            self.read_context(),
            *slot,
            &values,
            list_element_schema_at_path(self.plan, *slot, keys.len())?,
        );
        self.present_or(stored, || Ok((0, None)))?;
        let aligned_head = if let Some(ty) = scalar_type {
            ensure!(
                expressions.len() == 1,
                "scalar List push requires one expression"
            );
            let value = evaluate(&expressions[0], self.env)?;
            ensure!(
                value.scalar_type() == ty,
                "scalar List push expression type mismatch"
            );
            value.validate()?;
            aligned_storage_cell(&value)?
        } else {
            let checked = checked_list_record_schema(schema)?;
            let fields = record_values_from_expressions(&checked, expressions, self.env)?;
            aligned_record_value(&checked, &fields)?
        };
        let node = StateValue::Array(
            vec![
                StateValue::Cell(Sp::new(aligned_head)),
                StateValue::Null,
                StateValue::Null,
            ]
            .into(),
        );
        self.program.extend([
            index,
            Op::Dup { n: 0 },
            list_index(2),
            Op::Addi { immediate: 1 },
            push_native_state(node, true)?,
            Op::Swap { n: 0 },
            push_native_state(StateValue::Cell(Sp::new(2u8.into())), false)?,
            Op::Swap { n: 0 },
            Op::Ins {
                cached: false,
                n: 1,
            },
            Op::Swap { n: 0 },
            push_native_state(StateValue::Cell(Sp::new(1u8.into())), false)?,
            Op::Swap { n: 0 },
        ]);
        self.writes = true;
        Ok(Op::Ins {
            cached: false,
            n: LogicalDepth::list_push(keys.len())
                .physical(self.root_depth)?
                .0,
        })
    }

    pub(super) fn list_pop_front(&mut self, slot: &u32, keys: &[PathPart]) -> Result<NativeOp> {
        let schema = list_element_schema_at_path(self.plan, *slot, keys.len())?;
        let (index, values) = native_index(self.plan, *slot, keys, true, self.env)?;
        let stored = native_list_value(self.plan, self.read_context(), *slot, &values, schema);
        self.present_or(stored, || Ok((0, None)))?;
        self.program.extend([
            index,
            Op::Dup { n: 0 },
            list_index(0),
            Op::Type,
            Op::Branch { skip: 1 },
            list_index(1),
        ]);
        self.writes = true;
        Ok(Op::Ins {
            cached: false,
            n: LogicalDepth(keys.len() + 1).physical(self.root_depth)?.0,
        })
    }

    pub(super) fn list_reset(&mut self, slot: &u32, keys: &[PathPart]) -> Result<NativeOp> {
        list_element_schema_at_path(self.plan, *slot, keys.len())?;
        let (_, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        push_last_key(self.program, &state_path(self.plan, *slot, &values)?)?;
        self.program
            .push(push_native_state(empty_native_list(), true)?);
        self.writes = true;
        Ok(Op::Ins {
            cached: false,
            n: LogicalDepth(keys.len() + 1).physical(self.root_depth)?.0,
        })
    }
}
