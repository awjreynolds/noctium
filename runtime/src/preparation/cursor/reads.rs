use super::{NativeOp, Operation};
use crate::ScalarType;
use crate::expression::Expr;
use crate::expression::evaluate::evaluate;
use crate::ledger_schema::collections::ordinary_record_map_schema;
use crate::ledger_schema::paths::{
    counter_schema, record_schema_at_path, validate_scalar_storage_type,
};
use crate::ledger_schema::record_values::{aligned_record_value, decode_record_value};
use crate::ledger_schema::records::checked_cell_operation_record_schema;
use crate::native_state::read::{read_state_aligned, read_state_cell};
use crate::plan::Read;
use crate::preparation::ops::native_member_result;
use crate::preparation::reads::{
    bind_record_values, inactive_record_values, read_event, record_component_names,
    validate_byte_read_projections,
};
use crate::value::encoding::{
    aligned, aligned_storage_cell, decode_state_cell, is_typed_scalar, stored_alignment,
    typed_scalar_field_count, typed_scalar_fields, typed_scalar_schema_token,
};
use crate::value::{Value, inactive_read_value};
use anyhow::{Result, anyhow, ensure};
use onchain_runtime::ops::Op;
use serde_json::Value as Json;

impl Operation<'_> {
    pub(super) fn popeq(&mut self, expression: &Expr, alignment: &str) -> Result<NativeOp> {
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing read schema"))?;
        ensure!(
            read.guard.as_ref() == self.guard,
            "active read guard differs from the source read schema"
        );
        self.read_index += 1;
        let read_type = ScalarType::parse(&read.ty)?;
        if self.replay
            && self.member_result_pending
            && matches!(expression, Expr::Bool { value: false })
            && alignment == "bit"
            && read.ty == "Bool"
            && read.name == format!("_noctium_absence_{}", self.read_index - 1)
        {
            self.materialize()?;
            if native_member_result(
                self.read_context(),
                &self.program[self.materialized_prefix..],
                self.cost,
            )? {
                return Err(anyhow!(
                    crate::preparation_refusal::PreparationRefusal::DuplicateKey
                ));
            }
        }
        let read_reference = match expression {
            Expr::Reference { name } => Some(name),
            Expr::Cast { ty, value } if ty == "Native" => match value.as_ref() {
                Expr::Reference { name } => Some(name),
                _ => None,
            },
            _ => None,
        };
        let mut produced = Vec::new();
        if let Some(name) = read_reference
            && !self.env.contains_key(name)
        {
            let member_read = self.member_result_pending
                && read.ty == "Bool"
                && alignment == "bit"
                && name == &read.name;
            self.materialize()?;
            let value = if member_read {
                let known = native_member_result(
                    self.read_context(),
                    &self.program[self.materialized_prefix..],
                    self.cost,
                );
                Value::Bool(self.present_or(known, || Ok(false))?)
            } else {
                let stored = self.stored_value(read, &read_type, alignment);
                self.present_or(stored, || inactive_read_value(&read.ty))?
            };
            self.env.insert(name.clone(), value);
            produced.push(name.clone());
        }
        let value = evaluate(expression, self.env)?;
        ensure!(
            !matches!(&value, Value::Foreign(_)),
            "foreign comparisons require a typed field schema"
        );
        if !self.env.contains_key(&read.name) {
            self.env.insert(read.name.clone(), value.clone());
            produced.push(read.name.clone());
        }
        let result = aligned(&value, alignment)?;
        self.event = Some(read_event(read, true, self.env, produced));
        Ok(Op::Popeq {
            cached: false,
            result,
        })
    }

    /// Returns the value at the selected state path, or an error if the declared type does not fit it.
    fn stored_value(&self, read: &Read, read_type: &ScalarType, alignment: &str) -> Result<Value> {
        let (slot, keys) = self
            .previous_index
            .ok_or_else(|| anyhow!("unsupported state-read shape"))?;
        if alignment == "u64" {
            ensure!(
                counter_schema(self.plan, *slot, keys.len())?,
                "counter read path schema mismatch"
            );
        }
        if read_type.bytes_length().is_some() {
            validate_byte_read_projections(read, read_type)?;
        }
        if (keys.len() == 1 && ordinary_record_map_schema(self.plan, *slot).is_some())
            || is_typed_scalar(read_type)
            || read_type.bytes_length().is_some()
            || matches!(
                read_type,
                ScalarType::OpaqueBytes | ScalarType::OpaqueString
            )
        {
            validate_scalar_storage_type(self.plan, *slot, keys.len(), read_type)?;
        }
        read_state_cell(
            self.plan,
            self.read_context(),
            *slot,
            keys,
            &read.ty,
            alignment,
        )
    }

    pub(super) fn popeq_fields(&mut self, expressions: &[Expr], schema: &Json) -> Result<NativeOp> {
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing record read schema"))?;
        ensure!(
            read.guard.as_ref() == self.guard,
            "active record read guard mismatch"
        );
        Ok(if let Some(name) = typed_scalar_schema_token(schema) {
            let ty = ScalarType::parse(name)?;
            ensure!(
                read.ty == name && read.schema.is_none() && read.components.is_empty(),
                "typed read schema mismatch"
            );
            ensure!(
                expressions.len() == typed_scalar_field_count(&ty)?,
                "typed read field count mismatch"
            );
            let (slot, keys) = self
                .previous_index
                .ok_or_else(|| anyhow!("typed read lacks a state index"))?;
            validate_scalar_storage_type(self.plan, *slot, keys.len(), &ty)?;
            self.materialize()?;
            let stored = read_state_aligned(self.plan, self.read_context(), *slot, keys);
            let value = self.present_or(stored, || {
                aligned_storage_cell(&inactive_read_value(&read.ty)?)
            })?;
            let decoded = decode_state_cell(&value, &read.ty, &stored_alignment(&ty))?;
            let fields = typed_scalar_fields(&decoded)?;
            ensure!(
                !self.env.contains_key(&read.name),
                "typed read shadows an existing value"
            );
            self.env.insert(read.name.clone(), decoded);
            let produced = vec![read.name.clone()];
            let projected = expressions
                .iter()
                .map(|expression| evaluate(expression, self.env)?.field())
                .collect::<Result<Vec<_>>>()?;
            ensure!(projected == fields, "typed read projections mismatch");
            self.event = Some(read_event(read, true, self.env, produced));
            self.read_index += 1;
            Op::Popeq {
                cached: false,
                result: value,
            }
        } else {
            let checked = checked_cell_operation_record_schema(schema)?;
            record_component_names(read, expressions, schema, &checked)?;
            let (slot, keys) = self
                .previous_index
                .ok_or_else(|| anyhow!("record read lacks a native index"))?;
            ensure!(
                record_schema_at_path(self.plan, *slot, keys.len())? == schema,
                "record read differs from state schema"
            );
            self.materialize()?;
            let stored = read_state_aligned(self.plan, self.read_context(), *slot, keys);
            let value = self.present_or(stored, || {
                aligned_record_value(&checked, &inactive_record_values(&checked)?)
            })?;
            let values = decode_record_value(&checked, &value)?;
            let produced = bind_record_values(read, &checked, &values, self.env)?;
            self.event = Some(read_event(read, true, self.env, produced));
            self.read_index += 1;
            Op::Popeq {
                cached: false,
                result: value,
            }
        })
    }
}
