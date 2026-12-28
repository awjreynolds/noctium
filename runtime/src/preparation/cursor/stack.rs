use super::{NativeOp, Operation};
use crate::ScalarType;
use crate::expression::Expr;
use crate::expression::evaluate::evaluate;
use crate::ledger_schema::paths::{
    foreign_key_projection, map_key_type, projected_key_type, validate_ledger_key_value,
};
use crate::ledger_schema::record_values::{aligned_record_value, record_values_from_expressions};
use crate::ledger_schema::records::{
    checked_cell_operation_record_schema, checked_record_key_schema,
};
use crate::ledger_schema::writes::{
    inserts_named_field, opaque_compressed_storage_path, root_cell_type, root_write_slot,
    validate_root_cell_write,
};
use crate::plan::PathPart;
use crate::preparation::ops::{
    aligned_ledger_key, native_index, path_index, push_last_key, push_native_state, state_path,
};
use crate::root_layout::LogicalDepth;
use crate::value::encoding::{
    aligned, aligned_storage_cell, decode_typed_scalar, stored_alignment, typed_scalar_field_count,
    typed_scalar_schema_token,
};
use crate::value::{Value, validate_storage_scalar_type};
use anyhow::{Context, Result, anyhow, ensure};
use onchain_runtime::ops::Op;
use onchain_runtime::state::StateValue;
use serde_json::Value as Json;
use storage::arena::Sp;

impl Operation<'_> {
    pub(super) fn dup(&mut self) -> Result<NativeOp> {
        Ok(Op::Dup { n: 0 })
    }

    pub(super) fn checkpoint(&mut self) -> Result<NativeOp> {
        Ok(Op::Ckpt)
    }

    pub(super) fn index(
        &mut self,
        slot: &u32,
        push_path: &bool,
        key: &Option<PathPart>,
    ) -> Result<NativeOp> {
        let map_key = key
            .as_ref()
            .map(|key| {
                let key_type = map_key_type(self.plan, *slot)?;
                ensure!(
                    key.alignment == stored_alignment(&key_type).as_ref(),
                    "map key alignment mismatch"
                );
                aligned_ledger_key(&key.expression, &key_type, self.env)
            })
            .transpose()?;
        let values = map_key.into_iter().collect::<Vec<_>>();
        let index = path_index(&state_path(self.plan, *slot, &values)?, *push_path)?;
        self.current_index = Some((*slot, values));
        Ok(index)
    }

    pub(super) fn index_path(
        &mut self,
        slot: &u32,
        push_path: &bool,
        keys: &[PathPart],
    ) -> Result<NativeOp> {
        let (op, values) = native_index(self.plan, *slot, keys, *push_path, self.env)?;
        self.current_index = Some((*slot, values));
        Ok(op)
    }

    pub(super) fn index_record_path(
        &mut self,
        slot: &u32,
        schema: &Json,
        expressions: &[Expr],
        keys: &[PathPart],
    ) -> Result<NativeOp> {
        let record = checked_record_key_schema(schema)?;
        let fields = record_values_from_expressions(&record, expressions, self.env)?;
        let key = aligned_record_value(&record, &fields)?;
        let (_, mut values) = native_index(self.plan, *slot, keys, false, self.env)?;
        values.push(key);
        let index = path_index(&state_path(self.plan, *slot, &values)?, false)?;
        self.current_index = Some((*slot, values));
        Ok(index)
    }

    pub(super) fn new_value(&mut self) -> Result<NativeOp> {
        Ok(Op::New)
    }

    pub(super) fn push_value(
        &mut self,
        storage: &bool,
        expression: &Expr,
        alignment: &str,
    ) -> Result<NativeOp> {
        Ok(
            if !*storage
                && let Some((slot, parents)) = self.previous_index
                && let Some(ty) = projected_key_type(self.plan, *slot, parents.len())?
            {
                let key = aligned_ledger_key(expression, &ty, self.env)?;
                push_native_state(StateValue::Cell(Sp::new(key)), false)?
            } else {
                let value = evaluate(expression, self.env)?;
                if *storage {
                    validate_storage_scalar_type(&value.scalar_type())?;
                    validate_root_cell_write(self.plan, self.index, self.guard, alignment)?;
                }
                if *storage && matches!(&value, Value::OpaqueBytes(_) | Value::OpaqueString(_)) {
                    let ty = value.scalar_type();
                    opaque_compressed_storage_path(self.plan, self.index, self.guard, &ty)?;
                }
                ensure!(
                    !matches!(&value, Value::Foreign(_)),
                    "foreign pushes require a typed field schema"
                );
                if let Some(slot) = root_write_slot(self.plan, self.index) {
                    push_last_key(self.program, &state_path(self.plan, slot, &[])?)?;
                    self.program.pop().context("a pushed root key")?
                } else {
                    Op::Push {
                        storage: *storage,
                        value: StateValue::Cell(Sp::new(aligned(&value, alignment)?))
                            .try_into_checked()
                            .map_err(|_| anyhow!("invalid native pushed value"))?,
                    }
                }
            },
        )
    }

    pub(super) fn push_fields(
        &mut self,
        storage: &bool,
        expressions: &[Expr],
        schema: &Json,
    ) -> Result<NativeOp> {
        Ok(if let Some(name) = typed_scalar_schema_token(schema) {
            let ty = ScalarType::parse(name)?;
            if *storage {
                let declared = root_cell_type(self.plan, self.index, self.guard)?;
                ensure!(
                    declared.is_none_or(|declared| declared == ty),
                    "Cell write type differs from the declared type"
                );
            }
            ensure!(
                expressions.len() == typed_scalar_field_count(&ty)?,
                "typed storage field count mismatch"
            );
            let value = {
                if !*storage && matches!(&ty, ScalarType::Foreign(_)) {
                    let value = evaluate(foreign_key_projection(expressions, &ty)?, self.env)?;
                    validate_ledger_key_value(&ty, &value)?;
                    value
                } else {
                    let fields = expressions
                        .iter()
                        .map(|expression| evaluate(expression, self.env)?.field())
                        .collect::<Result<Vec<_>>>()?;
                    decode_typed_scalar(&ty, &fields)?
                }
            };
            Op::Push {
                storage: *storage,
                value: StateValue::Cell(Sp::new(aligned_storage_cell(&value)?))
                    .try_into_checked()
                    .map_err(|_| anyhow!("invalid typed storage value"))?,
            }
        } else {
            let schema = if *storage {
                checked_cell_operation_record_schema(schema)?
            } else {
                checked_record_key_schema(schema)?
            };
            let fields = record_values_from_expressions(&schema, expressions, self.env)?;
            Op::Push {
                storage: *storage,
                value: StateValue::Cell(Sp::new(aligned_record_value(&schema, &fields)?))
                    .try_into_checked()
                    .map_err(|_| anyhow!("invalid record value"))?,
            }
        })
    }

    pub(super) fn member(&mut self) -> Result<NativeOp> {
        Ok(Op::Member)
    }

    pub(super) fn insert_value(&mut self, n: &u8) -> Result<NativeOp> {
        self.writes = true;
        ensure!(
            *n != 1 || inserts_named_field(self.plan, self.index),
            "a root write does not start with its slot"
        );
        let levels = LogicalDepth(usize::from(*n)).physical(self.root_depth)?;
        Ok(Op::Ins {
            cached: false,
            n: levels.0,
        })
    }
}
