use super::Operation;
use crate::ScalarType;
use crate::amounts::balance_amount;
use crate::expression::Expr;
use crate::expression::evaluate::evaluate;
use crate::ledger_schema::paths::validate_scalar_storage_type;
use crate::ledger_schema::records::{
    checked_cell_operation_record_schema, checked_list_record_schema,
};
use crate::ledger_schema::trees::list_operation_scalar_type;
use crate::ledger_schema::writes::skipped_index_path;
use crate::plan::Instruction;
use crate::plan::PathPart;
use crate::preparation::reads::{
    bind_caller_reads, bind_context_scalar, bind_contract_address, bind_list_scalar_read,
    bind_record_values, consume_contract_caller_reads, read_event, record_component_names,
    validate_byte_read_projections,
};
use crate::value::encoding::{
    byte_alignment_length, typed_scalar_field_count, typed_scalar_fields, typed_scalar_schema_token,
};
use crate::value::{Value, inactive_read_value, record_type_name};
use anyhow::{Result, anyhow, bail, ensure};
use serde_json::Value as Json;

impl Operation<'_> {
    pub(super) fn skip(&mut self, operation: &Instruction, guard: &Expr) -> Result<()> {
        match operation {
            Instruction::RequireContractCaller { .. } => {
                consume_contract_caller_reads(self.plan, &mut self.read_index, Some(guard))?;
            }
            Instruction::ReadCaller {
                present,
                is_contract,
                contract_address,
                user_address,
            } => {
                self.event = Some(bind_caller_reads(
                    self.plan,
                    &mut self.read_index,
                    Some(guard),
                    [present, is_contract, contract_address, user_address],
                    false,
                    None,
                    self.env,
                )?);
            }
            Instruction::ReadContractAddress { destination } => {
                self.skip_address(guard, destination)?;
            }
            Instruction::ReadTokenBalance {
                destination,
                comparison,
                ..
            } => {
                let value = if comparison.is_some() {
                    Value::Bool(false)
                } else {
                    balance_amount(0)
                };
                self.skip_context(guard, destination, value)?;
            }
            Instruction::BlockTimeCompare { destination, .. }
            | Instruction::CounterLessThan { destination, .. }
            | Instruction::MerkleTreeIsFull { destination, .. }
            | Instruction::MerkleTreeCheckRoot { destination, .. } => {
                self.skip_context(guard, destination, Value::Bool(false))?;
            }
            Instruction::Popeq {
                expression,
                alignment,
            } => self.skip_scalar(guard, expression, alignment)?,
            Instruction::PopeqFields {
                expressions,
                schema,
            } => self.skip_fields(guard, expressions, schema)?,
            Instruction::MapIsEmpty { destination, .. } => self.skip_empty(guard, destination)?,
            Instruction::MapSize { expression, .. }
            | Instruction::ListLength { expression, .. } => self.skip_length(guard, expression)?,
            Instruction::ListHead {
                slot,
                keys,
                schema,
                expressions,
            } => self.skip_head(guard, slot, keys, schema, expressions)?,
            Instruction::Guarded { .. } => bail!("nested guarded native operation is unsupported"),
            Instruction::Dup
            | Instruction::Checkpoint
            | Instruction::Index { .. }
            | Instruction::IndexPath { .. }
            | Instruction::IndexRecordPath { .. }
            | Instruction::New
            | Instruction::Push { .. }
            | Instruction::PushFields { .. }
            | Instruction::Member
            | Instruction::Insert { .. }
            | Instruction::MerkleTreeInsertHash { .. }
            | Instruction::MerkleTreeInsertHashIndex { .. }
            | Instruction::MerkleTreeReset { .. }
            | Instruction::MerkleTreeResetHistory { .. }
            | Instruction::ListPushFront { .. }
            | Instruction::ListPopFront { .. }
            | Instruction::MapRemove { .. }
            | Instruction::MapRemoveRecord { .. }
            | Instruction::ListReset { .. }
            | Instruction::AddImmediate { .. }
            | Instruction::SubImmediate { .. }
            | Instruction::ClaimContractCall { .. }
            | Instruction::ClaimShielded { .. }
            | Instruction::MintShielded { .. }
            | Instruction::MintUnshielded { .. }
            | Instruction::IncUnshieldedOutputs { .. }
            | Instruction::IncUnshieldedInputs { .. }
            | Instruction::ClaimUnshieldedCoinSpend { .. }
            | Instruction::ReceiveShielded { .. }
            | Instruction::SpendShieldedInput { .. }
            | Instruction::OutputShielded { .. }
            | Instruction::EmitEvent { .. }
            | Instruction::NumberedInsert { .. }
            | Instruction::CounterRaiseTo { .. }
            | Instruction::CounterLowerTo { .. } => (),
        }
        Ok(())
    }

    fn skip_address(&mut self, guard: &Expr, destination: &str) -> Result<()> {
        self.event = Some(bind_contract_address(
            self.plan.reads.get(self.read_index),
            Some(guard),
            destination,
            None,
            self.env,
        )?);
        self.read_index += 1;
        Ok(())
    }

    fn skip_context(&mut self, guard: &Expr, destination: &str, value: Value) -> Result<()> {
        self.event = Some(bind_context_scalar(
            self.plan.reads.get(self.read_index),
            Some(guard),
            destination,
            false,
            value,
            self.env,
        )?);
        self.read_index += 1;
        Ok(())
    }

    fn skip_scalar(&mut self, guard: &Expr, expression: &Expr, alignment: &str) -> Result<()> {
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing read schema for inactive read"))?;
        ensure!(
            read.guard.as_ref() == Some(guard),
            "inactive read guard differs from the source read schema"
        );
        let read_reference = match expression {
            Expr::Reference { name } => Some(name),
            Expr::Cast { ty, value } if ty == "Native" => match value.as_ref() {
                Expr::Reference { name } => Some(name),
                _ => None,
            },
            _ => None,
        };
        ensure!(
            read_reference == Some(&read.name),
            "inactive read result differs from the source read schema"
        );
        let read_type = ScalarType::parse(&read.ty)?;
        if read_type == ScalarType::OpaqueString {
            ensure!(
                alignment == "compress",
                "OpaqueString read requires Compress alignment"
            );
            let (slot, depth) = skipped_index_path(self.plan, self.index, guard)
                .ok_or_else(|| anyhow!("OpaqueString read has no state path"))?;
            validate_scalar_storage_type(self.plan, slot, depth, &read_type)?;
        }
        if let Some(length) = byte_alignment_length(alignment)? {
            ensure!(
                read_type.bytes_length().or(read_type.stored_width()) == Some(length),
                "inactive byte read alignment mismatch"
            );
            if read_type.bytes_length().is_some() {
                validate_byte_read_projections(read, &read_type)?;
            }
        } else if alignment == "compress" {
            ensure!(
                matches!(
                    read_type,
                    ScalarType::OpaqueBytes | ScalarType::OpaqueString
                ),
                "inactive opaque read alignment mismatch"
            );
        } else {
            ensure!(
                matches!(alignment, "bit" | "u64")
                    || alignment == "field" && read_type.stored_width().is_none(),
                "unsupported inactive read alignment"
            );
        }
        self.read_index += 1;
        self.env
            .insert(read.name.clone(), inactive_read_value(&read.ty)?);
        self.event = Some(read_event(read, false, self.env, vec![read.name.clone()]));
        Ok(())
    }

    fn skip_fields(&mut self, guard: &Expr, expressions: &[Expr], schema: &Json) -> Result<()> {
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing inactive record read schema"))?;
        ensure!(
            read.guard.as_ref() == Some(guard),
            "inactive record read guard mismatch"
        );
        if let Some(name) = typed_scalar_schema_token(schema) {
            let ty = ScalarType::parse(name)?;
            ensure!(
                read.ty == name
                    && read.schema.is_none()
                    && read.components.is_empty()
                    && expressions.len() == typed_scalar_field_count(&ty)?,
                "inactive typed read schema mismatch"
            );
            ensure!(
                !self.env.contains_key(&read.name),
                "typed read shadows an existing value"
            );
            let value = inactive_read_value(&read.ty)?;
            let encoded = typed_scalar_fields(&value)?;
            self.env.insert(read.name.clone(), value);
            let projected = expressions
                .iter()
                .map(|expression| evaluate(expression, self.env)?.field())
                .collect::<Result<Vec<_>>>()?;
            ensure!(
                projected == encoded,
                "inactive typed read projections mismatch"
            );
            self.event = Some(read_event(read, false, self.env, vec![read.name.clone()]));
        } else {
            let checked = checked_cell_operation_record_schema(schema)?;
            record_component_names(read, expressions, schema, &checked)?;
            let defaults = checked
                .fields
                .iter()
                .map(|field| inactive_read_value(record_type_name(&field.ty)?.as_ref()))
                .collect::<Result<Vec<_>>>()?;
            let produced = bind_record_values(read, &checked, &defaults, self.env)?;
            self.event = Some(read_event(read, false, self.env, produced));
        }
        self.read_index += 1;
        Ok(())
    }

    fn skip_empty(&mut self, guard: &Expr, destination: &str) -> Result<()> {
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing inactive map emptiness read"))?;
        ensure!(
            read.name == destination
                && read.ty == "Bool"
                && read.guard.as_ref() == Some(guard)
                && read.components.is_empty()
                && read.projections.is_none()
                && read.schema.is_none()
                && !self.env.contains_key(destination),
            "inactive map emptiness read schema mismatch"
        );
        self.env.insert(destination.to_owned(), Value::Bool(false));
        self.event = Some(read_event(
            read,
            false,
            self.env,
            vec![destination.to_owned()],
        ));
        self.read_index += 1;
        Ok(())
    }

    fn skip_length(&mut self, guard: &Expr, expression: &Expr) -> Result<()> {
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing inactive cardinality read"))?;
        ensure!(
            read.guard.as_ref() == Some(guard) && read.ty == "UIntRange<18446744073709551616>",
            "inactive cardinality read schema mismatch"
        );
        ensure!(
            matches!(expression, Expr::Reference { name } if name == &read.name),
            "List length must bind its declared read"
        );
        ensure!(
            !self.env.contains_key(&read.name),
            "cardinality shadows an existing value"
        );
        self.env
            .insert(read.name.clone(), inactive_read_value(&read.ty)?);
        self.event = Some(read_event(read, false, self.env, vec![read.name.clone()]));
        self.read_index += 1;
        Ok(())
    }

    fn skip_head(
        &mut self,
        guard: &Expr,
        slot: &u32,
        keys: &[PathPart],
        schema: &Json,
        expressions: &[Expr],
    ) -> Result<()> {
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing inactive List head read"))?;
        ensure!(
            read.guard.as_ref() == Some(guard),
            "inactive List head guard mismatch"
        );
        if let Some(ty) = list_operation_scalar_type(self.plan, *slot, keys, schema)? {
            ensure!(
                expressions.len() == 1,
                "scalar List head requires one expression"
            );
            let ty_name = schema
                .as_str()
                .ok_or_else(|| anyhow!("invalid scalar List schema"))?;
            let value = inactive_read_value(ty_name)?;
            ensure!(
                value.scalar_type() == ty,
                "inactive scalar List default type mismatch"
            );
            self.event = Some(bind_list_scalar_read(
                read,
                &expressions[0],
                ty_name,
                Some(guard),
                false,
                value,
                self.env,
            )?);
        } else {
            let checked = checked_list_record_schema(schema)?;
            record_component_names(read, expressions, schema, &checked)?;
            let defaults = checked
                .fields
                .iter()
                .map(|field| inactive_read_value(record_type_name(&field.ty)?.as_ref()))
                .collect::<Result<Vec<_>>>()?;
            let produced = bind_record_values(read, &checked, &defaults, self.env)?;
            self.event = Some(read_event(read, false, self.env, produced));
        }
        self.read_index += 1;
        Ok(())
    }
}
