use super::{NativeOp, Operation, PreparationCursor, PreparationStep};
use crate::expression::evaluate::evaluate;
use crate::impact_widths::impact_field_counts;
use crate::ledger_schema::paths::{last_key_field_counts, path_key_field_counts};
use crate::ledger_schema::writes::root_write_slot;
use crate::plan::{Instruction, unguarded_operation};
use crate::preparation::probe::validate_guarded_shape;
use crate::root_layout::root_depth;
use anyhow::{Result, bail};

impl PreparationCursor {
    /// Advance one plan operation or report a preparation error.
    pub(super) fn execute_next(&mut self) -> Result<PreparationStep> {
        let index = self.next_operation;
        let previous = self.previous_index.take();
        let (instruction, guard) = unguarded_operation(&self.plan.operations[index]);
        let mut step = Operation {
            plan: &self.plan,
            env: &mut self.env,
            context: &self.context,
            prefix_context: &mut self.prefix_context,
            cost: &self.params.cost_model.runtime_cost_model,
            program: &mut self.program,
            shielded_actions: &mut self.shielded_actions,
            index,
            guard,
            previous_index: previous.as_ref(),
            current_index: None,
            event: None,
            root_depth: root_depth(self.plan.state.len()),
            read_index: self.read_index,
            materialized_prefix: self.materialized_prefix,
            mutation_boundary: self.mutation_boundary,
            member_result_pending: self.member_result_pending,
            has_written: self.has_written,
            has_block_time: self.has_block_time,
            writes: false,
        };
        let active = step.guarded(instruction, &mut self.activity_schedule)?;
        if active {
            let start = step.program.len();
            if needs_prefix(instruction) {
                step.materialize()?;
            }
            let op = dispatch(&mut step, instruction)?;
            step.program.push(op);
            self.activity_schedule
                .extend(std::iter::repeat_n(None, step.program.len() - start));
            self.member_result_pending = matches!(instruction, Instruction::Member);
            if step.writes {
                self.mutation_boundary = step.program.len();
                self.has_written = true;
            }
        }
        self.next_operation += 1;
        self.read_index = step.read_index;
        self.materialized_prefix = step.materialized_prefix;
        let read = step.event;
        self.previous_index = if active { step.current_index } else { previous };
        Ok(PreparationStep::Operation { index, read })
    }
}

impl Operation<'_> {
    fn guarded(
        &mut self,
        instruction: &Instruction,
        schedule: &mut Vec<Option<usize>>,
    ) -> Result<bool> {
        let Some(guard) = self.guard else {
            return Ok(true);
        };
        validate_guarded_shape(instruction)?;
        if evaluate(guard, self.env)?.boolean()? {
            return Ok(true);
        }
        let counts = match root_write_slot(self.plan, self.index) {
            Some(slot) => last_key_field_counts(&path_key_field_counts(self.plan, slot, &[])?),
            None => impact_field_counts(instruction, self.plan)?,
        };
        schedule.extend(counts.into_iter().map(Some));
        self.skip(instruction, guard)?;
        Ok(false)
    }
}

fn needs_prefix(instruction: &Instruction) -> bool {
    matches!(
        instruction,
        Instruction::ListLength { .. }
            | Instruction::MapSize { .. }
            | Instruction::MapIsEmpty { .. }
            | Instruction::ListHead { .. }
            | Instruction::ListPushFront { .. }
            | Instruction::ListPopFront { .. }
            | Instruction::NumberedInsert { .. }
            | Instruction::CounterRaiseTo { .. }
            | Instruction::CounterLowerTo { .. }
            | Instruction::ListReset { .. }
            | Instruction::MerkleTreeIsFull { .. }
            | Instruction::MerkleTreeCheckRoot { .. }
            | Instruction::MerkleTreeInsertHash { .. }
            | Instruction::MerkleTreeInsertHashIndex { .. }
            | Instruction::MerkleTreeResetHistory { .. }
    )
}

fn dispatch(step: &mut Operation<'_>, instruction: &Instruction) -> Result<NativeOp> {
    macro_rules! operations {
        ($($variant:ident $( { $($field:ident),+ } )? => $handler:ident),+ $(,)?) => {
            match instruction {
                Instruction::Guarded { .. } => bail!("nested guarded native operation is unsupported"),
                $(Instruction::$variant $( { $($field),+ } )? => step.$handler($($($field),+)?)),+
            }
        };
    }
    operations! {
        Dup => dup,
        Checkpoint => checkpoint,
        Index { slot, push_path, key } => index,
        IndexPath { slot, push_path, keys } => index_path,
        IndexRecordPath { slot, schema, expressions, keys } => index_record_path,
        New => new_value,
        Push { storage, expression, alignment } => push_value,
        PushFields { storage, expressions, schema } => push_fields,
        Popeq { expression, alignment } => popeq,
        PopeqFields { expressions, schema } => popeq_fields,
        Member => member,
        Insert { n } => insert_value,
        ListLength { slot, keys, expression } => list_length,
        MapSize { slot, keys, expression } => map_size,
        MapIsEmpty { slot, keys, destination } => map_is_empty,
        MerkleTreeIsFull { slot, keys, depth, destination } => merkle_tree_is_full,
        MerkleTreeCheckRoot { slot, keys, depth, expected, destination } => merkle_tree_check_root,
        MerkleTreeInsertHash { slot, keys, depth, hash } => merkle_tree_insert_hash,
        MerkleTreeInsertHashIndex { slot, keys, depth, hash, index } => merkle_tree_insert_hash_index,
        MerkleTreeReset { slot, keys, depth, empty_history } => merkle_tree_reset,
        MerkleTreeResetHistory { slot, keys, depth } => merkle_tree_reset_history,
        ListHead { slot, keys, schema, expressions } => list_head,
        ListPushFront { slot, keys, schema, expressions } => list_push_front,
        ListPopFront { slot, keys } => list_pop_front,
        MapRemove { slot, keys } => map_remove,
        MapRemoveRecord { slot, keys, schema, expressions } => map_remove_record,
        ListReset { slot, keys } => list_reset,
        AddImmediate { amount } => add_immediate,
        SubImmediate { amount } => sub_immediate,
        ClaimContractCall { address, entry_point_hash, commitment } => claim_contract_call,
        ClaimShielded { kind, digest } => claim_shielded,
        MintShielded { domain, amount } => mint_shielded,
        MintUnshielded { domain, amount } => mint_unshielded,
        IncUnshieldedOutputs { color, amount, is_unshielded } => inc_unshielded_outputs,
        IncUnshieldedInputs { color, amount, is_unshielded } => inc_unshielded_inputs,
        ClaimUnshieldedCoinSpend { color, amount, is_unshielded, is_contract, recipient } => claim_unshielded_coin_spend,
        ReceiveShielded { nonce, color, amount, commitment } => receive_shielded,
        SpendShieldedInput { nonce, color, amount, nullifier } => spend_shielded_input,
        OutputShielded { nonce, color, amount, is_contract, recipient, commitment } => output_shielded,
        RequireContractCaller { address } => require_contract_caller,
        ReadCaller { present, is_contract, contract_address, user_address } => read_caller,
        ReadContractAddress { destination } => read_contract_address,
        ReadTokenBalance { destination, color, is_unshielded, comparison } => read_token_balance,
        EmitEvent { tag, payload } => emit_event,
        BlockTimeCompare { destination, before, deadline } => block_time_compare,
        NumberedInsert { slot, key, advance } => numbered_insert,
        CounterRaiseTo { slot, keys, threshold } => counter_raise_to,
        CounterLowerTo { slot, keys, threshold } => counter_lower_to,
        CounterLessThan { slot, keys, threshold, destination } => counter_less_than,
    }
}
