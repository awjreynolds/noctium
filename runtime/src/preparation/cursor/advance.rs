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
            replay: self.replay,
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
            absent: false,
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
            if step.absent {
                self.mutation_boundary = step.program.len();
                step.materialized_prefix = self.mutation_boundary;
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
        ($($variant:ident $({$($field:ident),+})? => $call:expr,)+) => {
            match instruction {
                $(Instruction::$variant $({$($field),+})? => $call,)+
                Instruction::Guarded { .. } => bail!("nested guarded native operation is unsupported"),
            }
        };
    }
    operations! {
        Dup => step.dup(),
        Checkpoint => step.checkpoint(),
        Index { slot, push_path, key } => step.index(slot, push_path, key),
        IndexPath { slot, push_path, keys } => step.index_path(slot, push_path, keys),
        IndexRecordPath { slot, schema, expressions, keys } =>
            step.index_record_path(slot, schema, expressions, keys),
        New => step.new_value(),
        Push { storage, expression, alignment } => step.push_value(storage, expression, alignment),
        PushFields { storage, expressions, schema } =>
            step.push_fields(storage, expressions, schema),
        Popeq { expression, alignment } => step.popeq(expression, alignment),
        PopeqFields { expressions, schema } => step.popeq_fields(expressions, schema),
        Member => step.member(),
        Insert { n } => step.insert_value(n),
        ListLength { slot, keys, expression } => step.list_length(slot, keys, expression),
        MapSize { slot, keys, expression } => step.map_size(slot, keys, expression),
        MapIsEmpty { slot, keys, destination } => step.map_is_empty(slot, keys, destination),
        MerkleTreeIsFull { slot, keys, depth, destination } =>
            step.merkle_tree_is_full(slot, keys, depth, destination),
        MerkleTreeCheckRoot { slot, keys, depth, expected, destination } =>
            step.merkle_tree_check_root(slot, keys, depth, expected, destination),
        MerkleTreeInsertHash { slot, keys, depth, hash } =>
            step.merkle_tree_insert_hash(slot, keys, depth, hash),
        MerkleTreeInsertHashIndex { slot, keys, depth, hash, index } =>
            step.merkle_tree_insert_hash_index(slot, keys, depth, hash, index),
        MerkleTreeReset { slot, keys, depth, empty_history } =>
            step.merkle_tree_reset(slot, keys, depth, empty_history),
        MerkleTreeResetHistory { slot, keys, depth } =>
            step.merkle_tree_reset_history(slot, keys, depth),
        ListHead { slot, keys, schema, expressions } =>
            step.list_head(slot, keys, schema, expressions),
        ListPushFront { slot, keys, schema, expressions } =>
            step.list_push_front(slot, keys, schema, expressions),
        ListPopFront { slot, keys } => step.list_pop_front(slot, keys),
        MapRemove { slot, keys } => step.map_remove(slot, keys),
        MapRemoveRecord { slot, keys, schema, expressions } =>
            step.map_remove_record(slot, keys, schema, expressions),
        ListReset { slot, keys } => step.list_reset(slot, keys),
        AddImmediate { amount } => step.add_immediate(amount),
        SubImmediate { amount } => step.sub_immediate(amount),
        ClaimContractCall { address, entry_point_hash, commitment } =>
            step.claim_contract_call(address, entry_point_hash, commitment),
        ClaimShielded { kind, digest } => step.claim_shielded(kind, digest),
        MintShielded { domain, amount } => step.mint_shielded(domain, amount),
        MintUnshielded { domain, amount } => step.mint_unshielded(domain, amount),
        IncUnshieldedOutputs { color, amount, is_unshielded } =>
            step.inc_unshielded_outputs(color, amount, is_unshielded),
        IncUnshieldedInputs { color, amount, is_unshielded } =>
            step.inc_unshielded_inputs(color, amount, is_unshielded),
        ClaimUnshieldedCoinSpend { color, amount, is_unshielded, is_contract, recipient } =>
            step.claim_unshielded_coin_spend(color, amount, is_unshielded, is_contract, recipient),
        ReceiveShielded { nonce, color, amount, commitment } =>
            step.receive_shielded(nonce, color, amount, commitment),
        SpendShieldedInput { nonce, color, amount, nullifier } =>
            step.spend_shielded_input(nonce, color, amount, nullifier),
        OutputShielded { nonce, color, amount, is_contract, recipient, commitment } =>
            step.output_shielded(nonce, color, amount, is_contract, recipient, commitment),
        RequireContractCaller { address } => step.require_contract_caller(address),
        ReadCaller { present, is_contract, contract_address, user_address } =>
            step.read_caller(present, is_contract, contract_address, user_address),
        ReadContractAddress { destination } => step.read_contract_address(destination),
        ReadTokenBalance { destination, color, is_unshielded, comparison } =>
            step.read_token_balance(destination, color, is_unshielded, comparison),
        EmitEvent { tag, payload } => step.emit_event(tag, payload),
        BlockTimeCompare { destination, before, deadline } =>
            step.block_time_compare(destination, before, deadline),
        NumberedInsert { slot, key, advance } => step.numbered_insert(slot, key, advance),
        CounterRaiseTo { slot, keys, threshold } => step.counter_raise_to(slot, keys, threshold),
        CounterLowerTo { slot, keys, threshold } => step.counter_lower_to(slot, keys, threshold),
        CounterLessThan { slot, keys, threshold, destination } =>
            step.counter_less_than(slot, keys, threshold, destination),
    }
}
