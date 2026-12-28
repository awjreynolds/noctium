use super::{NativeOp, Operation};
use crate::expression::Expr;
use crate::expression::evaluate::evaluate;
use crate::ledger_schema::trees::{ensure_merkle_tree_depth, ensure_merkle_tree_reset_mode};
use crate::native_state::read::read_state_value;
use crate::native_state::{merkle_tree_default_state, merkle_tree_parts};
use crate::plan::PathPart;
use crate::preparation::ops::{
    append_historic_merkle_root, list_index, merkle_tree_index, native_index, push_last_key,
    push_native_state, state_path,
};
use crate::preparation::reads::bind_context_scalar;
use crate::primitives::field_value;
use crate::root_layout::LogicalDepth;
use crate::value::Value;
use crate::value::encoding::{aligned, aligned_bytes};
use anyhow::{Context, Result, bail, ensure};
use base_crypto::fab::AlignedValue;
use onchain_runtime::ops::Op;
use onchain_runtime::state::StateValue;
use storage::arena::Sp;

impl Operation<'_> {
    pub(super) fn merkle_tree_is_full(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        depth: &u8,
        destination: &str,
    ) -> Result<NativeOp> {
        let historic = ensure_merkle_tree_depth(self.plan, *slot, keys, *depth)?;
        let (index, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        let tree_state = read_state_value(self.plan, self.read_context(), *slot, &values)?;
        let (_, count, _) = merkle_tree_parts(&tree_state, *depth, historic)?;
        let capacity = 1u64 << depth;
        let result = count == capacity;
        self.event = Some(bind_context_scalar(
            self.plan.reads.get(self.read_index),
            self.guard,
            destination,
            true,
            Value::Bool(result),
            self.env,
        )?);
        self.read_index += 1;
        self.program.extend([
            Op::Dup { n: 0 },
            index,
            list_index(1),
            push_native_state(StateValue::Cell(Sp::new(capacity.into())), false)?,
            Op::Lt,
            Op::Neg,
        ]);
        Ok(Op::Popeq {
            cached: true,
            result: result.into(),
        })
    }

    pub(super) fn merkle_tree_check_root(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        depth: &u8,
        expected: &Expr,
        destination: &str,
    ) -> Result<NativeOp> {
        let historic = ensure_merkle_tree_depth(self.plan, *slot, keys, *depth)?;
        let (index, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        let read_context = self.read_context();
        let tree_state = read_state_value(self.plan, read_context, *slot, &values)?;
        let (tree, _, history) = merkle_tree_parts(&tree_state, *depth, historic)?;
        let expected_root = evaluate(expected, self.env)?.field()?;
        let expected_key = field_value(expected_root);
        let result = if let Some(history) = history {
            if let Some(entry) = history.get(&expected_key) {
                ensure!(
                    matches!(*entry, StateValue::Null),
                    "historic MerkleTree root value must be Null"
                );
                true
            } else {
                false
            }
        } else {
            tree.root()
                .context("MerkleTree state has an unrehashed root")?
                .0
                == expected_root
        };
        self.event = Some(bind_context_scalar(
            self.plan.reads.get(self.read_index),
            self.guard,
            destination,
            true,
            Value::Bool(result),
            self.env,
        )?);
        self.read_index += 1;
        self.program.extend([
            Op::Dup { n: 0 },
            index,
            merkle_tree_index(if historic { 2 } else { 0 }, false),
        ]);
        if !historic {
            self.program.push(Op::Root);
        }
        self.program.extend([
            push_native_state(StateValue::Cell(Sp::new(expected_key)), false)?,
            if historic { Op::Member } else { Op::Eq },
        ]);
        Ok(Op::Popeq {
            cached: true,
            result: result.into(),
        })
    }

    pub(super) fn merkle_tree_insert_hash(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        depth: &u8,
        hash: &Expr,
    ) -> Result<NativeOp> {
        let historic = ensure_merkle_tree_depth(self.plan, *slot, keys, *depth)?;
        let (root_index, values) = native_index(self.plan, *slot, keys, true, self.env)?;
        let tree_state = read_state_value(self.plan, self.read_context(), *slot, &values)?;
        let (_, count, _) = merkle_tree_parts(&tree_state, *depth, historic)?;
        let capacity = 1u64 << depth;
        ensure!(count < capacity, "MerkleTree is full");
        let hash = evaluate(hash, self.env)?;
        let Value::Bytes(bytes) = &hash else {
            bail!("MerkleTree inserted hash must be Bytes32")
        };
        ensure!(
            bytes.len() == 32,
            "MerkleTree inserted hash must be Bytes32"
        );
        let aligned_hash = aligned_bytes(&hash)?;
        self.program.extend([
            root_index,
            merkle_tree_index(0, true),
            Op::Dup { n: 2 },
            merkle_tree_index(1, false),
            push_native_state(StateValue::Cell(Sp::new(aligned_hash)), true)?,
            Op::Ins {
                cached: false,
                n: 1,
            },
            Op::Ins { cached: true, n: 1 },
            merkle_tree_index(1, true),
            Op::Addi { immediate: 1 },
        ]);
        if historic {
            self.program.push(Op::Ins { cached: true, n: 1 });
            append_historic_merkle_root(self.program)?;
        }
        self.writes = true;
        Ok(Op::Ins {
            cached: true,
            n: LogicalDepth(keys.len() + 2).physical(self.root_depth)?.0,
        })
    }

    pub(super) fn merkle_tree_insert_hash_index(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        depth: &u8,
        hash: &Expr,
        index: &Expr,
    ) -> Result<NativeOp> {
        let historic = ensure_merkle_tree_depth(self.plan, *slot, keys, *depth)?;
        let (root_index, values) = native_index(self.plan, *slot, keys, true, self.env)?;
        let read_context = self.read_context();
        let tree_state = read_state_value(self.plan, read_context, *slot, &values)?;
        merkle_tree_parts(&tree_state, *depth, historic)?;
        let capacity = 1u64 << depth;

        let index_value = evaluate(index, self.env)?;
        let Value::UInt { number, maximum } = &index_value else {
            bail!("MerkleTree insertion index must be UInt64")
        };
        ensure!(
            *maximum == u64::MAX.into(),
            "MerkleTree insertion index must be UInt64"
        );
        let index_value_u64: u64 = number.clone().try_into()?;
        ensure!(
            index_value_u64 < capacity,
            "MerkleTree insertion index exceeds its capacity"
        );
        let index_value = aligned(&index_value, "u64")?;

        let hash = evaluate(hash, self.env)?;
        let Value::Bytes(ref bytes) = hash else {
            bail!("MerkleTree inserted hash must be Bytes32")
        };
        ensure!(
            bytes.len() == 32,
            "MerkleTree inserted hash must be Bytes32"
        );
        let aligned_hash = aligned_bytes(&hash)?;
        self.program.extend([
            root_index,
            merkle_tree_index(0, true),
            push_native_state(StateValue::Cell(Sp::new(index_value.clone())), false)?,
            push_native_state(StateValue::Cell(Sp::new(aligned_hash)), true)?,
            Op::Ins {
                cached: false,
                n: 2,
            },
            merkle_tree_index(1, true),
            push_native_state(StateValue::Cell(Sp::new(index_value)), false)?,
            Op::Addi { immediate: 1 },
            Op::Dup { n: 1 },
            Op::Dup { n: 1 },
            Op::Lt,
            Op::Branch { skip: 2 },
            Op::Pop,
            Op::Jmp { skip: 2 },
            Op::Swap { n: 0 },
            Op::Pop,
            Op::Ins {
                cached: false,
                n: 1,
            },
        ]);
        if historic {
            append_historic_merkle_root(self.program)?;
        }
        self.writes = true;
        Ok(Op::Ins {
            cached: true,
            n: LogicalDepth(keys.len() + 1 + usize::from(historic))
                .physical(self.root_depth)?
                .0,
        })
    }

    pub(super) fn merkle_tree_reset(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        depth: &u8,
        empty_history: &bool,
    ) -> Result<NativeOp> {
        let historic =
            ensure_merkle_tree_reset_mode(self.plan, *slot, keys, *depth, *empty_history)?;
        let (_, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        push_last_key(self.program, &state_path(self.plan, *slot, &values)?)?;
        self.program.push(push_native_state(
            merkle_tree_default_state(*depth, historic, *empty_history),
            true,
        )?);
        self.writes = true;
        Ok(Op::Ins {
            cached: false,
            n: LogicalDepth(keys.len() + 1).physical(self.root_depth)?.0,
        })
    }

    pub(super) fn merkle_tree_reset_history(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        depth: &u8,
    ) -> Result<NativeOp> {
        ensure!(
            ensure_merkle_tree_depth(self.plan, *slot, keys, *depth)?,
            "resetHistory requires a historic MerkleTree"
        );
        let (root_index, values) = native_index(self.plan, *slot, keys, true, self.env)?;
        let read_context = self.read_context();
        let tree_state = read_state_value(self.plan, read_context, *slot, &values)?;
        merkle_tree_parts(&tree_state, *depth, true)?;
        self.program.extend([
            root_index,
            push_native_state(StateValue::Cell(Sp::new(AlignedValue::from(2u8))), false)?,
            push_native_state(StateValue::Map(Default::default()), true)?,
            Op::Dup { n: 2 },
            merkle_tree_index(0, false),
            Op::Root,
            push_native_state(StateValue::Null, true)?,
        ]);
        self.writes = true;
        Ok(Op::Ins {
            cached: true,
            n: LogicalDepth::tree_reset_history(keys.len())
                .physical(self.root_depth)?
                .0,
        })
    }
}
