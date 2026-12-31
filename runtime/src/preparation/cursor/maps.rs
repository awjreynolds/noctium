use super::{NativeOp, Operation};
use crate::expression::Expr;
use crate::ledger_schema::paths::numbered_key;
use crate::ledger_schema::record_values::{aligned_record_value, record_values_from_expressions};
use crate::ledger_schema::records::checked_record_key_schema;
use crate::ledger_schema::trees::validate_map_size_path;
use crate::native_state::read::read_state_value;
use crate::plan::PathPart;
use crate::preparation::ops::{
    aligned_ledger_key, list_index, merkle_tree_index, native_index, push_last_key,
    push_native_state, state_path,
};
use crate::preparation::reads::read_event;
use crate::root_layout::LogicalDepth;
use crate::value::Value;
use crate::value::encoding::stored_alignment;
use anyhow::{Context, Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use onchain_runtime::ops::Op;
use onchain_runtime::state::StateValue;
use serde_json::Value as Json;
use storage::arena::Sp;
use storage::storage::HashMap;

impl Operation<'_> {
    pub(super) fn map_size(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        expression: &Expr,
    ) -> Result<NativeOp> {
        validate_map_size_path(self.plan, *slot, keys.len())?;
        let (index, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing map size read"))?;
        ensure!(
            read.guard.as_ref() == self.guard && read.ty == "UIntRange<18446744073709551616>",
            "map size read schema mismatch"
        );
        ensure!(
            matches!(expression, Expr::Reference { name } if name == &read.name),
            "map size must bind its declared read"
        );
        let stored = read_state_value(self.plan, self.read_context(), *slot, &values);
        let StateValue::Map(ref map) =
            self.present_or(stored, || Ok(StateValue::Map(HashMap::new())))?
        else {
            bail!("size path does not address a map")
        };
        let size = u64::try_from(map.size())?;
        ensure!(
            !self.env.contains_key(&read.name),
            "map size shadows an existing value"
        );
        self.env.insert(
            read.name.clone(),
            Value::UInt {
                number: size.into(),
                maximum: u64::MAX.into(),
            },
        );
        self.event = Some(read_event(read, true, self.env, vec![read.name.clone()]));
        self.read_index += 1;
        self.program.extend([Op::Dup { n: 0 }, index, Op::Size]);
        Ok(Op::Popeq {
            cached: false,
            result: size.into(),
        })
    }

    pub(super) fn map_is_empty(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        destination: &str,
    ) -> Result<NativeOp> {
        validate_map_size_path(self.plan, *slot, keys.len())?;
        let (index, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        let stored = read_state_value(self.plan, self.read_context(), *slot, &values);
        let StateValue::Map(ref map) =
            self.present_or(stored, || Ok(StateValue::Map(HashMap::new())))?
        else {
            bail!("isEmpty path does not address a map")
        };
        let result = map.is_empty();
        let read = self
            .plan
            .reads
            .get(self.read_index)
            .ok_or_else(|| anyhow!("missing map emptiness read"))?;
        ensure!(
            read.name == destination
                && read.ty == "Bool"
                && read.guard.as_ref() == self.guard
                && read.components.is_empty()
                && read.projections.is_none()
                && read.schema.is_none()
                && !self.env.contains_key(destination),
            "map emptiness read schema mismatch"
        );
        self.env.insert(destination.to_owned(), Value::Bool(result));
        self.event = Some(read_event(
            read,
            true,
            self.env,
            vec![destination.to_owned()],
        ));
        self.read_index += 1;
        self.program.extend([
            Op::Dup { n: 0 },
            index,
            Op::Size,
            push_native_state(StateValue::Cell(Sp::new(AlignedValue::from(0u64))), false)?,
            Op::Eq,
        ]);
        Ok(Op::Popeq {
            cached: true,
            result: result.into(),
        })
    }

    pub(super) fn map_remove(&mut self, slot: &u32, keys: &[PathPart]) -> Result<NativeOp> {
        ensure!(!keys.is_empty(), "map removal requires a key");
        let (_, values) = native_index(self.plan, *slot, keys, false, self.env)?;
        push_last_key(self.program, &state_path(self.plan, *slot, &values)?)?;
        self.program.push(Op::Rem { cached: false });
        self.writes = true;
        Ok(Op::Ins {
            cached: false,
            n: LogicalDepth::map_remove(keys.len())
                .physical(self.root_depth)?
                .0,
        })
    }

    pub(super) fn map_remove_record(
        &mut self,
        slot: &u32,
        keys: &[PathPart],
        schema: &Json,
        expressions: &[Expr],
    ) -> Result<NativeOp> {
        let (index, _) = native_index(self.plan, *slot, keys, true, self.env)?;
        let record = checked_record_key_schema(schema)?;
        let fields = record_values_from_expressions(&record, expressions, self.env)?;
        let key = aligned_record_value(&record, &fields)?;
        self.program.extend([
            index,
            push_native_state(StateValue::Cell(Sp::new(key)), false)?,
            Op::Rem { cached: false },
        ]);
        self.writes = true;
        Ok(Op::Ins {
            cached: false,
            n: LogicalDepth(keys.len() + 1).physical(self.root_depth)?.0,
        })
    }

    pub(super) fn numbered_insert(
        &mut self,
        slot: &u32,
        key: &PathPart,
        advance: &bool,
    ) -> Result<NativeOp> {
        let ty = numbered_key(self.plan, *slot)?.context("expected NumberedSet state")?;
        ensure!(
            key.alignment == stored_alignment(&ty).as_ref(),
            "NumberedSet key alignment mismatch"
        );
        let key = aligned_ledger_key(&key.expression, &ty, self.env)?;
        let push = push_native_state(StateValue::Cell(Sp::new(key)), false)?;
        let (root, _) = native_index(self.plan, *slot, &[], true, self.env)?;
        self.program.extend([
            root,
            Op::Dup { n: 0 },
            list_index(1),
            push.clone(),
            Op::Member,
            Op::Branch {
                skip: if *advance { 9 } else { 6 },
            },
            merkle_tree_index(1, true),
            push,
            Op::Dup { n: 3 },
            list_index(0),
            Op::Ins {
                cached: false,
                n: 1,
            },
            Op::Ins { cached: true, n: 1 },
        ]);
        if *advance {
            self.program.extend([
                merkle_tree_index(0, true),
                Op::Addi { immediate: 1 },
                Op::Ins { cached: true, n: 1 },
            ]);
        }
        self.writes = true;
        Ok(Op::Ins {
            cached: true,
            n: LogicalDepth(1).physical(self.root_depth)?.0,
        })
    }
}
