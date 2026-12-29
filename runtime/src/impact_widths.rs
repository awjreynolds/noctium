use crate::ledger_schema::collections::record_removal_key_schema;
use crate::ledger_schema::paths::{
    counter_path_field_count, last_key_field_counts, ledger_key_aligned_field_count, map_key_type,
    numbered_key, path_field_count, path_key_field_counts,
};
use crate::ledger_schema::records::{
    checked_cell_operation_record_schema, checked_list_record_schema, checked_record_key_schema,
    scalar_payload_field_count,
};
use crate::ledger_schema::trees::{
    ensure_merkle_tree_depth, ensure_merkle_tree_reset_mode, list_operation_scalar_type,
    validate_map_size_path,
};
use crate::native_state::merkle_tree_default_state;
use crate::plan::{BalanceComparison, Instruction, Plan};
use crate::value::encoding::{
    byte_alignment_length, stored_alignment, typed_scalar_field_count, typed_scalar_schema_token,
};
use crate::{ScalarType, shielded};
use anyhow::{Context, Result, bail, ensure};
use transient_crypto::repr::FieldRepr;

pub(crate) fn event_payload_length(tag: u8) -> Result<usize> {
    match tag {
        0 => Ok(32),
        1 => Ok(578),
        2 => Ok(81),
        3 => Ok(49),
        4 | 5 => Ok(145),
        6 => Ok(80),
        7 => Ok(113),
        8 | 9 => Ok(0),
        10 => Ok(288),
        _ => bail!("unsupported native event tag"),
    }
}
fn merkle_widths(instruction: &Instruction, plan: &Plan) -> Result<Option<Vec<usize>>> {
    Ok(Some(match instruction {
        Instruction::MerkleTreeIsFull {
            slot, keys, depth, ..
        } => {
            ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
            vec![1, path_field_count(plan, *slot, keys)?, 4, 5, 1, 1, 4]
        }
        Instruction::MerkleTreeCheckRoot {
            slot, keys, depth, ..
        } => {
            let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
            let path = path_field_count(plan, *slot, keys)?;
            if historic {
                vec![1, path, 4, 5, 1, 4]
            } else {
                vec![1, path, 4, 1, 5, 1, 4]
            }
        }
        Instruction::MerkleTreeInsertHash {
            slot, keys, depth, ..
        } => {
            let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
            let path = path_field_count(plan, *slot, keys)?;
            let mut groups = vec![path, 4, 1, 4, 6, 1, 1, 4, 2, 1];
            if historic {
                groups.extend([4, 1, 4, 1, 2, 1, 1]);
            }
            groups
        }
        Instruction::MerkleTreeInsertHashIndex {
            slot, keys, depth, ..
        } => {
            let historic = ensure_merkle_tree_depth(plan, *slot, keys, *depth)?;
            let path = path_field_count(plan, *slot, keys)?;
            let mut groups = vec![path, 4, 5, 6, 1, 4, 5, 2, 1, 1, 1, 2, 1, 2, 1, 1, 1];
            if historic {
                groups.extend([4, 1, 4, 1, 2, 1]);
            }
            groups.push(1);
            groups
        }
        Instruction::MerkleTreeReset {
            slot,
            keys,
            depth,
            empty_history,
        } => {
            let historic =
                ensure_merkle_tree_reset_mode(plan, *slot, keys, *depth, *empty_history)?;
            let default_fields =
                1 + merkle_tree_default_state(*depth, historic, *empty_history).field_size();
            let mut counts = last_key_field_counts(&path_key_field_counts(plan, *slot, keys)?);
            counts.extend([default_fields, 1]);
            counts
        }
        Instruction::MerkleTreeResetHistory { slot, keys, depth } => {
            ensure!(
                ensure_merkle_tree_depth(plan, *slot, keys, *depth)?,
                "resetHistory requires a historic MerkleTree"
            );
            vec![path_field_count(plan, *slot, keys)?, 5, 2, 1, 4, 1, 2, 1]
        }
        _ => return Ok(None),
    }))
}
fn collection_widths(instruction: &Instruction, plan: &Plan) -> Result<Option<Vec<usize>>> {
    Ok(Some(match instruction {
        Instruction::ListLength { slot, keys, .. } => {
            vec![1, path_field_count(plan, *slot, keys)?, 4, 4]
        }
        Instruction::MapSize { slot, keys, .. } => {
            validate_map_size_path(plan, *slot, keys.len())?;
            vec![1, path_field_count(plan, *slot, keys)?, 1, 4]
        }
        Instruction::MapIsEmpty { slot, keys, .. } => {
            validate_map_size_path(plan, *slot, keys.len())?;
            vec![1, path_field_count(plan, *slot, keys)?, 1, 5, 1, 4]
        }

        Instruction::ListHead {
            slot,
            keys,
            schema,
            expressions,
        }
        | Instruction::ListPushFront {
            slot,
            keys,
            schema,
            expressions,
        } => {
            let (popeq_width, push_width) =
                match list_operation_scalar_type(plan, *slot, keys, schema)? {
                    Some(ty) => {
                        ensure!(
                            expressions.len() == 1,
                            "scalar List operation requires one expression"
                        );
                        (
                            list_scalar_popeq_impact_width(&ty),
                            list_scalar_push_impact_width(&ty),
                        )
                    }
                    None => {
                        let parsed = checked_list_record_schema(schema)?;
                        ensure!(
                            expressions.len() == parsed.fields.len(),
                            "list record expression count mismatch"
                        );
                        (parsed.popeq_impact_width(), parsed.push_impact_width())
                    }
                };
            let path = path_field_count(plan, *slot, keys)?;
            if matches!(instruction, Instruction::ListHead { .. }) {
                vec![1, path, 4, popeq_width]
            } else {
                vec![path, 1, 4, 2, push_width + 3, 1, 5, 1, 1, 1, 5, 1, 1]
            }
        }
        Instruction::ListPopFront { slot, keys } => {
            vec![path_field_count(plan, *slot, keys)?, 1, 4, 1, 2, 4, 1]
        }
        Instruction::MapRemove { slot, keys } => {
            ensure!(!keys.is_empty(), "map removal requires a key");
            let mut counts = last_key_field_counts(&path_key_field_counts(plan, *slot, keys)?);
            counts.extend([1, 1]);
            counts
        }
        Instruction::MapRemoveRecord {
            slot,
            keys,
            schema,
            expressions,
        } => {
            let expected = record_removal_key_schema(plan, *slot, keys)?;
            ensure!(
                expected == Some(schema),
                "record key removal differs from state schema"
            );
            let record = checked_record_key_schema(schema)?;
            ensure!(
                expressions.len() == record.fields.len(),
                "record Set key expression count mismatch"
            );
            vec![
                path_field_count(plan, *slot, keys)?,
                record.push_impact_width(),
                1,
                1,
            ]
        }
        Instruction::ListReset { slot, keys } => {
            let mut counts = last_key_field_counts(&path_key_field_counts(plan, *slot, keys)?);
            counts.extend([8, 1]);
            counts
        }
        _ => return Ok(None),
    }))
}
pub(crate) fn impact_field_counts(instruction: &Instruction, plan: &Plan) -> Result<Vec<usize>> {
    if let Some(widths) = merkle_widths(instruction, plan)? {
        return Ok(widths);
    }
    if let Some(widths) = collection_widths(instruction, plan)? {
        return Ok(widths);
    }
    Ok(match instruction {
        Instruction::ClaimContractCall { .. } => vec![1, 4, 1, 1, 11, 2, 2, 1, 1],
        Instruction::ClaimShielded { .. }
        | Instruction::ReceiveShielded { .. }
        | Instruction::SpendShieldedInput { .. }
        | Instruction::OutputShielded { .. } => shielded::CLAIM_FIELD_COUNTS.to_vec(),
        Instruction::MintShielded { .. } | Instruction::MintUnshielded { .. } => {
            MINT_FIELD_COUNTS.to_vec()
        }
        Instruction::IncUnshieldedOutputs { .. } | Instruction::IncUnshieldedInputs { .. } => {
            token_accumulation_fields(11).to_vec()
        }
        Instruction::ClaimUnshieldedCoinSpend { .. } => token_accumulation_fields(19).to_vec(),
        Instruction::RequireContractCaller { .. } => vec![1, 4, 10],
        Instruction::ReadCaller { .. } => vec![1, 4, 1, 1, 5, 1, 2, 5, 1, 2, 2, 1, 13, 12],
        Instruction::ReadContractAddress { .. } => vec![1, 4, 5],
        Instruction::ReadTokenBalance { comparison, .. } => {
            let mut counts = vec![1, 4, 1, 11, 1, 2, 1, 5, 2, 10];
            match comparison {
                None => counts.push(4),
                Some(BalanceComparison::LessThan(_)) => counts.extend([5, 1, 4]),
                Some(BalanceComparison::GreaterThan(_)) => {
                    counts.insert(0, 5);
                    counts.extend([1, 4]);
                }
            }
            counts
        }
        Instruction::EmitEvent { tag, .. } => {
            vec![13 + event_payload_length(*tag)?.div_ceil(31), 1]
        }
        Instruction::BlockTimeCompare { before, .. } => {
            if *before {
                vec![1, 4, 5, 1, 4]
            } else {
                vec![5, 1, 4, 1, 4]
            }
        }
        Instruction::NumberedInsert { slot, key, advance } => {
            let ty = numbered_key(plan, *slot)?.context("expected NumberedSet state")?;
            ensure!(
                key.alignment == stored_alignment(&ty).as_ref(),
                "NumberedSet key alignment mismatch"
            );
            let width = 2 + ledger_key_aligned_field_count(&ty);
            let mut groups = vec![
                path_field_count(plan, *slot, &[])?,
                1,
                4,
                width,
                1,
                2,
                4,
                width,
                1,
                4,
                1,
                1,
            ];
            if *advance {
                groups.extend([4, 2, 1]);
            }
            groups.push(1);
            groups
        }
        Instruction::CounterRaiseTo { slot, keys, .. }
        | Instruction::CounterLowerTo { slot, keys, .. } => {
            vec![
                counter_path_field_count(plan, *slot, keys)?,
                5,
                1,
                1,
                1,
                2,
                1,
                1,
                1,
            ]
        }
        Instruction::CounterLessThan { slot, keys, .. } => {
            vec![1, counter_path_field_count(plan, *slot, keys)?, 5, 1, 4]
        }
        _ => vec![impact_field_count(instruction, plan)?],
    })
}

fn aligned_width(alignment: &str) -> Result<usize> {
    match alignment {
        "field" | "bit" | "u64" | "compress" => Ok(1),
        _ => match byte_alignment_length(alignment)? {
            Some(length) => Ok(length.div_ceil(31)),
            None => bail!("unsupported alignment"),
        },
    }
}
fn push_width(schema: &serde_json::Value, count: usize, storage: bool) -> Result<usize> {
    Ok(if let Some(name) = typed_scalar_schema_token(schema) {
        let ty = ScalarType::parse(name)?;
        ensure!(
            count == typed_scalar_field_count(&ty)?,
            "aligned value expression count mismatch"
        );
        3 + 2 * count
    } else {
        let schema = if storage {
            checked_cell_operation_record_schema(schema)?
        } else {
            checked_record_key_schema(schema)?
        };
        ensure!(
            count == schema.fields.len(),
            "aligned value expression count mismatch"
        );
        schema.push_impact_width()
    })
}
fn pop_width(schema: &serde_json::Value, count: usize) -> Result<usize> {
    Ok(if let Some(name) = typed_scalar_schema_token(schema) {
        let ty = ScalarType::parse(name)?;
        ensure!(
            count == typed_scalar_field_count(&ty)?,
            "aligned value expression count mismatch"
        );
        2 + 2 * count
    } else {
        let schema = checked_cell_operation_record_schema(schema)?;
        ensure!(
            count == schema.fields.len(),
            "aligned value expression count mismatch"
        );
        schema.popeq_impact_width()
    })
}
fn scalar_index_width(plan: &Plan, slot: u32, alignment: &str) -> Result<usize> {
    let key_type = map_key_type(plan, slot)?;
    ensure!(
        alignment == stored_alignment(&key_type).as_ref(),
        "map key alignment mismatch"
    );
    Ok(path_field_count(plan, slot, &[])? + ledger_key_aligned_field_count(&key_type))
}
/// Number of transcript fields in one statically scheduled Impact group.
/// Inactive guarded writes use only this shape metadata, never their payloads.
fn impact_field_count(instruction: &Instruction, plan: &Plan) -> Result<usize> {
    Ok(match instruction {
        Instruction::AddImmediate { .. } | Instruction::SubImmediate { .. } => 2,
        Instruction::ClaimContractCall { .. } => 24,
        Instruction::ClaimShielded { .. }
        | Instruction::ReceiveShielded { .. }
        | Instruction::SpendShieldedInput { .. }
        | Instruction::OutputShielded { .. } => shielded::CLAIM_FIELD_COUNTS.iter().sum(),
        Instruction::MintShielded { .. } | Instruction::MintUnshielded { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::IncUnshieldedOutputs { .. }
        | Instruction::IncUnshieldedInputs { .. }
        | Instruction::ClaimUnshieldedCoinSpend { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::RequireContractCaller { .. } => 15,
        Instruction::ReadCaller { .. } => impact_field_counts(instruction, plan)?.into_iter().sum(),
        Instruction::ReadContractAddress { .. } => 10,
        Instruction::ReadTokenBalance { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::BlockTimeCompare { .. } => 15,
        Instruction::NumberedInsert { .. }
        | Instruction::CounterRaiseTo { .. }
        | Instruction::CounterLowerTo { .. }
        | Instruction::CounterLessThan { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::EmitEvent { .. } => impact_field_counts(instruction, plan)?.into_iter().sum(),
        Instruction::Dup
        | Instruction::Checkpoint
        | Instruction::Member
        | Instruction::Insert { .. }
        | Instruction::New => 1,
        Instruction::Index {
            slot, key: None, ..
        } => path_field_count(plan, *slot, &[])?,
        Instruction::Index {
            slot,
            key: Some(key),
            ..
        } => scalar_index_width(plan, *slot, &key.alignment)?,
        Instruction::IndexPath { slot, keys, .. } => path_field_count(plan, *slot, keys)?,
        Instruction::IndexRecordPath {
            slot,
            schema,
            expressions,
            keys,
        } => {
            let record = checked_record_key_schema(schema)?;
            ensure!(
                expressions.len() == record.fields.len(),
                "record Map index expression count mismatch"
            );
            path_field_count(plan, *slot, keys)? + record.popeq_impact_width() - 1
        }
        Instruction::ListLength { .. }
        | Instruction::MapSize { .. }
        | Instruction::MapIsEmpty { .. }
        | Instruction::MerkleTreeIsFull { .. }
        | Instruction::MerkleTreeCheckRoot { .. }
        | Instruction::MerkleTreeInsertHash { .. }
        | Instruction::MerkleTreeInsertHashIndex { .. }
        | Instruction::MerkleTreeReset { .. }
        | Instruction::MerkleTreeResetHistory { .. }
        | Instruction::ListHead { .. }
        | Instruction::ListPushFront { .. }
        | Instruction::ListPopFront { .. }
        | Instruction::ListReset { .. }
        | Instruction::MapRemove { .. }
        | Instruction::MapRemoveRecord { .. } => {
            impact_field_counts(instruction, plan)?.into_iter().sum()
        }
        Instruction::Push {
            alignment,
            storage: false,
            ..
        } if alignment == "nativeFields" => 7,
        Instruction::Push { alignment, .. } => 4 + aligned_width(alignment)?,
        Instruction::Popeq { alignment, .. } => 3 + aligned_width(alignment)?,

        Instruction::PushFields {
            expressions,
            schema,
            storage,
        } => push_width(schema, expressions.len(), *storage)?,
        Instruction::PopeqFields {
            expressions,
            schema,
        } => pop_width(schema, expressions.len())?,
        Instruction::Guarded { .. } => bail!("nested guarded native operation is unsupported"),
    })
}
const MINT_FIELD_COUNTS: [usize; 16] = [1, 4, 6, 1, 1, 1, 5, 1, 1, 2, 1, 1, 2, 1, 1, 1];

fn token_accumulation_fields(key_push: usize) -> [usize; 16] {
    [1, 4, key_push, 1, 1, 1, 5, 1, 1, 2, 1, 1, 2, 1, 1, 1]
}
fn list_scalar_atom_count(ty: &ScalarType) -> usize {
    match ty {
        ScalarType::JubjubPoint => 2,
        ScalarType::Foreign(ty) => ty.native_type().encoded_len(),
        _ => 1,
    }
}
fn list_scalar_popeq_impact_width(ty: &ScalarType) -> usize {
    2 + list_scalar_atom_count(ty) + scalar_payload_field_count(ty)
}

fn list_scalar_push_impact_width(ty: &ScalarType) -> usize {
    3 + list_scalar_atom_count(ty) + scalar_payload_field_count(ty)
}
