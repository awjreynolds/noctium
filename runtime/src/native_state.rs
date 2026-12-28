pub(crate) mod create;
pub(crate) mod read;

use crate::primitives::{Db, field_value};
use crate::value::Value;
use crate::value::encoding::decode_state_cell;
use anyhow::{Context, Result, bail, ensure};
use base_crypto::fab::AlignedValue;
use onchain_runtime::state::StateValue;
use storage::arena::Sp;
use storage::storage::HashMap;
use transient_crypto::curve::Fr;
use transient_crypto::merkle_tree::MerkleTree;

pub(crate) fn merkle_tree_default_state(
    depth: u8,
    historic: bool,
    empty_history: bool,
) -> StateValue<Db> {
    let mut values = vec![
        StateValue::BoundedMerkleTree(MerkleTree::<(), Db>::blank(depth)),
        StateValue::Cell(Sp::new(0u64.into())),
    ];
    if historic {
        let history = if empty_history {
            HashMap::default()
        } else {
            [(field_value(Fr::from(0u64)), StateValue::Null)]
                .into_iter()
                .collect()
        };
        values.push(StateValue::Map(history));
    }
    StateValue::Array(values.into())
}

type HistoricRoots = HashMap<AlignedValue, StateValue<Db>, Db>;

pub(crate) fn merkle_tree_parts(
    state: &StateValue<Db>,
    depth: u8,
    historic: bool,
) -> Result<(&MerkleTree<(), Db>, u64, Option<&HistoricRoots>)> {
    let StateValue::Array(node) = state else {
        bail!("MerkleTree state must be an array");
    };
    ensure!(
        node.len() == 2 + usize::from(historic),
        "MerkleTree state has an invalid shape"
    );
    let Some(StateValue::BoundedMerkleTree(tree)) = node.get(0) else {
        bail!("MerkleTree state is missing its bounded tree");
    };
    ensure!(
        tree.height() == depth,
        "MerkleTree height differs from state schema"
    );
    let Some(StateValue::Cell(count)) = node.get(1) else {
        bail!("MerkleTree state is missing its insertion count");
    };
    let Value::UInt { number, .. } =
        decode_state_cell(count, "UIntRange<18446744073709551616>", "u64")?
    else {
        bail!("MerkleTree count must be UInt64");
    };
    let count: u64 = number.try_into()?;
    ensure!(
        count <= 1u64 << depth,
        "MerkleTree count exceeds its capacity"
    );
    let history = if historic {
        let Some(StateValue::Map(history)) = node.get(2) else {
            bail!("historic MerkleTree state is missing its root map");
        };
        let current = tree
            .root()
            .context("MerkleTree state has an unrehashed root")?
            .0;
        let has_current_root = history
            .get(&field_value(current))
            .is_some_and(|entry| matches!(*entry, StateValue::Null));
        ensure!(
            has_current_root || (history.is_empty() && count == 0 && current == Fr::from(0u64)),
            "historic MerkleTree root map is missing its current root"
        );
        Some(history)
    } else {
        None
    };
    Ok((tree, count, history))
}
pub(crate) fn empty_native_list() -> StateValue<Db> {
    StateValue::Array(
        vec![
            StateValue::Null,
            StateValue::Null,
            StateValue::Cell(Sp::new(0u64.into())),
        ]
        .into(),
    )
}
