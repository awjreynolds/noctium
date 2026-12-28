//! The root of a contract state.
//!
//! The ledger's Array holds at most sixteen entries. Compact keeps up to
//! fifteen fields in one Array. Above that it groups the fields in segments of
//! fifteen, with the remainder in the first segment, and groups the segments in
//! the same way until at most fifteen remain. A plan names a field by its
//! declaration index; this module turns that index into the path in the state.

use crate::Db;
use anyhow::{Result, anyhow, bail, ensure};
use base_crypto::fab::AlignedValue;
use onchain_runtime::state::StateValue;

/// Most entries that one Array of the root holds.
pub(crate) const SEGMENT: usize = 15;

/// Most fields of a contract: three levels of segments. The compiler has the same limit.
pub(crate) const MAX_FIELDS: usize = SEGMENT.pow(3);

/// The path of declaration `slot` in a root of `total` declarations.
pub(crate) fn root_path(total: usize, slot: usize) -> Vec<u8> {
    let (mut total, mut slot, mut path) = (total, slot, Vec::new());
    while total > SEGMENT {
        let first = match total % SEGMENT {
            0 => SEGMENT,
            remainder => remainder,
        };
        let (segment, index) = if slot < first {
            (0, slot)
        } else {
            ((slot - first) / SEGMENT + 1, (slot - first) % SEGMENT)
        };
        path.push(index);
        (total, slot) = (total.div_ceil(SEGMENT), segment);
    }
    path.push(slot);
    path.iter()
        .rev()
        .map(|index| u8::try_from(*index).expect("a root index is at most fourteen"))
        .collect()
}

/// The keys that lead from the root Array to declaration `slot`.
pub(crate) fn root_keys(total: usize, slot: usize) -> Result<Vec<AlignedValue>> {
    ensure!(slot < total, "state slot out of range");
    Ok(root_path(total, slot)
        .into_iter()
        .map(AlignedValue::from)
        .collect())
}

/// The number of keys in every root path.
pub(crate) fn root_depth(total: usize) -> usize {
    root_path(total, 0).len()
}

pub(crate) struct LogicalDepth(pub usize);

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct PhysicalDepth(pub u8);

impl LogicalDepth {
    pub(crate) fn list_push(keys: usize) -> Self {
        Self(keys + 2)
    }

    pub(crate) fn map_remove(keys: usize) -> Self {
        Self(keys)
    }

    pub(crate) fn tree_reset_history(keys: usize) -> Self {
        Self(keys + 3)
    }

    pub(crate) fn physical(self, root: usize) -> Result<PhysicalDepth> {
        ensure!(self.0 > 0 && root > 0, "unsupported insertion depth");
        let levels = self.0 + root - 1;
        ensure!(levels < 16, "unsupported insertion depth");
        Ok(PhysicalDepth(levels.try_into()?))
    }
}

#[test]
fn shared_depth_boundaries() {
    use crate::refusal::refused;
    #[derive(serde::Deserialize)]
    struct Case {
        op: String,
        keys: usize,
        fields: usize,
        logical: usize,
        physical: usize,
    }
    let cases: Vec<Case> =
        serde_json::from_str(include_str!("../../tests/boundaries/depth.json")).unwrap();
    assert_eq!(cases.len(), 12);
    for row in cases {
        let logical = match row.op.as_str() {
            "listPushFront" => LogicalDepth::list_push(row.keys),
            "mapRemove" => LogicalDepth::map_remove(row.keys),
            "treeResetHistory" => LogicalDepth::tree_reset_history(row.keys),
            _ => panic!("unknown depth operation"),
        };
        assert_eq!(logical.0, row.logical);
        let physical = logical.physical(root_depth(row.fields));
        if row.physical < 16 {
            assert_eq!(usize::from(physical.unwrap().0), row.physical);
        } else {
            refused(physical, "unsupported insertion depth");
        }
    }
    refused(LogicalDepth(0).physical(2), "unsupported insertion depth");
}

/// Build the root from the fields in declaration order.
pub(crate) fn join_root(fields: Vec<StateValue<Db>>) -> StateValue<Db> {
    let mut fields = fields;
    while fields.len() > SEGMENT {
        let first = match fields.len() % SEGMENT {
            0 => SEGMENT,
            remainder => remainder,
        };
        let later = fields.split_off(first);
        let mut segments = vec![StateValue::Array(fields.into())];
        for segment in later.chunks(SEGMENT) {
            segments.push(StateValue::Array(segment.to_vec().into()));
        }
        fields = segments;
    }
    StateValue::Array(fields.into())
}

/// The fields of a root in declaration order.
pub(crate) fn split_root(root: &StateValue<Db>, total: usize) -> Result<Vec<StateValue<Db>>> {
    let entries = |value: &StateValue<Db>, count: usize| -> Result<Vec<StateValue<Db>>> {
        let StateValue::Array(entries) = value else {
            bail!("contract state root is not an Array")
        };
        ensure!(
            entries.len() == count,
            "contract state root has {} entries, not {count}",
            entries.len()
        );
        Ok(entries.iter_deref().cloned().collect())
    };
    if total <= SEGMENT {
        return entries(root, total);
    }
    let mut fields = Vec::with_capacity(total);
    for (index, segment) in split_root(root, total.div_ceil(SEGMENT))?
        .iter()
        .enumerate()
    {
        let count = match (index, total % SEGMENT) {
            (0, remainder) if remainder != 0 => remainder,
            _ => SEGMENT,
        };
        fields.extend(entries(segment, count)?);
    }
    Ok(fields)
}

/// One field of a root of `total` declarations.
pub(crate) fn root_field(
    root: &StateValue<Db>,
    total: usize,
    slot: usize,
) -> Result<&StateValue<Db>> {
    ensure!(slot < total, "state slot out of range");
    let mut value = root;
    for index in root_path(total, slot) {
        let StateValue::Array(entries) = value else {
            bail!("contract state root is not an Array")
        };
        value = entries
            .get(usize::from(index))
            .ok_or_else(|| anyhow!("state slot out of range"))?;
    }
    Ok(value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field_value;
    use crate::refusal::{refused, refused_in};
    use storage::arena::Sp;
    use transient_crypto::curve::Fr;

    /// Compact's `batch` in determine-ledger-paths.ss: cut the fields in segments from the
    /// end and repeat on the segments while more than fifteen remain.
    fn compact_paths(total: usize) -> Vec<Vec<u8>> {
        #[derive(Clone)]
        enum Node {
            Field(usize),
            Segment(Vec<Node>),
        }
        fn walk(nodes: &[Node], prefix: &[u8], paths: &mut Vec<Vec<u8>>) {
            for (index, node) in nodes.iter().enumerate() {
                let path = [prefix, &[index as u8]].concat();
                match node {
                    Node::Field(field) => {
                        assert_eq!(*field, paths.len());
                        paths.push(path);
                    }
                    Node::Segment(nodes) => walk(nodes, &path, paths),
                }
            }
        }
        let mut nodes = (0..total).map(Node::Field).collect::<Vec<_>>();
        while nodes.len() > SEGMENT {
            let mut segments = nodes.rchunks(SEGMENT).collect::<Vec<_>>();
            segments.reverse();
            nodes = segments
                .into_iter()
                .map(|nodes| Node::Segment(nodes.to_vec()))
                .collect();
        }
        let mut paths = Vec::new();
        walk(&nodes, &[], &mut paths);
        paths
    }

    fn cell(number: usize) -> StateValue<Db> {
        StateValue::Cell(Sp::new(field_value(Fr::from(number as u64))))
    }

    #[test]
    fn root_paths_follow_the_segments_of_compact() {
        assert_eq!(root_path(15, 14), [14]);
        assert_eq!(root_path(16, 0), [0, 0]);
        assert_eq!(root_path(16, 1), [1, 0]);
        assert_eq!(root_path(17, 1), [0, 1]);
        assert_eq!(root_path(30, 15), [1, 0]);
        assert_eq!(root_path(226, 0), [0, 0, 0]);
        for total in [
            1, 2, 15, 16, 17, 30, 31, 32, 225, 226, 227, 240, 241, MAX_FIELDS,
        ] {
            let expected = compact_paths(total);
            let actual = (0..total)
                .map(|slot| root_path(total, slot))
                .collect::<Vec<_>>();
            assert_eq!(actual, expected, "{total} fields");
            assert_eq!(root_depth(total), expected[0].len());
        }
        refused(root_keys(16, 16), "state slot out of range");
    }

    #[test]
    fn a_root_keeps_its_fields_in_declaration_order() {
        for (total, one_more) in [
            (0, "contract state root has 0 entries, not 1"),
            (1, "contract state root has 1 entries, not 2"),
            (15, "contract state root has 15 entries, not 2"),
            (16, "contract state root has 1 entries, not 2"),
            (17, "contract state root has 2 entries, not 3"),
            (30, "contract state root has 2 entries, not 3"),
            (31, "contract state root has 1 entries, not 2"),
            (225, "contract state root has 15 entries, not 2"),
            (226, "contract state root has 1 entries, not 2"),
            (241, "contract state root has 1 entries, not 2"),
        ] {
            let fields = (0..total).map(cell).collect::<Vec<_>>();
            let root = join_root(fields.clone());
            assert_eq!(split_root(&root, total).unwrap(), fields);
            for (slot, field) in fields.iter().enumerate() {
                assert_eq!(root_field(&root, total, slot).unwrap(), field);
            }
            refused_in(total, split_root(&root, total + 1), one_more);
            refused_in(
                total,
                root_field(&root, total, total),
                "state slot out of range",
            );
        }
    }

    #[test]
    fn a_flat_root_above_fifteen_fields_is_refused() {
        let flat = StateValue::Array((0..16).map(cell).collect::<Vec<_>>().into());
        refused(
            split_root(&flat, 16),
            "contract state root has 16 entries, not 2",
        );
        refused(
            root_field(&flat, 16, 3),
            "contract state root is not an Array",
        );
    }
}
