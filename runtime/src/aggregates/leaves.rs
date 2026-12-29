use super::{LayoutNode, Leaf, MAX_LEAVES, MAX_NODES, Schema, curve_width};
use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigUint;

impl Schema {
    pub fn native_field_only(&self) -> bool {
        self.nodes.iter().all(|node| {
            matches!(
                node,
                LayoutNode::Scalar(Leaf::Native)
                    | LayoutNode::Tuple(_)
                    | LayoutNode::Struct { .. }
                    | LayoutNode::Vector { .. }
            )
        })
    }

    pub fn leaf_types(&self) -> Result<Vec<String>> {
        let mut pending = vec![self.root];
        let mut result = Vec::with_capacity(self.counts().leaves);
        while let Some(index) = pending.pop() {
            ensure!(
                pending.len() <= MAX_NODES * 2,
                "aggregate type traversal limit exceeded"
            );
            match &self.nodes[index] {
                LayoutNode::Unit => {}
                LayoutNode::Scalar(Leaf::Native) => result.push("Native".to_owned()),
                LayoutNode::Scalar(Leaf::Bool) => result.push("Bool".to_owned()),
                LayoutNode::Scalar(Leaf::UInt(maximum)) => {
                    result.push(format!("UIntRange<{}>", maximum + BigUint::from(1u8)))
                }
                LayoutNode::Opaque(crate::ScalarType::OpaqueBytes) => {
                    result.push("OpaqueBytes".to_owned())
                }
                LayoutNode::Opaque(crate::ScalarType::OpaqueString) => {
                    result.push("OpaqueString".to_owned())
                }
                LayoutNode::Opaque(_) => bail!("unsupported opaque aggregate leaf"),
                LayoutNode::Curve(ty) => {
                    result.extend(std::iter::repeat_n("Native".to_owned(), curve_width(ty)?));
                }
                LayoutNode::Tuple(items) => pending.extend(items.iter().rev().copied()),
                LayoutNode::Struct { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| field.layout));
                }
                LayoutNode::Vector { length, element } => {
                    ensure!(
                        *length <= MAX_LEAVES,
                        "aggregate vector leaf limit exceeded"
                    );
                    for _ in 0..*length {
                        pending.push(*element);
                    }
                }
                LayoutNode::Bytes { length } => {
                    ensure!(
                        result
                            .len()
                            .checked_add(*length)
                            .is_some_and(|count| count <= MAX_LEAVES),
                        "aggregate leaf type limit exceeded"
                    );
                    result.extend(std::iter::repeat_n("Native".to_owned(), *length));
                }
                LayoutNode::Enum { payload, .. } => {
                    ensure!(
                        result
                            .len()
                            .checked_add(1 + *payload)
                            .is_some_and(|count| count <= MAX_LEAVES),
                        "aggregate leaf type limit exceeded"
                    );
                    result.extend(std::iter::repeat_n("Native".to_owned(), 1 + *payload));
                }
            }
            ensure!(
                result.len() <= MAX_LEAVES,
                "aggregate leaf type limit exceeded"
            );
        }
        ensure!(
            result.len() == self.counts().leaves,
            "aggregate leaf type count mismatch"
        );
        Ok(result)
    }

    /// Ensure a constructor Composite uses a named record root and only nested
    /// records, tuples, and scalar Native, Bool, or UInt leaves.
    pub fn validate_constructor_schema(&self) -> Result<()> {
        ensure!(
            matches!(&self.nodes[self.root], LayoutNode::Struct { .. }),
            "constructor Composite schema requires a struct root"
        );
        let mut pending = vec![self.root];
        while let Some(index) = pending.pop() {
            ensure!(
                pending.len() <= MAX_NODES * 2,
                "constructor Composite schema traversal limit exceeded"
            );
            match &self.nodes[index] {
                LayoutNode::Scalar(Leaf::Native | Leaf::Bool | Leaf::UInt(_)) => {}
                LayoutNode::Tuple(items) => pending.extend(items.iter().rev().copied()),
                LayoutNode::Struct { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| field.layout));
                }
                _ => bail!(
                    "constructor Composite schema supports only nested records, tuples, and Native, Bool, or UInt leaves"
                ),
            }
        }
        Ok(())
    }

    pub(crate) fn byte_leaf_ranges(&self) -> Result<Vec<(usize, usize)>> {
        let mut pending = vec![(self.root, 0usize)];
        let mut ranges = Vec::new();
        let mut visits = 0usize;
        while let Some((index, offset)) = pending.pop() {
            visits = visits
                .checked_add(1)
                .ok_or_else(|| anyhow!("aggregate byte path count overflow"))?;
            ensure!(
                visits <= MAX_NODES * 4,
                "aggregate byte path traversal limit exceeded"
            );
            match &self.nodes[index] {
                LayoutNode::Bytes { length } => {
                    if *length != 0 {
                        ranges.push((offset, *length));
                    }
                }
                LayoutNode::Tuple(items) => {
                    let mut child_offsets = Vec::with_capacity(items.len());
                    let mut current = offset;
                    for item in items {
                        child_offsets.push((*item, current));
                        current = current
                            .checked_add(self.measures[*item].leaves)
                            .ok_or_else(|| anyhow!("aggregate byte offset overflow"))?;
                    }
                    pending.extend(child_offsets.into_iter().rev());
                }
                LayoutNode::Struct { fields, .. } => {
                    let mut child_offsets = Vec::with_capacity(fields.len());
                    let mut current = offset;
                    for field in fields {
                        child_offsets.push((field.layout, current));
                        current = current
                            .checked_add(self.measures[field.layout].leaves)
                            .ok_or_else(|| anyhow!("aggregate byte offset overflow"))?;
                    }
                    pending.extend(child_offsets.into_iter().rev());
                }
                LayoutNode::Vector { length, element } => {
                    ensure!(
                        *length <= MAX_LEAVES,
                        "aggregate byte vector path limit exceeded"
                    );
                    let width = self.measures[*element].leaves;
                    for item in (0..*length).rev() {
                        let relative = item
                            .checked_mul(width)
                            .ok_or_else(|| anyhow!("aggregate byte vector offset overflow"))?;
                        pending.push((
                            *element,
                            offset
                                .checked_add(relative)
                                .ok_or_else(|| anyhow!("aggregate byte vector offset overflow"))?,
                        ));
                    }
                }
                _ => {}
            }
        }
        ranges.sort_unstable_by_key(|range| range.0);
        Ok(ranges)
    }
}
