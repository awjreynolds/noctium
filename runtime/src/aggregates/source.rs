use super::{LayoutNode, Leaf, MAX_LEAVES, MAX_NODES, Schema, add, curve_source_name, curve_width};
use anyhow::{Result, bail, ensure};
use num_bigint::BigUint;

#[derive(Clone, Debug)]
struct SourceLeaf {
    type_name: String,
    physical_width: usize,
    curve_type: Option<crate::ScalarType>,
}

impl Schema {
    fn source_leaf_specs(&self) -> Result<Vec<SourceLeaf>> {
        let mut pending = vec![self.root];
        let mut result = Vec::new();
        let mut physical_leaves = 0usize;
        let mut append = |type_name: String,
                          physical_width: usize,
                          curve_type: Option<crate::ScalarType>|
         -> Result<()> {
            ensure!(
                result.len() < MAX_LEAVES,
                "aggregate source leaf type limit exceeded"
            );
            physical_leaves = add(physical_leaves, physical_width)?;
            ensure!(
                physical_leaves <= MAX_LEAVES,
                "aggregate leaf type limit exceeded"
            );
            result.push(SourceLeaf {
                type_name,
                physical_width,
                curve_type,
            });
            Ok(())
        };
        while let Some(index) = pending.pop() {
            ensure!(
                pending.len() <= MAX_NODES * 2,
                "aggregate source leaf traversal limit exceeded"
            );
            match &self.nodes[index] {
                LayoutNode::Unit => {}
                LayoutNode::Scalar(Leaf::Native) => append("Native".into(), 1, None)?,
                LayoutNode::Scalar(Leaf::Bool) => append("Bool".into(), 1, None)?,
                LayoutNode::Scalar(Leaf::UInt(maximum)) => append(
                    format!("UIntRange<{}>", maximum + BigUint::from(1u8)),
                    1,
                    None,
                )?,
                LayoutNode::Opaque(crate::ScalarType::OpaqueBytes) => {
                    append("OpaqueBytes".into(), 1, None)?
                }
                LayoutNode::Opaque(crate::ScalarType::OpaqueString) => {
                    append("OpaqueString".into(), 1, None)?
                }
                LayoutNode::Opaque(_) => bail!("unsupported opaque aggregate leaf"),
                LayoutNode::Curve(ty) => {
                    append(curve_source_name(ty)?, curve_width(ty)?, Some(ty.clone()))?;
                }
                LayoutNode::Tuple(items) => pending.extend(items.iter().rev().copied()),
                LayoutNode::Struct { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| field.layout));
                }
                LayoutNode::Vector { length, element } => {
                    for _ in 0..*length {
                        pending.push(*element);
                    }
                }
                LayoutNode::Bytes { length } => {
                    for _ in 0..*length {
                        append("Native".into(), 1, None)?;
                    }
                }
                LayoutNode::Enum { payload, .. } => {
                    for _ in 0..=*payload {
                        append("Native".into(), 1, None)?;
                    }
                }
            }
        }
        ensure!(
            physical_leaves == self.counts().leaves,
            "aggregate source leaf physical count mismatch"
        );
        Ok(result)
    }

    pub(crate) fn source_leaf_types(&self) -> Result<Vec<String>> {
        Ok(self
            .source_leaf_specs()?
            .into_iter()
            .map(|leaf| leaf.type_name)
            .collect())
    }

    pub(crate) fn source_leaf_widths(&self) -> Result<Vec<usize>> {
        Ok(self
            .source_leaf_specs()?
            .into_iter()
            .map(|leaf| leaf.physical_width)
            .collect())
    }

    pub(crate) fn expand_source_leaves_json(
        &self,
        leaves: &[serde_json::Value],
    ) -> Result<Vec<serde_json::Value>> {
        let specs = self.source_leaf_specs()?;
        ensure!(
            leaves.len() == specs.len(),
            "aggregate source leaf count mismatch"
        );
        let mut expanded = Vec::with_capacity(self.counts().leaves);
        for (leaf, spec) in leaves.iter().zip(specs) {
            if let Some(ty) = spec.curve_type {
                ensure!(
                    curve_source_name(&ty)? == spec.type_name,
                    "aggregate curve source type mismatch"
                );
                let value = crate::value::input_value(&spec.type_name, leaf)?;
                let fields = crate::value::encoding::typed_scalar_fields(&value)?;
                ensure!(
                    fields.len() == spec.physical_width,
                    "aggregate curve encoding width mismatch"
                );
                expanded.extend(
                    fields
                        .into_iter()
                        .map(|field| serde_json::Value::String(crate::field_decimal(field))),
                );
            } else {
                ensure!(
                    spec.physical_width == 1,
                    "non-curve source leaf width mismatch"
                );
                if matches!(spec.type_name.as_str(), "OpaqueBytes" | "OpaqueString") {
                    let value = crate::value::input_value(&spec.type_name, leaf)?;
                    expanded.push(value.public_json());
                } else {
                    expanded.push(leaf.clone());
                }
            }
        }
        ensure!(
            expanded.len() == self.counts().leaves,
            "aggregate expanded source leaf count mismatch"
        );
        Ok(expanded)
    }
}
