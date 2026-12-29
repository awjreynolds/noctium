use super::{LayoutNode, Leaf, MAX_NODES, Schema, add};
use anyhow::{Result, bail, ensure};
use num_bigint::BigUint;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum FabHashField {
    Bytes(usize),
    Bool,
    UInt(BigUint),
    EnumTag { id: String, maximum: BigUint },
    Native,
    Curve(crate::ScalarType),
}

impl FabHashField {
    fn alignment_atom_count(&self) -> usize {
        match self {
            Self::Curve(_) => self.encoded_field_count(),
            _ => 1,
        }
    }

    pub(crate) fn encoded_field_count(&self) -> usize {
        match self {
            Self::Bytes(length) => length.div_ceil(31),
            Self::Curve(crate::ScalarType::JubjubScalar) => 1,
            Self::Curve(crate::ScalarType::JubjubPoint) => 2,
            Self::Curve(crate::ScalarType::Foreign(ty)) => ty.native_type().encoded_len(),
            Self::Curve(_) => 0,
            _ => 1,
        }
    }
}

impl Schema {
    fn fab_hash_field(&self, layout: usize) -> Result<FabHashField> {
        match &self.nodes[layout] {
            LayoutNode::Scalar(Leaf::Native) => Ok(FabHashField::Native),
            LayoutNode::Scalar(Leaf::Bool) => Ok(FabHashField::Bool),
            LayoutNode::Scalar(Leaf::UInt(maximum)) => {
                ensure!(
                    maximum.bits() <= crate::scalars::MAX_UINT_BITS as u64,
                    "FAB unsigned field maximum exceeds the supported UInt range"
                );
                Ok(FabHashField::UInt(maximum.clone()))
            }
            LayoutNode::Bytes { length } => {
                ensure!(
                    *length <= crate::scalars::MAX_BYTE_OPERATION_LENGTH,
                    "FAB byte field length is outside the supported range"
                );
                Ok(FabHashField::Bytes(*length))
            }
            LayoutNode::Enum { id, variants, .. } => {
                ensure!(
                    !variants.is_empty()
                        && variants.len() <= 256
                        && variants.iter().all(|variant| variant.fields.is_empty()),
                    "FAB hash supports only one-byte fieldless enums"
                );
                Ok(FabHashField::EnumTag {
                    id: id.clone(),
                    maximum: BigUint::from(variants.len() - 1),
                })
            }
            LayoutNode::Curve(ty) => Ok(FabHashField::Curve(ty.clone())),
            _ => bail!("unsupported FAB hash field layout"),
        }
    }

    /// Flatten a checked structure, tuple, or vector in declaration/index order.
    /// Unit contributes no logical fields.
    pub(crate) fn fab_hash_nested_fields(&self, operand_limit: usize) -> Result<Vec<FabHashField>> {
        let root = &self.nodes[self.root];
        ensure!(
            matches!(
                root,
                LayoutNode::Struct { .. } | LayoutNode::Tuple(_) | LayoutNode::Vector { .. }
            ),
            "FAB hash requires a structure, tuple, or fixed vector"
        );
        let fields = self.collect_fab_hash_fields(operand_limit)?;
        ensure!(
            !fields.is_empty() || matches!(root, LayoutNode::Vector { length: 0, .. }),
            "FAB hash needs at least one field or an empty root vector"
        );
        Ok(fields)
    }

    /// Commitments also admit a single checked FAB leaf at the root.
    pub(crate) fn fab_commit_fields(&self, operand_limit: usize) -> Result<Vec<FabHashField>> {
        match &self.nodes[self.root] {
            LayoutNode::Scalar(_)
            | LayoutNode::Bytes { .. }
            | LayoutNode::Curve(_)
            | LayoutNode::Enum { .. } => self.collect_fab_hash_fields(operand_limit),
            _ => self.fab_hash_nested_fields(operand_limit),
        }
    }

    /// Flatten a checked layout for transient hashing in struct, tuple, and
    /// fixed-vector order. Unit contributes no input fields.
    pub(crate) fn transient_hash_fields(&self) -> Result<Vec<FabHashField>> {
        self.collect_fab_hash_fields(crate::MAX_TRANSIENT_HASH_FIELDS)
    }

    fn collect_fab_hash_fields(&self, operand_limit: usize) -> Result<Vec<FabHashField>> {
        let mut pending = vec![self.root];
        let mut fields = Vec::with_capacity(self.counts().leaves.min(operand_limit));
        let mut encoded_fields = 0usize;
        let mut alignment_atoms = 0usize;
        let mut visited = 0usize;
        while let Some(layout) = pending.pop() {
            visited = add(visited, 1)?;
            ensure!(
                visited <= self.counts().expanded_nodes,
                "FAB hash layout traversal limit exceeded"
            );
            match &self.nodes[layout] {
                LayoutNode::Unit => {}
                LayoutNode::Tuple(items) => pending.extend(items.iter().rev().copied()),
                LayoutNode::Struct { fields, .. } => {
                    pending.extend(fields.iter().rev().map(|field| field.layout));
                }
                LayoutNode::Vector { length, element } => {
                    pending.extend(std::iter::repeat_n(*element, *length));
                }
                _ => {
                    let field = self.fab_hash_field(layout)?;
                    encoded_fields = add(encoded_fields, field.encoded_field_count())?;
                    alignment_atoms = add(alignment_atoms, field.alignment_atom_count())?;
                    ensure!(
                        encoded_fields <= operand_limit,
                        "FAB hash field vector exceeds compiler limit"
                    );
                    ensure!(
                        alignment_atoms <= MAX_NODES,
                        "FAB hash alignment exceeds compiler limit"
                    );
                    fields.push(field);
                }
            }
        }
        Ok(fields)
    }
}
