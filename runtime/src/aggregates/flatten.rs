use super::json::{JsonNode, JsonTree};
use super::{
    Field, LayoutNode, Leaf, Schema, curve_source_name, curve_width, decimal, scalar_maximum,
};
use anyhow::{Result, anyhow, bail, ensure};
use num_bigint::BigUint;
use std::collections::BTreeMap;

fn curve_from_tree(tree: &JsonTree, raw: usize, ty: &crate::ScalarType) -> Result<Vec<BigUint>> {
    let value = match ty {
        crate::ScalarType::JubjubScalar => {
            tree.exact(raw, &["kind", "value"])?;
            ensure!(
                tree.text(raw, "kind")? == "jubjubScalar",
                "aggregate curve value type mismatch"
            );
            serde_json::json!({"kind":"jubjubScalar","value":tree.text(raw, "value")?})
        }
        crate::ScalarType::JubjubPoint => {
            tree.exact(raw, &["kind", "x", "y"])?;
            ensure!(
                tree.text(raw, "kind")? == "jubjubPoint",
                "aggregate curve value type mismatch"
            );
            serde_json::json!({
                "kind":"jubjubPoint",
                "x":tree.text(raw, "x")?,
                "y":tree.text(raw, "y")?
            })
        }
        crate::ScalarType::Foreign(foreign_ty) => {
            tree.exact(raw, &["kind", "type", "bytes"])?;
            ensure!(
                tree.text(raw, "kind")? == "foreign"
                    && tree.text(raw, "type")? == foreign_ty.source_name(),
                "aggregate curve value type mismatch"
            );
            let bytes = tree
                .items(raw, "bytes")?
                .iter()
                .map(|index| {
                    let byte = tree.number(*index)?;
                    ensure!(byte <= 255, "aggregate foreign byte out of range");
                    Ok(byte)
                })
                .collect::<Result<Vec<_>>>()?;
            serde_json::json!({"kind":"foreign","type":foreign_ty.source_name(),"bytes":bytes})
        }
        _ => bail!("unsupported aggregate curve type"),
    };
    let value = crate::value::input_value(&curve_source_name(ty)?, &value)?;
    let fields = crate::value::encoding::typed_scalar_fields(&value)?;
    ensure!(
        fields.len() == curve_width(ty)?,
        "aggregate curve encoding width mismatch"
    );
    Ok(fields
        .iter()
        .map(|field| BigUint::from_bytes_le(&field.as_le_bytes()))
        .collect())
}
fn value_fields(tree: &JsonTree, raw: usize, fields: &[Field]) -> Result<Vec<usize>> {
    let values = tree.items(raw, "fields")?;
    ensure!(
        values.len() == fields.len(),
        "aggregate field arity mismatch"
    );
    values
        .iter()
        .zip(fields)
        .map(|(value, field)| {
            tree.exact(*value, &["name", "value"])?;
            ensure!(
                tree.text(*value, "name")? == field.name,
                "aggregate field name/order mismatch"
            );
            tree.field(*value, "value")
        })
        .collect()
}

enum FlattenTask {
    Visit(usize, usize),
    Pad(usize),
}

impl Schema {
    pub(super) fn flatten_value(&self, json: &[u8]) -> Result<Vec<BigUint>> {
        self.require_numeric_wire()?;
        self.flatten_value_with_opaque(json)
            .map(|(leaves, _)| leaves)
    }

    pub(super) fn flatten_value_with_opaque(
        &self,
        json: &[u8],
    ) -> Result<(Vec<BigUint>, BTreeMap<usize, serde_json::Value>)> {
        let tree = JsonTree::parse(json)?;
        let mut pending = vec![FlattenTask::Visit(self.root, tree.root)];
        let mut leaves = vec![];
        let mut opaque = BTreeMap::new();
        while let Some(task) = pending.pop() {
            self.flatten_task(task, &tree, &mut pending, &mut leaves, &mut opaque)?;
            ensure!(
                leaves.len() <= self.counts().leaves,
                "aggregate flattening count mismatch"
            );
        }
        ensure!(
            leaves.len() == self.counts().leaves,
            "aggregate flattening count mismatch"
        );
        Ok((leaves, opaque))
    }

    fn flatten_task(
        &self,
        task: FlattenTask,
        tree: &JsonTree,
        pending: &mut Vec<FlattenTask>,
        leaves: &mut Vec<BigUint>,
        opaque: &mut BTreeMap<usize, serde_json::Value>,
    ) -> Result<()> {
        match task {
            FlattenTask::Pad(count) => {
                leaves.extend((0..count).map(|_| BigUint::from(0u8)));
                Ok(())
            }
            FlattenTask::Visit(layout, raw) => match &self.nodes[layout] {
                LayoutNode::Unit => flatten_unit(tree, raw),
                LayoutNode::Scalar(leaf) => flatten_scalar(tree, raw, leaf, leaves),
                LayoutNode::Opaque(ty) => flatten_opaque(tree, raw, ty, leaves, opaque),
                LayoutNode::Curve(ty) => {
                    leaves.extend(curve_from_tree(tree, raw, ty)?);
                    Ok(())
                }
                LayoutNode::Tuple(items) => flatten_tuple(tree, raw, items, pending),
                LayoutNode::Struct { id, fields } => flatten_struct(tree, raw, id, fields, pending),
                LayoutNode::Vector { length, element } => {
                    flatten_vector(tree, raw, *length, *element, pending)
                }
                LayoutNode::Bytes { length } => flatten_bytes(tree, raw, *length, leaves),
                LayoutNode::Enum {
                    id,
                    variants,
                    payload,
                } => flatten_enum(tree, raw, id, variants, *payload, pending, leaves),
            },
        }
    }

    pub fn validate_value_json(&self, json: &[u8]) -> Result<()> {
        self.flatten_value_with_opaque(json).map(|_| ())
    }
}

fn flatten_unit(tree: &JsonTree, raw: usize) -> Result<()> {
    tree.exact(raw, &["kind"])?;
    ensure!(
        tree.text(raw, "kind")? == "unit",
        "aggregate value kind mismatch"
    );
    Ok(())
}

fn flatten_scalar(
    tree: &JsonTree,
    raw: usize,
    leaf: &Leaf,
    leaves: &mut Vec<BigUint>,
) -> Result<()> {
    let fields: &[&str] = if matches!(leaf, Leaf::UInt(_)) {
        &["kind", "maximum", "value"]
    } else {
        &["kind", "value"]
    };
    tree.exact(raw, fields)?;
    let number = match leaf {
        Leaf::Native => {
            ensure!(
                tree.text(raw, "kind")? == "native",
                "aggregate scalar kind mismatch"
            );
            decimal(tree.text(raw, "value")?)?
        }
        Leaf::Bool => {
            ensure!(
                tree.text(raw, "kind")? == "bool",
                "aggregate scalar kind mismatch"
            );
            match tree.nodes.get(tree.field(raw, "value")?) {
                Some(JsonNode::Bool(value)) => BigUint::from(u8::from(*value)),
                _ => bail!("aggregate Boolean is not a JSON boolean"),
            }
        }
        Leaf::UInt(maximum) => {
            ensure!(
                tree.text(raw, "kind")? == "uint"
                    && decimal(tree.text(raw, "maximum")?)? == *maximum,
                "aggregate unsigned type mismatch"
            );
            decimal(tree.text(raw, "value")?)?
        }
    };
    ensure!(
        number <= scalar_maximum(leaf),
        "aggregate scalar outside declared range"
    );
    leaves.push(number);
    Ok(())
}

fn flatten_opaque(
    tree: &JsonTree,
    raw: usize,
    expected: &crate::ScalarType,
    leaves: &mut Vec<BigUint>,
    opaque: &mut BTreeMap<usize, serde_json::Value>,
) -> Result<()> {
    let kind = tree.text(raw, "kind")?;
    let (ty, token) = match kind {
        "opaqueBytes" => {
            tree.exact(raw, &["kind", "values"])?;
            (crate::ScalarType::OpaqueBytes, "OpaqueBytes")
        }
        "opaqueString" => {
            tree.exact(raw, &["kind", "value"])?;
            (crate::ScalarType::OpaqueString, "OpaqueString")
        }
        _ => bail!("aggregate opaque scalar kind mismatch"),
    };
    ensure!(*expected == ty, "aggregate opaque scalar type mismatch");
    let value = tree.value_json(raw)?;
    let value = crate::value::input_value(token, &value)?;
    opaque.insert(leaves.len(), value.public_json());
    leaves.push(BigUint::from(0u8));
    Ok(())
}

fn flatten_tuple(
    tree: &JsonTree,
    raw: usize,
    items: &[usize],
    pending: &mut Vec<FlattenTask>,
) -> Result<()> {
    tree.exact(raw, &["kind", "items"])?;
    ensure!(
        tree.text(raw, "kind")? == "tuple",
        "aggregate value kind mismatch"
    );
    let values = tree.items(raw, "items")?;
    ensure!(
        values.len() == items.len(),
        "aggregate tuple arity mismatch"
    );
    pending.extend(
        items
            .iter()
            .zip(values)
            .rev()
            .map(|(layout, value)| FlattenTask::Visit(*layout, *value)),
    );
    Ok(())
}

fn flatten_struct(
    tree: &JsonTree,
    raw: usize,
    id: &str,
    fields: &[Field],
    pending: &mut Vec<FlattenTask>,
) -> Result<()> {
    tree.exact(raw, &["kind", "id", "fields"])?;
    ensure!(
        tree.text(raw, "kind")? == "struct" && tree.text(raw, "id")? == id,
        "aggregate nominal type mismatch"
    );
    let values = value_fields(tree, raw, fields)?;
    pending.extend(
        fields
            .iter()
            .zip(values)
            .rev()
            .map(|(field, value)| FlattenTask::Visit(field.layout, value)),
    );
    Ok(())
}

fn flatten_vector(
    tree: &JsonTree,
    raw: usize,
    length: usize,
    element: usize,
    pending: &mut Vec<FlattenTask>,
) -> Result<()> {
    tree.exact(raw, &["kind", "items"])?;
    ensure!(
        tree.text(raw, "kind")? == "vector",
        "aggregate value kind mismatch"
    );
    let values = tree.items(raw, "items")?;
    ensure!(values.len() == length, "aggregate vector length mismatch");
    pending.extend(
        values
            .iter()
            .rev()
            .map(|value| FlattenTask::Visit(element, *value)),
    );
    Ok(())
}

fn flatten_bytes(
    tree: &JsonTree,
    raw: usize,
    length: usize,
    leaves: &mut Vec<BigUint>,
) -> Result<()> {
    tree.exact(raw, &["kind", "values"])?;
    ensure!(
        tree.text(raw, "kind")? == "bytes",
        "aggregate value kind mismatch"
    );
    let values = tree.items(raw, "values")?;
    ensure!(values.len() == length, "aggregate byte length mismatch");
    for value in values {
        let value = tree.number(*value)?;
        ensure!(value <= 255, "aggregate byte out of range");
        leaves.push(value.into());
    }
    Ok(())
}

fn flatten_enum(
    tree: &JsonTree,
    raw: usize,
    id: &str,
    variants: &[super::Variant],
    payload: usize,
    pending: &mut Vec<FlattenTask>,
    leaves: &mut Vec<BigUint>,
) -> Result<()> {
    tree.exact(raw, &["kind", "id", "variant", "fields"])?;
    ensure!(
        tree.text(raw, "kind")? == "enum" && tree.text(raw, "id")? == id,
        "aggregate nominal type mismatch"
    );
    let tag = variants
        .iter()
        .position(|variant| variant.name == tree.text(raw, "variant").unwrap_or(""))
        .ok_or_else(|| anyhow!("unknown aggregate enum variant"))?;
    let variant = &variants[tag];
    let values = value_fields(tree, raw, &variant.fields)?;
    leaves.push(tag.into());
    pending.push(FlattenTask::Pad(payload - variant.leaves));
    pending.extend(
        variant
            .fields
            .iter()
            .zip(values)
            .rev()
            .map(|(field, value)| FlattenTask::Visit(field.layout, value)),
    );
    Ok(())
}
