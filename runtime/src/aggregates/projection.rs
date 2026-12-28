use super::{LayoutNode, Leaf, MAX_NODES, MAX_TRANSPORT_BYTES, Schema};
use anyhow::{Result, anyhow, bail, ensure};
use std::collections::BTreeSet;

fn curve_type_key(ty: &crate::ScalarType) -> Result<String> {
    Ok(match ty {
        crate::ScalarType::JubjubScalar => "jubjubScalar".to_owned(),
        crate::ScalarType::JubjubPoint => "jubjubPoint".to_owned(),
        crate::ScalarType::Foreign(ty) => format!("foreign:{}", ty.source_name()),
        _ => bail!("unsupported aggregate curve type"),
    })
}

#[derive(Clone, Debug)]
pub struct Projection {
    pub kind: String,
    pub index: Option<usize>,
    pub name: Option<String>,
    pub variant: Option<String>,
}

pub struct ProjectedValue {
    pub value: Vec<u8>,
    pub leaf_range: std::ops::Range<usize>,
    pub type_key: String,
}

impl Schema {
    fn node_type_key(&self, root: usize) -> Result<String> {
        enum Task {
            Node(usize),
            Text(String),
        }
        let mut pending = vec![Task::Node(root)];
        let mut output = String::new();
        let mut visits = 0usize;
        while let Some(task) = pending.pop() {
            visits = visits
                .checked_add(1)
                .ok_or_else(|| anyhow!("aggregate type key overflow"))?;
            ensure!(
                visits <= MAX_NODES * 4,
                "aggregate type key traversal limit exceeded"
            );
            match task {
                Task::Text(text) => output.push_str(&text),
                Task::Node(index) => match &self.nodes[index] {
                    LayoutNode::Unit => output.push('u'),
                    LayoutNode::Scalar(Leaf::Native) => output.push_str("sN"),
                    LayoutNode::Scalar(Leaf::Bool) => output.push_str("sB"),
                    LayoutNode::Scalar(Leaf::UInt(maximum)) => {
                        output.push_str(&format!("sU{};", maximum.to_str_radix(10)));
                    }
                    LayoutNode::Opaque(crate::ScalarType::OpaqueBytes) => {
                        output.push_str("opaqueBytes")
                    }
                    LayoutNode::Opaque(crate::ScalarType::OpaqueString) => {
                        output.push_str("opaqueString")
                    }
                    LayoutNode::Opaque(_) => bail!("unsupported opaque aggregate leaf"),
                    LayoutNode::Curve(ty) => output.push_str(&curve_type_key(ty)?),
                    LayoutNode::Tuple(items) => {
                        output.push_str(&format!("T{}[", items.len()));
                        pending.push(Task::Text("]".to_owned()));
                        for (index, item) in items.iter().enumerate().rev() {
                            pending.push(Task::Node(*item));
                            if index != 0 {
                                pending.push(Task::Text(",".to_owned()));
                            }
                        }
                    }
                    LayoutNode::Struct { id, fields } => {
                        output.push_str(&format!("S{}:{}{{", id.len(), id));
                        pending.push(Task::Text("}".to_owned()));
                        for (index, field) in fields.iter().enumerate().rev() {
                            pending.push(Task::Node(field.layout));
                            pending.push(Task::Text(format!(
                                "{}:{}=",
                                field.name.len(),
                                field.name
                            )));
                            if index != 0 {
                                pending.push(Task::Text(",".to_owned()));
                            }
                        }
                    }
                    LayoutNode::Vector { length, element } => {
                        output.push_str(&format!("V{length}["));
                        pending.push(Task::Node(*element));
                        pending.push(Task::Text("]".to_owned()));
                    }
                    LayoutNode::Bytes { length } => output.push_str(&format!("B{length}")),
                    LayoutNode::Enum {
                        id,
                        variants,
                        payload,
                    } => {
                        output.push_str(&format!("E{}:{}:{payload}{{", id.len(), id));
                        pending.push(Task::Text("}".to_owned()));
                        for (variant_index, variant) in variants.iter().enumerate().rev() {
                            pending.push(Task::Text("}".to_owned()));
                            for (field_index, field) in variant.fields.iter().enumerate().rev() {
                                pending.push(Task::Node(field.layout));
                                pending.push(Task::Text(format!(
                                    "{}:{}=",
                                    field.name.len(),
                                    field.name
                                )));
                                if field_index != 0 {
                                    pending.push(Task::Text(",".to_owned()));
                                }
                            }
                            pending.push(Task::Text(format!(
                                "{}:{}{{",
                                variant.name.len(),
                                variant.name
                            )));
                            if variant_index != 0 {
                                pending.push(Task::Text(",".to_owned()));
                            }
                        }
                    }
                },
            }
            ensure!(
                output.len() <= MAX_TRANSPORT_BYTES,
                "aggregate type key exceeds transport limit"
            );
        }
        Ok(output)
    }

    fn projection_node(&self, projection: &Projection) -> Result<(Option<usize>, usize, String)> {
        let root = &self.nodes[self.root];
        match (projection.kind.as_str(), root) {
            ("tupleIndex", LayoutNode::Tuple(items)) => {
                let index = projection
                    .index
                    .ok_or_else(|| anyhow!("missing aggregate tuple index"))?;
                let child = *items
                    .get(index)
                    .ok_or_else(|| anyhow!("aggregate tuple index out of bounds"))?;
                let offset = items[..index]
                    .iter()
                    .map(|item| self.measures[*item].leaves)
                    .sum();
                Ok((Some(child), offset, self.node_type_key(child)?))
            }
            ("field", LayoutNode::Struct { fields, .. }) => {
                let name = projection
                    .name
                    .as_deref()
                    .ok_or_else(|| anyhow!("missing aggregate field name"))?;
                let index = fields
                    .iter()
                    .position(|field| field.name == name)
                    .ok_or_else(|| anyhow!("unknown aggregate struct field"))?;
                let child = fields[index].layout;
                let offset = fields[..index]
                    .iter()
                    .map(|field| self.measures[field.layout].leaves)
                    .sum();
                Ok((Some(child), offset, self.node_type_key(child)?))
            }
            ("vectorIndex", LayoutNode::Vector { length, element }) => {
                let index = projection
                    .index
                    .ok_or_else(|| anyhow!("missing aggregate vector index"))?;
                ensure!(index < *length, "aggregate vector index out of bounds");
                let offset = index
                    .checked_mul(self.measures[*element].leaves)
                    .ok_or_else(|| anyhow!("aggregate vector offset overflow"))?;
                Ok((Some(*element), offset, self.node_type_key(*element)?))
            }
            ("byteIndex", LayoutNode::Bytes { length }) => {
                let index = projection
                    .index
                    .ok_or_else(|| anyhow!("missing aggregate byte index"))?;
                ensure!(index < *length, "aggregate byte index out of bounds");
                Ok((None, index, "sU255;".to_owned()))
            }
            ("enumTag", LayoutNode::Enum { .. }) => Ok((None, 0, "sN".to_owned())),
            ("enumField", LayoutNode::Enum { variants, .. }) => {
                let variant_name = projection
                    .variant
                    .as_deref()
                    .ok_or_else(|| anyhow!("missing aggregate enum variant"))?;
                let field_name = projection
                    .name
                    .as_deref()
                    .ok_or_else(|| anyhow!("missing aggregate enum field"))?;
                let variant = variants
                    .iter()
                    .find(|variant| variant.name == variant_name)
                    .ok_or_else(|| anyhow!("unknown aggregate enum variant"))?;
                let index = variant
                    .fields
                    .iter()
                    .position(|field| field.name == field_name)
                    .ok_or_else(|| anyhow!("unknown aggregate enum field"))?;
                let child = variant.fields[index].layout;
                let offset = 1 + variant.fields[..index]
                    .iter()
                    .map(|field| self.measures[field.layout].leaves)
                    .sum::<usize>();
                Ok((Some(child), offset, self.node_type_key(child)?))
            }
            _ => bail!("aggregate projection kind and source type mismatch"),
        }
    }

    fn projection_descriptor(&self, projection: &Projection) -> Result<(usize, usize, String)> {
        let (node, start, key) = self.projection_node(projection)?;
        Ok((node.map_or(usize::MAX, |index| index), start, key))
    }

    pub fn projection_type(
        &self,
        projection: &Projection,
    ) -> Result<(String, std::ops::Range<usize>)> {
        let (node, start, key) = self.projection_descriptor(projection)?;
        let count = if node == usize::MAX {
            1
        } else {
            self.measures[node].leaves
        };
        Ok((key, start..start + count))
    }

    pub fn index_projection(&self, index: usize) -> Result<Projection> {
        let kind = match self.nodes[self.root] {
            LayoutNode::Vector { .. } => "vectorIndex",
            LayoutNode::Bytes { .. } => "byteIndex",
            _ => bail!("aggregate indexing requires a vector or bytes"),
        };
        Ok(Projection {
            kind: kind.to_owned(),
            index: Some(index),
            name: None,
            variant: None,
        })
    }

    pub fn indexed_type_key(&self) -> Result<String> {
        match self.nodes[self.root] {
            LayoutNode::Vector { element, .. } => self.node_type_key(element),
            LayoutNode::Bytes { .. } => Ok("sU255;".to_owned()),
            _ => bail!("aggregate indexing requires a vector or bytes"),
        }
    }

    pub fn root_type_key(&self) -> Result<String> {
        self.node_type_key(self.root)
    }

    pub(crate) fn root_bytes_length(&self) -> Option<usize> {
        match &self.nodes[self.root] {
            LayoutNode::Bytes { length } => Some(*length),
            _ => None,
        }
    }

    pub(crate) fn can_widen_to(&self, target: &Self) -> Result<bool> {
        let mut pending = vec![(self.root, target.root)];
        let mut discovered = BTreeSet::from([(self.root, target.root)]);
        while let Some((source, destination)) = pending.pop() {
            ensure!(
                discovered.len() <= MAX_NODES,
                "aggregate widening comparison limit exceeded"
            );
            let compatible = match (&self.nodes[source], &target.nodes[destination]) {
                (LayoutNode::Unit, LayoutNode::Unit)
                | (LayoutNode::Scalar(Leaf::Native), LayoutNode::Scalar(Leaf::Native))
                | (LayoutNode::Scalar(Leaf::Bool), LayoutNode::Scalar(Leaf::Bool)) => true,
                (
                    LayoutNode::Scalar(Leaf::UInt(source)),
                    LayoutNode::Scalar(Leaf::UInt(target)),
                ) => source <= target,
                (LayoutNode::Scalar(Leaf::UInt(_)), LayoutNode::Scalar(Leaf::Native)) => true,
                (LayoutNode::Tuple(source), LayoutNode::Tuple(target))
                    if source.len() == target.len() =>
                {
                    for pair in source.iter().copied().zip(target.iter().copied()) {
                        if discovered.insert(pair) {
                            ensure!(
                                discovered.len() <= MAX_NODES,
                                "aggregate widening comparison limit exceeded"
                            );
                            pending.push(pair);
                        }
                    }
                    true
                }
                (
                    LayoutNode::Vector {
                        length: source_length,
                        element: source_element,
                    },
                    LayoutNode::Vector {
                        length: target_length,
                        element: target_element,
                    },
                ) if source_length == target_length => {
                    let pair = (*source_element, *target_element);
                    if discovered.insert(pair) {
                        ensure!(
                            discovered.len() <= MAX_NODES,
                            "aggregate widening comparison limit exceeded"
                        );
                        pending.push(pair);
                    }
                    true
                }
                (
                    LayoutNode::Bytes {
                        length: source_length,
                    },
                    LayoutNode::Bytes {
                        length: target_length,
                    },
                ) => source_length == target_length,
                (LayoutNode::Struct { .. }, LayoutNode::Struct { .. })
                | (LayoutNode::Enum { .. }, LayoutNode::Enum { .. }) => {
                    self.node_type_key(source)? == target.node_type_key(destination)?
                }
                (LayoutNode::Curve(source), LayoutNode::Curve(target)) => {
                    curve_type_key(source)? == curve_type_key(target)?
                }
                _ => false,
            };
            if !compatible {
                return Ok(false);
            }
        }
        Ok(self.measures[self.root].leaves == target.measures[target.root].leaves)
    }

    pub fn projection_value_json(
        &self,
        json: &[u8],
        projection: &Projection,
    ) -> Result<ProjectedValue> {
        self.project_value_json(json, projection)
    }

    pub fn project_value_json(
        &self,
        json: &[u8],
        projection: &Projection,
    ) -> Result<ProjectedValue> {
        let (leaves, _) = self.flatten_value_with_opaque(json)?;
        let (child, start, type_key) = self.projection_node(projection)?;
        let leaf_count = child.map_or(1, |index| self.measures[index].leaves);
        ensure!(
            start
                .checked_add(leaf_count)
                .is_some_and(|end| end <= leaves.len()),
            "aggregate projection range outside value"
        );
        let selected_json = if projection.kind == "enumTag" {
            let tag = leaves
                .get(start)
                .ok_or_else(|| anyhow!("missing aggregate enum tag"))?;
            serde_json::json!({"kind":"native","value":tag.to_str_radix(10)})
        } else if projection.kind == "byteIndex" {
            let value: serde_json::Value = serde_json::from_slice(json)?;
            let index = projection
                .index
                .ok_or_else(|| anyhow!("missing aggregate byte index"))?;
            let number = value
                .get("values")
                .and_then(serde_json::Value::as_array)
                .and_then(|items| items.get(index))
                .and_then(serde_json::Value::as_u64)
                .ok_or_else(|| anyhow!("invalid aggregate byte value"))?;
            serde_json::json!({"kind":"uint","maximum":"255","value":number.to_string()})
        } else {
            let value: serde_json::Value = serde_json::from_slice(json)?;
            let index = projection.index;
            match projection.kind.as_str() {
                "tupleIndex" => {
                    let index = index.ok_or_else(|| anyhow!("missing tuple index"))?;
                    value
                        .get("items")
                        .and_then(serde_json::Value::as_array)
                        .and_then(|items| items.get(index))
                        .cloned()
                        .ok_or_else(|| anyhow!("invalid aggregate tuple value"))?
                }
                "vectorIndex" => {
                    let index = index.ok_or_else(|| anyhow!("missing vector index"))?;
                    value
                        .get("items")
                        .and_then(serde_json::Value::as_array)
                        .and_then(|items| items.get(index))
                        .cloned()
                        .ok_or_else(|| anyhow!("invalid aggregate vector value"))?
                }
                "field" | "enumField" => {
                    let fields = value
                        .get("fields")
                        .and_then(serde_json::Value::as_array)
                        .ok_or_else(|| anyhow!("invalid aggregate fields"))?;
                    let name = projection
                        .name
                        .as_deref()
                        .ok_or_else(|| anyhow!("missing field name"))?;
                    if projection.kind == "enumField" {
                        ensure!(
                            value.get("variant").and_then(serde_json::Value::as_str)
                                == projection.variant.as_deref(),
                            "aggregate enum variant mismatch"
                        );
                    }
                    fields
                        .iter()
                        .find(|field| {
                            field.get("name").and_then(serde_json::Value::as_str) == Some(name)
                        })
                        .and_then(|field| field.get("value"))
                        .cloned()
                        .ok_or_else(|| anyhow!("unknown aggregate field value"))?
                }
                _ => bail!("unsupported aggregate projection"),
            }
        };
        let encoded = serde_json::to_vec(&selected_json)?;
        Ok(ProjectedValue {
            value: encoded,
            leaf_range: start..start + leaf_count,
            type_key,
        })
    }
}
