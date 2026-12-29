use super::{
    Field, LayoutNode, Leaf, MAX_TRANSPORT_BYTES, Schema, add, curve_width, scalar_maximum,
};
use anyhow::{Result, anyhow, ensure};
use num_bigint::BigUint;
use std::collections::BTreeMap;

fn quoted(value: &str) -> Result<String> {
    serde_json::to_string(value).map_err(|_| anyhow!("aggregate string encoding failed"))
}
fn push_fields<T>(
    pending: &mut Vec<T>,
    fields: &[Field],
    text: impl Fn(String) -> T,
    visit: impl Fn(usize) -> T,
) -> Result<()> {
    pending.push(text("]}".into()));
    for (index, field) in fields.iter().enumerate().rev() {
        pending.push(text("}".into()));
        pending.push(visit(field.layout));
        pending.push(text(format!(
            "{{\"name\":{},\"value\":",
            quoted(&field.name)?
        )));
        if index != 0 {
            pending.push(text(",".into()));
        }
    }
    Ok(())
}

enum RenderTask {
    Visit(usize),
    Text(String),
    Pad(usize),
}

impl Schema {
    pub(super) fn render_value(&self, leaves: &[BigUint]) -> Result<Vec<u8>> {
        self.render_value_with_opaque(leaves, &BTreeMap::new())
    }

    pub(super) fn render_value_with_opaque(
        &self,
        leaves: &[BigUint],
        opaque_values: &BTreeMap<usize, serde_json::Value>,
    ) -> Result<Vec<u8>> {
        let mut pending = vec![RenderTask::Visit(self.root)];
        let mut output = Vec::new();
        let mut cursor = 0;
        while let Some(task) = pending.pop() {
            render_task(
                self,
                task,
                leaves,
                opaque_values,
                &mut pending,
                &mut output,
                &mut cursor,
            )?;
            ensure!(
                output.len() <= MAX_TRANSPORT_BYTES,
                "aggregate JSON output transport limit exceeded"
            );
        }
        ensure!(
            cursor == leaves.len(),
            "aggregate decoded leaf count mismatch"
        );
        Ok(output)
    }
}

fn render_task(
    schema: &Schema,
    task: RenderTask,
    leaves: &[BigUint],
    opaque_values: &BTreeMap<usize, serde_json::Value>,
    pending: &mut Vec<RenderTask>,
    output: &mut Vec<u8>,
    cursor: &mut usize,
) -> Result<()> {
    match task {
        RenderTask::Text(text) => output.extend_from_slice(text.as_bytes()),
        RenderTask::Pad(count) => {
            let end = add(*cursor, count)?;
            ensure!(
                leaves
                    .get(*cursor..end)
                    .is_some_and(|values| values.iter().all(|value| *value == BigUint::from(0u8))),
                "nonzero inactive aggregate enum padding"
            );
            *cursor = end;
        }
        RenderTask::Visit(layout) => render_layout_node(
            &schema.nodes[layout],
            leaves,
            opaque_values,
            pending,
            output,
            cursor,
        )?,
    }
    Ok(())
}

fn render_layout_node(
    node: &LayoutNode,
    leaves: &[BigUint],
    opaque_values: &BTreeMap<usize, serde_json::Value>,
    pending: &mut Vec<RenderTask>,
    output: &mut Vec<u8>,
    cursor: &mut usize,
) -> Result<()> {
    match node {
        LayoutNode::Unit => {
            output.extend_from_slice(b"{\"kind\":\"unit\"}");
            Ok(())
        }
        LayoutNode::Opaque(_) => render_opaque(opaque_values, output, cursor),
        LayoutNode::Scalar(leaf) => render_scalar(leaf, leaves, output, cursor),
        LayoutNode::Curve(ty) => render_curve(ty, leaves, output, cursor),
        LayoutNode::Tuple(items) => render_tuple(items, pending, output),
        LayoutNode::Struct { id, fields } => render_struct(id, fields, pending, output),
        LayoutNode::Vector { length, element } => render_vector(*length, *element, pending, output),
        LayoutNode::Bytes { length } => render_bytes(*length, leaves, output, cursor),
        LayoutNode::Enum {
            id,
            variants,
            payload,
        } => render_enum(id, variants, *payload, leaves, pending, output, cursor),
    }
}

fn render_opaque(
    values: &BTreeMap<usize, serde_json::Value>,
    output: &mut Vec<u8>,
    cursor: &mut usize,
) -> Result<()> {
    let value = values
        .get(cursor)
        .ok_or_else(|| anyhow!("missing typed opaque return leaf"))?;
    output.extend_from_slice(&serde_json::to_vec(value)?);
    *cursor += 1;
    Ok(())
}

fn render_scalar(
    leaf: &Leaf,
    leaves: &[BigUint],
    output: &mut Vec<u8>,
    cursor: &mut usize,
) -> Result<()> {
    let number = leaves
        .get(*cursor)
        .ok_or_else(|| anyhow!("truncated aggregate leaves"))?;
    *cursor += 1;
    ensure!(
        *number <= scalar_maximum(leaf),
        "aggregate scalar outside declared range"
    );
    let text = match leaf {
        Leaf::Native => format!(
            "{{\"kind\":\"native\",\"value\":\"{}\"}}",
            number.to_str_radix(10)
        ),
        Leaf::Bool => format!(
            "{{\"kind\":\"bool\",\"value\":{}}}",
            *number == BigUint::from(1u8)
        ),
        Leaf::UInt(maximum) => format!(
            "{{\"kind\":\"uint\",\"maximum\":\"{}\",\"value\":\"{}\"}}",
            maximum.to_str_radix(10),
            number.to_str_radix(10)
        ),
    };
    output.extend_from_slice(text.as_bytes());
    Ok(())
}

fn render_curve(
    ty: &crate::ScalarType,
    leaves: &[BigUint],
    output: &mut Vec<u8>,
    cursor: &mut usize,
) -> Result<()> {
    let width = curve_width(ty)?;
    let end = add(*cursor, width)?;
    let fields = leaves
        .get(*cursor..end)
        .ok_or_else(|| anyhow!("truncated aggregate curve leaves"))?
        .iter()
        .map(|number| crate::canonical_field(&number.to_str_radix(10)))
        .collect::<Result<Vec<_>>>()?;
    let value = crate::value::encoding::decode_typed_scalar(ty, &fields)?;
    *cursor = end;
    output.extend_from_slice(&serde_json::to_vec(&value.public_json())?);
    Ok(())
}

fn render_tuple(
    items: &[usize],
    pending: &mut Vec<RenderTask>,
    output: &mut Vec<u8>,
) -> Result<()> {
    output.extend_from_slice(b"{\"kind\":\"tuple\",\"items\":[");
    pending.push(RenderTask::Text("]}".into()));
    for (index, child) in items.iter().enumerate().rev() {
        pending.push(RenderTask::Visit(*child));
        if index != 0 {
            pending.push(RenderTask::Text(",".into()));
        }
    }
    Ok(())
}

fn render_struct(
    id: &str,
    fields: &[Field],
    pending: &mut Vec<RenderTask>,
    output: &mut Vec<u8>,
) -> Result<()> {
    output.extend_from_slice(
        format!("{{\"kind\":\"struct\",\"id\":{},\"fields\":[", quoted(id)?).as_bytes(),
    );
    push_fields(pending, fields, RenderTask::Text, RenderTask::Visit)
}

fn render_vector(
    length: usize,
    element: usize,
    pending: &mut Vec<RenderTask>,
    output: &mut Vec<u8>,
) -> Result<()> {
    output.extend_from_slice(b"{\"kind\":\"vector\",\"items\":[");
    pending.push(RenderTask::Text("]}".into()));
    for index in (0..length).rev() {
        pending.push(RenderTask::Visit(element));
        if index != 0 {
            pending.push(RenderTask::Text(",".into()));
        }
    }
    Ok(())
}

fn render_bytes(
    length: usize,
    leaves: &[BigUint],
    output: &mut Vec<u8>,
    cursor: &mut usize,
) -> Result<()> {
    output.extend_from_slice(b"{\"kind\":\"bytes\",\"values\":[");
    for index in 0..length {
        if index != 0 {
            output.push(b',');
        }
        let number = leaves
            .get(*cursor)
            .ok_or_else(|| anyhow!("truncated aggregate byte leaves"))?;
        ensure!(
            *number <= BigUint::from(255u16),
            "aggregate byte out of range"
        );
        *cursor += 1;
        output.extend_from_slice(number.to_str_radix(10).as_bytes());
    }
    output.extend_from_slice(b"]}");
    Ok(())
}

fn render_enum(
    id: &str,
    variants: &[super::Variant],
    payload: usize,
    leaves: &[BigUint],
    pending: &mut Vec<RenderTask>,
    output: &mut Vec<u8>,
    cursor: &mut usize,
) -> Result<()> {
    let number = leaves
        .get(*cursor)
        .ok_or_else(|| anyhow!("missing aggregate enum tag"))?;
    *cursor += 1;
    let tag = number.to_u64_digits();
    ensure!(tag.len() <= 1, "aggregate enum tag out of range");
    let tag = tag.first().copied().unwrap_or(0);
    let variant = variants
        .get(usize::try_from(tag).map_err(|_| anyhow!("aggregate enum tag out of range"))?)
        .ok_or_else(|| anyhow!("aggregate enum tag out of range"))?;
    output.extend_from_slice(
        format!(
            "{{\"kind\":\"enum\",\"id\":{},\"variant\":{},\"fields\":[",
            quoted(id)?,
            quoted(&variant.name)?
        )
        .as_bytes(),
    );
    pending.push(RenderTask::Pad(payload - variant.leaves));
    push_fields(
        pending,
        &variant.fields,
        RenderTask::Text,
        RenderTask::Visit,
    )
}
