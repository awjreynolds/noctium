use super::json::JsonTree;
use super::{
    Counts, Field, LayoutNode, Leaf, MAX_DECLARATIONS, MAX_NODES, MAX_SEQUENCE,
    MAX_TRANSPORT_BYTES, Schema, Variant, add, curve_width, decimal, mul,
};
use anyhow::{Result, anyhow, bail, ensure};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug)]
struct Declaration {
    is_enum: bool,
    encoding: String,
    references: BTreeSet<String>,
}

fn valid_segment(name: &str) -> bool {
    let mut chars = name.bytes();
    chars
        .next()
        .is_some_and(|c| c.is_ascii_alphabetic() || c == b'_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn valid_id(name: &str) -> bool {
    name.split('.').all(valid_segment)
}

fn encoded_text(text: &str) -> String {
    format!("{}:{}", text.len(), text)
}

fn curve_type_encoding(ty: &crate::ScalarType) -> Result<String> {
    Ok(match ty {
        crate::ScalarType::JubjubScalar => "sJS".to_owned(),
        crate::ScalarType::JubjubPoint => "sJP".to_owned(),
        crate::ScalarType::Foreign(ty) => {
            format!("sF{}:{}", ty.source_name().len(), ty.source_name())
        }
        _ => bail!("unsupported aggregate curve type"),
    })
}

fn counts_fields(fields: &[Field], counts: &[Counts]) -> Result<Counts> {
    let mut result = Counts {
        leaves: 0,
        expanded_nodes: 0,
        layout_nodes: 0,
    };
    for field in fields {
        let c = counts[field.layout];
        result.leaves = add(result.leaves, c.leaves)?;
        result.expanded_nodes = add(result.expanded_nodes, c.expanded_nodes)?;
        result.layout_nodes = add(result.layout_nodes, c.layout_nodes)?;
    }
    Ok(result)
}
fn fields_raw(tree: &JsonTree, parent: usize) -> Result<Vec<(String, usize)>> {
    let mut names = BTreeSet::new();
    tree.items(parent, "fields")?
        .iter()
        .map(|index| {
            tree.exact(*index, &["name", "layout"])?;
            let name = tree.text(*index, "name")?;
            ensure!(
                valid_segment(name) && names.insert(name.to_string()),
                "invalid or duplicate aggregate field name"
            );
            Ok((name.into(), tree.field(*index, "layout")?))
        })
        .collect()
}
fn layout_children(tree: &JsonTree, index: usize) -> Result<Vec<usize>> {
    Ok(match tree.text(index, "kind")? {
        "unit" => {
            tree.exact(index, &["kind"])?;
            vec![]
        }
        "scalar" => {
            tree.exact(index, &["kind", "leaf"])?;
            vec![]
        }
        "opaque" => {
            tree.exact(index, &["kind", "type"])?;
            vec![]
        }
        "curve" => {
            tree.exact(index, &["kind", "type"])?;
            vec![]
        }
        "tuple" => {
            tree.exact(index, &["kind", "items"])?;
            tree.items(index, "items")?.to_vec()
        }
        "struct" => {
            tree.exact(index, &["kind", "id", "fields"])?;
            fields_raw(tree, index)?
                .into_iter()
                .map(|(_, child)| child)
                .collect()
        }
        "vector" => {
            tree.exact(index, &["kind", "length", "element"])?;
            vec![tree.field(index, "element")?]
        }
        "bytes" => {
            tree.exact(index, &["kind", "length"])?;
            vec![]
        }
        "enum" => {
            tree.exact(index, &["kind", "id", "variants"])?;
            let mut names = BTreeSet::new();
            let variants = tree.items(index, "variants")?;
            ensure!(!variants.is_empty(), "empty aggregate enum");
            let mut children = vec![];
            for variant in variants {
                tree.exact(*variant, &["name", "fields"])?;
                let name = tree.text(*variant, "name")?;
                ensure!(
                    valid_segment(name) && names.insert(name.to_string()),
                    "invalid or duplicate aggregate variant name"
                );
                children.extend(
                    fields_raw(tree, *variant)?
                        .into_iter()
                        .map(|(_, child)| child),
                );
            }
            children
        }
        _ => bail!("unsupported aggregate layout kind"),
    })
}
fn mapped_fields(
    tree: &JsonTree,
    parent: usize,
    mapping: &BTreeMap<usize, usize>,
) -> Result<Vec<Field>> {
    fields_raw(tree, parent)?
        .into_iter()
        .map(|(name, raw)| {
            Ok(Field {
                name,
                layout: *mapping
                    .get(&raw)
                    .ok_or_else(|| anyhow!("missing aggregate child layout"))?,
            })
        })
        .collect()
}
fn type_encoding(nodes: &[LayoutNode], root: usize) -> Result<String> {
    enum Task {
        Node(usize),
        Text(String),
    }
    let mut stack = vec![Task::Node(root)];
    let mut output = String::new();
    while let Some(task) = stack.pop() {
        match task {
            Task::Text(text) => output.push_str(&text),
            Task::Node(index) => match &nodes[index] {
                LayoutNode::Unit => output.push('u'),
                LayoutNode::Scalar(Leaf::Native) => output.push_str("sN"),
                LayoutNode::Scalar(Leaf::Bool) => output.push_str("sB"),
                LayoutNode::Scalar(Leaf::UInt(max)) => {
                    output.push_str(&format!("sU{};", max.to_str_radix(10)))
                }
                LayoutNode::Opaque(crate::ScalarType::OpaqueBytes) => output.push_str("sO"),
                LayoutNode::Opaque(crate::ScalarType::OpaqueString) => output.push_str("sS"),
                LayoutNode::Opaque(_) => bail!("unsupported opaque aggregate leaf"),
                LayoutNode::Curve(ty) => output.push_str(&curve_type_encoding(ty)?),
                LayoutNode::Struct { id, .. } => output.push_str(&format!("r{}", encoded_text(id))),
                LayoutNode::Enum { id, .. } => output.push_str(&format!("e{}", encoded_text(id))),
                LayoutNode::Vector { length, element } => {
                    output.push_str(&format!("v{length};"));
                    stack.push(Task::Node(*element));
                }
                LayoutNode::Bytes { length } => output.push_str(&format!("b{length};")),
                LayoutNode::Tuple(items) => {
                    output.push_str(&format!("t{};[", items.len()));
                    stack.push(Task::Text("]".into()));
                    stack.extend(items.iter().rev().map(|child| Task::Node(*child)));
                }
            },
        }
        ensure!(
            output.len() <= MAX_TRANSPORT_BYTES,
            "aggregate fingerprint transport limit exceeded"
        );
    }
    Ok(output)
}
fn type_references(
    nodes: &[LayoutNode],
    roots: impl IntoIterator<Item = usize>,
) -> BTreeSet<String> {
    let mut pending: Vec<_> = roots.into_iter().collect();
    let mut ids = BTreeSet::new();
    while let Some(index) = pending.pop() {
        match &nodes[index] {
            LayoutNode::Struct { id, .. } | LayoutNode::Enum { id, .. } => {
                ids.insert(id.clone());
            }
            LayoutNode::Vector { element, .. } => pending.push(*element),
            LayoutNode::Tuple(items) => pending.extend(items),
            _ => {}
        }
    }
    ids
}
fn encode_fields(nodes: &[LayoutNode], fields: &[Field]) -> Result<String> {
    let mut output = String::new();
    for field in fields {
        output.push_str(&format!(
            "f{}{}",
            encoded_text(&field.name),
            type_encoding(nodes, field.layout)?
        ));
        ensure!(
            output.len() <= MAX_TRANSPORT_BYTES,
            "aggregate fingerprint transport limit exceeded"
        );
    }
    Ok(output)
}
fn register_declaration(
    nodes: &[LayoutNode],
    index: usize,
    declarations: &mut BTreeMap<String, Declaration>,
) -> Result<()> {
    let entry = match &nodes[index] {
        LayoutNode::Struct { id, fields } => Some((
            id,
            Declaration {
                is_enum: false,
                encoding: format!(
                    "R{}{};{}",
                    encoded_text(id),
                    fields.len(),
                    encode_fields(nodes, fields)?
                ),
                references: type_references(nodes, fields.iter().map(|field| field.layout)),
            },
        )),
        LayoutNode::Enum { id, variants, .. } => {
            let mut encoding = format!("E{}{};", encoded_text(id), variants.len());
            for variant in variants {
                encoding.push_str(&format!(
                    "V{}{};{}",
                    encoded_text(&variant.name),
                    variant.fields.len(),
                    encode_fields(nodes, &variant.fields)?
                ));
            }
            Some((
                id,
                Declaration {
                    is_enum: true,
                    encoding,
                    references: type_references(
                        nodes,
                        variants
                            .iter()
                            .flat_map(|v| v.fields.iter().map(|f| f.layout)),
                    ),
                },
            ))
        }
        _ => None,
    };
    if let Some((id, declaration)) = entry {
        if let Some(previous) = declarations.get(id) {
            ensure!(
                previous.is_enum == declaration.is_enum
                    && previous.encoding == declaration.encoding,
                "conflicting nominal aggregate definitions"
            );
        } else {
            ensure!(
                declarations.len() < MAX_DECLARATIONS,
                "aggregate declaration limit exceeded"
            );
            declarations.insert(id.clone(), declaration);
        }
    }
    Ok(())
}

impl Schema {
    pub fn from_json(bytes: &[u8]) -> Result<Self> {
        let tree = JsonTree::parse(bytes)?;
        tree.exact(
            tree.root,
            &["schemaVersion", "typeFingerprint", "layout", "counts"],
        )?;
        ensure!(
            tree.natural(tree.root, "schemaVersion")? == 1,
            "unsupported aggregate schema version"
        );
        let raw_root = tree.field(tree.root, "layout")?;
        let mut pending = vec![(raw_root, false)];
        let mut mapping = BTreeMap::new();
        let mut nodes = vec![];
        let mut measures: Vec<Counts> = vec![];
        let mut declarations = BTreeMap::new();
        while let Some((raw, visited)) = pending.pop() {
            if !visited {
                ensure!(
                    pending.len() <= MAX_NODES * 2 && nodes.len() < MAX_NODES,
                    "aggregate retained layout limit exceeded"
                );
                let children = layout_children(&tree, raw)?;
                ensure!(
                    children.len() <= MAX_NODES,
                    "aggregate retained layout limit exceeded"
                );
                pending.push((raw, true));
                pending.extend(children.into_iter().rev().map(|child| (child, false)));
                continue;
            }
            let (node, counts) = match tree.text(raw, "kind")? {
                "unit" => (
                    LayoutNode::Unit,
                    Counts {
                        leaves: 0,
                        expanded_nodes: 1,
                        layout_nodes: 1,
                    },
                ),
                "scalar" => {
                    let leaf = tree.field(raw, "leaf")?;
                    let leaf = match tree.text(leaf, "kind")? {
                        "native" => {
                            tree.exact(leaf, &["kind"])?;
                            Leaf::Native
                        }
                        "bool" => {
                            tree.exact(leaf, &["kind"])?;
                            Leaf::Bool
                        }
                        "uint" => {
                            tree.exact(leaf, &["kind", "maximum"])?;
                            let maximum = decimal(tree.text(leaf, "maximum")?)?;
                            ensure!(
                                maximum <= crate::max_uint(),
                                "aggregate unsigned type exceeds target maximum"
                            );
                            Leaf::UInt(maximum)
                        }
                        _ => bail!("unsupported aggregate scalar leaf"),
                    };
                    (
                        LayoutNode::Scalar(leaf),
                        Counts {
                            leaves: 1,
                            expanded_nodes: 1,
                            layout_nodes: 1,
                        },
                    )
                }
                "opaque" => {
                    let ty = crate::ScalarType::parse(tree.text(raw, "type")?)?;
                    ensure!(
                        matches!(
                            ty,
                            crate::ScalarType::OpaqueBytes | crate::ScalarType::OpaqueString
                        ),
                        "unsupported qualified opaque aggregate leaf"
                    );
                    (
                        LayoutNode::Opaque(ty),
                        Counts {
                            leaves: 1,
                            expanded_nodes: 1,
                            layout_nodes: 1,
                        },
                    )
                }
                "curve" => {
                    let ty = crate::ScalarType::parse(tree.text(raw, "type")?)?;
                    let width = curve_width(&ty)?;
                    (
                        LayoutNode::Curve(ty),
                        Counts {
                            leaves: width,
                            expanded_nodes: add(1, width)?,
                            layout_nodes: 1,
                        },
                    )
                }
                "tuple" => {
                    let children: Vec<_> = tree
                        .items(raw, "items")?
                        .iter()
                        .map(|child| mapping[child])
                        .collect();
                    let fields: Vec<_> = children
                        .iter()
                        .map(|child| Field {
                            name: String::new(),
                            layout: *child,
                        })
                        .collect();
                    let count = counts_fields(&fields, &measures)?;
                    (
                        LayoutNode::Tuple(children),
                        Counts {
                            leaves: count.leaves,
                            expanded_nodes: add(1, count.expanded_nodes)?,
                            layout_nodes: add(1, count.layout_nodes)?,
                        },
                    )
                }
                "struct" => {
                    let id = tree.text(raw, "id")?.to_string();
                    ensure!(valid_id(&id), "invalid aggregate nominal identity");
                    let fields = mapped_fields(&tree, raw, &mapping)?;
                    let count = counts_fields(&fields, &measures)?;
                    (
                        LayoutNode::Struct { id, fields },
                        Counts {
                            leaves: count.leaves,
                            expanded_nodes: add(1, count.expanded_nodes)?,
                            layout_nodes: add(1, count.layout_nodes)?,
                        },
                    )
                }
                "vector" => {
                    let length = tree.natural(raw, "length")?;
                    ensure!(
                        length <= MAX_SEQUENCE,
                        "aggregate vector length exceeds target limit"
                    );
                    let element = mapping[&tree.field(raw, "element")?];
                    let child = measures[element];
                    (
                        LayoutNode::Vector { length, element },
                        Counts {
                            leaves: mul(length, child.leaves)?,
                            expanded_nodes: add(1, mul(length, child.expanded_nodes)?)?,
                            layout_nodes: add(1, child.layout_nodes)?,
                        },
                    )
                }
                "bytes" => {
                    let length = tree.natural(raw, "length")?;
                    ensure!(
                        length <= MAX_SEQUENCE,
                        "aggregate byte length exceeds target limit"
                    );
                    (
                        LayoutNode::Bytes { length },
                        Counts {
                            leaves: length,
                            expanded_nodes: add(1, length)?,
                            layout_nodes: 1,
                        },
                    )
                }
                "enum" => {
                    let id = tree.text(raw, "id")?.to_string();
                    ensure!(valid_id(&id), "invalid aggregate nominal identity");
                    let mut variants = vec![];
                    let mut payload = 0;
                    let mut expanded = 1;
                    let mut retained = 1;
                    for variant in tree.items(raw, "variants")? {
                        let fields = mapped_fields(&tree, *variant, &mapping)?;
                        let count = counts_fields(&fields, &measures)?;
                        payload = payload.max(count.leaves);
                        expanded = add(expanded, add(1, count.expanded_nodes)?)?;
                        retained = add(retained, add(1, count.layout_nodes)?)?;
                        variants.push(Variant {
                            name: tree.text(*variant, "name")?.into(),
                            fields,
                            leaves: count.leaves,
                        });
                    }
                    (
                        LayoutNode::Enum {
                            id,
                            variants,
                            payload,
                        },
                        Counts {
                            leaves: add(1, payload)?,
                            expanded_nodes: expanded,
                            layout_nodes: retained,
                        },
                    )
                }
                _ => bail!("unsupported aggregate layout kind"),
            };
            ensure!(
                nodes.len() < MAX_NODES,
                "aggregate retained layout limit exceeded"
            );
            let index = nodes.len();
            nodes.push(node);
            measures.push(counts.check()?);
            register_declaration(&nodes, index, &mut declarations)?;
            mapping.insert(raw, index);
        }
        let root = mapping[&raw_root];
        let count_index = tree.field(tree.root, "counts")?;
        tree.exact(count_index, &["leaves", "expandedNodes", "layoutNodes"])?;
        let claimed = Counts {
            leaves: tree.natural(count_index, "leaves")?,
            expanded_nodes: tree.natural(count_index, "expandedNodes")?,
            layout_nodes: tree.natural(count_index, "layoutNodes")?,
        };
        ensure!(
            claimed == measures[root],
            "aggregate checked-layout count mismatch"
        );
        // Validate nominal references/cycles independently of expanded-tree order.
        for start in declarations.keys() {
            let mut seen = BTreeSet::new();
            let mut work: Vec<_> = declarations[start].references.iter().cloned().collect();
            while let Some(id) = work.pop() {
                ensure!(id != *start, "recursive aggregate nominal definition");
                if !seen.insert(id.clone()) {
                    continue;
                }
                let declaration = declarations
                    .get(&id)
                    .ok_or_else(|| anyhow!("undefined aggregate nominal reference"))?;
                work.extend(declaration.references.iter().cloned());
            }
        }
        let mut fingerprint = format!(
            "NoctiumCompositeTypeV1;{}NoctiumCompositeLayoutV1;{};",
            type_encoding(&nodes, root)?,
            declarations.values().filter(|d| !d.is_enum).count()
        );
        for declaration in declarations.values().filter(|d| !d.is_enum) {
            fingerprint.push_str(&declaration.encoding);
        }
        fingerprint.push_str(&format!(
            "{};",
            declarations.values().filter(|d| d.is_enum).count()
        ));
        for declaration in declarations.values().filter(|d| d.is_enum) {
            fingerprint.push_str(&declaration.encoding);
        }
        ensure!(
            fingerprint.len() <= MAX_TRANSPORT_BYTES
                && fingerprint == tree.text(tree.root, "typeFingerprint")?,
            "aggregate type fingerprint mismatch"
        );
        Ok(Self {
            nodes,
            measures,
            root,
            fingerprint,
        })
    }
}
