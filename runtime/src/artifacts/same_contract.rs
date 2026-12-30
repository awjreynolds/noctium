use super::*;

const CONTROL: &str = "witness/entrypoint.control.json";

const MAY_DIFFER: [&[&str]; 12] = [
    &["manifest", "entries", "source/Contract.lean", "sha256"],
    &["manifest", "entries", "source/Contract.lean", "size"],
    &["manifest", "entries", "schema/noctium.json", "sha256"],
    &["manifest", "entries", "schema/noctium.json", "size"],
    &["manifest", "entries", CONTROL, "sha256"],
    &["manifest", "entries", CONTROL, "size"],
    &["control", "functions", "**", "span", "line"],
    &["control", "functions", "**", "span", "column"],
    &[
        "metadata",
        "contracts",
        "*",
        "entrypoints",
        "*",
        "assertionDiagnostics",
        "*",
        "span",
        "line",
    ],
    &[
        "metadata",
        "contracts",
        "*",
        "entrypoints",
        "*",
        "assertionDiagnostics",
        "*",
        "span",
        "column",
    ],
    &[
        "metadata",
        "circuits",
        "*",
        "assertionDiagnostics",
        "*",
        "span",
        "line",
    ],
    &[
        "metadata",
        "circuits",
        "*",
        "assertionDiagnostics",
        "*",
        "span",
        "column",
    ],
];

/// Replaces each number or text at `path` with null and keeps its field.
fn blank(value: &mut Value, path: &[&str]) {
    match path {
        [] if value.is_u64() || value.is_string() => *value = Value::Null,
        [] => {}
        ["**", rest @ ..] => {
            blank(value, rest);
            let (items, fields) = match value {
                Value::Array(items) => (Some(items), None),
                Value::Object(fields) => (None, Some(fields)),
                Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => (None, None),
            };
            let items = items.into_iter().flatten();
            for item in items.chain(fields.into_iter().flat_map(|fields| fields.values_mut())) {
                blank(item, path);
            }
        }
        ["*", rest @ ..] => {
            for item in value.as_array_mut().into_iter().flatten() {
                blank(item, rest);
            }
        }
        [name, rest @ ..] => {
            if let Some(field) = value.get_mut(*name) {
                blank(field, rest);
            }
        }
    }
}

/// Refuses a number that JSON values would round.
fn exact_numbers(value: &Value) -> Result<()> {
    match value {
        Value::Null | Value::Bool(_) | Value::String(_) => Ok(()),
        Value::Number(number) => require(
            number.is_u64() || number.is_i64(),
            "invalid_json",
            "compiler output holds a number that cannot be compared exactly",
        ),
        Value::Array(items) => items.iter().try_for_each(exact_numbers),
        Value::Object(fields) => fields.values().try_for_each(exact_numbers),
    }
}

/// Returns all content of one bundle, without the fields that may differ.
fn comparable(mut manifest: Value, metadata: Value, control: Value) -> Result<Value> {
    exact_numbers(&metadata)?;
    exact_numbers(&control)?;
    let entries = manifest["entries"]
        .as_array()
        .ok_or_else(|| error("invalid_manifest", "bundle manifest lacks entries"))?;
    let mut by_path = serde_json::Map::new();
    for entry in entries {
        let path = entry["path"]
            .as_str()
            .ok_or_else(|| error("invalid_manifest", "bundle entry lacks a path"))?;
        require(
            by_path.insert(path.to_owned(), entry.clone()).is_none(),
            "invalid_manifest",
            "bundle entry path occurs twice",
        )?;
    }
    require(
        by_path.contains_key(CONTROL) == control.is_object(),
        "invalid_manifest",
        "bundle control plan was not read",
    )?;
    manifest["entries"] = Value::Object(by_path);
    let mut content =
        serde_json::json!({"manifest": manifest, "metadata": metadata, "control": control});
    for path in MAY_DIFFER {
        blank(&mut content, path);
    }
    Ok(content)
}

/// How a second build relates to a first one.
pub(crate) enum Comparison {
    Same,
    OtherCompiler { first: String, second: String },
    Different(String),
}

/// Returns the first two values that differ, and appends their path.
fn first_values<'a>(
    left: &'a Value,
    right: &'a Value,
    path: &mut Vec<String>,
) -> Option<(&'a Value, &'a Value)> {
    if left == right {
        return None;
    }
    let names: Vec<String> = match (left, right) {
        (Value::Object(left), Value::Object(right)) => {
            left.keys().chain(right.keys()).cloned().collect()
        }
        (Value::Array(left), Value::Array(right)) => (0..left.len().max(right.len()))
            .map(|index| index.to_string())
            .collect(),
        _ => return Some((left, right)),
    };
    let item = |value: &'a Value, name: &str| match value {
        Value::Array(items) => name.parse().ok().and_then(|index: usize| items.get(index)),
        _ => value.get(name),
    };
    for name in names {
        let (before, after) = (item(left, &name), item(right, &name));
        if before == after {
            continue;
        }
        path.push(name);
        let (before, after) = (
            before.unwrap_or(&Value::Null),
            after.unwrap_or(&Value::Null),
        );
        return first_values(before, after, path).or(Some((before, after)));
    }
    None
}

/// Names the first difference in one part of an operation.
fn part_difference(name: &str, part: &str, left: &Value, right: &Value) -> Option<String> {
    let mut path = Vec::new();
    let (before, after) = first_values(&left[part], &right[part], &mut path)?;
    if path.last().is_some_and(|field| field == "message")
        && let (Some(before), Some(after)) = (before.as_str(), after.as_str())
    {
        return Some(format!("message {before:?} is now {after:?}"));
    }
    Some(match (part, path.as_slice()) {
        ("manifest", [entries, file, ..]) if entries == "entries" => {
            format!("file {file} of operation {name}")
        }
        _ => format!("{} in the {part} of operation {name}", path.join(".")),
    })
}

/// Names the first difference between two contracts, emitted files before their descriptions.
fn first_difference(left: &[(String, Value)], right: &[(String, Value)]) -> String {
    let lacks = |set: &[(String, Value)], name: &str| set.iter().all(|(other, _)| other != name);
    for (name, _) in left {
        if lacks(right, name) {
            return format!("operation {name} is missing");
        }
    }
    for (name, _) in right {
        if lacks(left, name) {
            return format!("operation {name} is new");
        }
    }
    for part in ["manifest", "metadata", "control"] {
        for ((name, before), (_, after)) in left.iter().zip(right) {
            if let Some(difference) = part_difference(name, part, before, after) {
                return difference;
            }
        }
    }
    "the order of the operations".into()
}

/// Returns the toolchain and the shortened source digest of the compiler of a contract.
fn compiler(set: &ContractBundleSet) -> Option<String> {
    let (_, bundle) = set.iter().next()?;
    let compiler = &bundle.manifest().compiler;
    let digest = compiler.source_digest.get(..12)?;
    Some(format!("{} source {digest}", compiler.toolchain))
}

impl ContractBundleSet {
    /// Compares the contract and the compiler of both sets, whatever the source text.
    pub(crate) fn compare(&self, other: &Self) -> Result<Comparison> {
        let content = |set: &Self| -> Result<Vec<(String, Value)>> {
            let mut operations = Vec::new();
            for (name, bundle) in set.iter() {
                let manifest = json(&manifest_bytes(bundle.manifest())?)?;
                let metadata = json(bundle.file(Role::Metadata)?)?;
                let control = match role_entry(bundle.manifest(), Role::WitnessControl) {
                    Ok(_) => json(bundle.file(Role::WitnessControl)?)?,
                    Err(_) => Value::Null,
                };
                operations.push((name.to_owned(), comparable(manifest, metadata, control)?));
            }
            Ok(operations)
        };
        let (left, right) = (content(self)?, content(other)?);
        if left == right {
            return Ok(Comparison::Same);
        }
        Ok(match (compiler(self), compiler(other)) {
            (Some(first), Some(second)) if first != second => {
                Comparison::OtherCompiler { first, second }
            }
            _ => Comparison::Different(first_difference(&left, &right)),
        })
    }
}

#[cfg(test)]
#[path = "same_contract_tests.rs"]
mod tests;
