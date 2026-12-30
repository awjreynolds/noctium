use super::*;

const MAY_DIFFER: [&[&str]; 8] = [
    &["manifest", "entries", "source/Contract.lean", "sha256"],
    &["manifest", "entries", "source/Contract.lean", "size"],
    &["manifest", "entries", "schema/noctium.json", "sha256"],
    &["manifest", "entries", "schema/noctium.json", "size"],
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
            "compiler metadata holds a number that cannot be compared exactly",
        ),
        Value::Array(items) => items.iter().try_for_each(exact_numbers),
        Value::Object(fields) => fields.values().try_for_each(exact_numbers),
    }
}

/// Returns all content of one bundle, without the fields that may differ.
fn comparable(mut manifest: Value, metadata: Value) -> Result<Value> {
    exact_numbers(&metadata)?;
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
    manifest["entries"] = Value::Object(by_path);
    let mut content = serde_json::json!({"manifest": manifest, "metadata": metadata});
    for path in MAY_DIFFER {
        blank(&mut content, path);
    }
    Ok(content)
}

impl ContractBundleSet {
    /// Whether both sets hold the same contract from the same compiler, whatever its source text.
    pub(crate) fn same_contract(&self, other: &Self) -> Result<bool> {
        let content = |set: &Self| -> Result<Vec<(String, Value)>> {
            let mut operations = Vec::new();
            for (name, bundle) in set.iter() {
                let manifest = json(&manifest_bytes(bundle.manifest())?)?;
                let metadata = json(bundle.file(Role::Metadata)?)?;
                operations.push((name.to_owned(), comparable(manifest, metadata)?));
            }
            Ok(operations)
        };
        Ok(content(self)? == content(other)?)
    }
}

#[cfg(test)]
#[path = "same_contract_tests.rs"]
mod tests;
