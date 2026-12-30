use super::*;
use serde_json::json;

const DIFFERS: [&str; 6] = [
    "/manifest/entries/0/sha256",
    "/manifest/entries/0/size",
    "/manifest/entries/1/sha256",
    "/manifest/entries/1/size",
    "/metadata/*/span/line",
    "/metadata/*/span/column",
];

fn build() -> Value {
    let entry = |role: &str, path: &str, name: &str| json!({"role": role, "name": name, "path": path, "size": 7, "sha256": "a".repeat(64)});
    let messages = json!([
        {"span": {"file": "Contract.lean", "line": 9, "column": 4}, "message": "too low"},
        {"span": {"file": "Contract.lean", "line": 12, "column": 4}, "message": "too high"}
    ]);
    json!({
        "manifest": {
            "schemaVersion": 2, "kind": "bundle", "profile": "local",
            "compiler": {"implementation": "noctium", "toolchain": "lean", "sourceDigest": "c"},
            "entries": [
                entry("source", "source/Contract.lean", "Contract.lean"),
                entry("metadata", "schema/noctium.json", "noctium.json"),
                entry("source", "source/Other.lean", "Other.lean"),
                entry("plan", "plan/entrypoint.impact.json", "call.impact.json"),
                entry("circuit", "circuit/entrypoint.zkir", "call.zkir"),
                entry("verifierKey", "keys/entrypoint.verifier", "entrypoint.verifier")
            ]
        },
        "metadata": {
            "schemaVersion": 4, "deployable": false,
            "contracts": [{"name": "Token", "line": 1, "entrypoints": [{
                "name": "call", "nativePlanSha256": "b", "span": {"line": 3, "column": 2},
                "assertionDiagnostics": messages
            }]}],
            "circuits": [{"name": "rule", "assertionDiagnostics": messages}]
        }
    })
}

fn content(build: &Value) -> Result<Value> {
    comparable(build["manifest"].clone(), build["metadata"].clone())
}

fn may_differ(path: &str) -> bool {
    DIFFERS
        .iter()
        .any(|allowed| match allowed.split_once("/*") {
            Some((start, end)) => {
                path.starts_with(start)
                    && path.contains("/assertionDiagnostics/")
                    && path.ends_with(end)
            }
            None => path == *allowed,
        })
}

fn paths(value: &Value, here: &str, found: &mut Vec<String>) {
    found.push(here.to_owned());
    match value {
        Value::Object(fields) => {
            for (name, field) in fields {
                paths(field, &format!("{here}/{name}"), found);
            }
        }
        Value::Array(items) => {
            for (index, item) in items.iter().enumerate() {
                paths(item, &format!("{here}/{index}"), found);
            }
        }
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
    }
}

fn is_same(changed: &Value) -> bool {
    content(changed).is_ok_and(|changed| changed == content(&build()).unwrap())
}

#[test]
fn only_source_text_and_message_positions_may_differ() {
    let original = build();
    assert!(is_same(&original));
    let mut found = Vec::new();
    paths(&original["manifest"], "/manifest", &mut found);
    paths(&original["metadata"], "/metadata", &mut found);
    let mut allowed = 0;
    for path in found {
        let mut changed = original.clone();
        let field = changed.pointer_mut(&path).unwrap();
        match field {
            Value::Bool(value) => *value = !*value,
            Value::Number(value) => *field = json!(value.as_u64().unwrap() + 1),
            Value::String(value) => value.push('x'),
            Value::Null | Value::Array(_) | Value::Object(_) => *field = json!("other"),
        }
        assert_eq!(is_same(&changed), may_differ(&path), "changed {path}");
        allowed += usize::from(may_differ(&path));
        if may_differ(&path) {
            *changed.pointer_mut(&path).unwrap() = json!([1]);
            assert!(!is_same(&changed), "another kind at {path}");
        }

        let mut added = original.clone();
        match added.pointer_mut(&path).unwrap() {
            Value::Object(fields) => {
                fields.insert("addedLater".into(), json!(1));
            }
            Value::Array(items) => items.push(json!(1)),
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => continue,
        }
        assert!(!is_same(&added), "added below {path}");
    }
    assert_eq!(allowed, 12);
}

#[test]
fn a_removed_or_repeated_part_differs() {
    let original = build();
    let mut found = Vec::new();
    paths(&original["manifest"], "/manifest", &mut found);
    paths(&original["metadata"], "/metadata", &mut found);
    for path in found {
        let (parent, name) = path.rsplit_once('/').unwrap();
        let mut removed = original.clone();
        match removed.pointer_mut(parent) {
            Some(Value::Object(fields)) if !parent.is_empty() => {
                fields.remove(name).unwrap();
            }
            Some(Value::Array(items)) => {
                items.remove(name.parse().unwrap());
            }
            _ => continue,
        }
        assert!(!is_same(&removed), "removed {path}");
    }
    let mut repeated = original.clone();
    let entries = repeated["manifest"]["entries"].as_array_mut().unwrap();
    let mut plan = entries[3].clone();
    plan["sha256"] = json!("hidden");
    entries.insert(0, plan);
    assert!(!is_same(&repeated));
}

#[test]
fn a_number_that_would_be_rounded_is_refused() {
    let rounded = |text: &str| {
        let mut changed = build();
        changed["metadata"]["bound"] = serde_json::from_str(text).unwrap();
        content(&changed)
    };
    let (left, right) = ("36893488147419103232", "36893488147419103233");
    let value = |text: &str| serde_json::from_str::<Value>(text).unwrap();
    assert_eq!(value(left), value(right));
    assert_eq!(rounded(left).err().unwrap().code, "invalid_json");
    assert!(rounded(&u64::MAX.to_string()).is_ok());
}
