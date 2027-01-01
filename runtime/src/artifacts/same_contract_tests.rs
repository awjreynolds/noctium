use super::*;
use serde_json::json;

const DIFFERS: [&str; 10] = [
    "/manifest/entries/0/sha256",
    "/manifest/entries/0/size",
    "/manifest/entries/1/sha256",
    "/manifest/entries/1/size",
    "/manifest/entries/6/sha256",
    "/manifest/entries/6/size",
    "/metadata/*/span/line",
    "/metadata/*/span/column",
    "/control/functions/*/span/line",
    "/control/functions/*/span/column",
];

fn build() -> Value {
    let entry = |role: &str, path: &str, name: &str| json!({"role": role, "name": name, "path": path, "size": 7, "sha256": "a".repeat(64)});
    let messages = json!([
        {"span": {"file": "Contract.lean", "line": 9, "column": 4}, "message": "too low"},
        {"span": {"file": "Contract.lean", "line": 12, "column": 4}, "message": "too high"}
    ]);
    let span = json!({"file": "Contract.lean", "line": 7, "column": 3});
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
                entry("verifierKey", "keys/entrypoint.verifier", "entrypoint.verifier"),
                entry("witnessControl", CONTROL, "mint.witness.control.json")
            ]
        },
        "metadata": {
            "schemaVersion": 4, "deployable": false,
            "contracts": [{"name": "Token", "line": 1, "entrypoints": [{
                "name": "call", "nativePlanSha256": "b", "span": {"line": 3, "column": 2},
                "assertionDiagnostics": messages
            }]}],
            "circuits": [{"name": "rule", "assertionDiagnostics": messages}]
        },
        "control": {
            "name": "mint", "span": {"line": 1, "column": 2}, "line": 3,
            "functions": [{"id": "s0", "line": 4, "body": [{
                "tag": "assert", "span": span, "message": "too low", "condition": {
                    "tag": "eq", "span": span, "left": {"tag": "uint", "value": 5, "span": span}
                }
            }]}]
        }
    })
}

fn content(build: &Value) -> Result<Value> {
    comparable(
        build["manifest"].clone(),
        build["metadata"].clone(),
        build["control"].clone(),
    )
}

fn may_differ(path: &str) -> bool {
    DIFFERS.iter().any(|allowed| {
        let Some((start, end)) = allowed.split_once("/*") else {
            return path == *allowed;
        };
        let message = start != "/metadata" || path.contains("/assertionDiagnostics/");
        path.starts_with(start) && message && path.ends_with(end)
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
    paths(&original["control"], "/control", &mut found);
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
    assert_eq!(allowed, 20);
}

#[test]
fn the_first_difference_names_an_operation_a_file_or_a_message() {
    let named = |change: fn(&mut Value)| {
        let (original, mut changed) = (build(), build());
        change(&mut changed);
        let operations = |build: &Value| {
            let transfer = ("transfer".to_owned(), content(&original).unwrap());
            vec![("mint".to_owned(), content(build).unwrap()), transfer]
        };
        first_difference(&operations(&original), &operations(&changed))
    };
    let message = "/metadata/contracts/0/entrypoints/0/assertionDiagnostics/0/message";
    let quoted = "message \"too low\" is now \"below\"";
    for (change, expected) in [
        (
            (|build| *build.pointer_mut("/manifest/entries/4/sha256").unwrap() = json!("b"))
                as fn(&mut Value),
            "file circuit/entrypoint.zkir of operation mint",
        ),
        (
            |build| {
                *build
                    .pointer_mut("/control/functions/0/body/0/condition/left/value")
                    .unwrap() = json!(6);
            },
            "functions.0.body.0.condition.left.value in the control of operation mint",
        ),
        (
            |build| {
                *build
                    .pointer_mut("/control/functions/0/body/0/message")
                    .unwrap() = json!("below")
            },
            quoted,
        ),
    ] {
        assert_eq!(named(change), expected);
    }
    let mut changed = build();
    *changed.pointer_mut(message).unwrap() = json!("below");
    let set = |name: &str, build: &Value| vec![(name.to_owned(), content(build).unwrap())];
    assert_eq!(
        first_difference(&set("mint", &build()), &set("mint", &changed)),
        quoted
    );
    let (arrive, mut both) = (set("arrive", &build()), set("arrive", &build()));
    both.extend(set("enter", &build()));
    assert_eq!(
        first_difference(&arrive, &set("enter", &build())),
        "operation arrive is missing"
    );
    assert_eq!(first_difference(&arrive, &both), "operation enter is new");
}

#[test]
fn a_removed_or_repeated_part_differs() {
    let original = build();
    let mut found = Vec::new();
    paths(&original["manifest"], "/manifest", &mut found);
    paths(&original["metadata"], "/metadata", &mut found);
    paths(&original["control"], "/control", &mut found);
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
fn a_listed_control_plan_must_be_read() {
    let mut unread = build();
    unread["control"] = Value::Null;
    assert_eq!(content(&unread).err().unwrap().code, "invalid_manifest");
    let entries = unread["manifest"]["entries"].as_array_mut().unwrap();
    entries.pop();
    assert!(content(&unread).is_ok());
}

#[test]
fn a_number_that_would_be_rounded_is_refused() {
    let rounded = |document: &str, text: &str| {
        let mut changed = build();
        changed[document]["bound"] = serde_json::from_str(text).unwrap();
        content(&changed)
    };
    let (left, right) = ("36893488147419103232", "36893488147419103233");
    let value = |text: &str| serde_json::from_str::<Value>(text).unwrap();
    assert_eq!(value(left), value(right));
    for document in ["metadata", "control"] {
        assert_eq!(rounded(document, left).err().unwrap().code, "invalid_json");
        assert!(rounded(document, &u64::MAX.to_string()).is_ok());
    }
}

/// Returns one contract whose control plan is written in this number of bytes.
fn contract_with_control(control: &Value, bytes: usize) -> ContractBundleSet {
    let fixture = crate::bundles::Fixture::new();
    fixture.assemble("bundle");
    let folder = fixture.path("bundle");
    let manifest = fs::read(folder.join("manifest.json")).unwrap();
    let mut bundle = verify(&folder, Some(&digest(&manifest))).unwrap();
    let mut text = control.to_string().into_bytes();
    text.resize(bytes, b' ');
    bundle.manifest.entries.push(Entry {
        role: Role::WitnessControl,
        name: "call.witness.control.json".into(),
        path: CONTROL.into(),
        size: text.len() as u64,
        sha256: digest(&text),
    });
    bundle.files.insert(CONTROL.into(), text);
    ContractBundleSet::new(vec![bundle]).unwrap()
}

#[test]
fn a_control_text_of_8_mib_is_compared() {
    const LIMIT: usize = 8 * 1024 * 1024;
    let control = build()["control"].clone();
    let mut changed = control.clone();
    changed["name"] = json!("burn");
    let short = contract_with_control(&control, 2048);
    let compared = |control, bytes| short.compare(&contract_with_control(control, bytes));
    assert!(matches!(compared(&control, LIMIT), Ok(Comparison::Same)));
    assert!(matches!(
        compared(&changed, LIMIT),
        Ok(Comparison::Different(reason)) if reason == "name in the control of operation call"
    ));
    let refused = compared(&control, LIMIT + 1).err().unwrap();
    assert_eq!(refused.code, "limit_exceeded");
}
