use super::super::descriptor::{field, list, text};
use crate::{ScalarType, value::input_value};
use anyhow::{Result, anyhow, bail};
use serde_json::Value as Json;
#[cfg(test)]
use serde_json::json;
use std::collections::{BTreeMap, BTreeSet};

pub(in crate::control) fn native_binding_version(binding: &Json) -> Result<u32> {
    field(binding, "schemaVersion")?
        .as_u64()
        .and_then(|version| u32::try_from(version).ok())
        .ok_or_else(|| anyhow!("invalid native witness binding version"))
}

pub(super) fn guard_references(
    value: &Json,
    scope: &mut Vec<String>,
    references: &mut BTreeSet<String>,
) -> Result<()> {
    match value {
        Json::Object(object) if object.get("tag").and_then(Json::as_str) == Some("reference") => {
            let reference = text(value, "name")?.to_owned();
            if !scope.iter().rev().any(|name| name == &reference) {
                references.insert(reference);
            }
        }
        Json::Object(object) if object.get("tag").and_then(Json::as_str) == Some("let") => {
            guard_references(field(value, "value")?, scope, references)?;
            scope.push(text(value, "name")?.to_owned());
            guard_references(field(value, "body")?, scope, references)?;
            scope.pop();
        }
        Json::Object(object) if object.get("tag").and_then(Json::as_str) == Some("lets") => {
            let outer = scope.len();
            for binding in list(value, "bindings")? {
                let Some([name, initializer]) = binding.as_array().map(Vec::as_slice) else {
                    bail!("invalid native witness guard binding");
                };
                guard_references(initializer, scope, references)?;
                let name = name
                    .as_str()
                    .ok_or_else(|| anyhow!("invalid native witness guard binding name"))?;
                scope.push(name.to_owned());
            }
            let result = guard_references(field(value, "body")?, scope, references);
            scope.truncate(outer);
            result?;
        }
        Json::Object(object) => {
            for child in object.values() {
                guard_references(child, scope, references)?;
            }
        }
        Json::Array(values) => {
            for child in values {
                guard_references(child, scope, references)?;
            }
        }
        Json::Null | Json::Bool(_) | Json::Number(_) | Json::String(_) => {}
    }
    Ok(())
}

#[cfg(test)]
#[test]
fn grouped_guard_bindings_only_scope_later_expressions() -> Result<()> {
    let reference = |name: &str| json!({"tag": "reference", "name": name});
    let guard = json!({
        "tag": "lets",
        "bindings": [
            ["first", reference("input")],
            ["second", reference("first")],
            ["third", reference("later")],
            ["later", reference("second")]
        ],
        "body": reference("third")
    });
    let mut references = BTreeSet::new();
    guard_references(&guard, &mut Vec::new(), &mut references)?;
    assert_eq!(references, BTreeSet::from(["input".into(), "later".into()]));
    Ok(())
}

pub(super) fn guard_is_bool(
    expression: &crate::Expr,
    input_types: &BTreeMap<String, String>,
    locals: &mut Vec<(String, bool)>,
) -> Result<bool> {
    use crate::Expr;
    Ok(match expression {
        Expr::Bool { .. } => true,
        Expr::Reference { name } => locals
            .iter()
            .rev()
            .find(|(local, _)| local == name)
            .map(|(_, is_bool)| *is_bool)
            .or_else(|| {
                input_types
                    .get(name)
                    .map(|ty| ScalarType::parse(ty).is_ok_and(|ty| ty == ScalarType::Bool))
            })
            .unwrap_or(false),
        Expr::Eq { .. } | Expr::Ult { .. } => true,
        Expr::BoolAnd { left, right }
        | Expr::BoolOr { left, right }
        | Expr::BoolXor { left, right } => {
            guard_is_bool(left, input_types, locals)? && guard_is_bool(right, input_types, locals)?
        }
        Expr::Cast { ty, .. } => ScalarType::parse(ty)? == ScalarType::Bool,
        Expr::Let { name, value, body } => {
            let is_bool = guard_is_bool(value, input_types, locals)?;
            locals.push((name.clone(), is_bool));
            let result = guard_is_bool(body, input_types, locals)?;
            locals.pop();
            result
        }
        Expr::Lets { bindings, body } => {
            let old_len = locals.len();
            for (name, value) in bindings {
                let is_bool = guard_is_bool(value, input_types, locals)?;
                locals.push((name.clone(), is_bool));
            }
            let result = guard_is_bool(body, input_types, locals)?;
            locals.truncate(old_len);
            result
        }
        Expr::AssertThen { condition, body } => {
            guard_is_bool(condition, input_types, locals)?
                && guard_is_bool(body, input_types, locals)?
        }
        Expr::Select { condition, yes, no } => {
            guard_is_bool(condition, input_types, locals)?
                && guard_is_bool(yes, input_types, locals)?
                && guard_is_bool(no, input_types, locals)?
        }
        _ => false,
    })
}

pub(in crate::control) fn evaluate_native_guard(
    call: &Json,
    input_types: &BTreeMap<String, String>,
    circuit_values: &BTreeMap<String, Json>,
) -> Result<bool> {
    let guard = field(call, "guard")?;
    let expression: crate::Expr = serde_json::from_value(guard.clone())
        .map_err(|_| anyhow!("invalid native witness guard"))?;
    let mut references = BTreeSet::new();
    guard_references(guard, &mut Vec::new(), &mut references)?;
    let environment = references
        .into_iter()
        .map(|name| {
            let value = circuit_values
                .get(&name)
                .ok_or_else(|| anyhow!("native witness guard input is unavailable"))?;
            let ty = input_types
                .get(&name)
                .ok_or_else(|| anyhow!("unknown native witness guard input"))?;
            Ok((name, input_value(ty, value)?))
        })
        .collect::<Result<crate::Environment>>()?;
    crate::evaluate(&expression, &environment)?.boolean()
}
