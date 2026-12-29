use super::{Result, require};
use serde_json::{Map, Value};

const MESSAGES: &str = "assertionDiagnostics";
const ASSERTION: &str = "assertThen";

pub(super) fn check(circuits: &[Value], plan: &Value, entrypoint: &Value) -> Result<()> {
    let circuit = &plan["circuit"];
    let Some(file) = circuit.get("file") else {
        return check_migration(circuits, plan);
    };
    let mut named = circuits.iter().filter(|row| row.get("file") == Some(file));
    let (Some(row), None) = (named.next(), named.next()) else {
        return require(
            false,
            "plan_mismatch",
            "the metadata needs exactly one circuit with the standalone file of the plan",
        );
    };
    require(
        without(row, &["name", MESSAGES]) == without(circuit, &["name"]),
        "plan_mismatch",
        "plan circuit schema differs from compiler metadata",
    )?;
    require(
        declaration(plan).is_some_and(|name| row["name"] == name),
        "plan_mismatch",
        "circuit row does not have the name of the declaration in the plan",
    )?;
    require(
        has_own_messages(row, plan, entrypoint),
        "plan_mismatch",
        "circuit assertion messages differ from those of the entrypoint",
    )
}

fn check_migration(circuits: &[Value], plan: &Value) -> Result<()> {
    let contract = plan["contractName"].as_str().unwrap_or_default();
    let circuit = format!("{contract}.migrate");
    require(
        plan["priorState"].is_array()
            && plan["entrypoint"] == "migrate"
            && plan["circuit"]["name"] == *circuit,
        "plan_mismatch",
        "only the plan of a migration names no standalone file",
    )?;
    let file = format!("{circuit}.zkir");
    require(
        circuits
            .iter()
            .all(|row| row["name"] != *circuit && row["file"] != *file),
        "plan_mismatch",
        "a migration has no standalone circuit in the metadata",
    )
}

fn without(value: &Value, names: &[&str]) -> Option<Map<String, Value>> {
    let mut fields = value.as_object()?.clone();
    for name in names {
        fields.remove(*name);
    }
    Some(fields)
}

fn declaration(plan: &Value) -> Option<&str> {
    let circuit = plan["circuit"]["name"].as_str()?;
    let declaration = plan["circuit"]["file"].as_str()?.strip_suffix(".zkir")?;
    let contract = plan["contractName"].as_str()?;
    let in_module = format!("{contract}.__moduleCircuit.{circuit}");
    (declaration == circuit || declaration == in_module).then_some(declaration)
}

fn messages(value: &Value) -> Option<&[Value]> {
    value
        .get(MESSAGES)
        .map_or(Some(&[]), |rows| rows.as_array().map(Vec::as_slice))
}

fn has_own_messages(row: &Value, plan: &Value, entrypoint: &Value) -> bool {
    let (Some(own), Some(all)) = (messages(row), messages(entrypoint)) else {
        return false;
    };
    let length = |value: &Value| value.as_array().map_or(0, Vec::len);
    let in_circuit = assertions_in_expressions(&plan["circuit"]);
    let elsewhere = assertions_in_expressions(plan) - in_circuit;
    all.starts_with(own)
        && own.len() <= length(&plan["circuit"]["constraints"]) + in_circuit
        && all.len() - own.len() <= length(&plan["guards"]) + elsewhere
}

fn assertions_in_expressions(value: &Value) -> usize {
    match value {
        Value::Object(fields) => {
            let own = fields.contains_key(ASSERTION) || value["tag"] == ASSERTION;
            usize::from(own)
                + fields
                    .values()
                    .map(assertions_in_expressions)
                    .sum::<usize>()
        }
        Value::Array(items) => items.iter().map(assertions_in_expressions).sum(),
        Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => 0,
    }
}
