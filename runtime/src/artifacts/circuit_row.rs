use super::{Result, require};
use serde_json::{Map, Value};

const MESSAGES: &str = "assertionDiagnostics";

pub(super) fn check(circuits: &[Value], plan: &Value, entrypoint: &Value) -> Result<()> {
    let circuit = &plan["circuit"];
    let Some(file) = circuit.get("file") else {
        return require(
            !circuits.iter().any(|row| names_circuit_of(plan, row)),
            "plan_mismatch",
            "the metadata has a standalone circuit that the plan does not name",
        );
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

fn without(value: &Value, names: &[&str]) -> Option<Map<String, Value>> {
    let mut fields = value.as_object()?.clone();
    for name in names {
        fields.remove(*name);
    }
    Some(fields)
}

fn declarations(plan: &Value) -> Option<[String; 2]> {
    let circuit = plan["circuit"]["name"].as_str()?;
    let contract = plan["contractName"].as_str()?;
    let in_module = format!("{contract}.__moduleCircuit.{circuit}");
    Some([circuit.to_owned(), in_module])
}

fn names_circuit_of(plan: &Value, row: &Value) -> bool {
    declarations(plan).is_none_or(|names| names.iter().any(|name| row["name"] == **name))
}

fn declaration(plan: &Value) -> Option<&str> {
    let declaration = plan["circuit"]["file"].as_str()?.strip_suffix(".zkir")?;
    declarations(plan)?
        .iter()
        .any(|name| name == declaration)
        .then_some(declaration)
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
    let constraints = length(&plan["circuit"]["constraints"]);
    let one_for_each_check = all.len() == constraints + length(&plan["guards"]);
    all.starts_with(own) && (!one_for_each_check || own.len() == constraints)
}
