use serde_json::Value as Json;
use std::collections::BTreeMap;

const UNREADABLE: &str = "Invalid compiled plan. Rebuild both versions.";

pub(super) fn compare_declarations(old: &[u8], new: &[u8]) -> Result<(), String> {
    fn fields(bytes: &[u8]) -> Result<BTreeMap<String, &serde_json::value::RawValue>, String> {
        serde_json::from_slice(bytes).map_err(|_| UNREADABLE.into())
    }
    let prior = fields(old)?;
    let next = fields(new)?;
    for field in [
        "contractName",
        "target",
        "targetProfile",
        "stateLayout",
        "state",
        "constructor",
        "opaqueBytesCodec",
        "priorState",
    ] {
        if prior.get(field).map(|v| v.get()) != next.get(field).map(|v| v.get()) {
            return Err(format!(
                "{field} changed. Restore the recorded declaration or use deploy --new."
            ));
        }
    }
    Ok(())
}

pub(super) fn caller_changes(
    operation: &str,
    old: &[u8],
    new: &[u8],
) -> Result<Vec<String>, String> {
    let read = |bytes| serde_json::from_slice::<Json>(bytes).map_err(|_| String::from(UNREADABLE));
    let (old, new) = (read(old)?, read(new)?);
    let mut found = Vec::new();
    for (path, what) in [
        ("/circuit/inputs", "input"),
        ("/circuit/outputs", "answer"),
        ("/returns", "answer"),
    ] {
        let values = [signature(&old, path)?, signature(&new, path)?];
        compare_values(&format!("{operation} {what}"), &values, &mut found);
    }
    for (path, what) in [
        ("/callInputs", "arguments"),
        ("/callInputViews", "arguments"),
        ("/circuit/inputViews", "arguments"),
        ("/returnViews", "answers"),
    ] {
        if found.is_empty() && old.pointer(path) != new.pointer(path) {
            found.push(format!("{operation}: the form of its {what} changed"));
        }
    }
    Ok(found)
}

type Signature = Vec<(String, [String; 2])>;

fn signature(plan: &Json, path: &str) -> Result<Signature, String> {
    let Some(values) = plan.pointer(path) else {
        return Ok(Vec::new());
    };
    let text = |value: &Json, key| value[key].as_str().map(readable).ok_or(UNREADABLE);
    values
        .as_array()
        .ok_or(UNREADABLE)?
        .iter()
        .map(|value| {
            let name = value["name"].as_str().ok_or(UNREADABLE)?.to_owned();
            Ok((name, [text(value, "type")?, text(value, "visibility")?]))
        })
        .collect()
}

fn readable(name: &str) -> String {
    let values = name
        .strip_prefix("UIntRange<")
        .and_then(|rest| rest.strip_suffix('>'))
        .and_then(|bound| bound.parse::<u128>().ok());
    match (name, values) {
        ("UIntRange<340282366920938463463374607431768211456>", _) => "UInt 128".into(),
        (_, Some(bound)) if bound > 1 && bound.is_power_of_two() => {
            format!("UInt {}", bound.trailing_zeros())
        }
        _ => name.into(),
    }
}

fn compare_values(label: &str, [old, new]: &[Signature; 2], found: &mut Vec<String>) {
    let before = found.len();
    for (name, prior) in old {
        match new.iter().find(|(other, _)| other == name) {
            None => found.push(format!("{label} {name} removed")),
            Some((_, next)) => {
                for (was, is) in prior.iter().zip(next).filter(|(was, is)| was != is) {
                    found.push(format!("{label} {name}: {was} became {is}"));
                }
            }
        }
    }
    for (name, _) in new {
        if !old.iter().any(|(other, _)| other == name) {
            found.push(format!("{label} {name} added"));
        }
    }
    if found.len() == before && old != new {
        found.push(format!("{label}s stand in another order"));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::{Value as Json, json};

    const CHANGED: &str = " changed. Restore the recorded declaration or use deploy --new.";

    #[test]
    fn project_upgrade_checks_each_declaration_byte() {
        let plan = json!({
            "contractName":"Test","target":"local","targetProfile":{"ledger":10,"zkir":4},
            "stateLayout":{"kind":"array","width":2},
            "state":[{"name":"x","type":"UInt","sealed":true},{"name":"y","type":"UInt"}],
            "constructor":{"params":["x"],"body":[{"value":1}]},"opaqueBytesCodec":"bytes","priorState":[{"name":"x"}]
        });
        let bytes = serde_json::to_vec(&plan).unwrap();
        let check = |fault: Json| {
            let altered = serde_json::to_vec(&fault).unwrap();
            for (old, new) in [(&bytes, &altered), (&altered, &bytes)] {
                let refused = compare_declarations(old, new).unwrap_err();
                assert!(refused.ends_with(CHANGED), "{refused}");
            }
        };
        fn faults(value: &Json, emit: &mut dyn FnMut(Json)) {
            match value {
                Json::Object(fields) => {
                    let mut added = value.clone();
                    added["added"] = json!(1);
                    emit(added);
                    for (name, child) in fields {
                        let mut removed = value.clone();
                        removed.as_object_mut().unwrap().remove(name);
                        emit(removed);
                        faults(child, &mut |changed| {
                            let mut copy = value.clone();
                            copy[name] = changed;
                            emit(copy)
                        });
                    }
                }
                Json::Array(items) => {
                    let mut added = value.clone();
                    added.as_array_mut().unwrap().push(Json::Null);
                    emit(added);
                    for (index, child) in items.iter().enumerate() {
                        let mut removed = value.clone();
                        removed.as_array_mut().unwrap().remove(index);
                        emit(removed);
                        faults(child, &mut |changed| {
                            let mut copy = value.clone();
                            copy[index] = changed;
                            emit(copy)
                        });
                    }
                }
                _ => emit(Json::Null),
            }
        }
        for (key, value) in plan.as_object().unwrap() {
            let mut removed = plan.clone();
            removed.as_object_mut().unwrap().remove(key);
            check(removed);
            faults(value, &mut |changed| {
                let mut copy = plan.clone();
                copy[key] = changed;
                check(copy)
            });
        }
        let mut reordered = plan.clone();
        reordered["state"].as_array_mut().unwrap().reverse();
        check(reordered);
        let spaced = plan.to_string().replace("[{", "[ {");
        let refused = compare_declarations(&bytes, spaced.as_bytes()).unwrap_err();
        assert!(refused.ends_with(CHANGED), "{refused}");
        let mut body = plan.clone();
        body["guards"] = json!([false]);
        compare_declarations(&bytes, &serde_json::to_vec(&body).unwrap()).unwrap();
    }

    macro_rules! plan {
        ($version:literal, $operation:literal) => {
            include_bytes!(concat!(
                "../../tests/fixtures/upgrade-surface/",
                $version,
                "/Mine.",
                $operation,
                ".impact.json"
            ))
        };
    }

    fn both_ways(operation: &str, old: &[u8], new: &[u8]) -> [Result<Vec<String>, String>; 2] {
        [(old, new), (new, old)].map(|(old, new)| {
            compare_declarations(old, new)?;
            caller_changes(operation, old, new)
        })
    }

    #[test]
    fn a_changed_input_type_names_the_operation_and_the_input() {
        assert_eq!(
            both_ways("mint", plan!("v1", "mint"), plan!("v3", "mint")),
            [
                Ok(vec!["mint input amount: UInt 32 became UInt 16".into()]),
                Ok(vec!["mint input amount: UInt 16 became UInt 32".into()]),
            ]
        );
    }

    #[test]
    fn a_new_rule_inside_an_operation_leaves_the_callers_alone() {
        assert_eq!(
            both_ways("transfer", plan!("v1", "transfer"), plan!("v5", "transfer")),
            [Ok(Vec::new()), Ok(Vec::new())]
        );
    }

    #[test]
    fn another_stored_field_or_first_value_needs_a_new_deployment() {
        let versions: [(&str, &[u8]); 5] = [
            ("state", plan!("v2", "mint")),
            ("state", plan!("v6", "mint")),
            ("state", plan!("v7", "mint")),
            ("constructor", plan!("v8", "mint")),
            ("state", plan!("v9", "mint")),
        ];
        for (field, version) in versions {
            let refused = Err(format!("{field}{CHANGED}"));
            assert_eq!(
                both_ways("mint", plan!("v1", "mint"), version),
                [refused.clone(), refused]
            );
        }
    }

    type Edit<'a> = &'a dyn Fn(&mut Json);

    fn changed(edit: impl Fn(&mut Json)) -> Vec<u8> {
        let mut plan = serde_json::from_slice(plan!("v1", "mint")).unwrap();
        edit(&mut plan);
        serde_json::to_vec(&plan).unwrap()
    }

    #[test]
    fn every_change_of_what_a_caller_sees_is_named() {
        let edits: [(Edit<'_>, &str); 8] = [
            (
                &|plan| plan["circuit"]["inputs"][1]["visibility"] = json!("private"),
                "mint input to: public became private",
            ),
            (
                &|plan| {
                    plan["circuit"]["inputs"].as_array_mut().unwrap().remove(1);
                },
                "mint input to removed",
            ),
            (
                &|plan| plan["circuit"]["inputs"].as_array_mut().unwrap().swap(1, 2),
                "mint inputs stand in another order",
            ),
            (
                &|plan| {
                    plan["circuit"]["inputs"][1]["type"] =
                        json!("UIntRange<340282366920938463463374607431768211456>")
                },
                "mint input to: Bytes<32> became UInt 128",
            ),
            (
                &|plan| {
                    plan["circuit"]["outputs"] =
                        json!([{"name":"sum","type":"Bool","visibility":"public","expression":{}}])
                },
                "mint answer sum added",
            ),
            (
                &|plan| plan["returns"] = json!([{"name":"done","type":"UIntRange<11>","visibility":"public","expression":{}}]),
                "mint answer done added",
            ),
            (
                &|plan| plan["callInputViews"] = json!([1]),
                "mint: the form of its arguments changed",
            ),
            (
                &|plan| plan["returnViews"] = json!([1]),
                "mint: the form of its answers changed",
            ),
        ];
        for (edit, expected) in edits {
            assert_eq!(
                caller_changes("mint", plan!("v1", "mint"), &changed(edit)),
                Ok(vec![expected.into()])
            );
        }
    }

    #[test]
    fn a_circuit_file_name_and_the_steps_are_no_concern_of_the_callers() {
        for field in ["nativeCircuitFile", "operations", "guards", "reads"] {
            let other = changed(|plan| plan[field] = json!("other"));
            assert_eq!(
                both_ways("mint", plan!("v1", "mint"), &other),
                [Ok(Vec::new()), Ok(Vec::new())],
                "{field}"
            );
        }
    }

    #[test]
    fn one_operation_alone_may_use_opaque_bytes_or_a_prior_state() {
        for field in ["opaqueBytesCodec", "priorState"] {
            let marked = changed(|plan| plan[field] = json!("one"));
            assert_eq!(compare_declarations(&marked, &marked), Ok(()));
            assert_eq!(
                compare_declarations(plan!("v1", "mint"), &marked),
                Err(format!("{field}{CHANGED}"))
            );
        }
    }

    #[test]
    fn a_plan_without_readable_inputs_is_refused() {
        for edit in [
            (&|plan: &mut Json| plan["circuit"]["inputs"] = json!(1)) as Edit<'_>,
            &|plan| plan["circuit"]["inputs"][0]["type"] = json!(1),
            &|plan| plan["circuit"]["inputs"][0]["name"] = Json::Null,
        ] {
            assert_eq!(
                caller_changes("mint", plan!("v1", "mint"), &changed(edit)),
                Err(UNREADABLE.into())
            );
        }
        assert_eq!(
            caller_changes("mint", b"no plan", plan!("v1", "mint")),
            Err(UNREADABLE.into())
        );
    }
}
