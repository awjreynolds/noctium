use crate::artifacts::{Role, VerifiedBundle};
use serde_json::Value as Json;
use std::collections::{BTreeMap, BTreeSet};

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

pub(super) struct Interface<'a> {
    pub(super) plan: &'a [u8],
    pub(super) control: Option<&'a Json>,
}

pub(super) fn caller_changes(
    operation: &str,
    old: &Interface<'_>,
    new: &Interface<'_>,
) -> Result<Vec<String>, String> {
    let read =
        |side: &Interface<'_>| serde_json::from_slice::<Json>(side.plan).map_err(|_| UNREADABLE);
    let hosted = [host_inputs(old.control)?, host_inputs(new.control)?];
    let (old, new) = (read(old)?, read(new)?);
    let mut found = Differences::default();
    let [prior, next] = hosted;
    let (prior, prior_forms) = inputs_of(prior, &old)?;
    let (next, next_forms) = inputs_of(next, &new)?;
    let label = format!("{operation} input");
    compare_values(&label, &[prior, next], &mut found);
    compare_forms(&label, &[prior_forms, next_forms], &mut found);
    for (path, what) in [("/circuit/outputs", "answer"), ("/returns", "answer")] {
        let values = [signature(&old, path)?, signature(&new, path)?];
        compare_values(&format!("{operation} {what}"), &values, &mut found);
    }
    for (path, what) in [
        ("/callInputs", "call argument"),
        ("/callInputViews", "argument"),
        ("/circuit/inputViews", "circuit argument"),
        ("/returnViews", "answer"),
    ] {
        let forms = [forms(&old, path)?, forms(&new, path)?];
        compare_forms(&format!("{operation} {what}"), &forms, &mut found);
    }
    Ok(found.lines)
}

#[derive(Default)]
struct Differences {
    lines: Vec<String>,
    values: BTreeSet<String>,
    reordered: bool,
}

const INPUTS: &str = "/circuit/inputs";

type Signature = Vec<(String, [String; 2])>;

type Inputs = (Signature, Forms);

fn inputs_of(hosted: Option<Inputs>, plan: &Json) -> Result<Inputs, &'static str> {
    match hosted {
        Some(inputs) => Ok(inputs),
        None => Ok((signature(plan, INPUTS)?, Vec::new())),
    }
}

fn host_inputs(control: Option<&Json>) -> Result<Option<Inputs>, &'static str> {
    let Some(control) = control else {
        return Ok(None);
    };
    let mut forms = Vec::new();
    let mut inputs = signature(control, "/inputs")?;
    for (name, [kind, _]) in &mut inputs {
        if let Some(id) = kind.strip_prefix("Aggregate:") {
            let types = control["types"].as_array().ok_or(UNREADABLE)?;
            let found = types.iter().find(|entry| entry["id"] == id);
            let schema = &found.ok_or(UNREADABLE)?["schema"];
            forms.push((name.clone(), schema.clone()));
            *kind = "record".into();
        }
    }
    Ok(Some((inputs, forms)))
}

fn signature(plan: &Json, path: &str) -> Result<Signature, &'static str> {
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

fn compare_values(label: &str, [old, new]: &[Signature; 2], found: &mut Differences) {
    for (name, prior) in old {
        let changes: Vec<String> = match new.iter().find(|(other, _)| other == name) {
            None => vec!["removed".into()],
            Some((_, next)) => (prior.iter().zip(next))
                .filter(|(was, is)| was != is)
                .map(|(was, is)| format!("{was} became {is}"))
                .collect(),
        };
        for change in changes {
            let gap = if change == "removed" { " " } else { ": " };
            found.lines.push(format!("{label} {name}{gap}{change}"));
            found.values.insert(name.clone());
        }
    }
    for (name, _) in new {
        if !old.iter().any(|(other, _)| other == name) {
            found.lines.push(format!("{label} {name} added"));
            found.values.insert(name.clone());
        }
    }
    if another_order(old, new) {
        found.lines.push(format!("{label}s stand in another order"));
        found.reordered = true;
    }
}

fn another_order<T, U>(old: &[(String, T)], new: &[(String, U)]) -> bool {
    let kept = new.iter().map(|(name, _)| name);
    let kept = kept.filter(|name| old.iter().any(|(other, _)| other == *name));
    let prior = old.iter().map(|(name, _)| name);
    !prior
        .filter(|name| new.iter().any(|(other, _)| other == *name))
        .eq(kept)
}

type Forms = Vec<(String, Json)>;

fn forms(plan: &Json, path: &str) -> Result<Forms, &'static str> {
    let Some(forms) = plan.pointer(path) else {
        return Ok(Vec::new());
    };
    let forms = forms.as_array().ok_or(UNREADABLE)?;
    let named = |form: &Json| Some((form_name(form)?.to_owned(), form.clone()));
    let named: Option<Forms> = forms.iter().map(named).collect();
    named.ok_or(UNREADABLE)
}

fn form_name(form: &Json) -> Option<&str> {
    form.as_str().or_else(|| form["name"].as_str())
}

fn compare_forms(label: &str, [old, new]: &[Forms; 2], found: &mut Differences) {
    let find = |forms: &Forms, name: &str| {
        let form = forms.iter().find(|(other, _)| other == name);
        form.map(|(_, form)| form.clone())
    };
    let names: BTreeSet<&String> = old.iter().chain(new).map(|(name, _)| name).collect();
    for name in names {
        let forms = [find(old, name), find(new, name)];
        let values = forms.iter().flatten().flat_map(|form| {
            let fields = form["fields"].as_array().map_or(&[][..], Vec::as_slice);
            fields.iter().filter_map(form_name)
        });
        let named =
            found.values.contains(name) || values.into_iter().any(|v| found.values.contains(v));
        if forms[0] != forms[1] && !named {
            found.lines.push(format!("{label} {name} has another form"));
            found.values.insert(name.clone());
        }
    }
    if another_order(old, new) && !found.reordered {
        found.lines.push(format!("{label}s stand in another order"));
        found.reordered = true;
    }
}

type Compiled<'a> = (&'a VerifiedBundle, Option<&'a Json>);

/// Returns the changes that callers of one operation see, or refuses its new bundle and control plan.
pub(super) fn compare_operation(
    name: &str,
    (old, old_control): Compiled,
    (new, new_control): Compiled,
) -> Result<Vec<String>, String> {
    let invalid = |_| "Missing compiled plan. Rebuild the project.";
    for role in [Role::Plan, Role::Metadata] {
        compare_declarations(
            old.file(role).map_err(invalid)?,
            new.file(role).map_err(invalid)?,
        )?;
    }
    let callers = caller_changes(
        name,
        &Interface {
            plan: old.file(Role::Plan).map_err(invalid)?,
            control: old_control,
        },
        &Interface {
            plan: new.file(Role::Plan).map_err(invalid)?,
            control: new_control,
        },
    )?;
    if old.file(Role::Profile).map_err(invalid)? != new.file(Role::Profile).map_err(invalid)? {
        return Err("Target profile changed. Restore the target or use deploy --new.".into());
    }
    Ok(callers)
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

    fn changes(operation: &str, old: &[u8], new: &[u8]) -> Result<Vec<String>, String> {
        let side = |plan| Interface {
            plan,
            control: None,
        };
        caller_changes(operation, &side(old), &side(new))
    }

    fn both_ways(operation: &str, old: &[u8], new: &[u8]) -> [Result<Vec<String>, String>; 2] {
        [(old, new), (new, old)].map(|(old, new)| {
            compare_declarations(old, new)?;
            changes(operation, old, new)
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
    fn a_new_rule_inside_an_operation_changes_no_input_and_no_answer() {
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
        let edits: [(Edit<'_>, &str); 11] = [
            (
                &|plan| plan["circuit"]["inputs"][2]["type"] = json!("UIntRange<1>"),
                "mint input amount: UInt 32 became UIntRange<1>",
            ),
            (
                &|plan| plan["circuit"]["inputs"][2]["type"] = json!("UIntRange<11>"),
                "mint input amount: UInt 32 became UIntRange<11>",
            ),
            (
                &|plan| {
                    plan["circuit"]["inputs"]
                        .as_array_mut()
                        .unwrap()
                        .push(json!({"name":"memo","type":"Bytes<32>","visibility":"public"}));
                },
                "mint input memo added",
            ),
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
                &|plan| plan["callInputViews"] = json!([{"name":"order","fields":["order.id"]}]),
                "mint argument order has another form",
            ),
            (
                &|plan| plan["returnViews"] = json!([{"name":"receipt","fields":["paid"]}]),
                "mint answer receipt has another form",
            ),
        ];
        for (edit, expected) in edits {
            assert_eq!(
                changes("mint", plan!("v1", "mint"), &changed(edit)),
                Ok(vec![expected.into()])
            );
        }
    }

    fn named(old: &[u8], new: &[u8]) -> Vec<String> {
        changes("mint", old, new).unwrap()
    }

    #[test]
    fn a_changed_type_and_a_changed_order_are_both_named() {
        let new = changed(|plan| {
            let inputs = plan["circuit"]["inputs"].as_array_mut().unwrap();
            inputs.swap(1, 2);
            inputs[1]["type"] = json!("UIntRange<65536>");
        });
        assert_eq!(
            named(plan!("v1", "mint"), &new),
            [
                "mint input amount: UInt 32 became UInt 16",
                "mint inputs stand in another order",
            ]
        );
    }

    #[test]
    fn a_removed_input_alone_is_no_other_order() {
        let new = changed(|plan| {
            plan["circuit"]["inputs"].as_array_mut().unwrap().remove(0);
        });
        assert_eq!(
            named(plan!("v1", "mint"), &new),
            ["mint input secret removed"]
        );
    }

    #[test]
    fn each_changed_form_is_named_beside_a_changed_type() {
        let form = |name: &str, field: &str, kind: &str| json!({"name":name,"fields":[{"name":field,"type":kind}]});
        let old = changed(|plan| {
            plan["callInputViews"] = json!([
                form("amount", "amount", "UInt 32"),
                form("order", "order.id", "UInt 8"),
            ]);
        });
        let new = changed(|plan| {
            plan["circuit"]["inputs"][2]["type"] = json!("UIntRange<65536>");
            plan["callInputViews"] = json!([
                form("amount", "amount", "UInt 16"),
                form("order", "order.id", "UInt 16"),
            ]);
            plan["callInputs"] = json!(["to"]);
            plan["returnViews"] = json!([form("receipt", "paid", "UInt 8")]);
        });
        assert_eq!(
            named(&old, &new),
            [
                "mint input amount: UInt 32 became UInt 16",
                "mint call argument to has another form",
                "mint argument order has another form",
                "mint answer receipt has another form",
            ]
        );
    }

    #[test]
    fn one_cause_gives_one_line() {
        let form = |kind: &str| json!([{"name":"pay","fields":[{"name":"amount","type":kind}]}]);
        let old = changed(|plan| plan["callInputViews"] = form("UInt 32"));
        let new = changed(|plan| {
            plan["circuit"]["inputs"][2]["type"] = json!("UIntRange<65536>");
            plan["callInputViews"] = form("UInt 16");
        });
        assert_eq!(
            named(&old, &new),
            ["mint input amount: UInt 32 became UInt 16"]
        );
        let ordered = changed(|plan| plan["callInputs"] = json!(["to", "amount"]));
        let swapped = changed(|plan| {
            plan["circuit"]["inputs"].as_array_mut().unwrap().swap(1, 2);
            plan["callInputs"] = json!(["amount", "to"]);
        });
        assert_eq!(
            named(&ordered, &swapped),
            ["mint inputs stand in another order"]
        );
    }

    fn hosted(old: &Json, new: &Json) -> Result<Vec<String>, String> {
        let side = |control| Interface {
            plan: plan!("v1", "mint"),
            control: Some(control),
        };
        caller_changes("pay", &side(old), &side(new))
    }

    fn control(id: &str, maximum: &str) -> Json {
        json!({
            "inputs": [{"name":"request","type":format!("Aggregate:{id}"),"visibility":"private"}],
            "types": [{"id":id,"schema":{"layout":{"fields":[{"name":"amount","maximum":maximum}]}}}]
        })
    }

    #[test]
    fn a_smaller_number_inside_a_record_is_named() {
        assert_eq!(
            hosted(&control("t0", "65535"), &control("t0", "255")),
            Ok(vec!["pay input request has another form".into()])
        );
        assert_eq!(
            hosted(&control("t0", "255"), &control("t1", "255")),
            Ok(Vec::new())
        );
    }

    #[test]
    fn a_record_without_its_type_is_refused() {
        let mut lost = control("t0", "255");
        lost["types"] = json!([]);
        assert_eq!(hosted(&lost, &control("t0", "255")), Err(UNREADABLE.into()));
    }

    #[test]
    fn a_circuit_file_name_and_the_steps_change_no_input_and_no_answer() {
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
            &|plan| plan["callInputs"] = json!("to"),
            &|plan| plan["returnViews"] = json!([1]),
        ] {
            assert_eq!(
                changes("mint", plan!("v1", "mint"), &changed(edit)),
                Err(UNREADABLE.into())
            );
        }
        assert_eq!(
            changes("mint", b"no plan", plan!("v1", "mint")),
            Err(UNREADABLE.into())
        );
    }
}
