use std::collections::BTreeMap;

pub(super) fn compare_plans(old: &[u8], new: &[u8]) -> Result<(), String> {
    fn fields(bytes: &[u8]) -> Result<BTreeMap<String, &serde_json::value::RawValue>, String> {
        serde_json::from_slice(bytes)
            .map_err(|_| "Invalid compiled plan. Rebuild both versions.".into())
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
    ] {
        if prior.get(field).map(|v| v.get()) != next.get(field).map(|v| v.get()) {
            return Err(format!(
                "{field} changed. Restore the recorded declaration or use deploy --new."
            ));
        }
    }
    Ok(())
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
            "constructor":{"params":["x"],"body":[{"value":1}]},"opaqueBytesCodec":"bytes"
        });
        let bytes = serde_json::to_vec(&plan).unwrap();
        let check = |fault: Json| {
            let altered = serde_json::to_vec(&fault).unwrap();
            for (old, new) in [(&bytes, &altered), (&altered, &bytes)] {
                let refused = compare_plans(old, new).unwrap_err();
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
        let refused = compare_plans(&bytes, spaced.as_bytes()).unwrap_err();
        assert!(refused.ends_with(CHANGED), "{refused}");
        let mut body = plan.clone();
        body["guards"] = json!([false]);
        compare_plans(&bytes, &serde_json::to_vec(&body).unwrap()).unwrap();
    }
}
