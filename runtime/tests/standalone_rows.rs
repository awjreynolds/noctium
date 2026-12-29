use noctium_runtime::artifacts::{self, BundleError, Recipe, Role, Selection};
use serde_json::{Map, Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
};

#[path = "common/bundles.rs"]
mod bundles;
use bundles::{Fixture, assemble, emitted_recipe};

const EMITTED: &str = "tests/fixtures/standalone-rows/321";
const MODULE: &str = "Stored.keep";
const ASSERTED: &str = "Range.move";
const INLINE: &str = "Subtract.take";
const MIGRATION: &str = "Widened.migrate";

fn load(entry: &str, change: impl FnOnce(&mut Value)) -> Result<(), BundleError> {
    load_with_plan(entry, |metadata, _| change(metadata))
}

fn load_with_plan(
    entry: &str,
    change: impl FnOnce(&mut Value, &mut Value),
) -> Result<(), BundleError> {
    let fixture = Fixture::new();
    let emitted = fixture.path("emitted");
    fs::create_dir(&emitted).unwrap();
    let committed = Path::new(env!("CARGO_MANIFEST_DIR")).join(EMITTED);
    for file in fs::read_dir(committed).unwrap() {
        let file = file.unwrap();
        fs::copy(file.path(), emitted.join(file.file_name())).unwrap();
    }
    let plan_file = format!("{entry}.impact.json");
    let mut metadata = fixture.json("emitted/noctium.json");
    let mut plan = fixture.json(&format!("emitted/{plan_file}"));
    let original = (metadata.clone(), plan.clone());
    change(&mut metadata, &mut plan);
    if plan != original.1 {
        let text = plan.to_string();
        entrypoint(&mut metadata, entry)["nativePlanSha256"] =
            json!(artifacts::digest(text.as_bytes()));
        fs::write(emitted.join(plan_file), text).unwrap();
    }
    if metadata != original.0 {
        fs::write(emitted.join("noctium.json"), metadata.to_string()).unwrap();
    }
    let recipe = emitted_recipe("tests/StandaloneRows.lean", &emitted, entry);
    assemble_and_verify(recipe, &fixture.path("bundle"))
}

fn assemble_and_verify(recipe: Recipe, bundle: &Path) -> Result<(), BundleError> {
    let manifest = assemble(recipe, bundle)?;
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    artifacts::verify(bundle, Some(&pin)).map(drop)
}

fn contract<'a>(metadata: &'a mut Value, entry: &str) -> &'a mut Map<String, Value> {
    let (owner, _) = entry.split_once('.').unwrap();
    let contracts = metadata["contracts"].as_array_mut().unwrap();
    let mut owners = contracts.iter_mut();
    let contract = owners.find(|contract| contract["name"] == owner).unwrap();
    contract.as_object_mut().unwrap()
}

fn entrypoint<'a>(metadata: &'a mut Value, entry: &str) -> &'a mut Value {
    &mut contract(metadata, entry)["entrypoints"][0]
}

fn refusal(entry: &str, change: impl FnOnce(&mut Value)) -> String {
    let error = load(entry, change).unwrap_err();
    assert_eq!(error.code, "plan_mismatch");
    error.message
}

fn row<'a>(metadata: &'a mut Value, entry: &str) -> &'a mut Value {
    let index = match entry {
        MODULE => 0,
        ASSERTED => 1,
        INLINE => 2,
        other => panic!("{other} has no circuit row"),
    };
    &mut metadata["circuits"][index]
}

#[test]
fn a_module_contract_with_standalone_output_loads() {
    load(MODULE, |_| ()).unwrap();
}

#[test]
fn a_circuit_with_an_assertion_and_standalone_output_loads() {
    load(ASSERTED, |_| ()).unwrap();
}

#[test]
fn an_assertion_inside_an_expression_loads() {
    load(INLINE, |metadata| {
        assert_eq!(row(metadata, INLINE)["constraints"], json!([]));
        let messages = &row(metadata, INLINE)["assertionDiagnostics"];
        assert_eq!(messages[0]["message"], "nothing is left");
    })
    .unwrap();
}

#[test]
fn a_migration_beside_standalone_circuits_loads() {
    load(MIGRATION, |_| ()).unwrap();
}

#[test]
fn a_migration_does_not_name_its_ledger_file_as_a_standalone_file() {
    let error = load_with_plan(MIGRATION, |_, plan| {
        assert_eq!(plan["circuit"].get("file"), None);
        plan["circuit"]["file"] = plan["nativeCircuitFile"].clone();
    })
    .unwrap_err();
    assert_eq!(
        error.message,
        "plan standalone file differs from the compiler inventory"
    );
}

#[test]
fn an_ordinary_plan_names_a_standalone_file() {
    let row_changes: [fn(&mut Value, &str); 3] = [
        |_, _| (),
        |metadata, entry| {
            row(metadata, entry)["name"] = json!("other");
            row(metadata, entry)["inputs"][0]["type"] = json!("Bool");
        },
        |metadata, entry| {
            let file = row(metadata, entry)["file"].clone();
            let rows = metadata["circuits"].as_array_mut().unwrap();
            rows.retain(|row| row["file"] != file);
        },
    ];
    for entry in [MODULE, ASSERTED] {
        for change in row_changes {
            let error = load_with_plan(entry, |metadata, plan| {
                plan["circuit"].as_object_mut().unwrap().remove("file");
                change(metadata, entry);
            })
            .unwrap_err();
            assert_eq!(
                error.message,
                "only the plan of a migration names no standalone file"
            );
        }
    }
}

#[test]
fn a_plan_without_a_standalone_file_has_the_whole_shape_of_a_migration() {
    let changes: [fn(&mut Value, &mut Value); 3] = [
        |metadata, plan| {
            plan.as_object_mut().unwrap().remove("priorState");
            contract(metadata, MIGRATION).remove("priorState");
        },
        |metadata, plan| {
            plan["entrypoint"] = json!("move");
            entrypoint(metadata, MIGRATION)["name"] = json!("move");
        },
        |metadata, plan| {
            plan["circuit"]["name"] = json!("Other.migrate");
            entrypoint(metadata, MIGRATION)["circuit"] = json!("Other.migrate");
        },
    ];
    for change in changes {
        let error = load_with_plan(MIGRATION, change).unwrap_err();
        assert_eq!(
            error.message,
            "only the plan of a migration names no standalone file"
        );
    }
}

#[test]
fn a_migration_has_no_circuit_row_by_name_or_file() {
    for (name, file) in [
        ("Widened.migrate", "other.zkir"),
        ("other", "Widened.migrate.zkir"),
    ] {
        let added = refusal(MIGRATION, |metadata| {
            let mut copy = row(metadata, ASSERTED).clone();
            copy["name"] = json!(name);
            copy["file"] = json!(file);
            metadata["circuits"].as_array_mut().unwrap().push(copy);
        });
        assert_eq!(
            added,
            "a migration has no standalone circuit in the metadata"
        );
    }
}

#[test]
fn a_plan_needs_exactly_one_row_with_its_file() {
    for entry in [MODULE, ASSERTED] {
        let expected =
            "the metadata needs exactly one circuit with the standalone file of the plan";
        let twice = refusal(entry, |metadata| {
            let mut copy = row(metadata, entry).clone();
            copy["name"] = json!("other");
            metadata["circuits"].as_array_mut().unwrap().push(copy);
        });
        assert_eq!(twice, expected);
        let absent = refusal(entry, |metadata| {
            row(metadata, entry)["file"] = json!("other.zkir");
        });
        assert_eq!(absent, expected);
    }
}

#[test]
fn a_changed_schema_is_refused() {
    let expected = "plan circuit schema differs from compiler metadata";
    for entry in [MODULE, ASSERTED] {
        let changed_type = refusal(entry, |metadata| {
            row(metadata, entry)["inputs"][0]["type"] = json!("Bool");
        });
        assert_eq!(changed_type, expected);
        let added = refusal(entry, |metadata| {
            row(metadata, entry)["note"] = json!("new");
        });
        assert_eq!(added, expected);
    }
}

#[test]
fn a_row_carries_the_name_of_the_declaration_in_the_plan() {
    let expected = "circuit row does not have the name of the declaration in the plan";
    for entry in [MODULE, ASSERTED] {
        for name in [json!("other"), json!(null)] {
            let changed = refusal(entry, |metadata| row(metadata, entry)["name"] = name);
            assert_eq!(changed, expected);
        }
    }
    let logical = refusal(MODULE, |metadata| {
        let circuit = entrypoint(metadata, MODULE)["circuit"].clone();
        row(metadata, MODULE)["name"] = circuit;
    });
    assert_eq!(logical, expected);
}

#[test]
fn a_plan_names_the_declaration_of_its_own_circuit() {
    for entry in [MODULE, ASSERTED] {
        let error = load_with_plan(entry, |metadata, plan| {
            let circuit = plan["circuit"]["name"].as_str().unwrap();
            let foreign = format!("Foreign.__moduleCircuit.{circuit}");
            let file = json!(format!("{foreign}.zkir"));
            let old = plan["circuit"]["file"].take();
            plan["circuit"]["file"] = file.clone();
            let row = row(metadata, entry);
            row["name"] = json!(foreign);
            row["file"] = file.clone();
            let mut inventory = metadata["artifacts"].as_array_mut().unwrap().iter_mut();
            inventory.find(|item| item["file"] == old).unwrap()["file"] = file;
        })
        .unwrap_err();
        assert_eq!(
            error.message,
            "circuit row does not have the name of the declaration in the plan"
        );
    }
}

#[test]
fn a_row_carries_the_assertion_messages_of_its_circuit() {
    let expected = "circuit assertion messages differ from those of the entrypoint";
    let changes: [fn(&mut Value); 5] = [
        |row| row["assertionDiagnostics"][0]["message"] = json!("other"),
        |row| row["assertionDiagnostics"][0]["span"]["line"] = json!(1),
        |row| row["assertionDiagnostics"] = json!([]),
        |row| row["assertionDiagnostics"] = json!("low equals high"),
        |row| drop(row.as_object_mut().unwrap().remove("assertionDiagnostics")),
    ];
    for change in changes {
        assert_eq!(
            refusal(ASSERTED, |metadata| change(row(metadata, ASSERTED))),
            expected
        );
    }
    let entry_message = refusal(ASSERTED, |metadata| {
        let entry = entrypoint(metadata, ASSERTED)["assertionDiagnostics"][1].clone();
        row(metadata, ASSERTED)["assertionDiagnostics"]
            .as_array_mut()
            .unwrap()
            .push(entry);
    });
    assert_eq!(entry_message, expected);
    let one_message = json!([{"message": "new", "span": {"file": "a", "line": 1, "column": 1}}]);
    for invented in [one_message, json!("new"), json!(null)] {
        let error = refusal(MODULE, |metadata| {
            row(metadata, MODULE)["assertionDiagnostics"] = invented;
        });
        assert_eq!(error, expected);
    }
}

fn with_checks(
    constraints: usize,
    guards: usize,
    entry_messages: &[usize],
    row_messages: &[usize],
) -> Result<(), BundleError> {
    load_with_plan(ASSERTED, |metadata, plan| {
        let constraint = plan["circuit"]["constraints"][0].clone();
        let guard = plan["guards"][0].clone();
        plan["circuit"]["constraints"] = json!(vec![constraint; constraints]);
        plan["guards"] = json!(vec![guard; guards]);
        let messages = entrypoint(metadata, ASSERTED)["assertionDiagnostics"].clone();
        let chosen = |indices: &[usize]| -> Value {
            indices
                .iter()
                .map(|index| messages[*index].clone())
                .collect()
        };
        entrypoint(metadata, ASSERTED)["assertionDiagnostics"] = chosen(entry_messages);
        let row = row(metadata, ASSERTED);
        row["constraints"] = plan["circuit"]["constraints"].clone();
        row["assertionDiagnostics"] = chosen(row_messages);
    })
}

fn with_assertion_in_guard(
    write: fn(Value) -> Value,
    row_messages: usize,
) -> Result<(), BundleError> {
    load_with_plan(ASSERTED, |metadata, plan| {
        plan["guards"][0] = write(plan["guards"][0].take());
        let messages = &mut entrypoint(metadata, ASSERTED)["assertionDiagnostics"];
        let guard_message = messages[1].clone();
        messages.as_array_mut().unwrap().push(guard_message);
        let own = messages.as_array().unwrap()[..row_messages].to_vec();
        row(metadata, ASSERTED)["assertionDiagnostics"] = json!(own);
    })
}

#[test]
fn an_assertion_inside_a_guard_counts_for_the_entrypoint() {
    let forms: [fn(Value) -> Value; 2] = [
        |guard| json!({"tag": "assertThen", "condition": guard, "body": guard}),
        |guard| json!({"assertThen": [guard, guard]}),
    ];
    for form in forms {
        with_assertion_in_guard(form, 1).unwrap();
        for row_messages in [0, 2, 3] {
            assert_eq!(
                with_assertion_in_guard(form, row_messages)
                    .unwrap_err()
                    .message,
                "circuit assertion messages differ from those of the entrypoint"
            );
        }
    }
}

#[test]
fn a_message_beyond_the_assertion_inside_an_expression_is_refused() {
    for in_row in [1, 2] {
        let error = refusal(INLINE, |metadata| {
            let message = row(metadata, INLINE)["assertionDiagnostics"][0].clone();
            entrypoint(metadata, INLINE)["assertionDiagnostics"] = json!([message, message]);
            row(metadata, INLINE)["assertionDiagnostics"] = json!(vec![message; in_row]);
        });
        assert_eq!(
            error,
            "circuit assertion messages differ from those of the entrypoint"
        );
    }
}

#[test]
fn a_circuit_has_at_most_one_message_for_each_check() {
    const CIRCUIT: usize = 0;
    const GUARD: usize = 1;
    for (constraints, guards, entry, row) in [
        (1, 1, vec![CIRCUIT, GUARD], vec![CIRCUIT]),
        (1, 2, vec![CIRCUIT, GUARD], vec![CIRCUIT]),
        (3, 1, vec![GUARD], vec![]),
        (3, 1, vec![], vec![]),
    ] {
        with_checks(constraints, guards, &entry, &row).unwrap();
    }
    for (constraints, guards, entry, row) in [
        (1, 2, vec![CIRCUIT, GUARD], vec![CIRCUIT, GUARD]),
        (1, 1, vec![CIRCUIT, GUARD, GUARD], vec![CIRCUIT, GUARD]),
        (1, 1, vec![CIRCUIT, GUARD, GUARD], vec![CIRCUIT]),
        (1, 0, vec![CIRCUIT], vec![]),
        (0, 1, vec![GUARD], vec![GUARD]),
    ] {
        let error = with_checks(constraints, guards, &entry, &row).unwrap_err();
        assert_eq!(
            error.message,
            "circuit assertion messages differ from those of the entrypoint"
        );
    }
}

#[test]
#[ignore = "requires fresh ConfidentialToken artifacts with standalone output"]
fn the_confidential_token_loads_with_standalone_output() {
    let emitted = PathBuf::from(std::env::var("NOCTIUM_STANDALONE_TOKEN_DIR").unwrap());
    let metadata: Value =
        serde_json::from_slice(&fs::read(emitted.join("noctium.json")).unwrap()).unwrap();
    let token = &metadata["contracts"][0];
    let fixture = Fixture::new();
    for entry in token["entrypoints"].as_array().unwrap() {
        let name = [&token["name"], &entry["name"]].map(|name| name.as_str().unwrap());
        let entry = name.join(".");
        let mut recipe = emitted_recipe(
            "examples/openzeppelin/ConfidentialToken.lean",
            &emitted,
            &entry,
        );
        for (role, kind) in [
            (Role::WitnessBinding, "witness.json"),
            (Role::WitnessControl, "witness.control.json"),
        ] {
            let name = format!("{entry}.{kind}");
            let input = emitted.join(&name);
            if input.exists() {
                recipe.files.push(Selection { role, name, input });
            }
        }
        assemble_and_verify(recipe, &fixture.path(&entry)).unwrap();
    }
}
