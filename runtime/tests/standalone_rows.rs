use noctium_runtime::artifacts::{self, BundleError};
use serde_json::{Value, json};
use std::{fs, path::Path};

#[path = "common/bundles.rs"]
mod bundles;
use bundles::{Fixture, assemble, emitted_recipe};

const EMITTED: &str = "tests/fixtures/standalone-rows/321";
const MODULE: &str = "Stored.keep";
const ASSERTED: &str = "Range.move";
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
    let bundle = fixture.path("bundle");
    let manifest = assemble(recipe, &bundle)?;
    let pin = artifacts::digest(&artifacts::manifest_bytes(&manifest).unwrap());
    artifacts::verify(&bundle, Some(&pin)).map(drop)
}

fn entrypoint<'a>(metadata: &'a mut Value, entry: &str) -> &'a mut Value {
    let (owner, _) = entry.split_once('.').unwrap();
    let contracts = metadata["contracts"].as_array_mut().unwrap();
    let mut owners = contracts.iter_mut();
    let contract = owners.find(|contract| contract["name"] == owner).unwrap();
    &mut contract["entrypoints"][0]
}

fn refusal(entry: &str, change: impl FnOnce(&mut Value)) -> String {
    let error = load(entry, change).unwrap_err();
    assert_eq!(error.code, "plan_mismatch");
    error.message
}

fn row<'a>(metadata: &'a mut Value, entry: &str) -> &'a mut Value {
    let index = usize::from(entry == ASSERTED);
    let row = &mut metadata["circuits"][index];
    assert_eq!(
        row["name"].as_str().unwrap().starts_with("Stored."),
        entry == MODULE
    );
    row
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
fn a_plan_without_a_standalone_file_has_no_circuit_row() {
    let expected = "the metadata has a standalone circuit that the plan does not name";
    for entry in [MODULE, ASSERTED] {
        let error = load_with_plan(entry, |_, plan| {
            plan["circuit"].as_object_mut().unwrap().remove("file");
        })
        .unwrap_err();
        assert_eq!(error.message, expected);
    }
    let added = refusal(MIGRATION, |metadata| {
        let mut copy = row(metadata, ASSERTED).clone();
        copy["name"] = json!(MIGRATION);
        copy["file"] = json!("other.zkir");
        metadata["circuits"].as_array_mut().unwrap().push(copy);
    });
    assert_eq!(added, expected);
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
