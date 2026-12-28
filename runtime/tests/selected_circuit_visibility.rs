#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

#[test]
#[ignore = "requires fresh selected circuit import artifacts in NOCTIUM_SELECTED_CIRCUIT_DIR"]
fn selected_import_keeps_identity_and_source_change_updates_native_result() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_SELECTED_CIRCUIT_DIR")?);
    let compact: Json = serde_json::from_reader(fs::File::open(root.join("compact-oracle.json"))?)?;
    assert!(
        compact["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(compact["runtime"], "0.23.0");
    assert_eq!(compact["hiddenAccess"], "rejected-before-output");
    assert_eq!(compact["base"]["selected"], json!(["run"]));
    assert_eq!(compact["changed"]["selected"], json!(["run"]));
    assert_eq!(compact["base"]["result"], "20");
    assert_eq!(compact["changed"]["result"], "21");
    check_selected_imports(root)
}

#[test]
#[ignore = "requires both selected import variants in NOCTIUM_SELECTED_CIRCUIT_DIR"]
fn selected_import_binds_each_library_body() -> Result<()> {
    check_selected_imports(PathBuf::from(std::env::var(
        "NOCTIUM_SELECTED_CIRCUIT_DIR",
    )?))
}

fn check_selected_imports(root: PathBuf) -> Result<()> {
    let identities: Json = serde_json::from_reader(fs::File::open(root.join("identity.json"))?)?;
    assert_ne!(
        identities["base"]["sourceSha256"],
        identities["changed"]["sourceSha256"]
    );
    assert_ne!(
        identities["base"]["entryZkirSha256"],
        identities["changed"]["entryZkirSha256"]
    );
    for key in ["circuit", "sourceExport", "sourceScope", "sourceOrdinal"] {
        assert_eq!(identities["base"][key], identities["changed"][key]);
    }
    assert_eq!(identities["base"]["sourceExport"], "selected");
    assert_eq!(identities["base"]["sourceScope"], "0");
    assert_eq!(identities["base"]["sourceOrdinal"], "0");
    assert_eq!(identities["base"]["nativeCircuitQualified"], false);

    let mut circuits = Vec::new();
    let mut executions = Vec::new();
    for (variant, expected) in [("base", "20"), ("changed", "21")] {
        let native = root.join(variant).join("native");
        let stem = "ImportedCircuitVisibilityContract.run";
        let plan: Plan =
            serde_json::from_reader(fs::File::open(native.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(fs::File::open(native.join(format!("{stem}.zkir")))?)?;
        let state = create_state(&plan, &BTreeMap::new())?;
        let execution = prepare(
            &plan,
            &BTreeMap::from([("value".into(), json!("17"))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &circuit)?;
        assert_eq!(execution.returns_json()["observed"], expected);
        circuits.push(circuit);
        executions.push(execution);
    }
    refused(
        executions[1].preimage.check(circuits[0].as_ir()),
        "Communications commitment mismatch",
    );
    refused(
        executions[0].preimage.check(circuits[1].as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
