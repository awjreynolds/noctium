#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

#[test]
#[ignore = "requires fresh import view artifacts in NOCTIUM_IMPORT_VIEW_DIR"]
fn same_named_imports_resolve_independently_and_changed_bound_output_rejects() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_IMPORT_VIEW_DIR")?);
    let compact: Json = serde_json::from_reader(fs::File::open(root.join("compact-oracle.json"))?)?;
    assert!(
        compact["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(compact["runtime"], "0.23.0");
    assert_eq!(compact["input"], "7");
    assert_eq!(compact["selected"], json!(["chooseLeft", "chooseRight"]));
    assert_eq!(compact["duplicateExport"], "rejected-before-output");
    assert_eq!(
        compact["results"],
        json!({"chooseLeft": "10", "chooseRight": "12"})
    );
    check_import_views(root)
}

#[test]
#[ignore = "requires both changed and original import views in NOCTIUM_IMPORT_VIEW_DIR"]
fn same_named_imports_bind_separate_library_bodies() -> Result<()> {
    check_import_views(PathBuf::from(std::env::var("NOCTIUM_IMPORT_VIEW_DIR")?))
}

fn check_import_views(root: PathBuf) -> Result<()> {
    let identities: Json = serde_json::from_reader(fs::File::open(root.join("identity.json"))?)?;
    assert_ne!(
        identities["base"]["bound"]["chooseLeft"]["circuit"],
        identities["base"]["bound"]["chooseRight"]["circuit"]
    );
    assert_ne!(
        identities["base"]["bound"]["chooseLeft"]["entryZkirSha256"],
        identities["changed"]["bound"]["chooseLeft"]["entryZkirSha256"]
    );
    assert_eq!(
        identities["base"]["bound"]["chooseRight"]["entryZkirSha256"],
        identities["changed"]["bound"]["chooseRight"]["entryZkirSha256"]
    );
    for variant in ["base", "changed"] {
        for name in ["chooseLeft", "chooseRight"] {
            let bound = &identities[variant]["bound"][name];
            assert_eq!(bound["sourceExport"], "offset");
            assert_eq!(bound["sourceScope"], "0");
            assert_eq!(bound["sourceOrdinal"], "0");
        }
    }

    let mut base_circuits = BTreeMap::new();
    let mut changed_left = None;
    for (variant, name, expected) in [
        ("base", "chooseLeft", "10"),
        ("base", "chooseRight", "12"),
        ("changed", "chooseLeft", "11"),
        ("changed", "chooseRight", "12"),
    ] {
        let native = root.join(variant).join("native");
        let stem = format!("ImportViewNameResolutionContract.{name}");
        let plan: Plan =
            serde_json::from_reader(fs::File::open(native.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(fs::File::open(native.join(format!("{stem}.zkir")))?)?;
        let state = create_state(&plan, &BTreeMap::new())?;
        let execution = prepare(
            &plan,
            &BTreeMap::from([("value".into(), json!("7"))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &circuit)?;
        assert_eq!(execution.returns_json()["observed"], expected);
        if variant == "base" {
            base_circuits.insert(name, circuit);
        } else if name == "chooseLeft" {
            changed_left = Some(execution);
        }
    }
    let changed_left = changed_left.expect("changed left execution");
    refused(
        changed_left
            .preimage
            .check(base_circuits["chooseLeft"].as_ir()),
        "Communications commitment mismatch",
    );
    refused(
        changed_left
            .preimage
            .check(base_circuits["chooseRight"].as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
