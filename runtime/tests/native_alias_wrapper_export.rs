#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, Value, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::EmbeddedGroupAffine;

#[test]
#[ignore = "requires fresh alias wrapper artifacts in NOCTIUM_NATIVE_ALIAS_WRAPPER_DIR"]
fn selected_point_wrapper_checks_typed_result_and_rejects_changed_bound_output() -> Result<()> {
    let root = PathBuf::from(std::env::var("NOCTIUM_NATIVE_ALIAS_WRAPPER_DIR")?);
    let identities: Json = serde_json::from_reader(fs::File::open(root.join("identity.json"))?)?;
    let compact: Json = serde_json::from_reader(fs::File::open(root.join("compact-oracle.json"))?)?;
    assert!(
        compact["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(compact["runtime"], "0.23.0");
    assert_eq!(compact["exportedType"], "Point");
    assert_eq!(compact["exportedCircuit"], "addPoints");
    assert_eq!(
        compact["signature"],
        json!(["JubjubPoint", "JubjubPoint", "JubjubPoint"])
    );
    assert_eq!(
        compact["directNativeTypeExport"],
        "parse-rejected-before-output"
    );
    assert_eq!(
        compact["importedEcAddReexport"],
        "parse-rejected-before-output"
    );
    assert_ne!(
        identities["base"]["entryZkirSha256"],
        identities["changed"]["entryZkirSha256"]
    );
    for key in ["circuit", "sourceExport", "sourceScope", "sourceOrdinal"] {
        assert_eq!(identities["base"][key], identities["changed"][key]);
    }
    assert_eq!(identities["base"]["sourceExport"], "addPoints");
    assert_eq!(identities["base"]["sourceScope"], "0");
    assert_eq!(identities["base"]["sourceOrdinal"], "0");

    let identity = json!({"kind":"jubjubPoint", "x":"0", "y":"1"});
    let generator = Value::JubjubPoint(EmbeddedGroupAffine::generator()).public_json();
    assert_eq!(
        compact["sample"]["identityPlusGenerator"]["x"],
        generator["x"]
    );
    assert_eq!(
        compact["sample"]["identityPlusGenerator"]["y"],
        generator["y"]
    );
    let mut original_circuit = None;
    let mut changed_execution = None;
    for (variant, expected) in [("base", &generator), ("changed", &identity)] {
        let native = root.join(variant).join("native");
        let stem = "NativeAliasWrapperContract.run";
        let plan: Plan =
            serde_json::from_reader(fs::File::open(native.join(format!("{stem}.impact.json")))?)?;
        let circuit = load_circuit(fs::File::open(native.join(format!("{stem}.zkir")))?)?;
        assert_eq!(plan.circuit.inputs.len(), 2);
        assert_eq!(plan.circuit.inputs[0].name, "left");
        assert_eq!(plan.circuit.inputs[0].ty, "JubjubPoint");
        assert_eq!(plan.circuit.inputs[1].name, "right");
        assert_eq!(plan.circuit.inputs[1].ty, "JubjubPoint");
        assert_eq!(plan.circuit.outputs.len(), 1);
        assert_eq!(plan.circuit.outputs[0].name, "result");
        assert_eq!(plan.circuit.outputs[0].ty, "JubjubPoint");
        let state = create_state(&plan, &BTreeMap::new())?;
        let execution = prepare(
            &plan,
            &BTreeMap::from([
                ("left".into(), identity.clone()),
                ("right".into(), generator.clone()),
            ]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        check(&execution, &circuit)?;
        assert_eq!(&execution.returns_json()["observed"], expected);
        if variant == "base" {
            original_circuit = Some(circuit);
        } else {
            changed_execution = Some(execution);
        }
    }
    refused(
        changed_execution
            .expect("changed execution")
            .preimage
            .check(original_circuit.expect("original relation").as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
