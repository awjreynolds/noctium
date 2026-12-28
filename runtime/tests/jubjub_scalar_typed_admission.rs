#[path = "common/exact.rs"]
mod exact;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const ORDER: &str = "6554484396890773809930967563523245729705921265872317281365359162392183254199";
const ORDER_PLUS_SEVEN: &str =
    "6554484396890773809930967563523245729705921265872317281365359162392183254206";

#[test]
#[ignore = "requires fresh selected JubjubGenericIdentity artifacts in NOCTIUM_JUBJUB_SCALAR_TYPED_ADMISSION_DIR"]
fn direct_typed_scalar_admission_matches_compact_and_binds_native_relation() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_JUBJUB_SCALAR_TYPED_ADMISSION_DIR")?);
    let receipt: Json = serde_json::from_str(include_str!(
        "fixtures/jubjub-scalar-typed-admission/receipt.json"
    ))?;
    let sha256 = |bytes: &[u8]| hex::encode(Sha256::digest(bytes));
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("repository root")
        .to_path_buf();
    for kind in ["compact", "lean", "target"] {
        let source = &receipt["sources"][kind];
        let path = source["path"].as_str().expect("source path");
        assert_eq!(sha256(&fs::read(root.join(path))?), source["sha256"]);
    }
    assert_eq!(
        receipt["tools"]["compactCompiler"],
        "0.38.0 (d542da7d7 2026-12-18)"
    );
    assert_eq!(receipt["tools"]["compactRuntime"], "0.23.0");
    assert_eq!(receipt["tools"]["ledger"], "10.1.0.0-rc.2");
    assert_eq!(receipt["tools"]["zkir"], "4.0.0-rc.2");
    assert_eq!(receipt["cases"][0]["input"], "37");
    assert_eq!(receipt["cases"][0]["compact"]["value"], "37");
    assert_eq!(receipt["cases"][1]["input"], ORDER);
    assert_eq!(receipt["cases"][2]["input"], ORDER_PLUS_SEVEN);
    for index in [1, 2] {
        assert_eq!(
            receipt["cases"][index]["compact"]["stage"],
            "argument validation"
        );
        assert_eq!(receipt["cases"][index]["native"]["stage"], "prepare");
    }
    let stem = "JubjubGenericIdentity.scalarIdentity";
    let impact = fs::read(directory.join(format!("{stem}.impact.json")))?;
    let zkir = fs::read(directory.join(format!("{stem}.zkir")))?;
    assert_eq!(sha256(&impact), receipt["selectedArtifact"]["impactSha256"]);
    assert_eq!(sha256(&zkir), receipt["selectedArtifact"]["zkirSha256"]);
    let plan: Plan = serde_json::from_slice(&impact)?;
    let circuit = load_circuit(zkir.as_slice())?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    assert_eq!(plan.entrypoint, "scalarIdentity");
    assert_eq!(plan.circuit.inputs.len(), 1);
    assert_eq!(plan.circuit.inputs[0].name, "value");
    assert_eq!(plan.circuit.inputs[0].ty, "JubjubScalar");
    assert_eq!(plan.circuit.outputs.len(), 1);
    assert_eq!(plan.circuit.outputs[0].name, "result");
    assert_eq!(plan.circuit.outputs[0].ty, "JubjubScalar");

    let state = create_state(
        &plan,
        &BTreeMap::from([
            (
                "nlm_7993361480016603506_state_0".into(),
                json!({"kind":"jubjubScalar","value":"0"}),
            ),
            (
                "nlm_7993361480016603506_state_1".into(),
                json!({"kind":"jubjubPoint","x":"0","y":"1"}),
            ),
        ]),
    )?;
    let run = |raw: &str| {
        prepare(
            &plan,
            &BTreeMap::from([("value".into(), json!({"kind":"jubjubScalar","value":raw}))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let mut admitted = run("37")?;
    assert_eq!(check(&admitted, &circuit)?, admitted.activity_schedule);
    let expected_state = create_state(
        &plan,
        &BTreeMap::from([
            (
                "nlm_7993361480016603506_state_0".into(),
                json!({"kind":"jubjubScalar","value":"37"}),
            ),
            (
                "nlm_7993361480016603506_state_1".into(),
                json!({"kind":"jubjubPoint","x":"0","y":"1"}),
            ),
        ]),
    )?;
    assert_eq!(admitted.after.state, expected_state);

    for raw in [ORDER, ORDER_PLUS_SEVEN] {
        let error = match run(raw) {
            Ok(_) => panic!("noncanonical typed JubjubScalar must fail at prepare"),
            Err(error) => error,
        };
        assert_eq!(
            format!("{error:#}"),
            "invalid input 'value': Jubjub scalar out of range"
        );
    }

    let output = admitted
        .preimage
        .public_transcript_outputs
        .last_mut()
        .expect("selected scalar result binding");
    assert_eq!(*output, Fr::from(37u64));
    *output = *output + Fr::from(1u64);
    exact::refused(
        check(&admitted, &circuit),
        "native circuit assertion or preimage check failed",
    );
    Ok(())
}
