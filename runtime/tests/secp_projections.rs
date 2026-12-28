#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use refusal::refused;
#[path = "common/curve_returns.rs"]
mod curve_returns;

use noctium_runtime::{
    CheckedCircuit, Plan, check, create_state, load_circuit, prepare, proof::TrustedParameters,
};
use serde::Deserialize;
use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs, fs::File, path::Path, path::PathBuf};

const SECP_PROJECTIONS_K: u8 = 10;
const SECP_PROJECTIONS_RELATION_SHA256: &str =
    "325371a3a2345a415c4887f44ae4427e4d0e913486788bcdd4d4214310f9f1c8";
const OFFICIAL_K10_SRS_SHA256: &str =
    "46b2290933cbed4c378889e4ba971f1a92888331ffb09466acd4ff61a1e2cb42";

#[derive(Deserialize)]
struct Reference {
    inputs: BTreeMap<String, Value>,
    outputs: BTreeMap<String, Value>,
}

fn artifacts(directory: &Path) -> anyhow::Result<(Plan, CheckedCircuit)> {
    let directory = directory.join("lean");
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("SecpProjections.inspect.impact.json"),
    )?)?;
    let circuit = load_circuit(File::open(directory.join("SecpProjections.inspect.zkir"))?)?;
    Ok((plan, circuit))
}

#[test]
#[ignore = "requires fresh Lean and Compact outputs in NOCTIUM_SECP_PROJECTIONS_DIR"]
fn native_secp_points_scalars_and_affine_coordinates_match_compact() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_SECP_PROJECTIONS_DIR")?);
    let reference: Reference =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    let (plan, circuit) = artifacts(&directory)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let execution = prepare(&plan, &reference.inputs, &initial, parameters, address)?;
    check(&execution, &circuit)?;
    assert_eq!(execution.returns_json(), reference.outputs);
    for (target, replacement) in [("kX", "kY"), ("kY", "kX"), ("rX", "rY"), ("rY", "rX")] {
        curve_returns::reject_substitution(
            &plan,
            &reference.inputs,
            &initial,
            &execution,
            &circuit,
            target,
            replacement,
        )?;
    }

    for (name, ty) in [("kPoint", "Secp256k1Point"), ("rPoint", "Secp256r1Point")] {
        let mut identity = reference.inputs.clone();
        identity.insert(
            name.into(),
            json!({"kind":"foreign", "type":ty, "bytes":vec![0; 33]}),
        );
        let Err(error) = prepare(&plan, &identity, &initial, parameters, address) else {
            anyhow::bail!("native projection must reject the {ty} identity");
        };
        assert!(
            format!("{error:#}").contains("Cannot extract coordinates"),
            "{error:#}"
        );
    }

    let mut invalid = reference.inputs;
    invalid.insert("kPoint".into(), invalid["rPoint"].clone());
    exact::refused(
        prepare(&plan, &invalid, &initial, parameters, address),
        "invalid input 'kPoint': invalid foreign value object",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh Lean and Compact outputs in NOCTIUM_SECP_PROJECTIONS_DIR"]
fn non_generator_secp_projection_and_scalar_boundaries_match_compact() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_SECP_PROJECTIONS_DIR")?);
    let reference: Reference =
        serde_json::from_reader(File::open(directory.join("compact-boundary.json"))?)?;
    let (plan, circuit) = artifacts(&directory)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let execution = prepare(&plan, &reference.inputs, &initial, parameters, address)?;
    check(&execution, &circuit)?;
    assert_eq!(execution.returns_json(), reference.outputs);

    for (prefix, family, order_hex) in [
        (
            "k",
            "Secp256k1",
            "fffffffffffffffffffffffffffffffebaaedce6af48a03bbfd25e8cd0364141",
        ),
        (
            "r",
            "Secp256r1",
            "ffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551",
        ),
    ] {
        let point = reference.inputs[&format!("{prefix}Point")]["bytes"]
            .as_array()
            .expect("compressed point bytes");
        let x = reference.outputs[&format!("{prefix}X")]["bytes"]
            .as_array()
            .expect("little-endian x bytes");
        let y = reference.outputs[&format!("{prefix}Y")]["bytes"]
            .as_array()
            .expect("little-endian y bytes");
        let scalar = reference.inputs[&format!("{prefix}Scalar")]["bytes"]
            .as_array()
            .expect("little-endian scalar bytes");
        assert_eq!(
            (point.len(), x.len(), y.len(), scalar.len()),
            (33, 32, 32, 32)
        );
        assert_eq!(point[1..], x.iter().rev().cloned().collect::<Vec<_>>());
        assert_eq!(point[0].as_u64(), Some(2 + y[0].as_u64().unwrap() % 2));
        let mut order = hex::decode(order_hex)?;
        order.reverse();
        let mut invalid = reference.inputs.clone();
        invalid.insert(
            format!("{prefix}Scalar"),
            json!({"kind":"foreign", "type":format!("{family}Scalar"), "bytes":order}),
        );
        refused(
            prepare(&plan, &invalid, &initial, parameters, address),
            "foreign bytes are not canonical",
        );
        let mut invalid_point = reference.inputs.clone();
        let mut noncanonical_point = vec![2u8];
        noncanonical_point.extend([255u8; 32]);
        invalid_point.insert(
            format!("{prefix}Point"),
            json!({"kind":"foreign", "type":format!("{family}Point"), "bytes":noncanonical_point}),
        );
        refused(
            prepare(&plan, &invalid_point, &initial, parameters, address),
            "Point encoding",
        );
    }
    let mut wrong_curve = reference.inputs.clone();
    wrong_curve.insert("kPoint".into(), wrong_curve["rPoint"].clone());
    refused(
        prepare(&plan, &wrong_curve, &initial, parameters, address),
        "invalid input 'kPoint': invalid foreign value object",
    );
    let mut wrong_curve = reference.inputs;
    wrong_curve.insert("rPoint".into(), wrong_curve["kPoint"].clone());
    refused(
        prepare(&plan, &wrong_curve, &initial, parameters, address),
        "invalid input 'rPoint': invalid foreign value object",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh Lean and Compact outputs in NOCTIUM_SECP_PROJECTIONS_DIR and the official k10 SRS in NOCTIUM_SECP_PROJECTIONS_PROOF_PARAMETERS"]
fn secp_projections_generate_and_bind_native_proof() -> anyhow::Result<()> {
    use futures::executor::block_on;
    use rand::rngs::OsRng;
    use sha2::{Digest, Sha256};
    use transient_crypto::{
        curve::Fr,
        proofs::{ParamsVerifier, Zkir},
    };

    let directory = PathBuf::from(
        env::var_os("NOCTIUM_SECP_PROJECTIONS_DIR")
            .expect("NOCTIUM_SECP_PROJECTIONS_DIR must point to fresh compiler outputs"),
    );
    let parameter_bytes = fs::read(
        env::var_os("NOCTIUM_SECP_PROJECTIONS_PROOF_PARAMETERS")
            .expect("NOCTIUM_SECP_PROJECTIONS_PROOF_PARAMETERS must point to the official k10 SRS"),
    )?;
    let relation_bytes = fs::read(directory.join("lean/SecpProjections.inspect.zkir"))?;
    assert_eq!(
        hex::encode(Sha256::digest(&relation_bytes)),
        SECP_PROJECTIONS_RELATION_SHA256
    );
    let relation = load_circuit(relation_bytes.as_slice())?;
    assert_eq!(relation.k(), SECP_PROJECTIONS_K);
    let parameters = TrustedParameters::from_bytes(
        &parameter_bytes,
        SECP_PROJECTIONS_K,
        OFFICIAL_K10_SRS_SHA256,
    )?;
    assert_eq!(parameters.sha256(), OFFICIAL_K10_SRS_SHA256);
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;

    let reference: Reference =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("lean/SecpProjections.inspect.impact.json"),
    )?)?;
    let initial = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &reference.inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(execution.returns_json(), reference.outputs);

    let (prover_key, verifier_key) = block_on(relation.keygen(&parameters))?;
    let (proof, statement, activity) =
        block_on(relation.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
    assert_eq!(activity, execution.activity_schedule);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;

    let (commitment, _) = execution
        .preimage
        .communications_commitment
        .expect("the native projection binds its communicated return values");
    assert_eq!(statement.get(1), Some(&commitment));
    let mut changed_statement = statement;
    changed_statement[1] = commitment + Fr::from(1u64);
    refused(
        verifier_key.verify(
            &verifier_parameters,
            &proof,
            changed_statement.iter().copied(),
        ),
        "Invalid outer proof",
    );

    println!(
        "Secp projection proof passed: k={}, relation_sha256={}, srs_sha256={}, proof_bytes={}, altered_return_commitment=rejected",
        SECP_PROJECTIONS_K,
        SECP_PROJECTIONS_RELATION_SHA256,
        parameters.sha256(),
        proof.bytes.len(),
    );
    Ok(())
}
