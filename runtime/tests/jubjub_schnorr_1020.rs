#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{Plan, check, create_state, field_value, load_circuit, prepare};
use refusal::refused_in;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{
    curve::{EmbeddedFr, EmbeddedGroupAffine, Fr},
    hash::transient_hash,
};

fn point(value: &Value) -> Value {
    json!({"kind":"jubjubPoint", "x":value["x"], "y":value["y"]})
}

fn inputs(oracle: &Value, changed: bool) -> BTreeMap<String, Value> {
    let mut values = BTreeMap::from([
        ("announcement".into(), point(&oracle["announcement"])),
        (
            "response".into(),
            json!({"kind":"jubjubScalar", "value":oracle["response"]}),
        ),
        ("key".into(), point(&oracle["key"])),
    ]);
    for (index, value) in oracle["messages"].as_array().unwrap().iter().enumerate() {
        values.insert(format!("message{index:04}"), value.clone());
    }
    if changed {
        values.insert("message1019".into(), oracle["changedLast"].clone());
    }
    values
}

#[test]
#[ignore = "requires JubjubSchnorr1020 artifacts and the output of jubjub-schnorr-1020.mjs"]
fn jubjub_schnorr_1020_matches_compact_and_binds_result() -> Result<()> {
    let root = PathBuf::from(std::env::var_os("NOCTIUM_SCHNORR_1020_DIR").unwrap());
    let compact = std::env::var_os("NOCTIUM_SCHNORR_1020_COMPACT").unwrap();
    let oracle: Value = serde_json::from_reader(fs::File::open(compact)?)?;
    assert!(
        oracle["compact"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["valid"], true);
    assert_eq!(oracle["changedValid"], false);
    assert_eq!(oracle["compactAdmits1021Source"], true);
    let messages = oracle["messages"].as_array().unwrap();
    assert_eq!(messages.len(), 1020);
    let digest = hex::encode(Sha256::digest(serde_json::to_vec(messages)?));
    assert_eq!(digest, oracle["messageJsonSha256"]);

    // Derive the synthetic signature independently of the Compact runner.
    let key = EmbeddedGroupAffine::generator() * EmbeddedFr::from(3u64);
    let announcement = EmbeddedGroupAffine::generator() * EmbeddedFr::from(5u64);
    let mut challenge_input = vec![
        announcement.x().unwrap(),
        announcement.y().unwrap(),
        key.x().unwrap(),
        key.y().unwrap(),
    ];
    for value in messages {
        challenge_input.push(Fr::from(value.as_str().unwrap().parse::<u64>()?));
    }
    let challenge = transient_hash(&challenge_input);
    let reduced = EmbeddedFr::from_le_bytes_wide(&challenge.as_le_bytes()).unwrap();
    let response = Fr::try_from(EmbeddedFr::from(5u64) + reduced * EmbeddedFr::from(3u64))
        .expect("embedded scalar fits the native field");
    assert_eq!(
        oracle["key"]["x"],
        noctium_runtime::field_decimal(key.x().unwrap())
    );
    assert_eq!(
        oracle["key"]["y"],
        noctium_runtime::field_decimal(key.y().unwrap())
    );
    assert_eq!(
        oracle["announcement"]["x"],
        noctium_runtime::field_decimal(announcement.x().unwrap())
    );
    assert_eq!(
        oracle["announcement"]["y"],
        noctium_runtime::field_decimal(announcement.y().unwrap())
    );
    assert_eq!(oracle["response"], noctium_runtime::field_decimal(response));

    let stem = "JubjubSchnorr1020.verify";
    let native = root.join("native");
    let plan: Plan =
        serde_json::from_reader(fs::File::open(native.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(native.join(format!("{stem}.zkir")))?)?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    let initial = create_state(&plan, &BTreeMap::new())?;
    for changed in [false, true] {
        let execution = prepare(
            &plan,
            &inputs(&oracle, changed),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            coin_structure::contract::ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["signatureValid"], !changed);
        if !changed {
            let mut forged_preimage = execution.preimage.clone();
            let (commitment, randomness) = forged_preimage.communications_commitment.unwrap();
            let arguments = forged_preimage
                .inputs
                .iter()
                .copied()
                .map(field_value)
                .collect::<Vec<_>>();
            let arguments = AlignedValue::concat(&arguments);
            let true_result = field_value(Fr::from(1u64));
            assert_eq!(
                commitment,
                onchain_runtime::communication_commitment(
                    arguments.clone(),
                    true_result,
                    randomness,
                )
            );
            let false_result = field_value(Fr::from(0u64));
            forged_preimage.communications_commitment = Some((
                onchain_runtime::communication_commitment(arguments, false_result, randomness),
                randomness,
            ));
            refused_in(
                "native relation accepted a commitment to the opposite result",
                forged_preimage.check(circuit.as_ir()),
                "Communications commitment mismatch",
            );
        }
    }
    Ok(())
}
