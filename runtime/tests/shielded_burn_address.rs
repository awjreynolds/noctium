#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    Plan, check, create_state, field_value, prepare, proof::TrustedParameters, zkir::IrSource,
};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;
use transient_crypto::proofs::{ParamsVerifier, Zkir};

const BURN_RELATION_K: u8 = 9;
// The production rangeAndAssertions pass retains one assertion for the
// repeated zero-byte equality in the two address arms.
const BURN_RELATION_SHA256: &str =
    "e070b40d78d1bc86018b724bf785f0065dab4c39b9f0267d251f6dfcb9070737";
const OFFICIAL_K9_SRS_SHA256: &str =
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

#[test]
#[ignore = "requires fresh ShieldedBurnAddress.lean outputs"]
fn burn_returns_both_typed_address_arms_without_ledger_effects() -> anyhow::Result<()> {
    let directory =
        PathBuf::from(env::var_os("NOCTIUM_BURN_ADDRESS_DIR").expect("set artifact directory"));
    let plan: Plan = serde_json::from_slice(&fs::read(
        directory.join("ShieldedBurnAddressReturnFixture.burn.impact.json"),
    )?)?;
    let relation_bytes = fs::read(directory.join("ShieldedBurnAddressReturnFixture.burn.zkir"))?;
    assert_eq!(
        hex::encode(Sha256::digest(&relation_bytes)),
        BURN_RELATION_SHA256
    );
    let circuit = IrSource::load(relation_bytes.as_slice())?;
    assert_eq!(circuit.k(), BURN_RELATION_K);
    let state = create_state(&plan, &BTreeMap::new())?;
    let execution = prepare(
        &plan,
        &BTreeMap::new(),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    let address = |id: &str| {
        json!({"kind":"struct","id":id,"fields":[
            {"name":"bytes","value":{"kind":"bytes","values":vec![0u8; 32]}}
        ]})
    };
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([(
            "result".into(),
            json!({
                "kind":"struct",
                "id":"Noctium.Midnight.ShieldedBurnAddressResult",
                "fields":[
                    {"name":"is_left","value":{"kind":"bool","value":true}},
                    {"name":"left","value":address("Noctium.Midnight.ZswapCoinPublicKey")},
                    {"name":"right","value":address("Noctium.Midnight.ContractAddress")}
                ]
            })
        )]),
    );
    assert_eq!(execution.after.state, state);
    assert!(execution.guaranteed.is_none() && execution.fallible.is_none());

    let parameter_path = env::var_os("NOCTIUM_BURN_ADDRESS_PROOF_PARAMETERS")
        .expect("set NOCTIUM_BURN_ADDRESS_PROOF_PARAMETERS to the pinned official k9 SRS");
    let parameter_bytes = fs::read(parameter_path)?;
    let parameters =
        TrustedParameters::from_bytes(&parameter_bytes, BURN_RELATION_K, OFFICIAL_K9_SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = futures::executor::block_on(circuit.keygen(&parameters))?;
    let (proof, statement, activity) = futures::executor::block_on(circuit.prove(
        OsRng,
        &parameters,
        prover_key,
        &execution.preimage,
    ))?;
    assert_eq!(activity, execution.activity_schedule);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    let (return_commitment, randomness) = execution
        .preimage
        .communications_commitment
        .expect("the logical return is bound by the communication commitment");
    assert_eq!(statement.get(1), Some(&return_commitment));
    // Each zero address occupies two fields. Keep all four fields and the
    // opening fixed so only the wallet/contract tag distinguishes the results.
    assert!(execution.preimage.inputs.is_empty());
    let burn_commitment = |wallet: bool| {
        let fields = [u8::from(wallet), 0, 0, 0, 0].map(|v| field_value(Fr::from(v)));
        onchain_runtime::communication_commitment(
            AlignedValue::concat(&[]),
            AlignedValue::concat(&fields),
            randomness,
        )
    };
    assert_eq!(return_commitment, burn_commitment(true));
    let mut changed = statement;
    for forged in [burn_commitment(false), return_commitment + Fr::from(1u64)] {
        changed[1] = forged;
        refused(
            verifier_key.verify(&verifier_parameters, &proof, changed.iter().copied()),
            "Invalid outer proof",
        );
    }
    Ok(())
}
