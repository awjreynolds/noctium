#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use futures::executor::block_on;
use noctium_runtime::{
    Plan, check, create_state, load_circuit, prepare_with_context, proof::TrustedParameters,
};
use onchain_runtime::context::QueryContext;
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::proofs::{ParamsVerifier, Zkir};

const OFFICIAL_K9_SRS_SHA256: &str =
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

#[test]
#[ignore = "requires fresh ShieldedMintTotals artifacts and official parameters"]
fn two_domains_bind_shielded_mint_totals_and_disabled_arm() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_SHIELDED_MINT_TOTALS_DIR")
            .expect("NOCTIUM_SHIELDED_MINT_TOTALS_DIR"),
    );
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("ShieldedMintTotals.accumulate.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("ShieldedMintTotals.accumulate.zkir"),
    )?)?;
    assert_eq!(circuit.k(), 9);
    let domain = HashOutput(std::array::from_fn(|i| i as u8));
    let other_domain = HashOutput(std::array::from_fn(|i| (31 - i) as u8));
    let context = QueryContext::new(
        create_state(&plan, &BTreeMap::new())?,
        ContractAddress(HashOutput([9; 32])),
    );
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let inputs = |first: u64,
                  second: u64,
                  other: u64,
                  enable_first: bool,
                  enable_other: bool,
                  first_domain: HashOutput| {
        BTreeMap::from([
            (
                "domain".into(),
                json!({"kind":"bytes", "values":first_domain.0}),
            ),
            (
                "otherDomain".into(),
                json!({"kind":"bytes", "values":other_domain.0}),
            ),
            ("first".into(), json!(first.to_string())),
            ("second".into(), json!(second.to_string())),
            ("other".into(), json!(other.to_string())),
            ("enableFirst".into(), json!(enable_first)),
            ("enableOther".into(), json!(enable_other)),
        ])
    };
    let prepare = |first, second, other, enable_first, enable_other, first_domain| {
        prepare_with_context(
            &plan,
            &inputs(
                first,
                second,
                other,
                enable_first,
                enable_other,
                first_domain,
            ),
            context.clone(),
            params,
        )
    };
    for (first, second, other, enable_first, enable_other, expected) in [
        (17, 2, 3, true, true, (19, Some(3))),
        (17, 2, 3, false, true, (2, Some(3))),
        (u64::MAX, 0, 3, true, true, (u64::MAX, Some(3))),
        (17, 2, 3, true, false, (19, None)),
    ] {
        let execution = prepare(first, second, other, enable_first, enable_other, domain)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let effects = &execution.after.effects;
        assert_eq!(
            effects.shielded_mints.get(&domain).map(|value| *value),
            Some(expected.0)
        );
        assert_eq!(
            effects
                .shielded_mints
                .get(&other_domain)
                .map(|value| *value),
            expected.1
        );
        assert_eq!(
            effects.shielded_mints.size(),
            1 + usize::from(expected.1.is_some())
        );
        assert_eq!(effects.unshielded_mints.size(), 0);
        assert_eq!(effects.claimed_shielded_spends.size(), 0);
        assert_eq!(effects.claimed_shielded_receives.size(), 0);
    }
    refused(
        prepare(u64::MAX, 1, 3, true, true, domain),
        "native state transcript rejected (spent nullifier or state mismatch)",
    );

    let control = prepare(17, 2, 3, true, true, domain)?;
    let changed_domain = prepare(17, 2, 3, true, true, HashOutput([5; 32]))?;
    let changed_total = prepare(18, 2, 3, true, true, domain)?;
    for changed in [&changed_domain, &changed_total] {
        let mut forged = control.preimage.clone();
        forged.public_transcript_inputs = changed.preimage.public_transcript_inputs.clone();
        refused(
            forged.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );
    }
    let parameter_bytes = fs::read(
        std::env::var_os("NOCTIUM_SHIELDED_MINT_TOTALS_SRS")
            .expect("NOCTIUM_SHIELDED_MINT_TOTALS_SRS"),
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, 9, OFFICIAL_K9_SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (proof, statement, activity) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &control.preimage))?;
    assert_eq!(activity, control.activity_schedule);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    for changed in [&changed_domain, &changed_total] {
        let (changed_prover_key, changed_verifier_key) = block_on(circuit.keygen(&parameters))?;
        let (changed_proof, changed_statement, changed_activity) =
            block_on(circuit.prove(OsRng, &parameters, changed_prover_key, &changed.preimage))?;
        assert_eq!(changed_activity, changed.activity_schedule);
        changed_verifier_key.verify(
            &verifier_parameters,
            &changed_proof,
            changed_statement.iter().copied(),
        )?;
        assert_ne!(statement, changed_statement);
        refused(
            verifier_key.verify(
                &verifier_parameters,
                &proof,
                changed_statement.iter().copied(),
            ),
            "Invalid outer proof",
        );
    }
    Ok(())
}
