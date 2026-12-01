#![cfg(feature = "zkir-321")]

use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{Commitment, Nullifier},
    contract::ContractAddress,
};
use noctium_runtime::{Plan, check, create_state, prepare, zkir::IrSource};
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh FundedRawShieldedPartialSpend ZKIR 3.2.1 artifacts"]
fn raw_partial_claim_sets_match_compact_and_bind_statement() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_RAW_PARTIAL_CLAIMS_DIR")?);
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("FundedRawShieldedPartialSpend.probeRaw.impact.json"),
    )?)?;
    let circuit = IrSource::load(File::open(
        directory.join("FundedRawShieldedPartialSpend.probeRaw.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::from([("pot".into(), json!([]))]))?;
    let address = ContractAddress(HashOutput([4; 32]));
    let inputs = |user: u8, change: u8, enabled: bool| {
        BTreeMap::from([
            (
                "inputNullifier".into(),
                json!({"kind":"bytes", "values":vec![0x30; 32]}),
            ),
            (
                "userCommitment".into(),
                json!({"kind":"bytes", "values":vec![user; 32]}),
            ),
            (
                "changeCommitment".into(),
                json!({"kind":"bytes", "values":vec![change; 32]}),
            ),
            ("enabled".into(), json!(enabled)),
        ])
    };
    for (user, change, enabled, expected_spends) in [
        (0x31, 0x32, true, 2),
        (0x31, 0x31, true, 1),
        (0x31, 0x32, false, 0),
        (0x31, 0x33, true, 2),
    ] {
        let execution = prepare(
            &plan,
            &inputs(user, change, enabled),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            address,
        )?;
        assert_eq!(
            check(&execution, &circuit)?,
            execution.activity_schedule
        );
        let effects = &execution.after.effects;
        assert_eq!(effects.claimed_nullifiers.size(), usize::from(enabled));
        assert_eq!(effects.claimed_shielded_spends.size(), expected_spends);
        assert_eq!(effects.claimed_shielded_receives.size(), usize::from(enabled));
        assert_eq!(
            effects
                .claimed_nullifiers
                .member(&Nullifier(HashOutput([0x30; 32]))),
            enabled
        );
        assert_eq!(
            effects
                .claimed_shielded_spends
                .member(&Commitment(HashOutput([user; 32]))),
            enabled
        );
        assert_eq!(
            effects
                .claimed_shielded_spends
                .member(&Commitment(HashOutput([change; 32]))),
            enabled
        );
        assert_eq!(
            effects
                .claimed_shielded_receives
                .member(&Commitment(HashOutput([change; 32]))),
            enabled
        );
    }

    let original = prepare(
        &plan,
        &inputs(0x31, 0x32, true),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        address,
    )?;
    let changed = prepare(
        &plan,
        &inputs(0x31, 0x33, true),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        address,
    )?;
    let mut forged = original.preimage;
    forged.public_transcript_inputs = changed.preimage.public_transcript_inputs.clone();
    assert!(
        forged.check(&circuit).is_err(),
        "changed commitment passed the original statement"
    );
    Ok(())
}
