#![cfg(feature = "zkir-321")]

use base_crypto::hash::HashOutput;
use coin_structure::{coin::Nullifier, contract::ContractAddress};
use noctium_runtime::{Plan, check, create_state, prepare, zkir::IrSource};
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh FundedRawShieldedMerge ZKIR 3.2.1 artifacts"]
fn raw_merge_nullifier_sets_match_compact_and_bind_statement() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_RAW_MERGE_NULLIFIERS_DIR")?);
    let plan: Plan = serde_json::from_reader(File::open(
        directory.join("FundedRawShieldedMerge.probeRaw.impact.json"),
    )?)?;
    let circuit = IrSource::load(File::open(
        directory.join("FundedRawShieldedMerge.probeRaw.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::from([("pot".into(), json!([]))]))?;
    let address = ContractAddress(HashOutput([4; 32]));
    let inputs = |first: u8, second: u8, enabled: bool| {
        BTreeMap::from([
            (
                "nullifierA".into(),
                json!({"kind":"bytes", "values":vec![first; 32]}),
            ),
            (
                "nullifierB".into(),
                json!({"kind":"bytes", "values":vec![second; 32]}),
            ),
            ("enabled".into(), json!(enabled)),
        ])
    };
    for (first, second, enabled, expected_count) in [
        (0x41, 0x42, true, 2),
        (0x41, 0x41, true, 1),
        (0x41, 0x42, false, 0),
        (0x41, 0x43, true, 2),
    ] {
        let execution = prepare(
            &plan,
            &inputs(first, second, enabled),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            address,
        )?;
        assert_eq!(
            check(&execution, &circuit)?,
            execution.activity_schedule
        );
        let effects = &execution.after.effects;
        assert_eq!(effects.claimed_nullifiers.size(), expected_count);
        assert_eq!(effects.claimed_shielded_spends.size(), 0);
        assert_eq!(effects.claimed_shielded_receives.size(), 0);
        assert_eq!(
            effects.claimed_nullifiers.member(&Nullifier(HashOutput([first; 32]))),
            enabled
        );
        assert_eq!(
            effects.claimed_nullifiers.member(&Nullifier(HashOutput([second; 32]))),
            enabled
        );
    }

    let original = prepare(
        &plan,
        &inputs(0x41, 0x42, true),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        address,
    )?;
    let changed = prepare(
        &plan,
        &inputs(0x41, 0x43, true),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        address,
    )?;
    let mut forged = original.preimage;
    forged.public_transcript_inputs = changed.preimage.public_transcript_inputs.clone();
    assert!(
        forged.check(&circuit).is_err(),
        "substituted nullifier passed the original statement"
    );
    Ok(())
}
