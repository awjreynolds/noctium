#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Instruction, Plan, PreparationCursor, PreparationStep, check, create_state, load_circuit,
    prepare_with_context,
};
use onchain_runtime::context::QueryContext;
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, fs, path::PathBuf};

#[test]
#[ignore = "requires generated NativeStandaloneMints artifacts in NOCTIUM_STANDALONE_MINTS_DIR"]
fn standalone_mints_bind_uint64_amount_and_the_correct_namespace() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_STANDALONE_MINTS_DIR").expect("NOCTIUM_STANDALONE_MINTS_DIR"),
    );
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("NativeStandaloneMints.record.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("NativeStandaloneMints.record.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let domain = HashOutput(std::array::from_fn(|index| index as u8));
    let context = QueryContext::new(state.clone(), ContractAddress::default());
    let prepare = |plan: &Plan, amount: u64, enabled, add_second| {
        let inputs = BTreeMap::from([
            ("domain".into(), json!({"kind":"bytes", "values":domain.0})),
            ("amount".into(), json!(amount.to_string())),
            ("enabled".into(), json!(enabled)),
            ("addSecond".into(), json!(add_second)),
        ]);
        prepare_with_context(plan, &inputs, context.clone(), params)
    };

    let mut cursor = PreparationCursor::new(
        &plan,
        &BTreeMap::from([
            ("domain".into(), json!({"kind":"bytes", "values":domain.0})),
            ("enabled".into(), json!(true)),
            ("addSecond".into(), json!(false)),
        ]),
        &state,
        params,
        ContractAddress::default(),
    )?;
    loop {
        match cursor.step()? {
            PreparationStep::Operation { .. } => {}
            PreparationStep::PendingInputs(missing) => {
                assert_eq!(missing.len(), 1);
                assert_eq!(missing[0].name, "amount");
                break;
            }
            PreparationStep::Complete => panic!("active mint did not request its private amount"),
        }
    }
    cursor.supply_inputs(&BTreeMap::from([("amount".into(), json!("17"))]))?;
    assert!(matches!(cursor.step()?, PreparationStep::Operation { .. }));

    for (amount, enabled, add_second, expected) in [
        (17, true, true, Some(19)),
        (u64::MAX, true, false, Some(u64::MAX)),
        (17, false, true, Some(2)),
        (17, false, false, None),
    ] {
        let execution = prepare(&plan, amount, enabled, add_second)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let effects = context
            .query(
                &execution.program,
                None,
                &params.cost_model.runtime_cost_model,
            )?
            .context
            .effects;
        assert_eq!(
            effects.shielded_mints.get(&domain).map(|value| *value),
            expected
        );
        assert_eq!(
            effects.unshielded_mints.get(&domain).map(|value| *value),
            expected
        );
        assert_eq!(
            effects.shielded_mints.size(),
            usize::from(expected.is_some())
        );
        assert_eq!(
            effects.unshielded_mints.size(),
            usize::from(expected.is_some())
        );
        assert_eq!(effects.unshielded_inputs.size(), 0);
        assert_eq!(effects.unshielded_outputs.size(), 0);
        assert_eq!(effects.claimed_unshielded_spends.size(), 0);
    }

    let mut forged = prepare(&plan, 17, true, true)?.preimage;
    let different_amount = prepare(&plan, 18, true, true)?.preimage;
    forged.public_transcript_inputs = different_amount.public_transcript_inputs.clone();
    refused(
        forged.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    let mut wrong_namespace = plan.clone();
    let mint = wrong_namespace
        .operations
        .iter_mut()
        .find_map(|instruction| match instruction {
            Instruction::Guarded { operation, .. }
                if matches!(operation.as_ref(), Instruction::MintShielded { .. }) =>
            {
                Some(operation.as_mut())
            }
            _ => None,
        })
        .expect("shielded mint instruction");
    let Instruction::MintShielded { domain, amount } = mint else {
        unreachable!()
    };
    *mint = Instruction::MintUnshielded {
        domain: domain.clone(),
        amount: amount.clone(),
    };
    refused(
        prepare(&wrong_namespace, 17, true, true)?
            .preimage
            .check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
    refused(
        prepare(&plan, u64::MAX, true, true),
        "native state transcript rejected (spent nullifier or state mismatch)",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh separated NativeStandaloneMints artifacts in NOCTIUM_STANDALONE_MINTS_DIR"]
fn late_unshielded_mint_overflow_preserves_the_initial_context() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_STANDALONE_MINTS_DIR").expect("NOCTIUM_STANDALONE_MINTS_DIR"),
    );
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("NativeStandaloneMints.recordSeparated.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("NativeStandaloneMints.recordSeparated.zkir"),
    )?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let domain = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let address = ContractAddress::default();
    let initial_context = QueryContext::new(state.clone(), address);
    let inputs = |shielded_amount: u64, unshielded_amount: u64, add_final_unshielded| {
        BTreeMap::from([
            ("domain".into(), json!({"kind":"bytes", "values":domain.0})),
            ("shieldedAmount".into(), json!(shielded_amount.to_string())),
            (
                "unshieldedAmount".into(),
                json!(unshielded_amount.to_string()),
            ),
            ("addFinalUnshielded".into(), json!(add_final_unshielded)),
        ])
    };
    let prepare = |shielded_amount, unshielded_amount, add_final_unshielded| {
        prepare_with_context(
            &plan,
            &inputs(shielded_amount, unshielded_amount, add_final_unshielded),
            initial_context.clone(),
            params,
        )
    };

    for (
        shielded_amount,
        unshielded_amount,
        add_final_unshielded,
        expected_shielded,
        expected_unshielded,
    ) in [
        (2, u64::MAX - 1, true, 2, u64::MAX),
        (u64::MAX, 3, false, u64::MAX, 3),
        (2, u64::MAX, false, 2, u64::MAX),
    ] {
        let execution = prepare(shielded_amount, unshielded_amount, add_final_unshielded)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let effects = &execution.after.effects;
        assert_eq!(
            effects.shielded_mints.get(&domain).map(|value| *value),
            Some(expected_shielded)
        );
        assert_eq!(
            effects.unshielded_mints.get(&domain).map(|value| *value),
            Some(expected_unshielded)
        );
        assert_eq!(effects.shielded_mints.size(), 1);
        assert_eq!(effects.unshielded_mints.size(), 1);
        assert_eq!(effects.unshielded_inputs.size(), 0);
        assert_eq!(effects.unshielded_outputs.size(), 0);
        assert_eq!(effects.claimed_unshielded_spends.size(), 0);
    }

    let overflow = prepare(2, u64::MAX, true)
        .err()
        .ok_or_else(|| anyhow::anyhow!("the final unshielded +1 did not overflow"))?
        .to_string();
    assert_eq!(
        overflow,
        "native state transcript rejected (spent nullifier or state mismatch)"
    );
    assert_eq!(initial_context.effects.shielded_mints.size(), 0);
    assert_eq!(initial_context.effects.unshielded_mints.size(), 0);

    let disabled = prepare(2, u64::MAX, false)?;
    assert_eq!(check(&disabled, &circuit)?, disabled.activity_schedule);
    let effects = &disabled.after.effects;
    assert_eq!(
        effects.shielded_mints.get(&domain).map(|value| *value),
        Some(2)
    );
    assert_eq!(
        effects.unshielded_mints.get(&domain).map(|value| *value),
        Some(u64::MAX)
    );
    assert_eq!(initial_context.effects.shielded_mints.size(), 0);
    assert_eq!(initial_context.effects.unshielded_mints.size(), 0);
    Ok(())
}
