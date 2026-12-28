#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{ShieldedTokenType, TokenType, UnshieldedTokenType},
    contract::ContractAddress,
};
use futures::executor::block_on;
use noctium_runtime::{
    Execution, Plan, check, create_state, load_circuit, prepare_with_context,
    proof::TrustedParameters,
};
use onchain_runtime::context::QueryContext;
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Zkir},
};

const OFFICIAL_K9_SRS_SHA256: &str =
    "b9009f1098bcefffec3c461ab3a5e3a17f7e5599f0f08c70fcdc55a89227bcbd";

#[test]
#[ignore = "requires generated NativeTaggedAccumulation artifacts and the official k9 SRS"]
fn tagged_input_and_output_totals_bind_to_the_native_proof() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_TAGGED_ACCUMULATION_DIR").expect("NOCTIUM_TAGGED_ACCUMULATION_DIR"),
    );
    let parameter_bytes = fs::read(
        env::var_os("NOCTIUM_TAGGED_ACCUMULATION_PROOF_PARAMETERS")
            .expect("NOCTIUM_TAGGED_ACCUMULATION_PROOF_PARAMETERS"),
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, 9, OFFICIAL_K9_SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let color = HashOutput(std::array::from_fn(|index| (index + 1) as u8));
    let unshielded = TokenType::Unshielded(UnshieldedTokenType(color));
    let shielded = TokenType::Shielded(ShieldedTokenType(color));

    for (entry, is_unshielded) in [("inputsOnly", true), ("outputsOnly", false)] {
        let plan: Plan = serde_json::from_reader(fs::File::open(
            directory.join(format!("NativeTaggedAccumulation.{entry}.impact.json")),
        )?)?;
        let circuit = load_circuit(fs::File::open(
            directory.join(format!("NativeTaggedAccumulation.{entry}.zkir")),
        )?)?;
        assert_eq!(circuit.k(), 9);
        let context = QueryContext::new(
            create_state(&plan, &BTreeMap::new())?,
            ContractAddress::default(),
        );
        let prepare = |amount: u128,
                       second: u128,
                       other: u128,
                       add_second: bool,
                       add_other: bool|
         -> anyhow::Result<Execution> {
            let inputs = BTreeMap::from([
                ("color".into(), json!({"kind":"bytes", "values":color.0})),
                ("amount".into(), json!(amount.to_string())),
                ("second".into(), json!(second.to_string())),
                ("other".into(), json!(other.to_string())),
                ("isUnshielded".into(), json!(is_unshielded)),
                ("addSecond".into(), json!(add_second)),
                ("addOther".into(), json!(add_other)),
            ]);
            Ok(prepare_with_context(
                &plan,
                &inputs,
                context.clone(),
                &ledger::structure::INITIAL_PARAMETERS,
            )?)
        };
        let checked = |execution: Execution| -> anyhow::Result<Execution> {
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            Ok(execution)
        };
        let execution = checked(prepare(17, 5, 3, true, true)?)?;
        let selected = if is_unshielded { unshielded } else { shielded };
        let opposite = if is_unshielded { shielded } else { unshielded };
        let effects = context
            .query(
                &execution.program,
                None,
                &ledger::structure::INITIAL_PARAMETERS
                    .cost_model
                    .runtime_cost_model,
            )?
            .context
            .effects;
        let (scheduled, unscheduled) = if entry == "inputsOnly" {
            (&effects.unshielded_inputs, &effects.unshielded_outputs)
        } else {
            (&effects.unshielded_outputs, &effects.unshielded_inputs)
        };
        assert_eq!(scheduled.get(&selected).map(|value| *value), Some(22));
        assert_eq!(scheduled.get(&opposite).map(|value| *value), Some(3));
        assert_eq!(scheduled.size(), 2);
        assert_eq!(unscheduled.size(), 0);

        let single = checked(prepare(u128::MAX, 0, 0, false, false)?)?;
        assert_eq!(
            single.after.effects.unshielded_inputs.size()
                + single.after.effects.unshielded_outputs.size(),
            1
        );
        let inactive = checked(prepare(17, u128::MAX, 0, false, false)?)?;
        let inactive_effects = if entry == "inputsOnly" {
            &inactive.after.effects.unshielded_inputs
        } else {
            &inactive.after.effects.unshielded_outputs
        };
        assert_eq!(
            inactive_effects.get(&selected).map(|value| *value),
            Some(17)
        );
        let zero = checked(prepare(0, 0, 0, false, false)?)?;
        let zero_effects = if entry == "inputsOnly" {
            &zero.after.effects.unshielded_inputs
        } else {
            &zero.after.effects.unshielded_outputs
        };
        assert_eq!(zero_effects.get(&selected).map(|value| *value), Some(0));
        refused(
            prepare(u64::MAX as u128, 1, 0, true, false),
            "native state transcript rejected (spent nullifier or state mismatch)",
        );

        let changed_total = checked(prepare(17, 4, 3, true, true)?)?;
        let mut forged = execution.preimage.clone();
        forged.public_transcript_inputs = changed_total.preimage.public_transcript_inputs.clone();
        refused(
            forged.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );
        let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
        let (proof, statement, activity) =
            block_on(circuit.prove(OsRng, &parameters, prover_key, &execution.preimage))?;
        assert_eq!(activity, execution.activity_schedule);
        verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
        let mut changed_statement = statement;
        changed_statement[0] = changed_statement[0] + Fr::from(1u64);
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
