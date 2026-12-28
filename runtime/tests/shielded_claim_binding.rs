#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::{coin::TokenType, contract::ContractAddress};
use ledger::structure::{INITIAL_PARAMETERS, StandardTransaction};
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Expr, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, load_circuit, prepare_with_context,
};
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn artifacts(fixture: &str, stem: &str) -> Result<(Plan, CheckedCircuit)> {
    let dir = PathBuf::from(std::env::var("NOCTIUM_SHIELDED_CLAIMS_DIR")?).join(fixture);
    let plan = serde_json::from_slice(&fs::read(dir.join(format!("{stem}.impact.json")))?)?;
    let source = load_circuit(fs::File::open(dir.join(format!("{stem}.zkir")))?)?;
    Ok((plan, source))
}

fn bytes(value: HashOutput) -> Json {
    json!({"kind":"bytes","values":value.0})
}

fn call<'a>(
    execution: &'a Execution,
    circuit: &'a CheckedCircuit,
    initial: QueryContext<Db>,
    opening: u64,
) -> CheckedNativeCall<'a> {
    CheckedNativeCall {
        execution,
        circuit,
        initial_context: initial,
        entry_point: EntryPointBuf(execution.preimage.key_location.0.as_bytes().to_vec()),
        communication_commitment_rand: Fr::from(opening),
    }
}

#[test]
#[ignore = "requires freshly emitted shielded fixtures in NOCTIUM_SHIELDED_CLAIMS_DIR"]
fn accumulated_mints_select_the_retained_issuer_tokens_and_exact_totals() -> Result<()> {
    let owner = ContractAddress(HashOutput([5; 32]));
    let (plan, relation) = artifacts("ShieldedMintTotals", "ShieldedMintTotals.accumulate")?;
    let initial = QueryContext::new(create_state(&plan, &BTreeMap::new())?, owner);
    let [first, second] = [3, 4].map(|byte| HashOutput([byte; 32]));
    for (enable_other, totals) in [
        (false, vec![(first, 19)]),
        (true, vec![(first, 19), (second, 3)]),
    ] {
        let execution = prepare_with_context(
            &plan,
            &BTreeMap::from([
                ("domain".into(), bytes(first)),
                ("otherDomain".into(), bytes(second)),
                ("first".into(), json!("17")),
                ("second".into(), json!("2")),
                ("other".into(), json!("3")),
                ("enableFirst".into(), json!(true)),
                ("enableOther".into(), json!(enable_other)),
            ]),
            initial.clone(),
            &INITIAL_PARAMETERS,
        )?;
        check(&execution, &relation)?;
        let intent = assemble_checked_calls(
            &[call(&execution, &relation, initial.clone(), 42)],
            &INITIAL_PARAMETERS,
            1_800_000_030,
            &mut OsRng,
        )?;
        let tx = StandardTransaction::new(
            "local",
            [(1, intent)].into_iter().collect(),
            None,
            Default::default(),
        );
        let expected = totals
            .into_iter()
            .map(|(domain, total)| {
                let token = TokenType::Shielded(owner.custom_shielded_token_type(domain));
                ((token, 0), total)
            })
            .collect::<BTreeMap<_, i128>>();
        assert_eq!(tx.balance(None)?, expected);
        assert_eq!(execution.after.effects.unshielded_mints.size(), 0);
        assert_eq!(execution.after.effects.unshielded_inputs.size(), 0);
        assert_eq!(execution.after.effects.unshielded_outputs.size(), 0);
    }
    Ok(())
}

#[test]
#[ignore = "requires freshly emitted shielded fixtures in NOCTIUM_SHIELDED_CLAIMS_DIR"]
fn grouped_mint_rejects_crossed_amount_and_recipient_arm() -> Result<()> {
    let (plan, relation) = artifacts(
        "ShieldedMintStructuredReturn",
        "ShieldedMintStructuredReturn.mint",
    )?;
    let owner = ContractAddress(HashOutput([9; 32]));
    let initial = QueryContext::new(create_state(&plan, &BTreeMap::new())?, owner);
    let run = |value: u64, contract: bool| {
        prepare_with_context(
            &plan,
            &BTreeMap::from([
                ("domain".into(), bytes(HashOutput([3; 32]))),
                ("nonce".into(), bytes(HashOutput([2; 32]))),
                ("value".into(), json!(value.to_string())),
                ("isContract".into(), json!(contract)),
                ("recipient".into(), bytes(owner.0)),
                ("executing".into(), bytes(owner.0)),
            ]),
            initial.clone(),
            &INITIAL_PARAMETERS,
        )
    };
    let original = run(5, true)?;
    check(&original, &relation)?;
    for changed in [run(6, true)?, run(5, false)?] {
        check(&changed, &relation)?;
        assert_ne!(original.after.effects, changed.after.effects);
        let mut forged = original.preimage.clone();
        forged.public_transcript_inputs = changed.preimage.public_transcript_inputs.clone();
        refused(
            forged.check(relation.as_ir()),
            "Public transcript input mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires freshly emitted shielded fixtures in NOCTIUM_SHIELDED_CLAIMS_DIR"]
fn indexed_nonce_rejects_an_altered_bound_return() -> Result<()> {
    let (mut plan, relation) = artifacts("IndexedShieldedNonce", "IndexedShieldedNonce.evolve")?;
    let initial = QueryContext::new(
        create_state(&plan, &BTreeMap::new())?,
        ContractAddress::default(),
    );
    let inputs = BTreeMap::from([
        ("index".into(), json!("0")),
        (
            "nonce".into(),
            bytes(HashOutput(std::array::from_fn(|i| (i + 1) as u8))),
        ),
    ]);
    let original = prepare_with_context(&plan, &inputs, initial.clone(), &INITIAL_PARAMETERS)?;
    check(&original, &relation)?;
    let mut changed: Vec<u8> =
        serde_json::from_value(original.returns_json()["result"]["values"].clone())?;
    changed[0] ^= 1;
    plan.returns[0].expression = Expr::Bytes32Literal { values: changed };
    let altered = prepare_with_context(&plan, &inputs, initial, &INITIAL_PARAMETERS)?;
    assert_ne!(altered.returns_json(), original.returns_json());
    refused(
        altered.preimage.check(relation.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[cfg(feature = "localnet")]
#[test]
#[ignore = "requires fresh RawShieldedClaims artifacts, in-memory ledger only"]
fn ledger_matches_each_shielded_claim_role_across_calls() -> Result<()> {
    use base_crypto::time::Timestamp;
    use coin_structure::coin::Info;
    use ledger::{
        error::{EffectsCheckError, MalformedTransaction},
        structure::{GUARANTEED_SEGMENT, LedgerState, Transaction},
        verify::WellFormedStrictness,
    };
    use zswap::{Offer, Output, Transient};

    let owner = ContractAddress(HashOutput([4; 32]));
    let coin = Info::new(
        &mut OsRng,
        5,
        owner.custom_shielded_token_type(HashOutput([3; 32])),
    );
    let output =
        Output::<_, Db>::new_contract_owned(&mut OsRng, &coin, Some(GUARANTEED_SEGMENT), owner)?;
    let transient = Transient::new_from_contract_owned_output(
        &mut OsRng,
        &coin,
        Some(GUARANTEED_SEGMENT),
        output,
    )?;
    let commitment = transient.coin_com.0;
    let nullifier = transient.nullifier.0;
    let offer = Offer::new(vec![], vec![], vec![transient]).unwrap();
    let (after, _) = zswap::ledger::State::<Db>::new()
        .try_apply(&offer, None)
        .unwrap();
    assert!(after.try_apply(&offer, None).is_err());
    let ledger = LedgerState::<Db>::new("local");
    let execute = |entry: &str, digest: HashOutput| -> Result<_> {
        let (plan, circuit) =
            artifacts("RawShieldedClaims", &format!("RawShieldedClaims.{entry}"))?;
        let initial = QueryContext::new(create_state(&plan, &BTreeMap::new())?, owner);
        let execution = prepare_with_context(
            &plan,
            &BTreeMap::from([("digest".into(), bytes(digest))]),
            initial.clone(),
            &ledger.parameters,
        )?;
        check(&execution, &circuit)?;
        Ok((execution, circuit, initial))
    };
    let receive = execute("claimReceive", commitment)?;
    let spend = execute("claimSpend", commitment)?;
    let input = execute("claimNullifier", nullifier)?;
    let wrong = HashOutput([0x77; 32]);
    let changed_receive = execute("claimReceive", wrong)?;
    let changed_spend = execute("claimSpend", wrong)?;
    let changed_input = execute("claimNullifier", wrong)?;

    // Check actual assembled calls against the ledger's effect multisets.
    // Each native relation is checked above. No signing, proving or fees.
    let verify = |calls: &[&(Execution, CheckedCircuit, QueryContext<Db>)], with_offer: bool| {
        let checked: Vec<_> = calls
            .iter()
            .enumerate()
            .map(|(i, (execution, circuit, initial))| {
                call(execution, circuit, initial.clone(), 37 + i as u64)
            })
            .collect();
        let intent =
            assemble_checked_calls(&checked, &ledger.parameters, 1_800_000_030, &mut OsRng)
                .unwrap();
        let tx = Transaction::Standard(StandardTransaction::new(
            "local",
            [(1, intent)].into_iter().collect(),
            with_offer.then(|| offer.clone()),
            Default::default(),
        ));
        let mut strictness = WellFormedStrictness::default();
        strictness.enforce_balancing = false;
        strictness.verify_contract_proofs = false;
        strictness.verify_native_proofs = false;
        strictness.verify_signatures = false;
        tx.well_formed(&ledger, strictness, Timestamp::from_secs(1_800_000_000))
            .map(|_| ())
    };
    verify(&[&input, &spend, &receive], true)?;
    let rejected =
        |calls: &[&(Execution, CheckedCircuit, QueryContext<Db>)], with_offer| match verify(
            calls, with_offer,
        ) {
            Err(MalformedTransaction::EffectsCheckFailure(error)) => error,
            other => panic!("expected shielded effects rejection, got {other:?}"),
        };
    for calls in [
        vec![&input, &spend],
        vec![&input, &spend, &changed_receive],
        vec![&input, &spend, &receive, &receive],
    ] {
        assert!(matches!(
            rejected(&calls, true),
            EffectsCheckError::CommitmentsNEClaimedShieldedReceives { .. }
        ));
    }
    for calls in [
        vec![&spend, &receive],
        vec![&changed_input, &spend, &receive],
        vec![&input, &spend, &receive, &input],
    ] {
        assert!(matches!(
            rejected(&calls, true),
            EffectsCheckError::NullifiersNEClaimedNullifiers { .. }
        ));
    }
    for (calls, include_offer) in [
        (vec![&spend], false),
        (vec![&input, &receive, &changed_spend], true),
    ] {
        assert!(matches!(
            rejected(&calls, include_offer),
            EffectsCheckError::AllCommitmentsSubsetCheckFailure(_)
        ));
    }
    // This upstream variant is named "Unshielded" but carries (segment, Commitment).
    let duplicate = rejected(&[&input, &receive, &spend, &spend], true);
    let EffectsCheckError::ClaimedUnshieldedSpendsUniquenessFailure(items) = duplicate else {
        panic!("expected duplicate shielded spend, got {duplicate:?}");
    };
    assert_eq!(
        items,
        vec![(
            (
                GUARANTEED_SEGMENT,
                coin_structure::coin::Commitment(commitment)
            ),
            2
        )]
    );
    Ok(())
}
