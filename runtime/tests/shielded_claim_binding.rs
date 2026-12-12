#![cfg(feature = "zkir-321")]

use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{Commitment, Nullifier, TokenType},
    contract::ContractAddress,
};
use ledger::structure::{INITIAL_PARAMETERS, StandardTransaction};
use noctium_runtime::{
    Db, Execution, Expr, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, prepare_with_context,
    zkir::IrSource,
};
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use rand::rngs::OsRng;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn artifacts(fixture: &str, stem: &str) -> Result<(Plan, IrSource)> {
    let dir = PathBuf::from(std::env::var("NOCTIUM_SHIELDED_CLAIMS_DIR")?).join(fixture);
    let plan = serde_json::from_slice(&fs::read(dir.join(format!("{stem}.impact.json")))?)?;
    let source = IrSource::load(fs::File::open(dir.join(format!("{stem}.zkir")))?)?;
    Ok((plan, source))
}

fn receipt(name: &str) -> Result<Json> {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../docs/development");
    Ok(serde_json::from_slice(&fs::read(
        dir.join(format!("{name}-localnet-receipt.json")),
    )?)?)
}

fn digest(value: &Json) -> HashOutput {
    HashOutput(
        hex::decode(value.as_str().unwrap())
            .unwrap()
            .try_into()
            .unwrap(),
    )
}

fn bytes(value: HashOutput) -> Json {
    json!({"kind":"bytes","values":value.0})
}

fn call<'a>(
    execution: &'a Execution,
    circuit: &'a IrSource,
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
fn retained_raw_digests_bind_current_receive_split_and_merge_relations() -> Result<()> {
    let owner = ContractAddress(HashOutput([4; 32]));
    let receipt_receive = receipt("funded-raw-shielded-receive")?;
    let stem = "FundedRawShieldedClaim.helperClaimReceive";
    let (plan, relation) = artifacts("RawShieldedClaims", stem)?;
    // The historical file containing this entry gained other fixtures. Match
    // the exact deployed relation, not the old whole-source digest.
    let dir =
        PathBuf::from(std::env::var("NOCTIUM_SHIELDED_CLAIMS_DIR")?).join("RawShieldedClaims");
    assert_eq!(
        hex::encode(Sha256::digest(fs::read(dir.join(format!("{stem}.zkir")))?)),
        receipt_receive["zkirSha256"]
    );
    let output = Commitment(digest(&receipt_receive["outputCommitment"]));
    let index = receipt_receive["outputIndex"].as_u64().unwrap();
    let mut context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, owner);
    context.call_context.com_indices = context.call_context.com_indices.insert(output, index);
    let prepare = |digest, enabled| {
        prepare_with_context(
            &plan,
            &BTreeMap::from([
                ("enabled".into(), json!(enabled)),
                ("digest".into(), bytes(digest)),
            ]),
            context.clone(),
            &INITIAL_PARAMETERS,
        )
    };
    let execution = prepare(output.0, true)?;
    check(&execution, &relation)?;
    assert_eq!(execution.after.state, context.state);
    assert_eq!(
        execution.after.call_context.com_indices.get(&output),
        Some(&30)
    );
    assert!(
        execution
            .after
            .effects
            .claimed_shielded_receives
            .member(&output)
    );
    assert_eq!(execution.after.effects.claimed_shielded_receives.size(), 1);
    for changed in [
        prepare(output.0, false)?,
        prepare(HashOutput([0; 32]), true)?,
    ] {
        check(&changed, &relation)?;
        let mut forged = execution.preimage.clone();
        forged.public_transcript_inputs = changed.preimage.public_transcript_inputs.clone();
        assert!(forged.check(&relation).is_err());
    }

    let split = receipt("funded-raw-shielded-partial-spend")?;
    assert_eq!(
        (split["sendAmount"].as_u64(), split["changeValue"].as_u64()),
        (Some(2), Some(3))
    );
    let user = Commitment(digest(&split["outputCommitment"]));
    let change = Commitment(digest(&split["changeCommitment"]));
    let input = Nullifier(digest(&split["inputNullifier"]));
    let (plan, circuit) = artifacts(
        "FundedRawShieldedPartialSpend",
        "FundedRawShieldedPartialSpend.probeRaw",
    )?;
    let empty_map = BTreeMap::from([("pot".into(), json!([]))]);
    let mut context = QueryContext::new(create_state(&plan, &empty_map)?, owner);
    for (commitment, key) in [(user, "outputIndex"), (change, "changeIndex")] {
        context.call_context.com_indices = context
            .call_context
            .com_indices
            .insert(commitment, split[key].as_u64().unwrap());
    }
    let mut split_call = prepare_with_context(
        &plan,
        &BTreeMap::from([
            ("inputNullifier".into(), bytes(input.0)),
            ("userCommitment".into(), bytes(user.0)),
            ("changeCommitment".into(), bytes(change.0)),
            ("enabled".into(), json!(true)),
        ]),
        context.clone(),
        &INITIAL_PARAMETERS,
    )?;
    check(&split_call, &circuit)?;
    let effects = &split_call.after.effects;
    assert!(effects.claimed_nullifiers.member(&input));
    assert_eq!(effects.claimed_shielded_spends.size(), 2);
    assert!(effects.claimed_shielded_spends.member(&user));
    assert!(effects.claimed_shielded_spends.member(&change));
    assert_eq!(effects.claimed_shielded_receives.size(), 1);
    assert!(effects.claimed_shielded_receives.member(&change));
    assert_eq!(
        split_call.after.call_context.com_indices.get(&user),
        Some(&35)
    );
    assert_eq!(
        split_call.after.call_context.com_indices.get(&change),
        Some(&36)
    );

    // The ledger checks a subset for spends. A missing claim from a specific
    // checked split is detected during replay of the original native call.
    call(&split_call, &circuit, context.clone(), 42).composition_offer(&INITIAL_PARAMETERS)?;
    for keep in [user, change] {
        let spends = &mut split_call.after.effects.claimed_shielded_spends;
        *spends = Default::default();
        *spends = spends.insert(keep);
        let error = call(&split_call, &circuit, context.clone(), 42)
            .composition_offer(&INITIAL_PARAMETERS)
            .err()
            .expect("missing split spend must fail replay");
        assert!(
            format!("{error:#}")
                .contains("native execution differs from the supplied initial context")
        );
    }

    let merge = receipt("funded-raw-shielded-merge")?;
    assert_eq!(merge["inputValues"], json!([5, 7]));
    assert_eq!(merge["inputNullifiersSpent"], true);
    let (plan, circuit) = artifacts("FundedRawShieldedMerge", "FundedRawShieldedMerge.probeRaw")?;
    let a = digest(&merge["inputNullifiers"][0]);
    let b = digest(&merge["inputNullifiers"][1]);
    let merged = prepare_with_context(
        &plan,
        &BTreeMap::from([
            ("nullifierA".into(), bytes(a)),
            ("nullifierB".into(), bytes(b)),
            ("enabled".into(), json!(true)),
        ]),
        QueryContext::new(
            create_state(&plan, &empty_map)?,
            ContractAddress(digest(&merge["contractAddress"])),
        ),
        &INITIAL_PARAMETERS,
    )?;
    check(&merged, &circuit)?;
    let claims = &merged.after.effects.claimed_nullifiers;
    assert_eq!(claims.size(), 2);
    assert!(claims.member(&Nullifier(a)) && claims.member(&Nullifier(b)));
    Ok(())
}

#[test]
#[ignore = "requires freshly emitted shielded fixtures in NOCTIUM_SHIELDED_CLAIMS_DIR"]
fn accumulated_mints_select_the_retained_issuer_tokens_and_exact_totals() -> Result<()> {
    let receipt = receipt("shielded-mint-totals")?;
    let owner = ContractAddress(digest(&receipt["contractAddress"]));
    let (plan, relation) = artifacts("ShieldedMintTotals", "ShieldedMintTotals.accumulate")?;
    let initial = QueryContext::new(create_state(&plan, &BTreeMap::new())?, owner);
    let first = digest(&receipt["domains"]["first"]);
    let second = digest(&receipt["domains"]["second"]);
    for event in ["control", "twoDomain"] {
        let record = &receipt[event];
        let execution = prepare_with_context(
            &plan,
            &BTreeMap::from([
                ("domain".into(), bytes(first)),
                ("otherDomain".into(), bytes(second)),
                ("first".into(), json!("17")),
                ("second".into(), json!("2")),
                ("other".into(), json!("3")),
                ("enableFirst".into(), json!(true)),
                ("enableOther".into(), record["enableOther"].clone()),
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
        let mut expected = BTreeMap::new();
        for (domain, field) in [(first, "domainTotal"), (second, "otherDomainTotal")] {
            if let Some(total) = record[field].as_str() {
                let token = TokenType::Shielded(owner.custom_shielded_token_type(domain));
                expected.insert((token, 0), total.parse::<i128>()?);
            }
        }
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
        assert!(forged.check(&relation).is_err());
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
    assert!(check(&altered, &relation).is_err());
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
        &coin.qualify(0),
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
    let verify = |calls: &[&(Execution, IrSource, QueryContext<Db>)], with_offer: bool| {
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
    let rejected = |calls: &[&(Execution, IrSource, QueryContext<Db>)], with_offer| match verify(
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
        vec![((GUARANTEED_SEGMENT, Commitment(commitment)), 2)]
    );
    Ok(())
}
