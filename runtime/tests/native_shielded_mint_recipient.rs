#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{Info, Nonce, PublicKey},
    contract::ContractAddress,
    transfer::Recipient,
};
use futures::executor::block_on;
use noctium_runtime::{
    Expr, Plan, check, create_state, load_circuit, prepare_with_context, proof::TrustedParameters,
};
use onchain_runtime::context::QueryContext;
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::{
    curve::Fr,
    proofs::{ParamsVerifier, Zkir},
};

const OFFICIAL_K14_SRS_SHA256: &str =
    "fc253016885ec830e97808c9ec920bb5cab5c21af590380a6cb5eb0538e2b244";

fn bytes(value: &[u8]) -> Json {
    json!({"kind": "bytes", "values": value})
}

#[test]
#[ignore = "requires fresh ShieldedMintRecipient artifacts and official K14 parameters"]
fn shielded_mint_binds_return_and_recipient_commitments() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_SHIELDED_MINT_RECIPIENT_DIR")
            .expect("NOCTIUM_SHIELDED_MINT_RECIPIENT_DIR"),
    );
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("ShieldedMintRecipient.mint.impact.json"),
    )?)?;
    assert_eq!(
        plan.returns
            .iter()
            .map(|output| {
                (
                    output.name.as_str(),
                    output.ty.as_str(),
                    output.visibility.as_str(),
                )
            })
            .collect::<Vec<_>>(),
        [
            ("coinNonce", "Bytes<32>", "public"),
            ("coinColor", "Bytes<32>", "public"),
            (
                "coinValue",
                "UIntRange<340282366920938463463374607431768211456>",
                "public"
            ),
        ],
        "native ABI returns three public fields, with a UInt128 coin value",
    );
    let circuit = load_circuit(fs::File::open(
        directory.join("ShieldedMintRecipient.mint.zkir"),
    )?)?;
    assert_eq!(circuit.k(), 14);
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let domain = HashOutput([3; 32]);
    let nonce = Nonce(HashOutput([2; 32]));
    let own = ContractAddress(HashOutput([9; 32]));
    let context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, own);
    let color = own.custom_shielded_token_type(domain);
    assert_eq!(
        color.0.0,
        [
            0xd7, 0x38, 0xbf, 0x22, 0x92, 0x68, 0x53, 0xc0, 0xb8, 0xfd, 0x6b, 0xa1, 0x8b, 0xa4,
            0x22, 0x5c, 0x55, 0xbe, 0xc0, 0x3c, 0xc1, 0x54, 0x21, 0x2d, 0x85, 0xb8, 0x3e, 0x4d,
            0xf2, 0xb1, 0x8c, 0xde,
        ],
        "pinned Compact mint color"
    );
    let inputs = |value: u64, is_contract: bool, recipient: &[u8; 32]| {
        BTreeMap::from([
            ("domain".into(), bytes(&domain.0)),
            ("nonce".into(), bytes(&nonce.0.0)),
            ("value".into(), json!(value.to_string())),
            ("isContract".into(), json!(is_contract)),
            ("recipient".into(), bytes(recipient)),
        ])
    };

    for value in [0, 5, u64::MAX] {
        for (is_contract, recipient_bytes, self_receive) in [
            (true, [9; 32], true),
            (true, [5; 32], false),
            (false, [9; 32], false),
        ] {
            let recipient = if is_contract {
                Recipient::Contract(ContractAddress(HashOutput(recipient_bytes)))
            } else {
                Recipient::User(PublicKey(HashOutput(recipient_bytes)))
            };
            let coin = Info {
                nonce,
                type_: color,
                value: u128::from(value),
            };
            let commitment = coin.commitment(&recipient);
            let execution = prepare_with_context(
                &plan,
                &inputs(value, is_contract, &recipient_bytes),
                context.clone(),
                params,
            )?;
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            assert_eq!(
                execution.returns_json(),
                BTreeMap::from([
                    ("coinNonce".into(), bytes(&nonce.0.0)),
                    ("coinColor".into(), bytes(&color.0.0)),
                    ("coinValue".into(), json!(value.to_string())),
                ])
            );
            let effects = &execution.after.effects;
            assert_eq!(effects.shielded_mints.size(), 1);
            assert_eq!(
                effects.shielded_mints.get(&domain).map(|value| *value),
                Some(value)
            );
            assert_eq!(effects.claimed_shielded_spends.size(), 1);
            assert!(effects.claimed_shielded_spends.member(&commitment));
            assert_eq!(
                effects.claimed_shielded_receives.size(),
                usize::from(self_receive)
            );
            assert_eq!(
                effects.claimed_shielded_receives.member(&commitment),
                self_receive
            );
        }
    }

    let original =
        prepare_with_context(&plan, &inputs(5, true, &[9; 32]), context.clone(), params)?;
    let parameter_path = std::env::var_os("NOCTIUM_SHIELDED_MINT_RECIPIENT_SRS")
        .expect("NOCTIUM_SHIELDED_MINT_RECIPIENT_SRS");
    let parameter_bytes = fs::read(parameter_path)?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, 14, OFFICIAL_K14_SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (proof, statement, activity) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &original.preimage))?;
    assert_eq!(activity, original.activity_schedule);
    verifier_key.verify(&verifier_parameters, &proof, statement.iter().copied())?;
    let (return_binding, _) = original.preimage.communications_commitment.unwrap();
    assert_eq!(statement.get(1), Some(&return_binding));
    let mut altered_statement = statement.clone();
    altered_statement[1] = return_binding + Fr::from(1u64);
    refused(
        verifier_key.verify(
            &verifier_parameters,
            &proof,
            altered_statement.iter().copied(),
        ),
        "Invalid outer proof",
    );

    let mut wrong_return = plan.clone();
    wrong_return.returns[1].expression = Expr::Reference {
        name: "recipient".into(),
    };
    let forged_return = prepare_with_context(
        &wrong_return,
        &inputs(5, true, &[9; 32]),
        context.clone(),
        params,
    )?;
    refused(
        forged_return.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    let changed_value =
        prepare_with_context(&plan, &inputs(6, true, &[9; 32]), context.clone(), params)?;
    let changed_arm = prepare_with_context(&plan, &inputs(5, false, &[9; 32]), context, params)?;
    let (other_prover_key, other_verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (wallet_proof, wallet_statement, wallet_activity) =
        block_on(circuit.prove(OsRng, &parameters, other_prover_key, &changed_arm.preimage))?;
    assert_eq!(wallet_activity, changed_arm.activity_schedule);
    other_verifier_key.verify(
        &verifier_parameters,
        &wallet_proof,
        wallet_statement.iter().copied(),
    )?;
    assert_ne!(statement, wallet_statement);
    refused(
        verifier_key.verify(
            &verifier_parameters,
            &proof,
            wallet_statement.iter().copied(),
        ),
        "Invalid outer proof",
    );
    for replacement in [changed_value, changed_arm] {
        let mut forged = original.preimage.clone();
        forged.public_transcript_inputs = replacement.preimage.public_transcript_inputs.clone();
        refused(
            forged.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh ShieldedMintRecipient artifacts and official K14 parameters"]
fn staged_output_commitments_have_distinct_proved_recipient_arms() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_SHIELDED_MINT_RECIPIENT_DIR")
            .expect("NOCTIUM_SHIELDED_MINT_RECIPIENT_DIR"),
    );
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("ShieldedMintRecipient.mint.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("ShieldedMintRecipient.mint.zkir"),
    )?)?;
    assert_eq!(circuit.k(), 14);
    let recipient_bytes: [u8; 32] =
        hex::decode("e9f0723125a26b093e3acf6349d60d1e4571eb42aab1d1dd47e2aabfe93435cc")?
            .try_into()
            .expect("32-byte recipient");
    let domain = HashOutput([3; 32]);
    let nonce = Nonce(HashOutput([2; 32]));
    let own = ContractAddress(HashOutput([9; 32]));
    let coin = Info {
        nonce,
        type_: own.custom_shielded_token_type(domain),
        value: 5,
    };
    let context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, own);
    let inputs = |value: u64, is_contract: bool| {
        BTreeMap::from([
            ("domain".into(), bytes(&domain.0)),
            ("nonce".into(), bytes(&nonce.0.0)),
            ("value".into(), json!(value.to_string())),
            ("isContract".into(), json!(is_contract)),
            ("recipient".into(), bytes(&recipient_bytes)),
        ])
    };
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let wallet = prepare_with_context(&plan, &inputs(5, false), context.clone(), params)?;
    let contract = prepare_with_context(&plan, &inputs(5, true), context.clone(), params)?;
    let recipient = ContractAddress(HashOutput(recipient_bytes));
    for (execution, commitment, expected) in [
        (
            &wallet,
            coin.commitment(&Recipient::User(PublicKey(HashOutput(recipient_bytes)))),
            "b9b64f29318245783de2a4540c1df9067a73d3b5d52cb5d88e4b2173ee4962f6",
        ),
        (
            &contract,
            coin.commitment(&Recipient::Contract(recipient)),
            "be2bc4a70598d04f83480f2935c8968344b46977f685ebb19b3b4aa391f26c15",
        ),
    ] {
        assert_eq!(hex::encode(commitment.0.0), expected);
        assert_eq!(check(execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.after.effects.claimed_shielded_spends.size(), 1);
        assert!(
            execution
                .after
                .effects
                .claimed_shielded_spends
                .member(&commitment)
        );
    }
    let parameter_bytes = fs::read(
        std::env::var_os("NOCTIUM_SHIELDED_MINT_RECIPIENT_SRS")
            .expect("NOCTIUM_SHIELDED_MINT_RECIPIENT_SRS"),
    )?;
    let parameters = TrustedParameters::from_bytes(&parameter_bytes, 14, OFFICIAL_K14_SRS_SHA256)?;
    let verifier_parameters = ParamsVerifier::read(parameter_bytes.as_slice())?;
    let (prover_key, verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (proof, wallet_statement, activity) =
        block_on(circuit.prove(OsRng, &parameters, prover_key, &wallet.preimage))?;
    assert_eq!(activity, wallet.activity_schedule);
    verifier_key.verify(
        &verifier_parameters,
        &proof,
        wallet_statement.iter().copied(),
    )?;
    let (contract_prover_key, contract_verifier_key) = block_on(circuit.keygen(&parameters))?;
    let (contract_proof, contract_statement, contract_activity) =
        block_on(circuit.prove(OsRng, &parameters, contract_prover_key, &contract.preimage))?;
    assert_eq!(contract_activity, contract.activity_schedule);
    contract_verifier_key.verify(
        &verifier_parameters,
        &contract_proof,
        contract_statement.iter().copied(),
    )?;
    assert_ne!(wallet_statement, contract_statement);
    refused(
        verifier_key.verify(
            &verifier_parameters,
            &proof,
            contract_statement.iter().copied(),
        ),
        "Invalid outer proof",
    );
    for replacement in [
        contract,
        prepare_with_context(&plan, &inputs(6, false), context, params)?,
    ] {
        let mut forged = wallet.preimage.clone();
        forged.public_transcript_inputs = replacement.preimage.public_transcript_inputs.clone();
        refused(
            forged.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );
    }
    Ok(())
}
