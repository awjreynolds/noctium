#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{Info, Nonce, PublicKey},
    contract::ContractAddress,
    transfer::Recipient,
};
use noctium_runtime::{
    Expr, Instruction, Plan, check, create_state, load_circuit, prepare_with_context,
};
use onchain_runtime::context::QueryContext;
use refusal::refused_in;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::proofs::Zkir;

const COIN_ID: &str = "Noctium.Midnight.ShieldedCoinInfo";
const UINT128_MAX: &str = "340282366920938463463374607431768211455";

fn bytes(value: &[u8]) -> Json {
    json!({"kind":"bytes", "values":value})
}

fn grouped_coin(nonce: &[u8], color: &[u8], value: u64) -> Json {
    json!({"kind":"struct", "id":COIN_ID, "fields":[
        {"name":"nonce", "value":bytes(nonce)},
        {"name":"color", "value":bytes(color)},
        {"name":"value", "value":{"kind":"uint", "maximum":UINT128_MAX, "value":value.to_string()}},
    ]})
}

#[test]
#[ignore = "requires fresh ShieldedMintStructuredReturn artifacts and pinned Compact output"]
fn mint_grouped_coin_binds_executing_address() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_SHIELDED_MINT_STRUCTURED_DIR")?);
    let compact: Json = serde_json::from_reader(fs::File::open(std::env::var(
        "NOCTIUM_SHIELDED_MINT_STRUCTURED_COMPACT",
    )?)?)?;
    assert_eq!(compact["fixture"], "shielded-mint-recipient");
    assert_eq!(compact["amounts"], json!(["0", "5", u64::MAX.to_string()]));
    assert_eq!(
        compact["routes"],
        json!(["self", "other-contract", "wallet"])
    );
    assert_eq!(compact["exactSpendAndSelfReceive"], true);
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("ShieldedMintStructuredReturn.mint.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("ShieldedMintStructuredReturn.mint.zkir"),
    )?)?;
    assert_eq!(circuit.k(), 14);
    assert_eq!(plan.return_views.len(), 1);
    let view = &plan.return_views[0];
    assert_eq!(view.name, "coin");
    assert_eq!(view.schema["layout"]["id"], COIN_ID);
    assert_eq!(view.fields.len(), 65);
    assert_eq!(plan.returns.len(), 65);
    assert_eq!(
        view.schema["layout"]["fields"]
            .as_array()
            .unwrap()
            .iter()
            .map(|field| field["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["nonce", "color", "value"]
    );
    assert_eq!(
        view.schema["layout"]["fields"][0]["layout"],
        json!({"kind":"bytes","length":32})
    );
    assert_eq!(
        view.schema["layout"]["fields"][1]["layout"],
        json!({"kind":"bytes","length":32})
    );
    assert_eq!(
        view.schema["layout"]["fields"][2]["layout"],
        json!({"kind":"scalar","leaf":{"kind":"uint","maximum":UINT128_MAX}})
    );
    assert_eq!(
        plan.reads.iter().filter(|read| read.name == "own").count(),
        1
    );
    let self_read = plan
        .operations
        .iter()
        .position(|operation| matches!(operation, Instruction::ReadContractAddress { .. }))
        .expect("native readSelf operation");
    let mint = plan
        .operations
        .iter()
        .position(|operation| matches!(operation, Instruction::MintShielded { .. }))
        .expect("native shielded mint operation");
    assert!(self_read < mint, "readSelf must precede mint");

    let domain = HashOutput([3; 32]);
    let nonce = Nonce(HashOutput([2; 32]));
    let own = ContractAddress(HashOutput([9; 32]));
    let state = create_state(&plan, &BTreeMap::new())?;
    let context = QueryContext::new(state, own);
    let color = own.custom_shielded_token_type(domain);
    assert_eq!(hex::encode(color.0.0), compact["derivedColor"]);
    let inputs = |value: u64, is_contract: bool, recipient: &[u8; 32]| {
        BTreeMap::from([
            ("domain".into(), bytes(&domain.0)),
            ("nonce".into(), bytes(&nonce.0.0)),
            ("value".into(), json!(value.to_string())),
            ("isContract".into(), json!(is_contract)),
            ("recipient".into(), bytes(recipient)),
            ("executing".into(), bytes(&own.0.0)),
        ])
    };
    let params = &ledger::structure::INITIAL_PARAMETERS;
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
            assert_eq!(execution.after.address, own, "native readSelf address");
            assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
            assert_eq!(
                execution.returns_json(),
                BTreeMap::from([("coin".into(), grouped_coin(&nonce.0.0, &color.0.0, value))])
            );
            let effects = &execution.after.effects;
            assert_eq!(effects.shielded_mints.size(), 1);
            assert_eq!(
                effects.shielded_mints.get(&domain).map(|amount| *amount),
                Some(value)
            );
            assert_eq!(effects.claimed_nullifiers.size(), 0);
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
    let mut wrong_return = plan.clone();
    wrong_return.returns[0].expression = Expr::Reference {
        name: "result.color.0".into(),
    };
    let forged = prepare_with_context(
        &wrong_return,
        &inputs(5, true, &[9; 32]),
        context.clone(),
        params,
    )?;
    assert_ne!(forged.returns_json(), original.returns_json());
    assert_eq!(
        forged.returns_json()["coin"]["fields"][0]["value"]["values"][0],
        json!(color.0.0[0])
    );
    refused_in(
        "substituted grouped nonce byte accepted",
        forged.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );

    let other = ContractAddress(HashOutput([5; 32]));
    let wrong_context = QueryContext::new(context.state.clone(), other);
    let wrong_address =
        prepare_with_context(&plan, &inputs(5, true, &[9; 32]), wrong_context, params)?;
    assert_ne!(wrong_address.after.address, own);
    refused_in(
        "wrong executing address accepted",
        wrong_address.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    assert_eq!(original.after.address, own);
    Ok(())
}
