#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{PublicAddress, TokenType},
    contract::ContractAddress,
};
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare_with_context};
use onchain_runtime::context::{ClaimedUnshieldedSpendsKey, QueryContext};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

const COMPACT_REFERENCE: &str =
    include_str!("../../tests/compact/unshielded-mint-amounts.expected.json");

fn bytes(value: &[u8]) -> Json {
    json!({"kind": "bytes", "values": value})
}

fn hash(value: &Json) -> anyhow::Result<HashOutput> {
    let raw = hex::decode(
        value
            .as_str()
            .ok_or_else(|| anyhow::anyhow!("expected a hexadecimal Bytes32 fixture value"))?,
    )?;
    let raw = raw
        .try_into()
        .map_err(|_| anyhow::anyhow!("expected a 32-byte fixture value"))?;
    Ok(HashOutput(raw))
}

fn unshielded_token(token: TokenType) -> Json {
    let TokenType::Unshielded(color) = token else {
        panic!("expected an unshielded token, got {token:?}");
    };
    json!({"tag": "unshielded", "raw": hex::encode(color.0.0)})
}

#[test]
#[ignore = "requires fresh Lean output in NOCTIUM_UNSHIELDED_MINT_AMOUNTS_DIR"]
fn issuer_self_mint_amounts_match_compact_and_bind_the_return() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_UNSHIELDED_MINT_AMOUNTS_DIR")?);
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join("NativeUnshieldedMintAmounts.mint.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("NativeUnshieldedMintAmounts.mint.zkir"),
    )?)?;

    let reference: Json = serde_json::from_str(COMPACT_REFERENCE)?;
    let fixture_context = &reference["context"];
    let own = ContractAddress(hash(&fixture_context["ownContractAddress"])?);
    let domain = hash(&fixture_context["domain"])?;
    let recipient = hash(&fixture_context["recipient"])?;
    let is_contract = &fixture_context["isContract"];
    assert_eq!((recipient, is_contract), (own.0, &json!(true)));
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let context = QueryContext::new(create_state(&plan, &BTreeMap::new())?, own);
    let inputs = |case_inputs: &Json| {
        BTreeMap::from([
            ("domain".into(), bytes(&domain.0)),
            ("amount".into(), case_inputs["amount"].clone()),
            ("isContract".into(), is_contract.clone()),
            ("recipient".into(), bytes(&recipient.0)),
            ("enabled".into(), case_inputs["enabled"].clone()),
        ])
    };

    let cases = reference["cases"].as_array().expect("Compact cases");
    assert_eq!(cases.len(), 4);
    for (case, (label, amount, enabled)) in cases.iter().zip([
        ("active-seven", 7, true),
        ("active-zero", 0, true),
        ("active-max", u64::MAX, true),
        ("inactive-max", u64::MAX, false),
    ]) {
        assert_eq!(case["label"], json!(label));
        assert_eq!(
            case["inputs"],
            json!({"amount": amount.to_string(), "enabled": enabled})
        );
        let inputs = inputs(&case["inputs"]);
        let execution = prepare_with_context(&plan, &inputs, context.clone(), params)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);

        let color = hash(&case["color"])?;
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("color".into(), bytes(&color.0))]),
            "{label}"
        );
        let effects = &execution.after.effects;
        let mints: Vec<_> = effects
            .unshielded_mints
            .iter()
            .map(|entry| json!([hex::encode(entry.0.0), entry.1.to_string()]))
            .collect();
        let balances =
            |entry: (TokenType, u128)| json!([unshielded_token(entry.0), entry.1.to_string()]);
        let credits: Vec<_> = effects
            .unshielded_inputs
            .iter()
            .map(|entry| balances((*entry.0, *entry.1)))
            .collect();
        let outputs: Vec<_> = effects
            .unshielded_outputs
            .iter()
            .map(|entry| balances((*entry.0, *entry.1)))
            .collect();
        let spends: Vec<_> = effects
            .claimed_unshielded_spends
            .iter()
            .map(|entry| {
                let ClaimedUnshieldedSpendsKey(token, target) = &*entry.0;
                let (tag, address) = match target {
                    PublicAddress::Contract(contract) => ("contract", contract.0),
                    PublicAddress::User(user) => ("user", user.0),
                };
                json!([
                    [unshielded_token(*token), {"tag": tag, "address": hex::encode(address.0)}],
                    entry.1.to_string(),
                ])
            })
            .collect();

        assert_eq!(
            json!({
                "unshieldedMints": mints,
                "unshieldedInputs": credits,
                "unshieldedOutputs": outputs,
                "claimedUnshieldedSpends": spends,
            }),
            case["effects"],
            "{label}"
        );

        if amount == u64::MAX && enabled {
            let mut changed_color = color.0;
            changed_color[31] ^= 1;
            let mut changed_plan = plan.clone();
            changed_plan.returns[0].expression = Expr::Bytes32Literal {
                values: changed_color.to_vec(),
            };
            let forged = prepare_with_context(&changed_plan, &inputs, context.clone(), params)?;
            assert_eq!(forged.returns_json()["color"], bytes(&changed_color));
            refused(
                forged.preimage.check(circuit.as_ir()),
                "Communications commitment mismatch",
            );
        }
    }

    let rejections = reference["admissionRejections"]
        .as_array()
        .expect("Compact admission rejections");
    assert_eq!(rejections.len(), 2);
    for (case, enabled) in rejections.iter().zip([true, false]) {
        assert_eq!(
            *case,
            json!({"amount": (u128::from(u64::MAX) + 1).to_string(), "enabled": enabled})
        );
        let Err(error) = prepare_with_context(&plan, &inputs(case), context.clone(), params) else {
            panic!("native Uint64 mint accepted 2^64 (enabled={enabled})");
        };
        assert_eq!(
            format!("{error:#}"),
            "invalid input 'amount': unsigned value outside declared type"
        );
    }
    Ok(())
}
