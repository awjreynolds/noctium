#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{TokenType, UnshieldedTokenType},
    contract::ContractAddress,
};
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare_with_context};
use onchain_runtime::context::QueryContext;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const QUERY_REFUSED: &str = "native state transcript rejected (spent nullifier or state mismatch)";

fn artifacts() -> PathBuf {
    env::var_os("NOCTIUM_COMPOSED_RECEIVE_DIR")
        .map(PathBuf::from)
        .expect("set fresh ComposedReceiveUnshielded outputs in NOCTIUM_COMPOSED_RECEIVE_DIR")
}

fn color(hex_color: &str) -> anyhow::Result<HashOutput> {
    let bytes: [u8; 32] = hex::decode(hex_color)?.try_into().expect("Bytes32 color");
    Ok(HashOutput(bytes))
}

fn inputs(row: &Json) -> anyhow::Result<BTreeMap<String, Json>> {
    Ok(BTreeMap::from([
        (
            "firstColor".into(),
            json!({"kind":"bytes","values":color(row["firstColor"].as_str().unwrap())?.0}),
        ),
        (
            "secondColor".into(),
            json!({"kind":"bytes","values":color(row["secondColor"].as_str().unwrap())?.0}),
        ),
        ("firstAmount".into(), row["firstAmount"].clone()),
        ("secondAmount".into(), row["secondAmount"].clone()),
        ("secondEnabled".into(), row["secondEnabled"].clone()),
    ]))
}

#[test]
#[ignore = "requires fresh ComposedReceiveUnshielded artifacts and pinned Compact oracle"]
fn two_receives_accumulate_by_color_and_bind_public_amounts() -> anyhow::Result<()> {
    let directory = artifacts();
    let oracle: Json = serde_json::from_reader(fs::File::open(std::env::var(
        "NOCTIUM_COMPOSED_RECEIVE_COMPACT",
    )?)?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let rows = oracle["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 3);

    let stem = "ComposedReceiveUnshielded.receive";
    let plan_json: Json =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let inputs_metadata = plan_json["circuit"]["inputs"].as_array().unwrap();
    assert_eq!(
        inputs_metadata
            .iter()
            .map(|input| input["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        [
            "firstColor",
            "secondColor",
            "firstAmount",
            "secondAmount",
            "secondEnabled"
        ]
    );
    assert_eq!(
        plan_json["operations"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|operation| operation["op"] == "incUnshieldedInputs"
                || operation["operation"]["op"] == "incUnshieldedInputs")
            .count(),
        2
    );
    let second = plan_json["operations"].as_array().unwrap().last().unwrap();
    assert_eq!(second["op"], "guarded");
    assert_eq!(second["guard"]["name"], "secondEnabled");
    assert_eq!(
        second["operation"]["amount"]["body"]["name"],
        "secondAmount"
    );
    let plan: Plan = serde_json::from_value(plan_json)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let params = &ledger::structure::INITIAL_PARAMETERS;

    for row in rows {
        let state = create_state(&plan, &BTreeMap::new())?;
        let context = QueryContext::new(state, ContractAddress::default());
        let mut execution = prepare_with_context(&plan, &inputs(row)?, context.clone(), params)?;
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
            effects.unshielded_inputs.iter().count(),
            row["inputEffects"].as_array().unwrap().len()
        );
        assert_eq!(effects.unshielded_outputs.iter().count(), 0);
        assert_eq!(effects.claimed_unshielded_spends.iter().count(), 0);
        for expected in row["inputEffects"].as_array().unwrap() {
            let token =
                TokenType::Unshielded(UnshieldedTokenType(color(expected[0].as_str().unwrap())?));
            let amount: u128 = expected[1].as_str().unwrap().parse()?;
            assert_eq!(
                effects.unshielded_inputs.get(&token).map(|value| *value),
                Some(amount)
            );
        }
        if row["name"] == "same color" {
            assert_eq!(effects.unshielded_inputs.iter().count(), 1);
            let amount_slot = execution
                .preimage
                .public_transcript_inputs
                .iter()
                .position(|field| *field == Fr::from(3u64))
                .expect("second amount public field");
            execution.preimage.public_transcript_inputs[amount_slot] = Fr::from(4u64);
            refused(
                execution.preimage.check(circuit.as_ir()),
                "Public transcript input mismatch",
            );
        }
    }

    let first = &rows[0];
    let mut noncanonical = inputs(first)?;
    noncanonical.insert(
        "firstAmount".into(),
        json!("340282366920938463463374607431768211456"),
    );
    let state = create_state(&plan, &BTreeMap::new())?;
    let context = QueryContext::new(state, ContractAddress::default());
    refused(
        prepare_with_context(&plan, &noncanonical, context, params),
        "invalid input 'firstAmount': unsigned value outside declared type",
    );

    let mut wide = inputs(first)?;
    wide.insert("firstAmount".into(), json!("18446744073709551616"));
    let state = create_state(&plan, &BTreeMap::new())?;
    let context = QueryContext::new(state, ContractAddress::default());
    let mut single = wide.clone();
    single.insert("secondEnabled".into(), json!(false));
    let execution = prepare_with_context(&plan, &single, context.clone(), params)?;
    assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
    let cost_model = &params.cost_model.runtime_cost_model;
    let received = context.query(&execution.program, None, cost_model)?;
    refused(
        received.context.query(&execution.program, None, cost_model),
        "failed to decode for built-in type u64",
    );
    refused(
        prepare_with_context(&plan, &wide, context, params),
        QUERY_REFUSED,
    );

    let wide_rows = oracle["wideRows"].as_array().unwrap();
    assert_eq!(wide_rows.len(), 2);
    let max = u128::MAX.to_string();
    let color_one = "01".repeat(32);
    let color_two = "02".repeat(32);
    assert_eq!(wide_rows[0]["name"], "full width with second disabled");
    assert_eq!(
        wide_rows[1]["name"],
        "full width with distinct second color"
    );
    for (index, row) in wide_rows.iter().enumerate() {
        assert_eq!(row["firstColor"], color_one);
        assert_eq!(row["firstAmount"], max);
        assert_eq!(
            row["secondColor"],
            if index == 0 {
                color_one.as_str()
            } else {
                color_two.as_str()
            }
        );
        assert_eq!(row["secondAmount"], if index == 0 { "0" } else { "1" });
        assert_eq!(row["secondEnabled"], index == 1);
        let state = create_state(&plan, &BTreeMap::new())?;
        let context = QueryContext::new(state, ContractAddress::default());
        let execution = prepare_with_context(&plan, &inputs(row)?, context.clone(), params)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let effects = context
            .query(
                &execution.program,
                None,
                &params.cost_model.runtime_cost_model,
            )?
            .context
            .effects;
        let expected = row["inputEffects"].as_array().unwrap();
        assert_eq!(effects.unshielded_inputs.iter().count(), expected.len());
        assert_eq!(effects.unshielded_outputs.iter().count(), 0);
        assert_eq!(effects.claimed_unshielded_spends.iter().count(), 0);
        for item in expected {
            assert_eq!(item[0], "unshielded");
            let token =
                TokenType::Unshielded(UnshieldedTokenType(color(item[1].as_str().unwrap())?));
            let amount: u128 = item[2].as_str().unwrap().parse()?;
            assert_eq!(
                effects.unshielded_inputs.get(&token).map(|value| *value),
                Some(amount)
            );
        }
    }

    let rejected = &oracle["rejectedSameColorZero"];
    assert_eq!(rejected["firstColor"], color_one);
    assert_eq!(rejected["secondColor"], color_one);
    assert_eq!(rejected["firstAmount"], max);
    assert_eq!(rejected["secondAmount"], "0");
    assert_eq!(rejected["secondEnabled"], true);
    assert_eq!(
        rejected["error"],
        "failed to decode for built-in type u64 after successful typecheck"
    );
    assert_eq!(rejected["inputEffectsAfterRejection"], json!([]));
    assert_eq!(
        rejected["recoveredInputEffects"],
        wide_rows[1]["inputEffects"]
    );
    let state = create_state(&plan, &BTreeMap::new())?;
    let context = QueryContext::new(state, ContractAddress::default());
    refused(
        prepare_with_context(&plan, &inputs(rejected)?, context.clone(), params),
        QUERY_REFUSED,
    );
    assert_eq!(context.effects.unshielded_inputs.iter().count(), 0);
    assert_eq!(context.effects.unshielded_outputs.iter().count(), 0);
    assert_eq!(context.effects.claimed_unshielded_spends.iter().count(), 0);
    let recovered = prepare_with_context(&plan, &inputs(&wide_rows[1])?, context.clone(), params)?;
    assert_eq!(check(&recovered, &circuit)?, recovered.activity_schedule);
    let recovered_effects = context
        .query(
            &recovered.program,
            None,
            &params.cost_model.runtime_cost_model,
        )?
        .context
        .effects;
    assert_eq!(recovered_effects.unshielded_inputs.iter().count(), 2);
    assert_eq!(recovered_effects.unshielded_outputs.iter().count(), 0);
    assert_eq!(
        recovered_effects.claimed_unshielded_spends.iter().count(),
        0
    );
    for item in rejected["recoveredInputEffects"].as_array().unwrap() {
        assert_eq!(item[0], "unshielded");
        let token = TokenType::Unshielded(UnshieldedTokenType(color(item[1].as_str().unwrap())?));
        let amount: u128 = item[2].as_str().unwrap().parse()?;
        assert_eq!(
            recovered_effects
                .unshielded_inputs
                .get(&token)
                .map(|value| *value),
            Some(amount)
        );
    }
    Ok(())
}
