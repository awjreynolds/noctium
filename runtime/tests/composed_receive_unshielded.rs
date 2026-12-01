#![cfg(feature = "zkir-321")]

use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{TokenType, UnshieldedTokenType},
    contract::ContractAddress,
};
use noctium_runtime::{Plan, check, create_state, prepare_with_context, zkir::IrSource};
use onchain_runtime::context::QueryContext;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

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
            .starts_with("0.36.1 (7fa3a117c")
    );
    assert_eq!(oracle["runtime"], "0.21.0");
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
    assert_eq!(second["operation"]["amount"]["body"]["name"], "secondAmount");
    let plan: Plan = serde_json::from_value(plan_json)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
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
            assert!(check(&execution, &circuit).is_err());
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
    assert!(prepare_with_context(&plan, &noncanonical, context, params).is_err());

    let mut wide = inputs(first)?;
    wide.insert("firstAmount".into(), json!("18446744073709551616"));
    let state = create_state(&plan, &BTreeMap::new())?;
    let context = QueryContext::new(state, ContractAddress::default());
    let wide_result = prepare_with_context(&plan, &wide, context.clone(), params);
    match wide_result {
        Ok(execution) => {
            assert!(
                context
                    .query(
                        &execution.program,
                        None,
                        &params.cost_model.runtime_cost_model
                    )
                    .is_err()
            );
        }
        Err(_) => {}
    }
    Ok(())
}
