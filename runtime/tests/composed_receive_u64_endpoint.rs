#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::hash::HashOutput;
use coin_structure::{
    coin::{TokenType, UnshieldedTokenType},
    contract::ContractAddress,
};
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare_with_context};
use onchain_runtime::context::QueryContext;
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const MAX: &str = "18446744073709551615";
const MAX_MINUS_ONE: &str = "18446744073709551614";

fn inputs(first: &str, second: &str) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "firstColor".into(),
            json!({"kind":"bytes","values":vec![1u8; 32]}),
        ),
        (
            "secondColor".into(),
            json!({"kind":"bytes","values":vec![1u8; 32]}),
        ),
        ("firstAmount".into(), json!(first)),
        ("secondAmount".into(), json!(second)),
        ("secondEnabled".into(), json!(true)),
    ])
}

#[test]
#[ignore = "requires selected ComposedReceiveUnshielded artifacts and pinned Compact endpoint oracle"]
fn same_color_receives_preserve_u64_endpoint_and_retry_after_overflow() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_COMPOSED_RECEIVE_U64_ENDPOINT_DIR")
            .expect("set fresh selected Lean outputs"),
    );
    let oracle: Json = serde_json::from_slice(&fs::read(
        env::var_os("NOCTIUM_COMPOSED_RECEIVE_U64_ENDPOINT_COMPACT")
            .expect("set fresh pinned Compact endpoint output"),
    )?)?;
    assert_eq!(oracle["compiler"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    let color = "01".repeat(32);
    assert_eq!(oracle["color"], color);
    let token = TokenType::Unshielded(UnshieldedTokenType(HashOutput([1; 32])));
    let expected_effects = json!([["unshielded", color, MAX]]);

    let stem = "ComposedReceiveUnshielded.receive";
    let plan_json: Json =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    assert_eq!(
        plan_json["circuit"]["inputs"]
            .as_array()
            .unwrap()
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
    let operations = plan_json["operations"].as_array().unwrap();
    assert_eq!(
        operations
            .iter()
            .filter(|operation| operation["op"] == "incUnshieldedInputs"
                || operation["operation"]["op"] == "incUnshieldedInputs")
            .count(),
        2
    );
    let second = operations.last().unwrap();
    assert_eq!(second["op"], "guarded");
    assert_eq!(second["guard"]["name"], "secondEnabled");
    assert_eq!(second["operation"]["op"], "incUnshieldedInputs");
    let plan: Plan = serde_json::from_value(plan_json)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let state = create_state(&plan, &BTreeMap::new())?;

    let rows = oracle["accepted"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    let cases = [
        ("max-minus-one-plus-one", MAX_MINUS_ONE, "1"),
        ("max-plus-zero", MAX, "0"),
    ];
    let mut accepted_tagged_effects = None;
    for (row, (name, first, second)) in rows.iter().zip(cases) {
        assert_eq!(row["name"], name);
        assert_eq!(row["firstAmount"], first);
        assert_eq!(row["secondAmount"], second);
        assert_eq!(row["inputEffects"], expected_effects);
        assert_eq!(row["outputEffects"], json!([]));
        assert_eq!(row["spendEffects"], json!([]));
        let source = QueryContext::new(state.clone(), ContractAddress::default());
        let mut execution =
            prepare_with_context(&plan, &inputs(first, second), source.clone(), params)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        if name == "max-plus-zero" {
            let first_field = Fr::from(u64::MAX);
            let slot = execution
                .preimage
                .public_transcript_inputs
                .iter()
                .position(|value| *value == first_field)
                .expect("first amount transcript slot");
            execution.preimage.public_transcript_inputs[slot] = Fr::from(u64::MAX - 1);
            refused_in(
                "changed first bound amount",
                execution.preimage.check(circuit.as_ir()),
                "Public transcript input mismatch",
            );
        }
        let effects = source
            .query(
                &execution.program,
                None,
                &params.cost_model.runtime_cost_model,
            )?
            .context
            .effects;
        assert_eq!(effects.unshielded_inputs.iter().count(), 1);
        assert_eq!(
            effects.unshielded_inputs.get(&token).map(|amount| *amount),
            Some(u64::MAX as u128)
        );
        assert_eq!(effects.unshielded_outputs.iter().count(), 0);
        assert_eq!(effects.claimed_unshielded_spends.iter().count(), 0);
        let mut tagged = Vec::new();
        tagged_serialize(&effects, &mut tagged)?;
        if let Some(expected) = &accepted_tagged_effects {
            assert_eq!(&tagged, expected, "same-color endpoint tagged effects");
        } else {
            accepted_tagged_effects = Some(tagged);
        }
    }

    let rejected = &oracle["rejected"];
    assert_eq!(rejected["firstAmount"], MAX);
    assert_eq!(rejected["secondAmount"], "1");
    assert_eq!(rejected["error"], "Error: arithmetic overflow");
    assert_eq!(rejected["inputEffectsAfterRejection"], json!([]));
    assert_eq!(rejected["outputEffectsAfterRejection"], json!([]));
    assert_eq!(rejected["spendEffectsAfterRejection"], json!([]));
    assert_eq!(rejected["recoveredInputEffects"], expected_effects);
    let source = QueryContext::new(state, ContractAddress::default());
    let mut before = Vec::new();
    tagged_serialize(&source.effects, &mut before)?;
    refused(
        prepare_with_context(&plan, &inputs(MAX, "1"), source.clone(), params),
        "native state transcript rejected (spent nullifier or state mismatch)",
    );
    let mut after = Vec::new();
    tagged_serialize(&source.effects, &mut after)?;
    assert_eq!(after, before, "rejected caller tagged effects");
    assert_eq!(source.effects.unshielded_inputs.iter().count(), 0);
    assert_eq!(source.effects.unshielded_outputs.iter().count(), 0);
    assert_eq!(source.effects.claimed_unshielded_spends.iter().count(), 0);

    let retry = prepare_with_context(&plan, &inputs(MAX, "0"), source.clone(), params)?;
    assert_eq!(check(&retry, &circuit)?, retry.activity_schedule);
    let effects = source
        .query(&retry.program, None, &params.cost_model.runtime_cost_model)?
        .context
        .effects;
    let mut retry_tagged = Vec::new();
    tagged_serialize(&effects, &mut retry_tagged)?;
    assert_eq!(Some(retry_tagged), accepted_tagged_effects);
    Ok(())
}
