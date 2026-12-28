#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[test]
#[ignore = "requires freshly emitted NominalAggregateAlias ledger and specialization artifacts"]
fn nominal_vector_cast_preserves_uint16_order_and_checks_index() -> Result<()> {
    let dir = PathBuf::from(env::var("NOCTIUM_NOMINAL_AGGREGATE_DIR")?);
    let plan: Plan = serde_json::from_reader(File::open(
        dir.join("NominalAggregateAlias.forward.impact.json"),
    )?)?;
    let relation = load_circuit(File::open(dir.join("NominalAggregateAlias.forward.zkir"))?)?;
    let signatures: Json = serde_json::from_reader(File::open(
        dir.join("nominalRoundTrip.specialization.json"),
    )?)?;
    let helper = signatures["declarations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|d| d["sourceOrdinal"] == "1")
        .unwrap();
    assert!(helper["result"]["structure"]["id"].is_string());
    assert_eq!(helper["parameters"][0]["type"], helper["result"]);
    assert_eq!(helper["arguments"][0]["type"]["value"], helper["result"]);
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|i| i.name.as_str())
            .collect::<Vec<_>>(),
        ["position", "items.0", "items.1", "items.2"]
    );

    let state = create_state(&plan, &BTreeMap::new())?;
    let run = |plan: &Plan, position: u32, last: u32| {
        prepare(
            plan,
            &BTreeMap::from([
                ("position".into(), json!(position.to_string())),
                ("items.0".into(), json!("9")),
                ("items.1".into(), json!("257")),
                ("items.2".into(), json!(last.to_string())),
            ]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let execution = run(&plan, 1, 65535)?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    let expected =
        ["9", "257", "65535"].map(|value| json!({"kind":"uint", "maximum":"65535", "value":value}));
    assert_eq!(
        execution.returns_json()["result"],
        json!({"kind":"vector", "items":expected})
    );
    refused(
        run(&plan, 0, 65535)?.preimage.check(relation.as_ir()),
        "Failed direct assertion",
    );
    // The fallback element equals the selected one, isolating the index bound.
    refused(
        run(&plan, 3, 257)?.preimage.check(relation.as_ir()),
        "Failed direct assertion",
    );
    exact::refused(run(&plan, 1, 65536), "unsigned value outside declared type");

    let mut reordered = plan.clone();
    let (first, rest) = reordered.returns.split_first_mut().unwrap();
    std::mem::swap(&mut first.expression, &mut rest[1].expression);
    refused(
        run(&reordered, 1, 65535)?.preimage.check(relation.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
