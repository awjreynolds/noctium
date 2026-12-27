#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, prepare, zkir::IrSource};
use refusal::refused;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[derive(Deserialize)]
struct CompactOracle {
    compiler: String,
    runtime: String,
    result: [String; 4],
}

#[test]
#[ignore = "requires fresh NamedMapOverloads artifacts and compact.json in NOCTIUM_NAMED_MAP_OVERLOADS_DIR"]
fn selected_map_elements_bind_ordered_native_results() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_NAMED_MAP_OVERLOADS_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    assert_eq!(oracle.result, ["41", "42", "87", "335"]);

    let stem = "NamedMapOverloads.compare";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
    let control: Json = serde_json::from_reader(File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| input.name.as_str())
            .collect::<Vec<_>>(),
        ["firstFlag", "secondFlag", "firstCount", "secondCount"]
    );
    assert_eq!(plan.circuit.inputs[0].ty, "Bool");
    assert_eq!(plan.circuit.inputs[1].ty, "Bool");
    assert_eq!(plan.circuit.inputs[2].ty, "UIntRange<256>");
    assert_eq!(plan.circuit.inputs[3].ty, "UIntRange<256>");
    assert_eq!(
        binding["circuitOutputs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|output| output["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        [
            "result.firstFlagResult",
            "result.secondFlagResult",
            "result.firstCountResult",
            "result.secondCountResult"
        ]
    );

    let inputs = BTreeMap::from([
        ("firstFlag".into(), json!(true)),
        ("secondFlag".into(), json!(false)),
        ("firstCount".into(), json!("7")),
        ("secondCount".into(), json!("255")),
    ]);
    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |plan: &Plan| {
        prepare(
            plan,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let execution = execute(&plan)?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("first".into(), json!(oracle.result[0])),
            ("second".into(), json!(oracle.result[1])),
            ("third".into(), json!(oracle.result[2])),
            ("fourth".into(), json!(oracle.result[3])),
        ])
    );

    let mut changed = plan.clone();
    changed.returns[3].expression = Expr::Constant {
        value: "334".into(),
    };
    refused(
        execute(&changed)?.preimage.check(&relation),
        "Communications commitment mismatch",
    );
    Ok(())
}
