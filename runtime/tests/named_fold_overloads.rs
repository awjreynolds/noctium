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
    cases: Vec<CompactCase>,
}

#[derive(Deserialize)]
struct CompactCase {
    input: [bool; 2],
    result: (bool, String),
}

#[test]
#[ignore = "requires fresh NamedFoldOverloads artifacts and compact.json in NOCTIUM_NAMED_FOLD_OVERLOADS_DIR"]
fn accumulator_types_select_named_fold_overloads() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_NAMED_FOLD_OVERLOADS_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    assert_eq!(oracle.cases.len(), 3);
    assert_eq!(oracle.cases[0].result, (false, "312".into()));
    assert_eq!(oracle.cases[1].result, (false, "321".into()));
    assert_eq!(oracle.cases[2].result, (true, "311".into()));

    let stem = "NamedFoldOverloads.compare";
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
        ["firstFlag", "secondFlag"]
    );
    assert!(plan.circuit.inputs.iter().all(|input| input.ty == "Bool"));
    assert_eq!(
        binding["circuitOutputs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|output| output["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["result.foldedBool", "result.foldedField"]
    );

    let state = create_state(&plan, &BTreeMap::new())?;
    for test_case in &oracle.cases {
        let inputs = BTreeMap::from([
            ("firstFlag".into(), json!(test_case.input[0])),
            ("secondFlag".into(), json!(test_case.input[1])),
        ]);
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
                ("boolResult".into(), json!(test_case.result.0)),
                ("fieldResult".into(), json!(test_case.result.1)),
            ])
        );

        let mut changed = plan.clone();
        changed.returns[1].expression = Expr::Constant {
            value: "999".into(),
        };
        refused(
            execute(&changed)?.preimage.check(&relation),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}
