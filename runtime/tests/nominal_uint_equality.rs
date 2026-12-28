#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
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
    input: [String; 2],
    result: bool,
}

#[test]
#[ignore = "requires fresh NominalUIntEquality artifacts and compact.json in NOCTIUM_NOMINAL_UINT_EQUALITY_DIR"]
fn same_nominal_uint_values_bind_native_boolean_equality() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_NOMINAL_UINT_EQUALITY_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    assert_eq!(oracle.cases.len(), 3);
    assert_eq!(oracle.cases[0].input, ["0", "0"]);
    assert!(oracle.cases[0].result);
    assert_eq!(oracle.cases[1].input, ["0", "255"]);
    assert!(!oracle.cases[1].result);
    assert_eq!(oracle.cases[2].input, ["255", "255"]);
    assert!(oracle.cases[2].result);

    let stem = "NominalUIntEquality.compare";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    let control: Json = serde_json::from_reader(File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| (input.name.as_str(), input.ty.as_str()))
            .collect::<Vec<_>>(),
        [("left", "UIntRange<256>"), ("right", "UIntRange<256>")]
    );
    assert_eq!(binding["circuitOutputs"][0]["name"], "equal");

    let state = create_state(&plan, &BTreeMap::new())?;
    for test_case in &oracle.cases {
        let inputs = BTreeMap::from([
            ("left".into(), json!(test_case.input[0])),
            ("right".into(), json!(test_case.input[1])),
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
        assert_eq!(execution.returns_json()["result"], json!(test_case.result));

        let mut changed = plan.clone();
        changed.returns[0].expression = Expr::Bool {
            value: !test_case.result,
        };
        refused(
            execute(&changed)?.preimage.check(relation.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}
