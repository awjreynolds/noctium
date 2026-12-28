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
    cases: [CompactCase; 2],
}

#[derive(Deserialize)]
struct CompactCase {
    flag: bool,
    count: u8,
    result: [String; 2],
}

#[test]
#[ignore = "requires fresh TypedHelperOverloads artifacts and compact.json in NOCTIUM_TYPED_HELPER_OVERLOADS_DIR"]
fn selected_boolean_and_uint8_helpers_bind_native_results() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_TYPED_HELPER_OVERLOADS_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    assert_eq!(oracle.cases[0].result, ["41", "87"]);
    assert_eq!(oracle.cases[1].result, ["42", "87"]);

    let stem = "TypedHelperOverloads.compare";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    let control: Json = serde_json::from_reader(File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(plan.circuit.inputs[0].name, "flag");
    assert_eq!(plan.circuit.inputs[0].ty, "Bool");
    assert_eq!(plan.circuit.inputs[1].name, "count");
    assert_eq!(plan.circuit.inputs[1].ty, "UIntRange<256>");
    assert_eq!(binding["circuitOutputs"].as_array().unwrap().len(), 2);
    assert_eq!(binding["circuitOutputs"][0]["name"], "selectedBool");
    assert_eq!(binding["circuitOutputs"][1]["name"], "selectedUint");
    assert_eq!(plan.returns[0].name, "first");
    assert_eq!(plan.returns[1].name, "second");

    let state = create_state(&plan, &BTreeMap::new())?;
    for case in oracle.cases {
        let inputs = BTreeMap::from([
            ("flag".into(), json!(case.flag)),
            ("count".into(), json!(case.count.to_string())),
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
                ("first".into(), json!(case.result[0])),
                ("second".into(), json!(case.result[1])),
            ])
        );

        let mut changed = plan.clone();
        changed.returns[0].expression = Expr::Constant {
            value: if case.flag { "40" } else { "41" }.into(),
        };
        refused(
            execute(&changed)?.preimage.check(relation.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}
