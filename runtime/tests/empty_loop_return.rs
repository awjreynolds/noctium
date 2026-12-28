#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value, json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh EmptyLoopReturn selected-profile artifacts and Compact oracle"]
fn empty_loop_returns_seven_and_rejects_altered_bound_output() -> Result<()> {
    let root = PathBuf::from(env::var("NOCTIUM_EMPTY_LOOP_RETURN_DIR")?);
    let oracle: Value = serde_json::from_reader(File::open(root.join("compact.json"))?)?;
    assert_eq!(oracle["fixture"], "EmptyLoopReturn");
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["input"], "7");
    assert_eq!(oracle["result"], "7");
    assert_eq!(
        oracle["invalidDiagnostic"],
        "return is not supported within for loops"
    );

    let stem = "EmptyLoopReturn.emptyLoopReturn";
    let plan: Plan =
        serde_json::from_reader(File::open(root.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(File::open(root.join(format!("{stem}.zkir")))?)?;
    let state = create_state(&plan, &BTreeMap::new())?;
    let inputs = BTreeMap::from([("value".into(), json!("7"))]);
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
        BTreeMap::from([("result".into(), json!("7"))])
    );

    let mut altered = plan.clone();
    assert_eq!(altered.returns.len(), 1);
    altered.returns[0].expression = Expr::Constant { value: "8".into() };
    refused(
        execute(&altered)?.preimage.check(relation.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
