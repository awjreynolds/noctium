use anyhow::{Context, Result, ensure};
use noctium_runtime::{Plan, construct_state, replay_state};
use serde_json::Value;
use std::process::Command;

#[test]
#[ignore = "requires the Lean compiler build"]
fn constructor_states_match_lean() -> Result<()> {
    let output = Command::new("lake")
        .args(["env", "lean", "--run", "tests/ConstructorState.lean"])
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/.."))
        .output()?;
    ensure!(
        output.status.success(),
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    let mut failures = Vec::new();
    let mut count = 0;
    for line in std::str::from_utf8(&output.stdout)?.lines() {
        let row: Value = serde_json::from_str(line).context("Lean deployment")?;
        let plan: Plan = serde_json::from_value(row["plan"].clone())?;
        let args = serde_json::from_value(row["call"]["constructor"].clone())?;
        let fields = serde_json::from_value(row["call"]["before"].clone())?;
        let expected = replay_state(&plan, &fields)?;
        let result = construct_state(&plan, &args);
        println!("{args:?} => {fields:?}");
        match result {
            Ok(state) if state.get_ref() == expected.get_ref() => (),
            Ok(_) => failures.push(format!("{args:?}: state mismatch")),
            Err(error) => failures.push(format!("{args:?}: {error:#}")),
        }
        count += 1;
    }
    ensure!(failures.is_empty(), "{}", failures.join("\n"));
    ensure!(count == 8, "expected eight constructor states");
    Ok(())
}
