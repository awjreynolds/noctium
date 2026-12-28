#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde::Deserialize;
use serde_json::json;
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[derive(Deserialize)]
struct CompactOracle {
    compiler: String,
    runtime: String,
    accepted: Accepted,
}

#[derive(Deserialize)]
struct Accepted {
    first: Vec<u8>,
    longer: Vec<u8>,
}

#[test]
#[ignore = "requires fresh ComputedByteWindow artifacts and compact.json in NOCTIUM_COMPUTED_BYTE_WINDOW_DIR"]
fn computed_byte_windows_match_compact_and_bind_results() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_COMPUTED_BYTE_WINDOW_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    assert_eq!(oracle.accepted.first, [128, 255]);
    assert_eq!(oracle.accepted.longer, [12, 128, 255]);

    let payload = [0, 12, 128, 255, 4];
    for (entry, expected) in [
        ("first", oracle.accepted.first),
        ("longer", oracle.accepted.longer),
    ] {
        let stem = format!("ComputedByteWindow.{entry}");
        let plan: Plan =
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
        let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
        assert_eq!(plan.circuit.inputs.len(), 1);
        assert_eq!(plan.circuit.inputs[0].name, "payload");
        assert_eq!(plan.circuit.inputs[0].ty, "Bytes<5>");
        assert_eq!(plan.returns.len(), 1);
        assert_eq!(plan.returns[0].ty, format!("Bytes<{}>", expected.len()));

        let state = create_state(&plan, &BTreeMap::new())?;
        let inputs =
            BTreeMap::from([("payload".into(), json!({"kind":"bytes", "values":payload}))]);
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
            BTreeMap::from([("result".into(), json!({"kind":"bytes", "values":expected}))])
        );

        let mut changed = plan.clone();
        let mut altered = expected;
        altered[0] ^= 1;
        changed.returns[0].expression = Expr::BytesLiteral {
            length: altered.len(),
            values: altered,
        };
        refused(
            execute(&changed)?.preimage.check(relation.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}
