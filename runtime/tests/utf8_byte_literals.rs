#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value, json};
use std::{collections::BTreeMap, fs::File, path::PathBuf};

#[test]
#[ignore = "requires fresh Utf8ByteLiterals.inspect artifacts in NOCTIUM_UTF8_BYTE_LITERAL_DIR"]
fn utf8_literals_match_compact_and_bind_padded_byte() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_UTF8_BYTE_LITERAL_DIR").expect("NOCTIUM_UTF8_BYTE_LITERAL_DIR"),
    );
    let oracle: Value =
        serde_json::from_str(include_str!("../../tests/utf8-byte-literals-evidence.json"))?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["abi"], json!(["Bytes<2>", "Bytes<4>"]));
    assert_eq!(oracle["result"], json!([[0xc3, 0xa9], [0xc3, 0xa9, 0, 0]]));
    assert_eq!(oracle["rejected"]["outputDirectoriesAbsent"], true);

    let metadata: Value = serde_json::from_reader(File::open(directory.join("noctium.json"))?)?;
    let entry = &metadata["contracts"][0]["entrypoints"][0];
    assert_eq!(entry["name"], "inspect");
    assert_eq!(entry["returns"][0]["type"], "Bytes<2>");
    assert_eq!(entry["returns"][1]["type"], "Bytes<4>");
    let stem = "Utf8ByteLiterals.inspect";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert!(plan.circuit.inputs.is_empty());
    assert_eq!(plan.returns[0].ty, "Bytes<2>");
    assert_eq!(plan.returns[1].ty, "Bytes<4>");
    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |plan: &Plan| {
        prepare(
            plan,
            &BTreeMap::new(),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    let execution = execute(&plan)?;
    assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
    assert_eq!(execution.after.state, state);
    assert_eq!(
        execution.returns_json()["exactResult"],
        json!({"kind":"bytes","values":[0xc3,0xa9]})
    );
    assert_eq!(
        execution.returns_json()["paddedResult"],
        json!({"kind":"bytes","values":[0xc3,0xa9,0,0]})
    );

    let mut changed = plan.clone();
    changed.returns[1].expression = Expr::BytesLiteral {
        length: 4,
        values: vec![0xc3, 0xa9, 1, 0],
    };
    refused(
        execute(&changed)?.preimage.check(relation.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
