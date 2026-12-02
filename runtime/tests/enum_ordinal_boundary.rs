#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{check, create_state, prepare, zkir::IrSource, Expr, Plan};
use serde::Deserialize;
use serde_json::{json, Value as Json};
use std::{collections::BTreeMap, env, fs::File, path::PathBuf};

#[derive(Deserialize)]
struct CompactOracle {
    compiler: String,
    runtime: String,
    ordinal255: Vec<u8>,
    ordinal256: Vec<u8>,
    cases: Vec<CompactCase>,
    #[serde(rename = "invalidInputs")]
    invalid_inputs: Vec<Vec<u8>>,
}

#[derive(Deserialize)]
struct CompactCase {
    input: Vec<u8>,
    decoded: u64,
}

#[test]
#[ignore = "requires fresh enum boundary artifacts and compact.json in NOCTIUM_ENUM_ORDINAL_BOUNDARY_DIR"]
fn selected_enum_boundary_matches_compact_and_rejects_bad_ordinals() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_ENUM_ORDINAL_BOUNDARY_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compiler.starts_with("0.36.1 (7fa3a117c"));
    assert_eq!(oracle.runtime, "0.21.0");
    assert_eq!(oracle.ordinal255, [255]);
    assert_eq!(oracle.ordinal256, [0, 1]);
    assert_eq!(oracle.cases.len(), 2);
    assert_eq!(oracle.invalid_inputs, [[255, 255], [1, 1]]);

    let stem = "EnumOrdinalBoundary.EnumOrdinalBoundary.transcode";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
    let control: Json = serde_json::from_reader(File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    assert_eq!(plan.circuit.inputs.len(), 1);
    assert_eq!(plan.circuit.inputs[0].name, "wire");
    assert_eq!(plan.circuit.inputs[0].ty, "Bytes<2>");
    assert_eq!(
        plan.returns
            .iter()
            .map(|item| item.ty.as_str())
            .collect::<Vec<_>>(),
        ["Bytes<1>", "Bytes<2>", "Native"]
    );
    assert_eq!(
        binding["circuitOutputs"]
            .as_array()
            .unwrap()
            .iter()
            .map(|output| output["name"].as_str().unwrap())
            .collect::<Vec<_>>(),
        [
            "result.encoded255.0",
            "result.encoded256.0",
            "result.encoded256.1",
            "result.decodedOrdinal"
        ]
    );

    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |plan: &Plan, bytes: &[u8]| {
        prepare(
            plan,
            &BTreeMap::from([("wire".into(), json!({"kind":"bytes","values":bytes}))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    for test_case in &oracle.cases {
        let execution = execute(&plan, &test_case.input)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("first".into(), json!({"kind":"bytes","values":[255]})),
                ("second".into(), json!({"kind":"bytes","values":[0,1]})),
                ("ordinal".into(), json!(test_case.decoded.to_string())),
            ])
        );
        let mut changed = plan.clone();
        changed.returns[2].expression = Expr::Constant { value: "0".into() };
        assert!(check(&execute(&changed, &test_case.input)?, &relation).is_err());
    }
    for invalid in &oracle.invalid_inputs {
        assert!(execute(&plan, invalid).is_err());
    }
    Ok(())
}
