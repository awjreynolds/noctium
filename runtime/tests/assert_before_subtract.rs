#![cfg(feature = "zkir-321")]

use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{Execution, Plan, Value, check, create_state, prepare, zkir::IrSource};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};

const STEM: &str = "AssertBeforeSubtract.checkedSubtract";
const PROFILE: &str = "midnight-ledger-9-zkir-3.2.1";

fn sha256(path: PathBuf) -> anyhow::Result<String> {
    Ok(hex::encode(Sha256::digest(fs::read(path)?)))
}

fn run(plan: &Plan, permitted: bool, left: u8, right: u8) -> anyhow::Result<Execution> {
    let inputs = BTreeMap::from([
        ("permitted".into(), json!(permitted)),
        ("left".into(), json!(left.to_string())),
        ("right".into(), json!(right.to_string())),
    ]);
    let state = create_state(plan, &BTreeMap::new())?;
    prepare(
        plan,
        &inputs,
        &state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

#[test]
#[ignore = "requires fresh AssertBeforeSubtract artifacts in NOCTIUM_ASSERT_BEFORE_SUBTRACT_DIR"]
fn assertion_precedes_uint8_underflow_in_one_native_relation() -> anyhow::Result<()> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("..");
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ASSERT_BEFORE_SUBTRACT_DIR")
            .expect("NOCTIUM_ASSERT_BEFORE_SUBTRACT_DIR"),
    );
    let receipt: Json = serde_json::from_slice(&fs::read(
        root.join("tests/assert-before-subtract-receipt.json"),
    )?)?;
    for (name, path) in [
        ("leanSource", root.join("tests/AssertBeforeSubtract.lean")),
        (
            "compactSource",
            root.join("tests/compact/AssertBeforeSubtract.compact"),
        ),
        (
            "compactRunner",
            root.join("tests/compact/assert-before-subtract.mjs"),
        ),
        (
            "rustTest",
            root.join("runtime/tests/assert_before_subtract.rs"),
        ),
        ("impact", directory.join(format!("{STEM}.impact.json"))),
        ("zkir", directory.join(format!("{STEM}.zkir"))),
        ("metadata", directory.join("noctium.json")),
    ] {
        assert_eq!(
            sha256(path)?,
            receipt["sha256"][name].as_str().expect("receipt digest")
        );
    }
    assert_eq!(receipt["target"], PROFILE);
    assert_eq!(receipt["compactCompiler"], "0.36.1 (7fa3a117c 2026-11-11)");
    assert_eq!(receipt["compactRuntime"], "0.21.0");
    let relations = fs::read_dir(&directory)?
        .filter_map(Result::ok)
        .filter(|entry| entry.path().extension().is_some_and(|ext| ext == "zkir"))
        .count();
    assert_eq!(relations, 1, "expected one selected native relation");

    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{STEM}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{STEM}.zkir")))?)?;
    assert_eq!(plan.target.as_deref(), Some(PROFILE));
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| (input.name.as_str(), input.ty.as_str()))
            .collect::<Vec<_>>(),
        [
            ("permitted", "Bool"),
            ("left", "UIntRange<256>"),
            ("right", "UIntRange<256>")
        ]
    );
    assert_eq!(plan.returns.len(), 1);
    assert_eq!(plan.returns[0].name, "result");
    assert_eq!(plan.returns[0].ty, "UIntRange<256>");

    for (left, right, expected) in [(9, 4, 5u32), (4, 4, 0)] {
        let execution = run(&plan, true, left, right)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns(),
            &[(
                "result".into(),
                Value::UInt {
                    number: expected.into(),
                    maximum: 255u32.into(),
                }
            )]
        );
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), json!(expected.to_string()))])
        );
    }
    for (permitted, expected) in [
        (false, "helper assertion failed"),
        (true, "unsigned subtraction underflow"),
    ] {
        let failure = match run(&plan, permitted, 4, 9) {
            Ok(execution) => match check(&execution, &circuit) {
                Ok(_) => panic!("{permitted}: 4-9 must reject"),
                Err(error) => error.to_string(),
            },
            Err(error) => error.to_string(),
        };
        assert!(failure.contains(expected), "{permitted}: {failure}");
        let other = if permitted {
            "helper assertion failed"
        } else {
            "unsigned subtraction underflow"
        };
        assert!(!failure.contains(other), "{permitted}: {failure}");
    }
    Ok(())
}
