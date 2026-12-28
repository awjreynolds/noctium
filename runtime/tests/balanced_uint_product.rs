#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, Value, check, create_state, load_circuit, max_uint, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const MAXIMUM: &str = "21267647932558653966460912964485513215";
const PREDECESSOR: &str = "21267647932558653966460912964485513214";
const OUTSIDE: &str = "21267647932558653966460912964485513216";
const SQUARE: &str = "452312848583266388373324160190187140009300581735041145346209361601939636225";
const PREDECESSOR_PRODUCT: &str =
    "452312848583266388373324160190187139988032933802482491379748448637454123010";

#[test]
#[ignore = "requires fresh BalancedUintProduct artifacts and pinned Compact oracle"]
fn balanced_uint_product_binds_exact_maximum_results_and_input_admission() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_BALANCED_UINT_PRODUCT_DIR")?);
    let oracle: Json = serde_json::from_slice(&fs::read(directory.join("compact.json"))?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["operands"]["maximum"], MAXIMUM);
    assert_eq!(oracle["operands"]["outside"], OUTSIDE);
    assert_eq!(oracle["typedResult"], "Uint<248>");
    assert_eq!(
        oracle["accepted"][0],
        json!({"left": MAXIMUM, "right": MAXIMUM, "result": SQUARE})
    );
    assert_eq!(
        oracle["accepted"][1],
        json!({"left": MAXIMUM, "right": PREDECESSOR, "result": PREDECESSOR_PRODUCT})
    );
    assert_eq!(oracle["invalidSource"]["status"], 255);
    assert_eq!(oracle["invalidSource"]["artifactAbsent"], true);
    assert!(
        oracle["invalidSource"]["diagnostic"]
            .as_str()
            .unwrap()
            .contains("resulting value might exceed largest representable Uint value")
    );

    let plan: Plan = serde_json::from_slice(&fs::read(
        directory.join("BalancedUintProduct.multiply.impact.json"),
    )?)?;
    let relation =
        load_circuit(fs::read(directory.join("BalancedUintProduct.multiply.zkir"))?.as_slice())?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    assert_eq!(
        plan.target_profile.as_ref().unwrap()["ledger"],
        "10.1.0.0-rc.2"
    );
    assert_eq!(plan.target_profile.as_ref().unwrap()["zkir"], "4.0.0-rc.2");
    let input_type = format!("UIntRange<{OUTSIDE}>");
    let result_maximum = max_uint();
    let result_type = format!("UIntRange<{}>", &result_maximum + 1u8);
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| (input.name.as_str(), input.ty.as_str()))
            .collect::<Vec<_>>(),
        [
            ("left", input_type.as_str()),
            ("right", input_type.as_str())
        ]
    );
    assert_eq!(plan.circuit.outputs[0].ty, result_type);
    assert_eq!(plan.returns[0].ty, result_type);
    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |left: &str, right: &str| {
        prepare(
            &plan,
            &BTreeMap::from([("left".into(), json!(left)), ("right".into(), json!(right))]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    for (name, left, right) in [("left", OUTSIDE, MAXIMUM), ("right", MAXIMUM, OUTSIDE)] {
        let error = execute(left, right)
            .err()
            .expect("out-of-range operand rejected before execution");
        assert_eq!(
            format!("{error:#}"),
            format!("invalid input '{name}': unsigned value outside declared type")
        );
    }
    for (right, expected) in [(MAXIMUM, SQUARE), (PREDECESSOR, PREDECESSOR_PRODUCT)] {
        let mut execution = execute(MAXIMUM, right)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), json!(expected))])
        );
        assert_eq!(
            execution.returns(),
            &[(
                "result".into(),
                Value::UInt {
                    number: expected.parse()?,
                    maximum: result_maximum.clone(),
                }
            )]
        );
        assert_eq!(execution.preimage.private_transcript.len(), 2);
        execution.preimage.private_transcript[1] = Fr::from(0u64);
        refused(
            execution.preimage.check(relation.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}
