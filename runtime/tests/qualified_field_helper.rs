#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, check, create_state, load_circuit, prepare};
use refusal::refused_in;
use serde::Deserialize;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
struct Case {
    units: String,
    amount: String,
    result: String,
}

#[derive(Deserialize)]
struct CompactOracle {
    compact: String,
    runtime: String,
    cases: Vec<Case>,
}

#[test]
#[ignore = "requires fresh QualifiedFieldHelper outputs and the pinned Compact oracle"]
fn explicit_uint_to_named_field_helper_matches_compact() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_QUALIFIED_FIELD_HELPER_DIR").expect(
            "set NOCTIUM_QUALIFIED_FIELD_HELPER_DIR to fresh compiler outputs and compact.json",
        ),
    );
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    assert!(oracle.compact.starts_with("0.38.0 (d542da7d7"));
    assert_eq!(oracle.runtime, "0.23.0");
    assert_eq!(
        oracle
            .cases
            .iter()
            .map(|case| (
                case.units.as_str(),
                case.amount.as_str(),
                case.result.as_str()
            ))
            .collect::<Vec<_>>(),
        [("0", "23", "23"), ("255", "23", "278")]
    );

    let stem = "QualifiedFieldHelper.compare";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert!(noctium_runtime::profile::validate_plan(
        plan.target.as_deref(),
        plan.target_profile.as_ref()
    ));
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| (input.name.as_str(), input.ty.as_str()))
            .collect::<Vec<_>>(),
        [("units", "UIntRange<256>"), ("amount", "Native")]
    );
    assert_eq!(
        plan.returns
            .iter()
            .map(|output| (output.name.as_str(), output.ty.as_str()))
            .collect::<Vec<_>>(),
        [("total", "Native")]
    );

    let initial = create_state(&plan, &BTreeMap::new())?;
    let execute = |units: &str, amount: &str| {
        prepare(
            &plan,
            &BTreeMap::from([
                ("units".into(), json!(units)),
                ("amount".into(), json!(amount)),
            ]),
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };
    for case in oracle.cases {
        let execution = execute(&case.units, &case.amount)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("total".into(), json!(case.result))]),
            "Compact and Noctium disagree at UInt8 {}",
            case.units
        );
    }

    let overflow = execute("256", "23")
        .err()
        .expect("native inputs accepted UInt8 overflow");
    assert!(format!("{overflow:#}").contains("unsigned value outside declared type"));
    let mut changed = execute("255", "23")?;
    assert_eq!(plan.call_inputs, ["units", "amount"]);
    assert_eq!(changed.preimage.inputs, [Fr::from(255u64), Fr::from(23u64)]);
    changed.preimage.inputs[0] = Fr::from(256u64);
    refused_in(
        "native relation accepted an altered UInt8 input",
        changed.preimage.check(relation.as_ir()),
        "Bit bound failed",
    );
    Ok(())
}
