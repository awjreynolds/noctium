#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Plan, Value, artifacts, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires fresh NonbinaryUintConditional artifacts and pinned Compact oracle"]
fn nonbinary_uint_conditional_preserves_join_and_rejects_inactive_inputs() -> Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_NONBINARY_UINT_CONDITIONAL_DIR")?);
    let oracle: Json = serde_json::from_slice(&fs::read(env::var(
        "NOCTIUM_NONBINARY_UINT_CONDITIONAL_COMPACT",
    )?)?)?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.38.0 (d542da7d7")
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["inputInclusiveMaxima"], json!([6, 9]));
    assert_eq!(oracle["joinedInclusiveMaximum"], 9);
    assert_eq!(oracle["malformedInactiveSmallRejected"], true);
    assert_eq!(oracle["malformedInactiveWideRejected"], true);
    assert_eq!(oracle["negativeStatus"], 255);
    assert_eq!(oracle["negativeArtifacts"], 0);
    assert_eq!(
        oracle["negativeDiagnostic"],
        "mismatch between actual return type Uint<0..10> and declared return type Uint<0..9>"
    );
    assert_eq!(
        oracle["sourceSha256"],
        artifacts::digest(include_bytes!(
            "../../tests/compact/NonbinaryUintConditional.compact"
        ))
    );
    assert_eq!(
        oracle["invalidSourceSha256"],
        artifacts::digest(include_bytes!(
            "../../tests/compact/NonbinaryUintConditionalInvalid.compact"
        ))
    );

    let stem = "NonbinaryUintConditional.choose";
    let plan_bytes = fs::read(directory.join(format!("{stem}.impact.json")))?;
    let relation_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
    let witness_bytes = fs::read(directory.join(format!("{stem}.witness.json")))?;
    let control_bytes = fs::read(directory.join(format!("{stem}.witness.control.json")))?;
    assert_eq!(
        artifacts::digest(&plan_bytes),
        "3e076cf3c45e1ac0ca329d7ec6e85a28912a7974a629663a38f676bc426f256e"
    );
    assert_eq!(
        artifacts::digest(&relation_bytes),
        "aa09937e08b964c16e88017dbc0c75e6c291ed9dbfbfd024ad0694c3e711bdff"
    );
    assert_eq!(
        artifacts::digest(&witness_bytes),
        "77975bf111f410daecf2b5b319d02bc98dedcf2b79e925984795460b09393362"
    );
    assert_eq!(
        artifacts::digest(&control_bytes),
        "37358945279c43b62a60dd3c4a83ec1406ebc3bb22904bb9b3e4206c5e606a34"
    );
    let witness: Json = serde_json::from_slice(&witness_bytes)?;
    let control: Json = serde_json::from_slice(&control_bytes)?;
    assert_eq!(witness["calls"], json!([]));
    assert_eq!(control["witnesses"], json!([]));
    let plan: Plan = serde_json::from_slice(&plan_bytes)?;
    let relation = load_circuit(relation_bytes.as_slice())?;
    assert_eq!(
        plan.target.as_deref(),
        Some("midnight-ledger-10-zkir-4.0.0-rc.2")
    );
    assert_eq!(
        plan.target_profile.as_ref().unwrap()["ledger"],
        "10.1.0.0-rc.2"
    );
    assert_eq!(plan.target_profile.as_ref().unwrap()["zkir"], "4.0.0-rc.2");
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|i| i.ty.as_str())
            .collect::<Vec<_>>(),
        ["Bool", "UIntRange<7>", "UIntRange<10>"]
    );
    assert_eq!(plan.returns[0].ty, "UIntRange<10>");
    let state = create_state(&plan, &BTreeMap::new())?;
    let execute = |choice: bool, small: &str, wide: &str| {
        prepare(
            &plan,
            &BTreeMap::from([
                ("choice".into(), json!(choice)),
                ("small".into(), json!(small)),
                ("wide".into(), json!(wide)),
            ]),
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };

    let cases = oracle["accepted"].as_array().unwrap();
    assert_eq!(cases.len(), 2);
    for ((choice, expected), case) in [(true, 6u8), (false, 9u8)].into_iter().zip(cases) {
        assert_eq!(case["choice"], choice);
        assert_eq!(case["small"], "6");
        assert_eq!(case["wide"], "9");
        assert_eq!(case["result"], expected.to_string());
        let mut execution = execute(choice, "6", "9")?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        assert_eq!(execution.returns_json()["result"], expected.to_string());
        assert_eq!(
            execution.returns()[0].1,
            Value::UInt {
                number: expected.into(),
                maximum: 9u8.into(),
            }
        );
        assert!(!execution.preimage.public_transcript_outputs.is_empty());
        assert_eq!(
            execution.preimage.public_transcript_outputs[0],
            Fr::from(u64::from(choice))
        );
        execution.preimage.public_transcript_outputs[0] = Fr::from(u64::from(!choice));
        refused(
            execution.preimage.check(relation.as_ir()),
            "Public transcript input mismatch",
        );
    }
    for (label, choice, small, wide) in [("small", false, "7", "9"), ("wide", true, "6", "10")] {
        let error = execute(choice, small, wide)
            .err()
            .expect("malformed inactive operand rejected");
        assert_eq!(
            format!("{error:#}"),
            format!("invalid input '{label}': unsigned value outside declared type")
        );
    }
    Ok(())
}
