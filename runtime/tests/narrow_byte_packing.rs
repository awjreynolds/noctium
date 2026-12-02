#![cfg(feature = "zkir-321")]

use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare,
    zkir::IrSource,
};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs::File, path::PathBuf};

fn context() -> Context {
    Context {
        protocol_version: host::PROTOCOL_VERSION,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: "6".repeat(64),
        capabilities: vec![Capability {
            id: "commit".into(),
            namespace: "noctium".into(),
            key_prefix: "noctium/".into(),
            operations: vec![host::CAS.into()],
        }],
        operations: vec![],
        providers: vec![],
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn values(middle: &str) -> BTreeMap<String, Value> {
    let uint = |maximum: &str, value: &str| json!({"kind":"uint","maximum":maximum,"value":value});
    BTreeMap::from([(
        "values".into(),
        json!({"kind":"tuple","items":[uint("7","7"), uint("15",middle), uint("1","1")]}),
    )])
}

#[test]
#[ignore = "requires fresh NarrowBytePacking.inspect artifacts in NOCTIUM_NARROW_BYTE_PACKING_DIR"]
fn narrow_tuple_packing_matches_compact_and_binds_output() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NARROW_BYTE_PACKING_DIR")
            .expect("NOCTIUM_NARROW_BYTE_PACKING_DIR"),
    );
    let oracle: Value = serde_json::from_str(include_str!(
        "../../tests/narrow-byte-packing-evidence.json"
    ))?;
    assert!(
        oracle["compiler"]
            .as_str()
            .unwrap()
            .starts_with("0.36.1 (7fa3a117c")
    );
    assert_eq!(oracle["runtime"], "0.21.0");
    assert_eq!(
        oracle["inputTypes"],
        json!(["Uint<3>", "Uint<4>", "Uint<1>"])
    );
    assert_eq!(oracle["input"], json!(["7", "15", "1"]));
    assert_eq!(oracle["output"], json!([7, 15, 1]));
    assert_eq!(oracle["middle16RejectedBeforeOutput"], true);

    let stem = "NarrowBytePacking.inspect";
    let control: Value = serde_json::from_reader(File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let encoded = control["binding"].as_str().expect("embedded typed binding");
    let binding: Value = serde_json::from_str(encoded)?;
    let items = binding["types"][0]["schema"]["layout"]["items"]
        .as_array()
        .expect("tuple input layout");
    assert_eq!(items.len(), 3);
    for (item, maximum) in items.iter().zip(["7", "15", "1"]) {
        assert_eq!(item["leaf"]["kind"], "uint");
        assert_eq!(item["leaf"]["maximum"], maximum);
    }
    let pin = hex::encode(Sha256::digest(encoded.as_bytes()));
    let target = Some(InvocationTarget {
        contract_address: "a".repeat(64),
        entrypoint: "inspect".into(),
    });
    let mut session = Session::from_json_with_invocation_target(
        control.clone(),
        values("15"),
        context(),
        Some(&pin),
        target.clone(),
    )?;
    let completed = session.advance()?;
    assert_eq!(completed["status"], "completed");
    let completion = session.private_completion(&binding["nativeRelation"])?;
    let inputs = serde_json::from_value(completion["inputs"].clone())?;
    let wrong = Session::from_json_with_invocation_target(
        control,
        values("16"),
        context(),
        Some(&pin),
        target,
    );
    match wrong {
        Ok(mut session) => assert!(
            session.advance().is_err(),
            "middle 16 passed typed admission"
        ),
        Err(_) => {}
    }

    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert_eq!(
        plan.circuit
            .inputs
            .iter()
            .map(|input| input.name.as_str())
            .collect::<Vec<_>>(),
        ["values.0", "values.1", "values.2"]
    );
    assert_eq!(plan.returns[0].ty, "Bytes<3>");
    let state = create_state(&plan, &BTreeMap::new())?;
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
        execution.returns_json()["result"],
        json!({"kind":"bytes","values":[7,15,1]})
    );

    let mut changed = plan.clone();
    changed.returns[0].expression = Expr::BytesLiteral {
        length: 3,
        values: vec![7, 15, 2],
    };
    assert!(check(&execute(&changed)?, &relation).is_err());
    Ok(())
}
