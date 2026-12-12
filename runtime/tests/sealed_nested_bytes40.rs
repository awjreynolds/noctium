#![cfg(feature = "zkir-321")]

use anyhow::Context as _;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Instruction, Plan, check, construct_state, constructor::ConstructorAction, field_value,
    prepare, zkir::IrSource,
};
use onchain_runtime::state::StateValue;
use serde_json::json;
use serialize::Serializable;
use sha2::Digest;
use std::{collections::BTreeMap, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires fresh SealedNestedBytes40Cell artifacts in NOCTIUM_SEALED_NESTED_BYTES40_DIR"]
fn sealed_nested_bytes40_preserves_constructor_state_and_rejects_forgery() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_SEALED_NESTED_BYTES40_DIR")
            .context("NOCTIUM_SEALED_NESTED_BYTES40_DIR")?,
    );
    let artifacts = |entry: &str| -> anyhow::Result<(Plan, IrSource)> {
        let stem = format!("SealedNestedBytes40Cell.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
            IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?,
        ))
    };
    let (inspect, inspect_relation) = artifacts("inspect")?;
    let (touch, touch_relation) = artifacts("touch")?;
    let record = inspect
        .state
        .iter()
        .position(|slot| slot.name == "record")
        .unwrap();
    let neighbor = inspect
        .state
        .iter()
        .position(|slot| slot.name == "neighbor")
        .unwrap();
    assert!(inspect.state[record].sealed);
    assert!(matches!(
        inspect.constructor.as_ref().unwrap().actions.as_slice(),
        [ConstructorAction::InitializeRecordCell { state, .. }] if state == "record"
    ));

    let mut payload = (1..=35).collect::<Vec<u8>>();
    payload.extend_from_slice(&[0, 0, 0, 0, 0]);
    let marker = "81985529216486895";
    let count = "18446744073709551615";
    let arguments = BTreeMap::from([
        ("payload".into(), json!({"kind":"bytes", "values":payload})),
        ("marker".into(), json!(marker)),
        ("count".into(), json!(count)),
    ]);
    let initial = construct_state(&inspect, &arguments)?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let inputs = BTreeMap::new();
    let expected = BTreeMap::from([
        ("payloadResult".into(), arguments["payload"].clone()),
        ("markerResult".into(), json!(marker)),
        ("countResult".into(), json!(count)),
    ]);
    let read = prepare(&inspect, &inputs, &initial, params, address)?;
    assert_eq!(check(&read, &inspect_relation)?, read.activity_schedule);
    assert_eq!(read.returns_json(), expected);
    assert_eq!(read.after.state, initial);

    let mut changed = prepare(&touch, &inputs, &initial, params, address)?;
    assert_eq!(check(&changed, &touch_relation)?, changed.activity_schedule);
    let (StateValue::Array(before), StateValue::Array(after)) =
        (initial.get_ref(), changed.after.state.get_ref())
    else {
        panic!("expected root state arrays");
    };
    let mut before_bytes = Vec::new();
    let mut after_bytes = Vec::new();
    before.get(record).unwrap().serialize(&mut before_bytes)?;
    after.get(record).unwrap().serialize(&mut after_bytes)?;
    assert_eq!(
        after_bytes, before_bytes,
        "sealed nested slot bytes changed"
    );
    let receipt: serde_json::Value = serde_json::from_str(include_str!(
        "../../docs/development/sealed-nested-bytes40-localnet-receipt.json"
    ))?;
    assert_eq!(
        hex::encode(sha2::Sha256::digest(&after_bytes)),
        receipt["sealedSlotSha256"]
    );
    let StateValue::Cell(neighbor_cell) = &*after.get(neighbor).unwrap() else {
        panic!("expected neighboring Cell");
    };
    assert_eq!(&**neighbor_cell, &field_value(Fr::from(37u64)));
    let reread = prepare(&inspect, &inputs, &changed.after.state, params, address)?;
    assert_eq!(check(&reread, &inspect_relation)?, reread.activity_schedule);
    assert_eq!(reread.returns_json(), expected);

    let schema = inspect
        .operations
        .iter()
        .find_map(|op| match op {
            Instruction::PopeqFields { schema, .. } => Some(schema.clone()),
            _ => None,
        })
        .context("nested record schema")?;
    let mut forged = touch;
    forged.operations = vec![
        Instruction::Push {
            storage: false,
            expression: Expr::Constant {
                value: record.to_string(),
            },
            alignment: "field".into(),
        },
        Instruction::PushFields {
            storage: true,
            schema,
            expressions: vec![
                Expr::BytesLiteral {
                    length: 40,
                    values: vec![0; 40],
                },
                Expr::Constant { value: "1".into() },
                Expr::Uint {
                    maximum: count.into(),
                    value: "2".into(),
                },
            ],
        },
        Instruction::Insert { n: 1 },
    ];
    let error = prepare(&forged, &inputs, &initial, params, address)
        .err()
        .context("forged sealed write must reject")?;
    assert!(error.to_string().contains("sealed"), "{error:#}");
    Ok(())
}
