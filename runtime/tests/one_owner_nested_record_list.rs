#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Db, Execution, Expr, Plan, check, create_state, field_decimal, load_circuit,
    prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;
use transient_crypto::fab::AlignedValueExt;

fn fixture(directory: &std::path::Path, entry: &str) -> Result<(Plan, CheckedCircuit)> {
    let stem = format!("OneOwnerNestedRecordList.{entry}");
    Ok((
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?,
        load_circuit(fs::read(directory.join(format!("{stem}.zkir")))?.as_slice())?,
    ))
}

fn inputs(plan: &Plan, owner: u8, first: u64) -> BTreeMap<String, Json> {
    plan.circuit
        .inputs
        .iter()
        .map(|input| {
            let value = match input.name.as_str() {
                "owner" => json!({"kind":"bytes", "values":vec![owner; 32]}),
                "sibling" => json!({"kind":"bytes", "values":vec![2u8; 32]}),
                "first" => json!(first.to_string()),
                "active" => json!(true),
                "tag" => json!("23"),
                other => panic!("unexpected input {other}"),
            };
            (input.name.clone(), value)
        })
        .collect()
}

fn run(
    operation: &(Plan, CheckedCircuit),
    owner: u8,
    state: &ChargedState<Db>,
) -> Result<Execution> {
    let execution = prepare(
        &operation.0,
        &inputs(&operation.0, owner, 65_535),
        state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(
        check(&execution, &operation.1)?,
        execution.activity_schedule
    );
    Ok(execution)
}

fn assert_list(state: &ChargedState<Db>, plan: &Plan, owner: u8, head: Option<[u64; 3]>) {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected contract state array")
    };
    let slot = plan
        .state
        .iter()
        .position(|field| field.name == "records")
        .unwrap();
    let StateValue::Map(owners) = root.get(slot).unwrap() else {
        panic!("expected records Map")
    };
    let value = owners.get(&AlignedValue::from([owner; 32])).unwrap();
    let StateValue::Array(list) = &*value else {
        panic!("expected owner List")
    };
    let StateValue::Cell(length) = list.get(2).unwrap() else {
        panic!("expected List length Cell")
    };
    assert_eq!(**length, AlignedValue::from(u64::from(head.is_some())));
    match head {
        Some(expected) => {
            let StateValue::Cell(record) = list.get(0).unwrap() else {
                panic!("expected flattened record Cell")
            };
            let mut fields = Vec::new();
            record.value_only_field_repr(&mut fields);
            assert_eq!(
                fields.into_iter().map(field_decimal).collect::<Vec<_>>(),
                expected
                    .into_iter()
                    .map(|value| value.to_string())
                    .collect::<Vec<_>>()
            );
        }
        None => assert!(matches!(list.get(0), Some(StateValue::Null))),
    }
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_ONE_OWNER_NESTED_RECORD_LIST_DIR"]
fn one_owner_nested_record_list_seed_read_reset_and_bound_checks() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_ONE_OWNER_NESTED_RECORD_LIST_DIR")?);
    let seed = fixture(&directory, "seed")?;
    let read = fixture(&directory, "inspect")?;
    let reset = fixture(&directory, "resetSelected")?;
    let empty = create_state(&seed.0, &BTreeMap::from([("records".into(), json!([]))]))?;

    refused(
        prepare(
            &read.0,
            &inputs(&read.0, 1, 65_535),
            &empty,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "missing map path key",
    );

    let seeded = run(&seed, 1, &empty)?;
    assert_list(&seeded.after.state, &seed.0, 1, Some([65_535, 1, 23]));
    assert_list(&seeded.after.state, &seed.0, 2, Some([19, 0, 29]));
    let selected = run(&read, 1, &seeded.after.state)?;
    assert_eq!(
        selected.returns_json(),
        BTreeMap::from([
            ("hasHead".into(), json!(true)),
            ("readFirst".into(), json!("65535")),
            ("readActive".into(), json!(true)),
            ("readTag".into(), json!("23")),
            ("readCount".into(), json!("1")),
        ])
    );
    let sibling = run(&read, 2, &seeded.after.state)?;
    assert_eq!(sibling.returns_json()["readFirst"], json!("19"));
    assert_eq!(sibling.returns_json()["readCount"], json!("1"));

    let reset_result = run(&reset, 1, &seeded.after.state)?;
    assert_eq!(
        reset_result.returns_json(),
        BTreeMap::from([
            ("hadHead".into(), json!(true)),
            ("priorFirst".into(), json!("65535")),
            ("priorActive".into(), json!(true)),
            ("priorTag".into(), json!("23")),
            ("beforeLength".into(), json!("1")),
            ("afterLength".into(), json!("0")),
        ])
    );
    assert_list(&reset_result.after.state, &reset.0, 1, None);
    assert_list(&reset_result.after.state, &reset.0, 2, Some([19, 0, 29]));
    assert_eq!(
        run(&read, 2, &reset_result.after.state)?.returns_json(),
        sibling.returns_json()
    );

    let mut forged_plan = reset.0.clone();
    forged_plan
        .returns
        .iter_mut()
        .find(|value| value.name == "priorFirst")
        .expect("resetSelected must return priorFirst")
        .expression = Expr::Uint {
        maximum: "65535".into(),
        value: "65534".into(),
    };
    let forged = prepare(
        &forged_plan,
        &inputs(&forged_plan, 1, 65_535),
        &seeded.after.state,
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(forged.returns_json()["priorFirst"], json!("65534"));
    let (forged_commitment, forged_randomness) = forged.preimage.communications_commitment.unwrap();
    let (accepted_commitment, accepted_randomness) =
        reset_result.preimage.communications_commitment.unwrap();
    assert_eq!(forged_randomness, accepted_randomness);
    assert_ne!(forged_commitment, accepted_commitment);
    refused(
        forged.preimage.check(reset.1.as_ir()),
        "Communications commitment mismatch",
    );

    let mut changed = run(&reset, 1, &seeded.after.state)?;
    assert!(!changed.preimage.public_transcript_outputs.is_empty());
    changed.preimage.public_transcript_outputs[0] = Fr::from(42u64);
    refused(
        changed.preimage.check(reset.1.as_ir()),
        "Public transcript input mismatch",
    );
    refused(
        prepare(
            &seed.0,
            &inputs(&seed.0, 1, 65_536),
            &empty,
            &INITIAL_PARAMETERS,
            ContractAddress::default(),
        ),
        "invalid input 'first': unsigned value outside declared type",
    );
    Ok(())
}
