#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{CheckedCircuit, Db, Expr, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::ChargedState;
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::Serializable;
use std::{collections::BTreeMap, fs::File, path::PathBuf};

fn owner(byte: u8) -> Json {
    let bytes = [byte; 32];
    json!({"kind": "bytes", "values": bytes.as_slice()})
}

fn query(owner_byte: u8, enabled: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("owner".into(), owner(owner_byte)),
        ("enabled".into(), json!(enabled)),
    ])
}

fn state_bytes(state: &ChargedState<Db>) -> Result<Vec<u8>> {
    let mut bytes = Vec::new();
    state.get_ref().serialize(&mut bytes)?;
    Ok(bytes)
}

#[test]
#[ignore = "requires fresh NestedRecordMapReadGuards artifacts and pinned Compact observations"]
fn guarded_nested_record_map_reads_match_compact_without_writing_state() -> Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_NESTED_RECORD_MAP_READ_GUARDS_DIR")?);
    let compact: Json = serde_json::from_reader(File::open(std::env::var(
        "NOCTIUM_NESTED_RECORD_MAP_READ_GUARDS_COMPACT",
    )?)?)?;
    assert!(
        compact["compactVersion"]
            .as_str()
            .is_some_and(|pin| pin.starts_with("0.38.0 (d542da7d7"))
    );
    assert_eq!(compact["runtime"], "0.23.0");
    assert_eq!(compact["stateUnchanged"], true);
    assert_eq!(compact["missingRejected"], true);

    let load = |entry: &str| -> Result<(Plan, CheckedCircuit)> {
        let stem = format!("NestedRecordMapReadGuards.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
            load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?,
        ))
    };
    let (seed, seed_circuit) = load("seed")?;
    let (inspect, inspect_circuit) = load("inspect")?;
    let initial = create_state(&seed, &BTreeMap::from([("memos".into(), json!([]))]))?;
    let parameters = &INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let seeded = prepare(
        &seed,
        &BTreeMap::from([
            ("emptyOwner".into(), owner(0x11)),
            ("populatedOwner".into(), owner(0x22)),
        ]),
        &initial,
        parameters,
        address,
    )?;
    assert_eq!(check(&seeded, &seed_circuit)?, seeded.activity_schedule);
    let state = &seeded.after.state;
    let before = state_bytes(state)?;
    let observations = &compact["observations"];
    for (name, owner_byte, enabled, empty, count) in [
        ("emptyEnabled", 0x11, true, true, "0"),
        ("populatedEnabled", 0x22, true, false, "2"),
        ("emptyInactive", 0x11, false, false, "0"),
        ("populatedInactive", 0x22, false, false, "0"),
        ("missingInactive", 0x33, false, false, "0"),
    ] {
        let execution = prepare(
            &inspect,
            &query(owner_byte, enabled),
            state,
            parameters,
            address,
        )?;
        assert_eq!(
            check(&execution, &inspect_circuit)?,
            execution.activity_schedule
        );
        let returned = serde_json::to_value(execution.returns_json())?;
        assert_eq!(returned, json!({"empty": empty, "count": count}), "{name}");
        assert_eq!(returned, observations[name], "{name}");
        assert_eq!(state_bytes(&execution.after.state)?, before, "{name}");
    }

    let missing = prepare(&inspect, &query(0x33, true), state, parameters, address)
        .err()
        .expect("enabled lookup of a missing owner must reject");
    assert!(format!("{missing:#}").contains("missing map path key"));
    assert_eq!(state_bytes(state)?, before);

    let mut changed = inspect;
    let count = changed
        .returns
        .iter_mut()
        .find(|item| item.name == "count")
        .expect("public count return");
    assert_eq!(count.ty, "UIntRange<18446744073709551616>");
    count.expression = Expr::Cast {
        ty: count.ty.clone(),
        value: Box::new(Expr::Constant { value: "3".into() }),
    };
    let altered = prepare(&changed, &query(0x22, true), state, parameters, address)?;
    assert_eq!(
        serde_json::to_value(altered.returns_json())?,
        json!({"empty": false, "count": "3"})
    );
    assert_eq!(state_bytes(&altered.after.state)?, before);
    refused(
        altered.preimage.check(inspect_circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
