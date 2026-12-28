#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Context as _;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Db, Expr, Instruction, Plan, artifacts, check,
    collection_ffi::noctium_ledger_cell_get,
    construct_state,
    constructor::ConstructorAction,
    field_value, load_circuit,
    native_ffi::{
        INVALID_ARGUMENT, OK, noctium_native_result_copy, noctium_native_result_free,
        noctium_native_result_length,
    },
    prepare,
};
use onchain_runtime::state::{ChargedState, ContractState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use serialize::{Serializable, tagged_serialize};
use std::{
    collections::BTreeMap,
    fs::{self, File},
    path::PathBuf,
};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires fresh NestedRecordCell artifacts in NOCTIUM_NESTED_RECORD_CELL_DIR"]
fn nested_record_cell_matches_compact() -> anyhow::Result<()> {
    let directory = PathBuf::from(std::env::var("NOCTIUM_NESTED_RECORD_CELL_DIR")?);
    let artifacts = |entry: &str| -> anyhow::Result<(Plan, CheckedCircuit)> {
        let stem = format!("NestedRecordCell.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
            load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?,
        ))
    };
    let (inspect, inspect_relation) = artifacts("inspect")?;
    let (replace, replace_relation) = artifacts("replacePosition")?;
    let record = |total: &str, count: &str, active: bool| {
        BTreeMap::from([
            ("totalArg".into(), json!(total)),
            ("countArg".into(), json!(count)),
            ("activeArg".into(), json!(active)),
        ])
    };
    let expected = |total: &str, count: &str, active: bool| {
        BTreeMap::from([
            ("totalResult".into(), json!(total)),
            ("countResult".into(), json!(count)),
            ("activeResult".into(), json!(active)),
        ])
    };
    let initial = construct_state(&inspect, &record("241", "513", true))
        .context("initialize the nested record")?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let run_inspect = |state: &_| -> anyhow::Result<_> {
        let exec = prepare(&inspect, &BTreeMap::new(), state, params, address)?;
        check(&exec, &inspect_relation)?;
        assert_eq!(&exec.after.state, state);
        Ok(exec.returns_json())
    };
    assert_eq!(
        run_inspect(&initial).context("inspect constructor state")?,
        expected("241", "513", true)
    );
    let updated = prepare(
        &replace,
        &record("19", "97", false),
        &initial,
        params,
        address,
    )
    .context("replace the nested record")?;
    check(&updated, &replace_relation)?;
    assert_eq!(
        run_inspect(&updated.after.state)?,
        expected("19", "97", false)
    );
    exact::refused(
        prepare(
            &replace,
            &record("19", "65536", false),
            &updated.after.state,
            params,
            address,
        ),
        "invalid input 'countArg': unsigned value outside declared type",
    );

    let mut forged = replace;
    let schema = forged
        .operations
        .iter_mut()
        .find_map(|operation| match operation {
            Instruction::PushFields { schema, .. } => Some(schema),
            _ => None,
        })
        .expect("record write schema");
    let details = &mut schema["layout"]["fields"][1];
    assert_eq!(details["name"], "details");
    details["name"] = json!("wrongDetails");
    let error = prepare(
        &forged,
        &record("19", "97", false),
        &initial,
        params,
        address,
    )
    .err()
    .expect("mismatched Cell layout must reject");
    assert!(
        error.to_string().contains("differs from state schema"),
        "{error:#}"
    );
    Ok(())
}

fn fixed_bytes_json(value: &[u8]) -> serde_json::Value {
    json!({"kind":"bytes", "values":value})
}

#[test]
#[ignore = "requires fresh NestedFixedBytesRecordCell artifacts in NOCTIUM_NESTED_FIXED_BYTES_CELL_DIR"]
fn nested_fixed_bytes_record_cell_matches_compact() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_NESTED_FIXED_BYTES_CELL_DIR")
            .expect("NOCTIUM_NESTED_FIXED_BYTES_CELL_DIR"),
    );
    let artifacts = |entry: &str| -> anyhow::Result<(Plan, CheckedCircuit)> {
        let stem = format!("NestedFixedBytesRecordCell.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
            load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?,
        ))
    };
    let (inspect, inspect_relation) = artifacts("inspect")?;
    let (write, write_relation) = artifacts("writeRecord")?;
    let (reset, reset_relation) = artifacts("clearRecord")?;
    let zero_payload = vec![0u8; 40];
    let expected = |payload: &[u8], marker: &str, counter: &str| {
        BTreeMap::from([
            ("payloadResult".into(), fixed_bytes_json(payload)),
            ("markerResult".into(), json!(marker)),
            ("counterResult".into(), json!(counter)),
        ])
    };
    let initial = construct_state(&inspect, &BTreeMap::new())
        .context("construct the default nested record Cell")?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let run_inspect = |state: &_| -> anyhow::Result<_> {
        let execution = prepare(&inspect, &BTreeMap::new(), state, params, address)?;
        check(&execution, &inspect_relation)?;
        assert_eq!(&execution.after.state, state);
        Ok(execution.returns_json())
    };

    assert_eq!(
        run_inspect(&initial).context("inspect the zero default")?,
        expected(&zero_payload, "0", "0")
    );

    let mut payload = (1..=35).collect::<Vec<u8>>();
    payload.extend_from_slice(&[0, 0, 0, 0, 0]);
    assert_eq!(payload.len(), 40);
    let marker = "81985529216486895";
    let counter = "18446744073709551615";
    let write_inputs = |value: &[u8]| {
        BTreeMap::from([
            ("payloadArg".into(), fixed_bytes_json(value)),
            ("markerArg".into(), json!(marker)),
            ("counterArg".into(), json!(counter)),
        ])
    };
    let invalid_write = prepare(
        &write,
        &write_inputs(&payload[..39]),
        &initial,
        params,
        address,
    );
    exact::refused(
        invalid_write,
        "invalid input 'payloadArg': byte input length mismatch",
    );
    assert_eq!(run_inspect(&initial)?, expected(&zero_payload, "0", "0"));

    let mut written = prepare(&write, &write_inputs(&payload), &initial, params, address)
        .context("write the nested Bytes<40> leaf")?;
    assert_eq!(check(&written, &write_relation)?, written.activity_schedule);
    assert_eq!(
        run_inspect(&written.after.state).context("read the exact nested write")?,
        expected(&payload, marker, counter)
    );
    let first_chunk = written
        .preimage
        .inputs
        .first_mut()
        .context("missing packed write input")?;
    *first_chunk = *first_chunk + Fr::from(1u64);
    refused(
        written.preimage.check(write_relation.as_ir()),
        "Public transcript input mismatch",
    );

    let cleared = prepare(
        &reset,
        &BTreeMap::new(),
        &written.after.state,
        params,
        address,
    )
    .context("reset the nested record Cell")?;
    assert_eq!(check(&cleared, &reset_relation)?, cleared.activity_schedule);
    assert_eq!(
        run_inspect(&cleared.after.state).context("inspect the reset default")?,
        expected(&zero_payload, "0", "0")
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh SealedRecordCell artifacts in NOCTIUM_SEALED_RECORD_CELL_DIR"]
fn sealed_record_cell_preserves_seeded_fields_and_rejects_mutation() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_SEALED_RECORD_CELL_DIR").expect("artifact directory"),
    );
    let artifacts = |entry: &str| -> anyhow::Result<(Plan, CheckedCircuit)> {
        let stem = format!("SealedRecordCell.{entry}");
        Ok((
            serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?,
            load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?,
        ))
    };
    let (inspect, inspect_relation) = artifacts("inspect")?;
    let (touch, touch_relation) = artifacts("touch")?;
    let position = inspect
        .state
        .iter()
        .position(|slot| slot.name == "position")
        .unwrap();
    let marker = inspect
        .state
        .iter()
        .position(|slot| slot.name == "marker")
        .unwrap();
    assert!(inspect.state[position].sealed);
    assert_eq!(
        inspect.state[position].kind["tree"]["composite"],
        json!({
            "id":"SealedRecordCell.Position",
            "fields":[
                {"name":"amount","type":"UIntRange<256>"},
                {"name":"count","type":"UIntRange<65536>"},
                {"name":"active","type":"Bool"}
            ]
        })
    );
    assert!(matches!(
        inspect.constructor.as_ref().unwrap().actions.as_slice(),
        [ConstructorAction::InitializeRecordCell { state, .. }] if state == "position"
    ));
    let inputs = BTreeMap::new();
    let arguments = BTreeMap::from([
        ("amount".into(), json!("241")),
        ("count".into(), json!("513")),
        ("active".into(), json!(true)),
    ]);
    let initial = construct_state(&inspect, &arguments)?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let read = prepare(&inspect, &inputs, &initial, params, address)?;
    check(&read, &inspect_relation)?;
    assert_eq!(read.returns_json(), arguments);
    assert_eq!(read.after.state, initial);

    let changed = prepare(&touch, &inputs, &initial, params, address)?;
    check(&changed, &touch_relation)?;
    let (StateValue::Array(before), StateValue::Array(after)) =
        (initial.get_ref(), changed.after.state.get_ref())
    else {
        panic!("expected root state arrays");
    };
    let mut before_bytes = Vec::new();
    let mut after_bytes = Vec::new();
    before.get(position).unwrap().serialize(&mut before_bytes)?;
    after.get(position).unwrap().serialize(&mut after_bytes)?;
    assert_eq!(after_bytes, before_bytes);
    let StateValue::Cell(marker) = after.get(marker).unwrap() else {
        panic!("expected a marker Cell");
    };
    assert_eq!(&**marker, &field_value(Fr::from(37u64)));

    let inspect_plan = fs::read(directory.join("SealedRecordCell.inspect.impact.json"))?;
    let plan_digest = artifacts::digest(&inspect_plan);
    let tagged_state = |data: &ChargedState<Db>| -> anyhow::Result<Vec<u8>> {
        let mut tagged = Vec::new();
        let contract = ContractState::<Db> {
            data: data.clone(),
            ..Default::default()
        };
        tagged_serialize(&contract, &mut tagged)?;
        Ok(tagged)
    };
    let get_cell = |name: &str, tagged: &[u8], state_digest: &str| -> Result<Json, i32> {
        let request = serde_json::to_vec(&json!({
            "abiVersion":1,
            "planSha256":plan_digest,
            "stateSha256":state_digest,
            "name":name,
            "keys":[],
        }))
        .unwrap();
        let mut token = u64::MAX;
        let status = unsafe {
            noctium_ledger_cell_get(
                request.as_ptr(),
                request.len(),
                inspect_plan.as_ptr(),
                inspect_plan.len(),
                tagged.as_ptr(),
                tagged.len(),
                &mut token,
            )
        };
        if status != OK {
            assert_eq!(token, 0, "rejected Cell read returned a result token");
            return Err(status);
        }
        assert_ne!(token, 0, "successful Cell read returned no result token");
        let mut length = 0;
        let length_status = unsafe { noctium_native_result_length(token, &mut length) };
        let mut output = vec![0; length];
        let mut written = 0;
        let copy_status = unsafe {
            noctium_native_result_copy(token, output.as_mut_ptr(), output.len(), &mut written)
        };
        assert_eq!(noctium_native_result_free(token), OK);
        assert_eq!(length_status, OK);
        assert_eq!(copy_status, OK);
        assert_eq!(written, length);
        Ok(serde_json::from_slice(&output).unwrap())
    };

    let position_cell = json!({
        "abiVersion":1,
        "kind":"cell",
        "value":{"amount":"241","count":"513","active":true}
    });
    let marker_cell = |value: &str| json!({"abiVersion":1,"kind":"cell","value":value});
    let assert_cells = |tagged: &[u8], digest: &str, marker: &str| {
        assert_eq!(
            get_cell("position", tagged, digest),
            Ok(position_cell.clone())
        );
        assert_eq!(get_cell("marker", tagged, digest), Ok(marker_cell(marker)));
    };
    let initial_tagged = tagged_state(&initial)?;
    let initial_bytes = initial_tagged.clone();
    let initial_digest = artifacts::digest(&initial_tagged);
    assert_cells(&initial_tagged, &initial_digest, "0");
    assert_eq!(initial_tagged, initial_bytes);

    let updated_tagged = tagged_state(&changed.after.state)?;
    let updated_bytes = updated_tagged.clone();
    let updated_digest = artifacts::digest(&updated_tagged);
    assert_ne!(initial_digest, updated_digest);
    assert_cells(&updated_tagged, &updated_digest, "37");
    assert_eq!(updated_tagged, updated_bytes);

    assert_eq!(INVALID_ARGUMENT, 1);
    assert_eq!(
        get_cell("position", &updated_tagged, &initial_digest),
        Err(INVALID_ARGUMENT)
    );
    let null_position = ChargedState::new(StateValue::Array(
        after.insert(position, StateValue::Null).unwrap(),
    ));
    let malformed_tagged = tagged_state(&null_position)?;
    let malformed_bytes = malformed_tagged.clone();
    let malformed_digest = artifacts::digest(&malformed_tagged);
    assert_ne!(malformed_digest, updated_digest);
    assert_eq!(
        get_cell("position", &malformed_tagged, &malformed_digest),
        Err(INVALID_ARGUMENT)
    );
    assert_eq!(malformed_tagged, malformed_bytes);

    assert_cells(&updated_tagged, &updated_digest, "37");
    assert_eq!(updated_tagged, updated_bytes);

    let schema = inspect
        .operations
        .iter()
        .find_map(|op| match op {
            Instruction::PopeqFields { schema, .. } => Some(schema.clone()),
            _ => None,
        })
        .expect("record schema from the checked read");
    let mut forged = touch;
    forged.operations = vec![
        Instruction::Push {
            storage: false,
            expression: Expr::Constant {
                value: position.to_string(),
            },
            alignment: "bytes:1".into(),
        },
        Instruction::PushFields {
            storage: true,
            schema,
            expressions: vec![
                Expr::Uint {
                    maximum: "255".into(),
                    value: "1".into(),
                },
                Expr::Uint {
                    maximum: "65535".into(),
                    value: "2".into(),
                },
                Expr::Bool { value: false },
            ],
        },
        Instruction::Insert { n: 1 },
    ];
    let error = prepare(&forged, &inputs, &initial, params, address)
        .err()
        .expect("forged sealed record write must reject");
    assert!(error.to_string().contains("sealed"), "{error:#}");
    forged.state[position].sealed = false;
    let ordinary_write = prepare(&forged, &inputs, &initial, params, address)?;
    assert_ne!(ordinary_write.after.state, initial);
    Ok(())
}

#[test]
#[ignore = "requires fresh GuardedRecordConstructor.inspect artifacts in NOCTIUM_RECORD_CONSTRUCTOR_DIR"]
fn record_constructor_initializes_cell_and_map_with_guard() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_RECORD_CONSTRUCTOR_DIR").expect("NOCTIUM_RECORD_CONSTRUCTOR_DIR"),
    );
    let stem = "GuardedRecordConstructor.inspect";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    let actions = &plan
        .constructor
        .as_ref()
        .expect("constructor metadata")
        .actions;
    assert_eq!(actions.len(), 2);
    assert!(matches!(
        &actions[0],
        ConstructorAction::InsertRecordMap { state, guard: None, .. } if state == "positions"
    ));
    assert!(matches!(
        &actions[1],
        ConstructorAction::InsertRecordMap { state, guard: Some(_), .. } if state == "positions"
    ));

    let owner = [19u8; 32];
    let other = [23u8; 32];
    let owner_json = json!({"kind": "bytes", "values": owner.as_slice()});
    let other_json = json!({"kind": "bytes", "values": other.as_slice()});
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();

    for enabled in [false, true] {
        let arguments = BTreeMap::from([
            ("owner".into(), owner_json.clone()),
            ("amount".into(), json!("19")),
            ("count".into(), json!("7")),
            ("active".into(), json!(true)),
            ("enabled".into(), json!(enabled)),
        ]);
        let initial = construct_state(&plan, &arguments)?;
        let inputs = BTreeMap::from([("owner".into(), owner_json.clone())]);
        let execution = prepare(&plan, &inputs, &initial, parameters, address)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        let returns = execution.returns_json();
        assert_eq!(
            returns.get("mapAmount"),
            Some(&json!(if enabled { "19" } else { "0" }))
        );
        assert_eq!(returns.get("mapCount"), Some(&json!("7")));
        assert_eq!(returns.get("mapActive"), Some(&json!(enabled)));
        assert_eq!(execution.after.state, initial);

        let missing = BTreeMap::from([("owner".into(), other_json.clone())]);
        exact::refused(
            prepare(&plan, &missing, &initial, parameters, address),
            "missing map path key",
        );
    }
    Ok(())
}
