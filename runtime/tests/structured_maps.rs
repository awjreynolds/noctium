#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    CheckedCircuit, Db, Expr, Plan, check, create_state, field_decimal, load_circuit, prepare,
};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::refused;
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::{curve::Fr, fab::AlignedValueExt};

const PLAN: &str = include_str!("fixtures/structured-maps/321/StructuredMaps.update.impact.json");
const CIRCUIT: &[u8] = include_bytes!("fixtures/structured-maps/321/StructuredMaps.update.zkir");

fn inputs(enabled: bool, account: &[u8; 32], amount: u64) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("enabled".into(), json!(enabled)),
        (
            "account".into(),
            json!({"kind":"bytes", "values":account.as_slice()}),
        ),
        ("amount".into(), json!(amount.to_string())),
    ])
}

fn assert_balance(
    state: &ChargedState<Db>,
    account: &[u8; 32],
    expected: Option<&str>,
    expected_size: usize,
) {
    let StateValue::Array(array) = state.get_ref() else {
        panic!("expected state array");
    };
    let StateValue::Map(map) = array.get(0).expect("balances map exists") else {
        panic!("expected balances map");
    };
    assert_eq!(map.size(), expected_size);
    let key: AlignedValue = (*account).into();
    match (map.get(&key), expected) {
        (None, None) => {}
        (Some(value), Some(expected)) => {
            let StateValue::Cell(cell) = &*value else {
                panic!("expected balance cell");
            };
            let mut fields = Vec::new();
            cell.value_only_field_repr(&mut fields);
            assert_eq!(fields.len(), 1);
            assert_eq!(field_decimal(fields[0]), expected);
        }
        _ => panic!("map state differs from the expected entry"),
    }
}

fn assert_result(execution: &noctium_runtime::Execution, expected: u64) {
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([("result".into(), json!(expected.to_string()))])
    );
}

fn load_entrypoint(
    directory: &std::path::Path,
    stem: &str,
) -> anyhow::Result<(Plan, CheckedCircuit)> {
    Ok((
        serde_json::from_slice(&std::fs::read(
            directory.join(format!("{stem}.impact.json")),
        )?)?,
        load_circuit(std::fs::File::open(directory.join(format!("{stem}.zkir")))?)?,
    ))
}

fn nested_bool_entries(state: &ChargedState<Db>, owner: u8) -> Vec<(String, bool)> {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected state array");
    };
    let StateValue::Map(flags) = slots.get(0).unwrap() else {
        panic!("expected outer Map");
    };
    let owner_key: AlignedValue = [owner; 32].into();
    let bucket = flags.get(&owner_key).expect("owner bucket");
    let StateValue::Map(bucket) = &*bucket else {
        panic!("expected inner Map");
    };
    let mut entries = Vec::new();
    for entry in bucket.iter() {
        let (key, value) = &*entry;
        let StateValue::Cell(value) = &**value else {
            panic!("expected Bool cell");
        };
        let mut fields = Vec::new();
        key.value_only_field_repr(&mut fields);
        value.value_only_field_repr(&mut fields);
        let [key, value] = fields.as_slice() else {
            panic!("expected Field key and Bool value");
        };
        let value = match field_decimal(*value).as_str() {
            "0" => false,
            "1" => true,
            _ => panic!("invalid Bool value"),
        };
        entries.push((field_decimal(*key), value));
    }
    entries.sort();
    entries
}

#[test]
#[ignore = "requires fresh NestedMapSize artifacts and the pinned Compact oracle"]
fn nested_map_size_matches_compact_and_preserves_sibling() -> anyhow::Result<()> {
    let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_NESTED_MAP_SIZE_DIR")?);
    let oracle: Json = serde_json::from_slice(&std::fs::read(std::env::var(
        "NOCTIUM_NESTED_MAP_SIZE_COMPACT",
    )?)?)?;
    assert!(
        oracle["compactVersion"]
            .as_str()
            .is_some_and(|pin| pin.starts_with("0.38.0 (d542da7d7"))
    );
    assert_eq!(oracle["runtime"], "0.23.0");
    let fixture = |name| load_entrypoint(&directory, &format!("NestedMapSize.{name}"));
    let initialize = fixture("initializeOwner")?;
    let put = fixture("put")?;
    let drop_key = fixture("dropKey")?;
    let count = fixture("count")?;
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let run = |(plan, circuit): &(Plan, CheckedCircuit), inputs, state: &ChargedState<Db>| {
        let execution = prepare(plan, &inputs, state, params, address)?;
        check(&execution, circuit)?;
        Ok::<_, anyhow::Error>(execution)
    };
    let owner = |byte: u8| {
        BTreeMap::from([(
            "owner".into(),
            json!({"kind":"bytes", "values":vec![byte; 32]}),
        )])
    };
    let selected = 1;
    let sibling = 2;
    let missing = 3;
    let mut state = create_state(
        &initialize.0,
        &BTreeMap::from([("flags".into(), json!([]))]),
    )?;
    for byte in [selected, sibling] {
        state = run(&initialize, owner(byte), &state)?.after.state;
    }
    let insert = |byte, key: &str, value, state: &ChargedState<Db>| {
        let mut input = owner(byte);
        input.extend([("key".into(), json!(key)), ("value".into(), json!(value))]);
        Ok::<_, anyhow::Error>(run(&put, input, state)?.after.state)
    };
    state = insert(sibling, "2", false, &state)?;
    let initialized_empty = state.clone();
    state = insert(selected, "2", true, &state)?;
    state = insert(selected, "3", false, &state)?;
    let overwrite = insert(selected, "2", false, &state)?;
    let mut removal = owner(selected);
    removal.insert("key".into(), json!("3"));
    let removed = run(&drop_key, removal, &overwrite)?.after.state;
    let mut final_removal = owner(selected);
    final_removal.insert("key".into(), json!("2"));
    let empty_after_remove = run(&drop_key, final_removal, &removed)?.after.state;

    let query = |byte, active| {
        let mut input = owner(byte);
        input.insert("active".into(), json!(active));
        input
    };
    let observations = oracle["observations"]
        .as_array()
        .expect("Compact observations");
    assert_eq!(observations.len(), 5);
    for ((stage, snapshot, size), expected) in [
        ("initializedEmpty", &initialized_empty, "0"),
        ("insert", &state, "2"),
        ("overwrite", &overwrite, "2"),
        ("remove", &removed, "1"),
        ("emptyAfterRemove", &empty_after_remove, "0"),
    ]
    .into_iter()
    .zip(observations)
    {
        let result = run(&count, query(selected, true), snapshot)?;
        let sibling_result = run(&count, query(sibling, true), snapshot)?;
        assert_eq!(result.returns_json()["innerSize"], size);
        assert_eq!(sibling_result.returns_json()["innerSize"], "1");
        assert_eq!(&result.after.state, snapshot);
        assert_eq!(&sibling_result.after.state, snapshot);
        assert_eq!(
            *expected,
            json!({"stage":stage, "size":result.returns_json()["innerSize"],
                "isEmpty":size == "0",
                "entries":nested_bool_entries(snapshot, selected),
                "siblingSize":sibling_result.returns_json()["innerSize"],
                "siblingEmpty":false,
                "siblingEntries":nested_bool_entries(snapshot, sibling)})
        );
    }
    let inactive = run(&count, query(missing, false), &empty_after_remove)?;
    assert_eq!(inactive.returns_json()["innerSize"], "0");
    assert_eq!(oracle["inactive"], "0");
    assert_eq!(inactive.after.state, empty_after_remove);
    exact::refused(
        prepare(
            &count.0,
            &query(missing, true),
            &empty_after_remove,
            params,
            address,
        ),
        "missing map path key",
    );
    assert_eq!(oracle["missingRejected"], true);

    let mut changed = count.0.clone();
    let output = &mut changed.returns[0];
    assert_eq!(output.name, "innerSize");
    output.expression = Expr::Cast {
        ty: output.ty.clone(),
        value: Box::new(Expr::Constant { value: "9".into() }),
    };
    let altered = prepare(
        &changed,
        &query(selected, true),
        &empty_after_remove,
        params,
        address,
    )?;
    assert_eq!(altered.returns_json()["innerSize"], "9");
    refused(
        altered.preimage.check(count.1.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh RecordMapDefaults outputs in NOCTIUM_RECORD_MAP_DEFAULTS_DIR"]
fn guarded_record_map_defaults_insert_replace_and_preserve_siblings() -> anyhow::Result<()> {
    let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_RECORD_MAP_DEFAULTS_DIR")?);
    let seed = load_entrypoint(&directory, "RecordMapDefaults.seedRecordMaps")?;
    let default = load_entrypoint(&directory, "RecordMapDefaults.defaultRecordMaps")?;
    let config = seed
        .0
        .state
        .iter()
        .map(|declaration| (declaration.name.clone(), json!([])))
        .collect();
    let initial = create_state(&seed.0, &config)?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let seed_args = |active, nonce: u16, amount: u16, accepted, receipt_amount: u16| {
        BTreeMap::from([
            ("active".into(), json!(active)),
            ("nonce".into(), json!(nonce.to_string())),
            ("amount".into(), json!(amount.to_string())),
            ("accepted".into(), json!(accepted)),
            ("receiptAmount".into(), json!(receipt_amount.to_string())),
        ])
    };
    let default_args = |active, nonce: u16, enabled| {
        BTreeMap::from([
            ("active".into(), json!(active)),
            ("nonce".into(), json!(nonce.to_string())),
            ("enabled".into(), json!(enabled)),
        ])
    };
    let run = |operation: &(Plan, CheckedCircuit),
               args: &BTreeMap<String, Json>,
               state: &ChargedState<Db>| {
        let execution = prepare(&operation.0, args, state, parameters, address)?;
        assert_eq!(
            check(&execution, &operation.1)?,
            execution.activity_schedule
        );
        Ok::<_, anyhow::Error>(execution)
    };

    let sibling = run(&seed, &seed_args(false, 513, 22, false, 42), &initial)?;

    let expected = run(
        &seed,
        &seed_args(true, 513, 0, false, 0),
        &sibling.after.state,
    )?;
    let inserted = run(
        &default,
        &default_args(true, 513, true),
        &sibling.after.state,
    )?;
    assert_eq!(
        inserted.after.state.get_ref(),
        expected.after.state.get_ref()
    );

    let replaced = run(
        &seed,
        &seed_args(true, 513, 19, true, 91),
        &inserted.after.state,
    )?;
    let reset = run(
        &default,
        &default_args(true, 513, true),
        &replaced.after.state,
    )?;
    assert_eq!(reset.after.state.get_ref(), expected.after.state.get_ref());

    let disabled = run(
        &default,
        &default_args(true, 513, false),
        &replaced.after.state,
    )?;
    assert_eq!(disabled.after.state, replaced.after.state);
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_RECORD_MAP_KEYS_DIR"]
fn record_map_keys_preserve_strict_lookup_and_distinct_members() -> anyhow::Result<()> {
    let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_RECORD_MAP_KEYS_DIR")?);
    let load = |entry| load_entrypoint(&directory, &format!("RecordMapKeys.{entry}"));
    let (update, update_relation) = load("update")?;
    let (lookup, lookup_relation) = load("lookup")?;
    let (remove, remove_relation) = load("removeMemo")?;
    let mut state = create_state(&update, &BTreeMap::from([("memos".into(), json!([]))]))?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let key = |active, amount: u32| {
        BTreeMap::from([
            ("active".into(), json!(active)),
            ("amount".into(), json!(amount.to_string())),
        ])
    };
    let update_args = |active, amount, value: u16| {
        let mut arguments = key(active, amount);
        arguments.insert("value".into(), json!(value.to_string()));
        arguments
    };
    let remove_args = |active, amount, removing| {
        let mut arguments = key(active, amount);
        arguments.insert("removing".into(), json!(removing));
        arguments
    };
    let read = |active, amount, state: &ChargedState<Db>| -> anyhow::Result<Json> {
        let execution = prepare(&lookup, &key(active, amount), state, parameters, address)?;
        assert_eq!(
            check(&execution, &lookup_relation)?,
            execution.activity_schedule
        );
        Ok(execution.returns_json()["storedValue"].clone())
    };

    exact::refused(read(true, 513, &state), "missing map path key");
    let records = [(true, 513, 11u16), (false, 513, 22u16), (true, 514, 33u16)];
    for (active, amount, value) in records {
        let arguments = update_args(active, amount, value);
        let execution = prepare(&update, &arguments, &state, parameters, address)?;
        assert_eq!(
            check(&execution, &update_relation)?,
            execution.activity_schedule
        );
        assert_eq!(execution.returns_json()["presentBefore"], json!(false));
        assert_eq!(execution.returns_json()["presentAfter"], json!(true));
        state = execution.after.state;
    }
    for (active, amount, value) in records {
        assert_eq!(read(active, amount, &state)?, json!(value.to_string()));
    }

    let inactive_remove = prepare(
        &remove,
        &remove_args(true, 513, false),
        &state,
        parameters,
        address,
    )?;
    assert_eq!(
        check(&inactive_remove, &remove_relation)?,
        inactive_remove.activity_schedule
    );
    assert_eq!(inactive_remove.returns_json()["presentBefore"], json!(true));
    assert_eq!(inactive_remove.returns_json()["presentAfter"], json!(true));
    assert_eq!(inactive_remove.after.state, state);
    assert_eq!(read(true, 513, &inactive_remove.after.state)?, json!("11"));
    assert_eq!(read(false, 513, &inactive_remove.after.state)?, json!("22"));
    assert_eq!(read(true, 514, &inactive_remove.after.state)?, json!("33"));

    let removed = prepare(
        &remove,
        &remove_args(true, 513, true),
        &inactive_remove.after.state,
        parameters,
        address,
    )?;
    assert_eq!(
        check(&removed, &remove_relation)?,
        removed.activity_schedule
    );
    assert_eq!(removed.returns_json()["presentBefore"], json!(true));
    assert_eq!(removed.returns_json()["presentAfter"], json!(false));
    state = removed.after.state;
    exact::refused(read(true, 513, &state), "missing map path key");
    assert_eq!(read(false, 513, &state)?, json!("22"));
    assert_eq!(read(true, 514, &state)?, json!("33"));
    exact::refused(
        read(true, 65536, &state),
        "invalid input 'amount': unsigned value outside declared type",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_RECORD_MAP_COMPOSITION_DIR"]
fn record_map_composes_typed_keys_and_values() -> anyhow::Result<()> {
    let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_RECORD_MAP_COMPOSITION_DIR")?);
    let load = |entry| load_entrypoint(&directory, &format!("RecordMapComposition.{entry}"));
    let put = load("put")?;
    let lookup = load("lookup")?;
    let member = load("contains")?;
    let remove = load("deleteMemo")?;
    let mut state = create_state(&put.0, &BTreeMap::from([("receipts".into(), json!([]))]))?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let key = |active, amount: u32| {
        BTreeMap::from([
            ("active".into(), json!(active)),
            ("amount".into(), json!(amount.to_string())),
        ])
    };
    let put_args = |active, amount, accepted, code: u32| {
        let mut arguments = key(active, amount);
        arguments.insert("accepted".into(), json!(accepted));
        arguments.insert("code".into(), json!(code.to_string()));
        arguments
    };
    let run = |operation: &(Plan, CheckedCircuit),
               args: &BTreeMap<String, Json>,
               state: &ChargedState<Db>| {
        let result = prepare(&operation.0, args, state, parameters, address)?;
        assert_eq!(check(&result, &operation.1)?, result.activity_schedule);
        Ok::<_, anyhow::Error>(result)
    };
    let read = |active, amount, state: &ChargedState<Db>| -> anyhow::Result<(Json, Json)> {
        let returns = run(&lookup, &key(active, amount), state)?.returns_json();
        Ok((
            returns["storedAccepted"].clone(),
            returns["storedCode"].clone(),
        ))
    };
    assert_eq!(
        run(&member, &key(true, 513), &state)?.returns_json()["isFound"],
        json!(false)
    );
    for (active, accepted, code) in [(true, false, 7), (false, false, 22), (true, true, 41)] {
        state = run(&put, &put_args(active, 513, accepted, code), &state)?
            .after
            .state;
        assert_eq!(
            read(active, 513, &state)?,
            (json!(accepted), json!(code.to_string()))
        );
    }
    for (active, amount, present) in [(true, 513, true), (false, 513, true), (true, 514, false)] {
        let result = run(&member, &key(active, amount), &state)?;
        assert_eq!(result.returns_json()["isFound"], json!(present));
    }
    let StateValue::Array(slots) = state.get_ref() else {
        anyhow::bail!("expected a state array");
    };
    let Some(StateValue::Map(entries)) = slots.get(0) else {
        anyhow::bail!("expected a Map of records");
    };
    assert_eq!(entries.size(), 2);
    let removed = run(&remove, &key(true, 513), &state)?;
    assert_eq!(removed.returns_json()["presentBefore"], json!(true));
    assert_eq!(removed.returns_json()["presentAfter"], json!(false));
    state = removed.after.state;
    exact::refused(read(true, 513, &state), "missing map path key");
    assert_eq!(read(false, 513, &state)?, (json!(false), json!("22")));
    exact::refused(
        run(&put, &put_args(true, 65536, false, 7), &state),
        "invalid input 'amount': unsigned value outside declared type",
    );
    exact::refused(
        run(&put, &put_args(true, 513, false, 65536), &state),
        "invalid input 'code': unsigned value outside declared type",
    );
    let mut wrong_value_plan = lookup.0.clone();
    wrong_value_plan.state[0].kind["tree"]["map"][1]["composite"]["fields"]
        .as_array_mut()
        .expect("composed Map value fields")
        .swap(0, 1);
    exact::refused(
        prepare(
            &wrong_value_plan,
            &key(false, 513),
            &state,
            parameters,
            address,
        ),
        "record Map read differs from state schema",
    );
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_RECORD_MAP_COLLECTIONS_DIR"]
fn record_key_maps_report_size_and_reset_to_constructor_state() -> anyhow::Result<()> {
    let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_RECORD_MAP_COLLECTIONS_DIR")?);
    let (plan, relation) = load_entrypoint(&directory, "RecordMapCollections.update")?;
    let initial = create_state(
        &plan,
        &BTreeMap::from([("scalars".into(), json!([])), ("records".into(), json!([]))]),
    )?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let mut state = initial.clone();
    for (active, adding, clear, size) in [
        (true, false, false, 0),
        (true, true, false, 1),
        (true, true, false, 1),
        (false, true, false, 2),
        (false, false, false, 2),
        (true, false, true, 0),
    ] {
        let inputs = BTreeMap::from([
            ("active".into(), json!(active)),
            ("amount".into(), json!("513")),
            ("adding".into(), json!(adding)),
            ("clear".into(), json!(clear)),
        ]);
        let step = prepare(&plan, &inputs, &state, parameters, address)?;
        assert_eq!(check(&step, &relation)?, step.activity_schedule);
        let returns = step.returns_json();
        assert_eq!(returns["scalarSize"], json!(size.to_string()));
        assert_eq!(returns["recordSize"], json!(size.to_string()));
        assert_eq!(returns["scalarEmpty"], json!(size == 0));
        assert_eq!(returns["recordEmpty"], json!(size == 0));
        if !adding && !clear {
            assert_eq!(step.after.state.get_ref(), state.get_ref());
        }
        state = step.after.state;
    }
    assert_eq!(state.get_ref(), initial.get_ref());
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_NESTED_RECORD_MAP_DIR"]
fn nested_record_key_map_reads_inserts_and_guarded_removes() -> anyhow::Result<()> {
    let directory = std::path::PathBuf::from(std::env::var("NOCTIUM_NESTED_RECORD_MAP_DIR")?);
    let load = |entry| load_entrypoint(&directory, &format!("NestedRecordMap.{entry}"));
    let (initialize, initialize_relation) = load("initializeOwner")?;
    let (upsert, upsert_relation) = load("upsert")?;
    let (lookup, lookup_relation) = load("lookup")?;
    let (remove, remove_relation) = load("removeMemo")?;
    let mut state = create_state(&upsert, &BTreeMap::from([("memos".into(), json!([]))]))?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let owner = |byte: u8| json!({"kind":"bytes", "values":vec![byte; 32]});
    let owner_args = |owner_byte| BTreeMap::from([("owner".into(), owner(owner_byte))]);
    for owner_byte in [1, 2] {
        let step = prepare(
            &initialize,
            &owner_args(owner_byte),
            &state,
            parameters,
            address,
        )?;
        assert_eq!(
            check(&step, &initialize_relation)
                .map_err(|error| anyhow::anyhow!("initializeOwner check: {error}"))?,
            step.activity_schedule
        );
        state = step.after.state;
    }
    let key_args = |owner_byte, active, amount: u16| {
        BTreeMap::from([
            ("owner".into(), owner(owner_byte)),
            ("active".into(), json!(active)),
            ("amount".into(), json!(amount.to_string())),
        ])
    };
    for (owner_byte, active, value) in [(1, true, 11u16), (1, false, 22), (2, true, 99)] {
        let mut args = key_args(owner_byte, active, 513);
        args.insert("value".into(), json!(value.to_string()));
        let step = prepare(&upsert, &args, &state, parameters, address)?;
        assert_eq!(
            check(&step, &upsert_relation).map_err(|error| {
                anyhow::anyhow!("upsert owner={owner_byte} active={active}: {error}")
            })?,
            step.activity_schedule
        );
        let returns = step.returns_json();
        assert_eq!(returns["presentBefore"], json!(false));
        assert_eq!(returns["presentAfter"], json!(true));
        assert_eq!(returns["storedValue"], json!(value.to_string()));
        state = step.after.state;
    }

    let mut overwrite_args = key_args(1, true, 513);
    overwrite_args.insert("value".into(), json!("33"));
    let overwrite = prepare(&upsert, &overwrite_args, &state, parameters, address)?;
    assert_eq!(
        check(&overwrite, &upsert_relation)
            .map_err(|error| anyhow::anyhow!("overwrite check: {error}"))?,
        overwrite.activity_schedule
    );
    assert_eq!(overwrite.returns_json()["presentBefore"], json!(true));
    assert_eq!(overwrite.returns_json()["presentAfter"], json!(true));
    assert_eq!(overwrite.returns_json()["storedValue"], json!("33"));
    state = overwrite.after.state;

    let lookup_args = |owner_byte, active, amount: u16, should_read| {
        let mut args = key_args(owner_byte, active, amount);
        args.insert("shouldRead".into(), json!(should_read));
        args
    };
    let found = prepare(
        &lookup,
        &lookup_args(1, true, 513, true),
        &state,
        parameters,
        address,
    )?;
    assert_eq!(
        check(&found, &lookup_relation)
            .map_err(|error| anyhow::anyhow!("found lookup check: {error}"))?,
        found.activity_schedule
    );
    assert_eq!(found.returns_json()["present"], json!(true));
    assert_eq!(found.returns_json()["storedValue"], json!("33"));

    let miss_args = lookup_args(1, true, 514, false);
    let miss = prepare(&lookup, &miss_args, &state, parameters, address)?;
    assert_eq!(
        check(&miss, &lookup_relation)
            .map_err(|error| anyhow::anyhow!("missing lookup check: {error}"))?,
        miss.activity_schedule
    );
    assert_eq!(miss.returns_json()["present"], json!(false));
    assert_eq!(miss.returns_json()["storedValue"], json!("0"));
    let mut invalid_miss_args = miss_args;
    invalid_miss_args.insert("shouldRead".into(), json!(true));
    exact::refused(
        prepare(&lookup, &invalid_miss_args, &state, parameters, address),
        "missing map path key",
    );

    let mut inactive_args = key_args(1, false, 513);
    inactive_args.insert("removeIt".into(), json!(false));
    let inactive = prepare(&remove, &inactive_args, &state, parameters, address)?;
    assert_eq!(
        check(&inactive, &remove_relation)
            .map_err(|error| anyhow::anyhow!("inactive remove check: {error}"))?,
        inactive.activity_schedule
    );
    assert_eq!(inactive.returns_json()["presentBefore"], json!(true));
    assert_eq!(inactive.returns_json()["presentAfter"], json!(true));
    assert_eq!(inactive.after.state.get_ref(), state.get_ref());

    let mut active_args = key_args(1, false, 513);
    active_args.insert("removeIt".into(), json!(true));
    let removed = prepare(
        &remove,
        &active_args,
        &inactive.after.state,
        parameters,
        address,
    )?;
    assert_eq!(
        check(&removed, &remove_relation)
            .map_err(|error| anyhow::anyhow!("active remove check: {error}"))?,
        removed.activity_schedule
    );
    assert_eq!(removed.returns_json()["presentBefore"], json!(true));
    assert_eq!(removed.returns_json()["presentAfter"], json!(false));
    for (owner_byte, active, value) in [(1, true, 33u16), (2, true, 99)] {
        let step = prepare(
            &lookup,
            &lookup_args(owner_byte, active, 513, true),
            &removed.after.state,
            parameters,
            address,
        )?;
        assert_eq!(
            check(&step, &lookup_relation)
                .map_err(|error| anyhow::anyhow!("retained lookup check: {error}"))?,
            step.activity_schedule
        );
        assert_eq!(step.returns_json()["present"], json!(true));
        assert_eq!(step.returns_json()["storedValue"], json!(value.to_string()));
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_NESTED_RECORD_MAP_RECORDS_DIR"]
fn nested_record_key_map_reads_and_writes_typed_record_values() -> anyhow::Result<()> {
    let directory =
        std::path::PathBuf::from(std::env::var("NOCTIUM_NESTED_RECORD_MAP_RECORDS_DIR")?);
    let load = |entry| load_entrypoint(&directory, &format!("NestedRecordMapRecords.{entry}"));
    let (initialize, initialize_relation) = load("initializeOwner")?;
    let upsert = load("upsert")?;
    let lookup = load("lookup")?;
    let remove = load("removeMemo")?;
    let default = load("defaultMemo")?;
    let default_unconditional = load("defaultMemoUnconditional")?;
    let mut state = create_state(&upsert.0, &BTreeMap::from([("memos".into(), json!([]))]))?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let owner = |byte: u8| json!({"kind":"bytes", "values":vec![byte; 32]});
    let owner_args = |owner_byte| BTreeMap::from([("owner".into(), owner(owner_byte))]);
    for owner_byte in [1, 2] {
        let step = prepare(
            &initialize,
            &owner_args(owner_byte),
            &state,
            parameters,
            address,
        )?;
        assert_eq!(check(&step, &initialize_relation)?, step.activity_schedule);
        state = step.after.state;
    }
    let key_args = |owner_byte, active, amount: u16| {
        BTreeMap::from([
            ("owner".into(), owner(owner_byte)),
            ("active".into(), json!(active)),
            ("amount".into(), json!(amount.to_string())),
        ])
    };
    let run = |operation: &(Plan, CheckedCircuit),
               args: &BTreeMap<String, Json>,
               state: &ChargedState<Db>| {
        let execution = prepare(&operation.0, args, state, parameters, address)?;
        assert_eq!(
            check(&execution, &operation.1)?,
            execution.activity_schedule
        );
        Ok::<_, anyhow::Error>(execution)
    };

    for (owner_byte, active, accepted, code) in [
        (1, true, false, 7u16),
        (1, false, false, 22),
        (2, true, true, 99),
    ] {
        let mut args = key_args(owner_byte, active, 513);
        args.insert("accepted".into(), json!(accepted));
        args.insert("code".into(), json!(code.to_string()));
        let step = run(&upsert, &args, &state)?;
        let returns = step.returns_json();
        assert_eq!(returns["presentBefore"], json!(false));
        assert_eq!(returns["presentAfter"], json!(true));
        assert_eq!(returns["storedAccepted"], json!(accepted));
        assert_eq!(returns["storedCode"], json!(code.to_string()));
        state = step.after.state;
    }

    let mut overwrite_args = key_args(1, true, 513);
    overwrite_args.insert("accepted".into(), json!(true));
    overwrite_args.insert("code".into(), json!("41"));
    let overwrite = run(&upsert, &overwrite_args, &state)?;
    assert_eq!(overwrite.returns_json()["presentBefore"], json!(true));
    assert_eq!(overwrite.returns_json()["presentAfter"], json!(true));
    assert_eq!(overwrite.returns_json()["storedAccepted"], json!(true));
    assert_eq!(overwrite.returns_json()["storedCode"], json!("41"));
    state = overwrite.after.state;

    let lookup_args = |owner_byte, active, amount: u16, should_read| {
        let mut args = key_args(owner_byte, active, amount);
        args.insert("shouldRead".into(), json!(should_read));
        args
    };
    let default_args = |owner_byte, active, amount: u16, should_default| {
        let mut args = key_args(owner_byte, active, amount);
        args.insert("shouldDefault".into(), json!(should_default));
        args
    };
    for (owner_byte, active, accepted, code) in [
        (1, true, true, 41u16),
        (1, false, false, 22),
        (2, true, true, 99),
    ] {
        let step = run(&lookup, &lookup_args(owner_byte, active, 513, true), &state)?;
        assert_eq!(step.returns_json()["present"], json!(true));
        assert_eq!(step.returns_json()["storedAccepted"], json!(accepted));
        assert_eq!(step.returns_json()["storedCode"], json!(code.to_string()));
    }
    let default_state = state.clone();

    let mut remove_args = key_args(1, false, 513);
    remove_args.insert("removeIt".into(), json!(true));
    let removed = run(&remove, &remove_args, &state)?;
    assert_eq!(removed.returns_json()["presentBefore"], json!(true));
    assert_eq!(removed.returns_json()["presentAfter"], json!(false));
    state = removed.after.state;
    let absent = run(&lookup, &lookup_args(1, false, 513, false), &state)?;
    assert_eq!(absent.returns_json()["present"], json!(false));
    assert_eq!(absent.returns_json()["storedAccepted"], json!(false));
    assert_eq!(absent.returns_json()["storedCode"], json!("0"));
    for (owner_byte, accepted, code) in [(1, true, 41u16), (2, true, 99)] {
        let retained = run(&lookup, &lookup_args(owner_byte, true, 513, true), &state)?;
        assert_eq!(retained.returns_json()["present"], json!(true));
        assert_eq!(retained.returns_json()["storedAccepted"], json!(accepted));
        assert_eq!(
            retained.returns_json()["storedCode"],
            json!(code.to_string())
        );
    }

    let miss = lookup_args(1, true, 514, false);
    let absent = run(&lookup, &miss, &state)?;
    assert_eq!(absent.returns_json()["present"], json!(false));
    assert_eq!(absent.returns_json()["storedAccepted"], json!(false));
    assert_eq!(absent.returns_json()["storedCode"], json!("0"));
    let mut invalid_miss = miss;
    invalid_miss.insert("shouldRead".into(), json!(true));
    exact::refused(
        prepare(&lookup.0, &invalid_miss, &state, parameters, address),
        "missing map path key",
    );

    let inactive_default = run(&default, &default_args(1, true, 513, false), &default_state)?;
    assert_eq!(
        inactive_default.after.state.get_ref(),
        default_state.get_ref()
    );
    assert_eq!(
        inactive_default.returns_json()["presentBefore"],
        json!(true)
    );
    assert_eq!(inactive_default.returns_json()["presentAfter"], json!(true));
    assert_eq!(
        inactive_default.returns_json()["storedAccepted"],
        json!(true)
    );
    assert_eq!(inactive_default.returns_json()["storedCode"], json!("41"));
    assert_eq!(inactive_default.returns_json()["bucketSize"], json!("2"));

    let cleared = run(
        &default,
        &default_args(1, true, 513, true),
        &inactive_default.after.state,
    )?;
    let mut clear_args = key_args(1, true, 513);
    clear_args.insert("accepted".into(), json!(false));
    clear_args.insert("code".into(), json!("0"));
    let expected_cleared = run(&upsert, &clear_args, &inactive_default.after.state)?;
    assert_eq!(
        cleared.after.state.get_ref(),
        expected_cleared.after.state.get_ref()
    );
    assert_eq!(cleared.returns_json()["presentBefore"], json!(true));
    assert_eq!(cleared.returns_json()["presentAfter"], json!(true));
    assert_eq!(cleared.returns_json()["storedAccepted"], json!(false));
    assert_eq!(cleared.returns_json()["storedCode"], json!("0"));
    assert_eq!(cleared.returns_json()["bucketSize"], json!("2"));

    let missing = run(
        &default,
        &default_args(1, true, 514, true),
        &cleared.after.state,
    )?;
    let mut insert_args = key_args(1, true, 514);
    insert_args.insert("accepted".into(), json!(false));
    insert_args.insert("code".into(), json!("0"));
    let expected_inserted = run(&upsert, &insert_args, &cleared.after.state)?;
    assert_eq!(
        missing.after.state.get_ref(),
        expected_inserted.after.state.get_ref()
    );
    assert_eq!(missing.returns_json()["presentBefore"], json!(false));
    assert_eq!(missing.returns_json()["presentAfter"], json!(true));
    assert_eq!(missing.returns_json()["storedAccepted"], json!(false));
    assert_eq!(missing.returns_json()["storedCode"], json!("0"));
    assert_eq!(missing.returns_json()["bucketSize"], json!("3"));

    let mut unconditional_args = key_args(2, true, 514);
    let unconditional = run(
        &default_unconditional,
        &unconditional_args,
        &missing.after.state,
    )?;
    unconditional_args.insert("accepted".into(), json!(false));
    unconditional_args.insert("code".into(), json!("0"));
    let expected_unconditional = run(&upsert, &unconditional_args, &missing.after.state)?;
    assert_eq!(
        unconditional.after.state.get_ref(),
        expected_unconditional.after.state.get_ref()
    );
    assert_eq!(unconditional.returns_json()["presentBefore"], json!(false));
    assert_eq!(unconditional.returns_json()["presentAfter"], json!(true));
    assert_eq!(unconditional.returns_json()["storedAccepted"], json!(false));
    assert_eq!(unconditional.returns_json()["storedCode"], json!("0"));
    assert_eq!(unconditional.returns_json()["bucketSize"], json!("2"));

    for (owner_byte, active, amount, accepted, code) in [
        (1, true, 513, false, 0u16),
        (1, false, 513, false, 22),
        (1, true, 514, false, 0),
        (2, true, 513, true, 99),
        (2, true, 514, false, 0),
    ] {
        let retained = run(
            &lookup,
            &lookup_args(owner_byte, active, amount, true),
            &unconditional.after.state,
        )?;
        assert_eq!(retained.returns_json()["present"], json!(true));
        assert_eq!(retained.returns_json()["storedAccepted"], json!(accepted));
        assert_eq!(
            retained.returns_json()["storedCode"],
            json!(code.to_string())
        );
    }
    Ok(())
}

#[test]
fn structured_helper_binds_guarded_bytes32_map_effects_and_returns() {
    let plan: Plan = serde_json::from_str(PLAN).expect("source map plan parses");
    let circuit = load_circuit(CIRCUIT).expect("source ZKIR parses");
    let initial = create_state(&plan, &BTreeMap::from([("balances".into(), json!([]))]))
        .expect("empty balances map creates");
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let account = [0x42; 32];

    let disabled_empty = prepare(
        &plan,
        &inputs(false, &account, 8),
        &initial,
        params,
        address,
    )
    .expect("disabled call skips narrowing and map writes");
    check(&disabled_empty, &circuit).expect("disabled call relation checks");
    assert_eq!(disabled_empty.after.state, initial);
    assert_balance(&disabled_empty.after.state, &account, None, 0);
    assert_result(&disabled_empty, 0);

    let first = prepare(&plan, &inputs(true, &account, 7), &initial, params, address)
        .expect("active call inserts a missing balance");
    check(&first, &circuit).expect("insert call relation checks");
    assert_balance(&first.after.state, &account, Some("7"), 1);
    assert_result(&first, 7);

    let second = prepare(
        &plan,
        &inputs(true, &account, 2),
        &first.after.state,
        params,
        address,
    )
    .expect("active call reads and increments an existing balance");
    check(&second, &circuit).expect("increment call relation checks");
    assert_balance(&second.after.state, &account, Some("9"), 1);
    assert_result(&second, 9);

    let disabled_existing = prepare(
        &plan,
        &inputs(false, &account, 8),
        &second.after.state,
        params,
        address,
    )
    .expect("disabled call preserves an existing balance");
    check(&disabled_existing, &circuit).expect("disabled existing call relation checks");
    assert_eq!(disabled_existing.after.state, second.after.state);
    assert_balance(&disabled_existing.after.state, &account, Some("9"), 1);
    assert_result(&disabled_existing, 9);

    refused(
        prepare(
            &plan,
            &inputs(true, &account, 8),
            &second.after.state,
            params,
            address,
        ),
        "unsigned value outside declared type",
    );

    // Only the guard and the reads of the active branch differ from the disabled call.
    let [active, disabled] = [true, false].map(|enabled| {
        let inputs = inputs(enabled, &account, 7);
        let call = prepare(&plan, &inputs, &second.after.state, params, address)
            .expect("call prepares for guard tampering");
        check(&call, &circuit).expect("call relation checks");
        call.preimage
    });
    assert_eq!(active.private_transcript, [Fr::from(1u64)]);
    let mut altered_guard = disabled;
    altered_guard.private_transcript = active.private_transcript.clone();
    altered_guard.public_transcript_outputs = active.public_transcript_outputs.clone();
    refused(
        altered_guard.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );
}

#[test]
#[ignore = "requires fresh NestedRecordMapDefaults outputs in NOCTIUM_NESTED_RECORD_MAP_DEFAULTS_DIR"]
fn nested_record_map_defaults_insert_replace_and_preserve_siblings() -> anyhow::Result<()> {
    let directory =
        std::path::PathBuf::from(std::env::var("NOCTIUM_NESTED_RECORD_MAP_DEFAULTS_DIR")?);
    let load = |entry| load_entrypoint(&directory, &format!("NestedRecordMapDefaults.{entry}"));
    let initialize = load("initializeOwner")?;
    let seed = load("seedMemo")?;
    let default = load("defaultMemo")?;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let owner = |byte: u8| json!({"kind": "bytes", "values": vec![byte; 32]});
    let key_args = |owner_byte, active, amount: u16| {
        BTreeMap::from([
            ("owner".into(), owner(owner_byte)),
            ("active".into(), json!(active)),
            ("amount".into(), json!(amount.to_string())),
        ])
    };
    let seed_args = |owner_byte, active, amount, value: u16| {
        let mut inputs = key_args(owner_byte, active, amount);
        inputs.insert("value".into(), json!(value.to_string()));
        inputs
    };
    let default_args = |owner_byte, active, amount, enabled| {
        let mut inputs = key_args(owner_byte, active, amount);
        inputs.insert("enabled".into(), json!(enabled));
        inputs
    };
    let run = |entry: &(Plan, CheckedCircuit),
               inputs: &BTreeMap<String, Json>,
               state: &ChargedState<Db>| {
        let execution = prepare(&entry.0, inputs, state, parameters, address)?;
        assert_eq!(check(&execution, &entry.1)?, execution.activity_schedule);
        Ok::<_, anyhow::Error>(execution)
    };

    let mut state = create_state(
        &initialize.0,
        &BTreeMap::from([("memos".into(), json!([]))]),
    )?;
    for owner_byte in [1, 2] {
        let inputs = BTreeMap::from([("owner".into(), owner(owner_byte))]);
        state = run(&initialize, &inputs, &state)?.after.state;
    }
    for (owner_byte, active, value) in [(1, true, 11), (1, false, 22), (2, true, 99)] {
        state = run(&seed, &seed_args(owner_byte, active, 513, value), &state)?
            .after
            .state;
    }

    let inactive = run(&default, &default_args(1, false, 513, false), &state)?;
    assert_eq!(inactive.after.state, state);
    assert_eq!(inactive.returns_json()["bucketSize"], json!("2"));

    let inserted = run(&default, &default_args(1, true, 514, true), &state)?;
    let expected_inserted = run(&seed, &seed_args(1, true, 514, 0), &state)?;
    assert_eq!(
        inserted.after.state.get_ref(),
        expected_inserted.after.state.get_ref()
    );
    assert_eq!(inserted.returns_json()["presentBefore"], json!(false));
    assert_eq!(inserted.returns_json()["presentAfter"], json!(true));
    assert_eq!(inserted.returns_json()["chosenValue"], json!("0"));
    assert_eq!(inserted.returns_json()["bucketSize"], json!("3"));

    let replaced = run(
        &default,
        &default_args(1, true, 513, true),
        &inserted.after.state,
    )?;
    let expected_replaced = run(&seed, &seed_args(1, true, 513, 0), &inserted.after.state)?;
    assert_eq!(
        replaced.after.state.get_ref(),
        expected_replaced.after.state.get_ref()
    );
    assert_eq!(replaced.returns_json()["presentBefore"], json!(true));
    assert_eq!(replaced.returns_json()["presentAfter"], json!(true));
    assert_eq!(replaced.returns_json()["chosenValue"], json!("0"));
    assert_eq!(replaced.returns_json()["bucketSize"], json!("3"));
    Ok(())
}
