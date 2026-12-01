#![cfg(feature = "zkir-321")]

use anyhow::{Context, Result};
use base_crypto::fab::{AlignedValue, Alignment, AlignmentAtom, Value as FabValue, ValueAtom};
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Db, Expr, Plan, check, create_state, prepare, zkir::IrSource};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::Path};

fn fixture(directory: &Path, entry: &str) -> Result<(Plan, IrSource)> {
    let stem = format!("DeepOpaqueBytesList.{entry}");
    let plan = serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    Ok((plan, circuit))
}

fn inputs(owner: u8, group: u8, bytes: Option<&[u8]>) -> BTreeMap<String, Json> {
    let owner_key = [owner; 32];
    let group_key = [group; 32];
    let mut inputs = BTreeMap::from([
        ("owner".into(), json!({"kind":"bytes", "values":owner_key})),
        ("group".into(), json!({"kind":"bytes", "values":group_key})),
    ]);
    if let Some(bytes) = bytes {
        inputs.insert(
            "bytes".into(),
            json!({"kind":"opaqueBytes", "values":bytes}),
        );
    }
    inputs
}

fn list_at(state: &ChargedState<Db>, owner: u8, group: u8) -> StateValue<Db> {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected native state slots");
    };
    let StateValue::Map(owners) = root.get(0).expect("payloads Map slot") else {
        panic!("expected an owner Map");
    };
    let owner_value = owners
        .get(&AlignedValue::from([owner; 32]))
        .expect("owner exists");
    let StateValue::Map(groups) = &*owner_value else {
        panic!("expected a group Map");
    };
    (*groups
        .get(&AlignedValue::from([group; 32]))
        .expect("group exists"))
    .clone()
}

fn assert_compress_list(mut list: &StateValue<Db>, items: &[Vec<u8>]) {
    for bytes in items {
        let StateValue::Array(node) = list else {
            panic!("expected a native List node");
        };
        let StateValue::Cell(head) = node.get(0).expect("List head slot") else {
            panic!("expected a standalone FAB cell for each present item");
        };
        let compress = AlignedValue::new(
            FabValue(vec![ValueAtom::from(bytes.as_slice())]),
            Alignment::singleton(AlignmentAtom::Compress),
        )
        .expect("canonical opaque Compress value");
        assert_eq!(**head, compress);
        list = node.get(1).expect("List tail slot");
    }
    let StateValue::Array(empty) = list else {
        panic!("expected the empty List sentinel");
    };
    assert!(matches!(empty.get(0), Some(StateValue::Null)));
    assert!(matches!(empty.get(1), Some(StateValue::Null)));
}

#[test]
#[ignore = "requires fresh DeepOpaqueBytesList artifacts and the pinned Compact oracle"]
fn deep_opaque_bytes_list_matches_compact_and_preserves_the_sibling_group() -> Result<()> {
    let directory = env::var("NOCTIUM_DEEP_OPAQUE_BYTES_LIST_DIR")?;
    let oracle: Json = serde_json::from_slice(&fs::read(env::var(
        "NOCTIUM_DEEP_OPAQUE_BYTES_LIST_COMPACT",
    )?)?)?;
    assert!(
        oracle["compact"]
            .as_str()
            .context("Compact compiler identity")?
            .starts_with("0.36.1 (7fa3a117c")
    );
    assert_eq!(oracle["runtime"], "0.21.0");
    let directory = Path::new(&directory);
    let (clear, clear_circuit) = fixture(directory, "clear")?;
    let (push, push_circuit) = fixture(directory, "push")?;
    let (inspect, inspect_circuit) = fixture(directory, "inspect")?;
    let (pop, pop_circuit) = fixture(directory, "pop")?;

    let owner = 0x61;
    let selected = 0x62;
    let sibling = 0x63;
    let missing_owner = 0x64;
    let missing_group = 0x65;
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let initial = create_state(&clear, &BTreeMap::from([("payloads".into(), json!([]))]))?;
    let run = |plan: &Plan,
               circuit: &IrSource,
               values: &BTreeMap<String, Json>,
               state: &ChargedState<Db>| {
        let execution = prepare(plan, values, state, parameters, address)
            .expect("native List operation prepares");
        check(&execution, circuit).expect("native List relation checks");
        execution
    };

    let selected_path = inputs(owner, selected, None);
    let sibling_path = inputs(owner, sibling, None);
    let selected_clear = run(&clear, &clear_circuit, &selected_path, &initial);
    for (flag, path, state) in [
        (
            "missingOwnerRejected",
            inputs(missing_owner, selected, None),
            &initial,
        ),
        (
            "missingGroupRejected",
            inputs(owner, missing_group, None),
            &selected_clear.after.state,
        ),
    ] {
        assert_eq!(oracle[flag], true);
        assert!(
            prepare(&inspect, &path, state, parameters, address).is_err(),
            "{flag}"
        );
    }

    let sibling_clear = run(
        &clear,
        &clear_circuit,
        &sibling_path,
        &selected_clear.after.state,
    );
    let seeded = run(
        &push,
        &push_circuit,
        &inputs(owner, sibling, Some(&[0x80, 0, 0xfe])),
        &sibling_clear.after.state,
    );
    let empty = run(
        &push,
        &push_circuit,
        &inputs(owner, selected, Some(&[])),
        &seeded.after.state,
    );
    let binary = run(
        &push,
        &push_circuit,
        &inputs(owner, selected, Some(&[0, 0xff])),
        &empty.after.state,
    );
    let first_pop = run(&pop, &pop_circuit, &selected_path, &binary.after.state);
    let final_pop = run(&pop, &pop_circuit, &selected_path, &first_pop.after.state);

    let sibling_list = list_at(&seeded.after.state, owner, sibling);
    for (stage, state) in [
        ("afterClear", &seeded.after.state),
        ("afterEmptyPush", &empty.after.state),
        ("afterBinaryPush", &binary.after.state),
        ("afterFirstPop", &first_pop.after.state),
        ("afterFinalPop", &final_pop.after.state),
    ] {
        assert_eq!(list_at(state, owner, sibling), sibling_list, "{stage}");
        for (group, label, path) in [
            (selected, "selected", &selected_path),
            (sibling, "sibling", &sibling_path),
        ] {
            let expected = &oracle[stage][label];
            let items: Vec<Vec<u8>> = serde_json::from_value(expected["items"].clone())?;
            assert_compress_list(&list_at(state, owner, group), &items);

            let head = run(&inspect, &inspect_circuit, path, state);
            assert_eq!(
                head.after.state.get_ref(),
                state.get_ref(),
                "{stage}.{label}"
            );
            assert_eq!(
                head.returns_json()["bytesHead"],
                json!({
                    "kind":"struct",
                    "id":"DeepOpaqueBytesList.MaybeOpaqueBytes",
                    "fields":[
                        {"name":"is_some", "value":{"kind":"bool", "value":expected["is_some"]}},
                        {"name":"value", "value":{"kind":"opaqueBytes", "values":expected["value"]}},
                    ],
                }),
                "{stage}.{label}",
            );
        }
    }

    let mut changed_inspect = inspect.clone();
    changed_inspect
        .returns
        .iter_mut()
        .find(|output| output.name == "bytesHead_value")
        .context("typed head payload is a bound return")?
        .expression = Expr::OpaqueEmpty {
        ty: "OpaqueBytes".into(),
    };
    let changed = prepare(
        &changed_inspect,
        &selected_path,
        &binary.after.state,
        parameters,
        address,
    )?;
    assert_eq!(
        changed.returns_json()["bytesHead"]["fields"][1]["value"]["values"],
        json!([])
    );
    assert!(
        check(&changed, &inspect_circuit).is_err(),
        "a substituted head payload must reject"
    );
    Ok(())
}
