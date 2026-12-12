#![cfg(feature = "zkir-321")]

use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Db, Expr, Plan, check, construct_state, constructor::ConstructorAction, prepare, zkir::IrSource,
};
use onchain_runtime::state::ChargedState;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};

// Ordered pushes use record Lists. A single Native field has the same storage
// layout as the emitted scalar List, so both routes use the original readback.
fn ordered_plan(grouped: &Plan) -> Plan {
    let mut ordered = grouped.clone();
    let constructor = ordered.constructor.as_mut().unwrap();
    let increment = constructor.counter_increments.pop().unwrap();
    let push = constructor.list_pushes.pop().unwrap();
    let items = ordered
        .state
        .iter_mut()
        .find(|s| s.name == push.state)
        .unwrap();
    // The sealed List constructor accepts scalar elements only.
    items.sealed = false;
    items.kind = json!({"tree":{"list":{"composite":{
        "id":"Item", "fields":[{"name":"first","type":"Native"}]
    }}}});
    constructor.actions = vec![
        ConstructorAction::CounterIncrement {
            state: increment.state,
            amount: increment.amount,
            guard: increment.guard,
        },
        ConstructorAction::PushRecordList {
            state: push.state,
            fields: vec![push.value],
            guard: push.guard,
        },
    ];
    ordered
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_GUARDED_CONSTRUCTOR_LIST_COUNTER_DIR"]
fn guarded_constructor_counter_and_list_match_native_readback() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_GUARDED_CONSTRUCTOR_LIST_COUNTER_DIR")
            .expect("NOCTIUM_GUARDED_CONSTRUCTOR_LIST_COUNTER_DIR"),
    );
    let stem = "GuardedConstructorListCounter.readBack";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = IrSource::load(File::open(directory.join(format!("{stem}.zkir")))?)?;
    let constructor = plan.constructor.as_ref().expect("constructor metadata");
    assert_eq!(constructor.counter_increments.len(), 1);
    assert!(constructor.counter_increments[0].guard.is_some());
    assert_eq!(constructor.list_pushes.len(), 1);
    assert!(constructor.list_pushes[0].guard.is_some());

    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let entry_inputs = BTreeMap::new();
    let constructor_arguments = |enabled| {
        BTreeMap::from([
            ("enabled".into(), json!(enabled)),
            ("amount".into(), json!("1234")),
            ("first".into(), json!("42")),
        ])
    };
    let read_and_check = |state: &ChargedState<Db>, enabled: bool| -> anyhow::Result<()> {
        let execution = prepare(&plan, &entry_inputs, state, parameters, address)?;
        assert_eq!(check(&execution, &relation)?, execution.activity_schedule);
        let returns = execution.returns_json();
        assert_eq!(
            returns["amountRead"],
            json!(if enabled { "1234" } else { "0" })
        );
        assert_eq!(
            returns["lengthRead"],
            json!(if enabled { "1" } else { "0" })
        );
        assert_eq!(returns["head"]["kind"], json!("struct"));
        assert_eq!(
            returns["head"]["fields"],
            json!([
                {"name": "is_some", "value": {"kind": "bool", "value": enabled}},
                {"name": "value", "value": {"kind": "native", "value": if enabled { "42" } else { "0" }}}
            ])
        );
        assert_eq!(execution.after.state.get_ref(), state.get_ref());
        Ok(())
    };

    for route in [&plan, &ordered_plan(&plan)] {
        for enabled in [false, true] {
            let initial = construct_state(route, &constructor_arguments(enabled))?;
            read_and_check(&initial, enabled)?;
        }
    }

    let mut unguarded = plan.clone();
    let constructor = unguarded.constructor.as_mut().unwrap();
    constructor.counter_increments[0].guard = None;
    constructor.list_pushes[0].guard = None;
    for route in [&unguarded, &ordered_plan(&unguarded)] {
        let state = construct_state(route, &constructor_arguments(false))?;
        read_and_check(&state, true)?;
    }

    let reference = |name: &str| Expr::Reference { name: name.into() };
    let mut bad_counter = plan.clone();
    bad_counter.constructor.as_mut().unwrap().counter_increments[0].amount =
        reference("missingAmount");
    let mut bad_list = plan.clone();
    bad_list.constructor.as_mut().unwrap().list_pushes[0].value = reference("missingFirst");
    for (invalid, missing) in [(&bad_counter, "missingAmount"), (&bad_list, "missingFirst")] {
        for route in [invalid, &ordered_plan(invalid)] {
            let disabled = construct_state(route, &constructor_arguments(false))?;
            read_and_check(&disabled, false)?;
            let failure = construct_state(route, &constructor_arguments(true)).unwrap_err();
            assert_eq!(
                failure.to_string(),
                format!("unbound reference '{missing}'")
            );
        }
    }

    // A malformed guard must reject before evaluating the missing value.
    bad_counter.constructor.as_mut().unwrap().counter_increments[0].guard =
        Some(reference("amount"));
    bad_list.constructor.as_mut().unwrap().list_pushes[0].guard = Some(reference("amount"));
    for (invalid, error) in [
        (
            &bad_counter,
            "constructor Counter increment guard must be Bool",
        ),
        (&bad_list, "constructor List push guard must be Bool"),
    ] {
        for route in [invalid, &ordered_plan(invalid)] {
            let failure = construct_state(route, &constructor_arguments(false)).unwrap_err();
            assert_eq!(failure.to_string(), error);
        }
    }
    Ok(())
}
