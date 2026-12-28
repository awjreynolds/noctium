use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Db, Expr, Plan, check, construct_state,
    constructor::{ConstructorAction, ConstructorStep},
    prepare,
    load_circuit,
};
use onchain_runtime::state::ChargedState;
use serde_json::json;
use std::{collections::BTreeMap, fs::File, path::PathBuf};

fn actions(plan: &mut Plan) -> &mut [ConstructorAction] {
    &mut plan.constructor.as_mut().unwrap().actions
}

fn record_plan(plan: &Plan) -> Plan {
    let mut record = plan.clone();
    let ConstructorAction::Step {
        effect: ConstructorStep::PushFront { state, value },
        guard,
    } = &actions(&mut record)[1]
    else {
        panic!("expected scalar push")
    };
    let push = ConstructorAction::PushRecordList {
        state: state.clone(),
        fields: vec![value.clone()],
        guard: guard.clone(),
    };
    actions(&mut record)[1] = push;
    let items = record.state.iter_mut().find(|s| s.name == "items").unwrap();
    items.sealed = false;
    items.kind = json!({"tree":{"list":{"composite":{
        "id":"Item", "fields":[{"name":"first","type":"Native"}]
    }}}});
    record
}

fn counter_and_push(
    plan: &mut Plan,
) -> (&mut Expr, &mut Option<Expr>, &mut Expr, &mut Option<Expr>) {
    let [
        ConstructorAction::CounterIncrement {
            amount,
            guard: counter,
            ..
        },
        ConstructorAction::Step {
            effect: ConstructorStep::PushFront { value, .. },
            guard: list,
        },
    ] = actions(plan)
    else {
        panic!("expected ordered increment and push")
    };
    (amount, counter, value, list)
}

#[test]
#[ignore = "requires fresh artifacts in NOCTIUM_GUARDED_CONSTRUCTOR_LIST_COUNTER_DIR"]
fn guarded_constructor_counter_and_list_match_native_readback() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_GUARDED_CONSTRUCTOR_LIST_COUNTER_DIR")
            .expect("NOCTIUM_GUARDED_CONSTRUCTOR_LIST_COUNTER_DIR"),
    );
    let stem = "GuardedConstructorListCounter.readBack";
    let mut plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation = load_circuit(File::open(directory.join(format!("{stem}.zkir")))?)?;
    let (_, counter, _, list) = counter_and_push(&mut plan);
    assert!(counter.is_some() && list.is_some());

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

    for route in [&plan, &record_plan(&plan)] {
        for enabled in [false, true] {
            let initial = construct_state(route, &constructor_arguments(enabled))?;
            read_and_check(&initial, enabled)?;
        }
    }

    let mut unguarded = plan.clone();
    let (_, counter, _, list) = counter_and_push(&mut unguarded);
    *counter = None;
    *list = None;
    for route in [&unguarded, &record_plan(&unguarded)] {
        let state = construct_state(route, &constructor_arguments(false))?;
        read_and_check(&state, true)?;
    }

    let reference = |name: &str| Expr::Reference { name: name.into() };
    let mut bad_counter = plan.clone();
    *counter_and_push(&mut bad_counter).0 = reference("missingAmount");
    let mut bad_list = plan.clone();
    *counter_and_push(&mut bad_list).2 = reference("missingFirst");
    for (invalid, missing) in [(&bad_counter, "missingAmount"), (&bad_list, "missingFirst")] {
        for route in [invalid, &record_plan(invalid)] {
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
    *counter_and_push(&mut bad_counter).1 = Some(reference("amount"));
    *counter_and_push(&mut bad_list).3 = Some(reference("amount"));
    for (invalid, error) in [
        (
            &bad_counter,
            "constructor Counter increment guard must be Bool",
        ),
        (&bad_list, "constructor List push guard must be Bool"),
    ] {
        for route in [invalid, &record_plan(invalid)] {
            let failure = construct_state(route, &constructor_arguments(false)).unwrap_err();
            assert_eq!(failure.to_string(), error);
        }
    }
    Ok(())
}
