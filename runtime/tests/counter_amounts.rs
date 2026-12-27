#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    Db, Expr, ImmediateAmount, Instruction, Plan, check, create_state, prepare, zkir::IrSource,
};
use onchain_runtime::{
    ops::Op,
    state::{ChargedState, ContractState, StateValue},
};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use serialize::tagged_serialize;
use std::{
    collections::BTreeMap,
    env,
    path::{Path, PathBuf},
};
use storage::{arena::Sp, storage::HashMap};

fn artifacts() -> PathBuf {
    env::var_os("NOCTIUM_COUNTER_AMOUNTS_DIR")
        .map(PathBuf::from)
        .expect("set fresh outputs in NOCTIUM_COUNTER_AMOUNTS_DIR")
}

fn fixture(directory: &Path, entry: &str) -> (Plan, IrSource) {
    let stem = format!("CounterAmounts.{entry}");
    let plan = serde_json::from_slice(
        &std::fs::read(directory.join(format!("{stem}.impact.json"))).unwrap(),
    )
    .unwrap();
    let circuit = IrSource::load(
        std::fs::read(directory.join(format!("{stem}.zkir")))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    (plan, circuit)
}

fn inputs(
    plan: &Plan,
    owner: u8,
    spender: u8,
    amount: u64,
    enabled: bool,
) -> BTreeMap<String, Json> {
    plan.circuit
        .inputs
        .iter()
        .map(|input| {
            let value = match input.name.as_str() {
                "owner" => json!({"kind":"bytes", "values":vec![owner; 32]}),
                "spender" => json!({"kind":"bytes", "values":vec![spender; 32]}),
                "amount" => json!(amount.to_string()),
                "enabled" => json!(enabled),
                other => panic!("unexpected input {other}"),
            };
            (input.name.clone(), value)
        })
        .collect()
}

fn total(state: &ChargedState<Db>) -> AlignedValue {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected contract state array")
    };
    let StateValue::Cell(value) = slots.get(0).unwrap() else {
        panic!("expected standalone Counter cell")
    };
    (**value).clone()
}

fn epoch(state: &ChargedState<Db>, owner: u8, spender: u8) -> AlignedValue {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected contract state array")
    };
    let StateValue::Map(owners) = slots.get(1).unwrap() else {
        panic!("expected owner map")
    };
    let owner_key: AlignedValue = [owner; 32].into();
    let StateValue::Map(spenders) = &*owners.get(&owner_key).unwrap() else {
        panic!("expected spender map")
    };
    let spender_key: AlignedValue = [spender; 32].into();
    let StateValue::Cell(value) = &*spenders.get(&spender_key).unwrap() else {
        panic!("expected nested Counter cell")
    };
    (**value).clone()
}

fn assert_amount_immediate(execution: &noctium_runtime::Execution, amount: u64, subtract: bool) {
    let immediates = execution
        .program
        .iter()
        .filter(|operation| match (operation, subtract) {
            (Op::Addi { immediate }, false) | (Op::Subi { immediate }, true) => {
                *immediate == amount as u32
            }
            _ => false,
        })
        .count();
    assert_eq!(immediates, 2, "one native immediate per Counter update");
    let counter_updates = execution
        .program
        .iter()
        .filter(|operation| matches!(operation, Op::Addi { .. } | Op::Subi { .. }))
        .count();
    assert_eq!(
        counter_updates, 2,
        "each source update uses one native opcode"
    );
}

#[test]
#[ignore = "requires fresh CounterAmounts ledger outputs in NOCTIUM_COUNTER_AMOUNTS_DIR"]
fn counter_amounts_bind_dynamic_u16_updates_on_standalone_and_nested_paths() {
    let directory = artifacts();
    let (apply, apply_circuit) = fixture(&directory, "apply");
    let (reduce, reduce_circuit) = fixture(&directory, "reduce");
    let (guarded, guarded_circuit) = fixture(&directory, "guarded");
    let initial = create_state(
        &apply,
        &BTreeMap::from([("total".into(), json!("10")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    let mut state = initial.clone();
    for (entry, circuit, subtract, amount, expected_total, expected_epoch) in [
        ("apply", &apply_circuit, false, 0u64, 10u64, 0u64),
        ("apply", &apply_circuit, false, 3u64, 13u64, 3u64),
        ("reduce", &reduce_circuit, true, 2u64, 11u64, 1u64),
    ] {
        let plan = match entry {
            "apply" => &apply,
            "reduce" => &reduce,
            _ => unreachable!(),
        };
        let before = state.clone();
        let execution = prepare(
            plan,
            &inputs(plan, 4, 7, amount, true),
            &before,
            parameters,
            address,
        )
        .unwrap();
        check(&execution, circuit).unwrap();
        assert_amount_immediate(&execution, amount, subtract);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("totalValue".into(), json!(expected_total.to_string())),
                ("epochValue".into(), json!(expected_epoch.to_string())),
            ])
        );
        state = execution.after.state;
        assert_eq!(total(&state), AlignedValue::from(expected_total));
        assert_eq!(epoch(&state, 4, 7), AlignedValue::from(expected_epoch));

        if amount == 3 {
            let mut tampered = apply.clone();
            let amount = tampered
                .operations
                .iter_mut()
                .find_map(|operation| match operation {
                    Instruction::AddImmediate { amount } => Some(amount),
                    _ => None,
                })
                .expect("source plan has a standalone increment");
            *amount = ImmediateAmount::Expression(Expr::Uint {
                maximum: u16::MAX.to_string(),
                value: "4".into(),
            });
            let dishonest = prepare(
                &tampered,
                &inputs(&tampered, 4, 7, 3, true),
                &before,
                parameters,
                address,
            )
            .expect("tampered amount still prepares against the same input");
            refused(
                dishonest.preimage.check(circuit),
                "Public transcript input mismatch",
            );
        }
    }

    let max_state = create_state(
        &apply,
        &BTreeMap::from([("total".into(), json!("0")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    let maximum = prepare(
        &apply,
        &inputs(&apply, 4, 7, u16::MAX as u64, true),
        &max_state,
        parameters,
        address,
    )
    .unwrap();
    check(&maximum, &apply_circuit).unwrap();
    assert_amount_immediate(&maximum, u16::MAX as u64, false);
    assert_eq!(
        total(&maximum.after.state),
        AlignedValue::from(u16::MAX as u64)
    );
    assert_eq!(
        epoch(&maximum.after.state, 4, 7),
        AlignedValue::from(u16::MAX as u64)
    );

    refused(
        prepare(
            &apply,
            &inputs(&apply, 4, 7, u16::MAX as u64 + 1, true),
            &max_state,
            parameters,
            address,
        ),
        "invalid input 'amount': unsigned value outside declared type",
    );

    let zero_state = create_state(
        &apply,
        &BTreeMap::from([("total".into(), json!("0")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    let seeded = prepare(
        &apply,
        &inputs(&apply, 4, 7, 0, true),
        &zero_state,
        parameters,
        address,
    )
    .unwrap()
    .after
    .state;
    refused(
        prepare(
            &reduce,
            &inputs(&reduce, 4, 7, 1, true),
            &seeded,
            parameters,
            address,
        ),
        "native state prefix rejected",
    );

    let inactive = prepare(
        &guarded,
        &inputs(&guarded, 8, 9, 7, false),
        &zero_state,
        parameters,
        address,
    )
    .unwrap();
    check(&inactive, &guarded_circuit).unwrap();
    assert_eq!(inactive.after.state, zero_state);
    assert!(
        !inactive
            .program
            .iter()
            .any(|operation| matches!(operation, Op::Addi { .. } | Op::Subi { .. }))
    );
}

#[test]
#[ignore = "requires fresh CounterAmounts ledger outputs in NOCTIUM_COUNTER_AMOUNTS_DIR"]
fn nested_counter_underflow_after_valid_root_decrement_preserves_state() {
    let directory = artifacts();
    let (apply, apply_circuit) = fixture(&directory, "apply");
    let (reduce, reduce_circuit) = fixture(&directory, "reduce");
    let initial = create_state(
        &apply,
        &BTreeMap::from([("total".into(), json!("0")), ("epochs".into(), json!([]))]),
    )
    .unwrap();
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let seed = |selected_amount: u64, sibling_amount: u64| {
        let sibling = prepare(
            &apply,
            &inputs(&apply, 4, 9, sibling_amount, true),
            &initial,
            parameters,
            address,
        )
        .unwrap();
        check(&sibling, &apply_circuit).unwrap();
        let selected = prepare(
            &apply,
            &inputs(&apply, 4, 7, selected_amount, true),
            &sibling.after.state,
            parameters,
            address,
        )
        .unwrap();
        check(&selected, &apply_circuit).unwrap();
        let state = selected.after.state;
        assert_eq!(total(&state), AlignedValue::from(10u64));
        assert_eq!(epoch(&state, 4, 7), AlignedValue::from(selected_amount));
        assert_eq!(epoch(&state, 4, 9), AlignedValue::from(sibling_amount));
        state
    };

    let underflow_state = seed(0, 10);
    let before = underflow_state.clone();
    assert!(
        prepare(
            &reduce,
            &inputs(&reduce, 4, 7, 1, true),
            &underflow_state,
            parameters,
            address,
        )
        .is_err()
    );
    assert_eq!(
        underflow_state, before,
        "failed call changed the prior state"
    );
    assert_eq!(total(&underflow_state), AlignedValue::from(10u64));
    assert_eq!(epoch(&underflow_state, 4, 7), AlignedValue::from(0u64));
    assert_eq!(epoch(&underflow_state, 4, 9), AlignedValue::from(10u64));

    let selected_one = seed(1, 9);
    let execution = prepare(
        &reduce,
        &inputs(&reduce, 4, 7, 1, true),
        &selected_one,
        parameters,
        address,
    )
    .unwrap();
    assert_eq!(
        check(&execution, &reduce_circuit).unwrap(),
        execution.activity_schedule
    );
    assert_amount_immediate(&execution, 1, true);
    assert_eq!(
        execution.returns_json(),
        BTreeMap::from([
            ("totalValue".into(), json!("9")),
            ("epochValue".into(), json!("0")),
        ])
    );
    assert_eq!(total(&execution.after.state), AlignedValue::from(9u64));
    assert_eq!(
        epoch(&execution.after.state, 4, 7),
        AlignedValue::from(0u64)
    );
    assert_eq!(
        epoch(&execution.after.state, 4, 9),
        AlignedValue::from(9u64)
    );

    let mut altered = reduce.clone();
    let selected_subi = altered
        .operations
        .iter_mut()
        .filter_map(|operation| match operation {
            Instruction::SubImmediate { amount } => Some(amount),
            _ => None,
        })
        .nth(1)
        .expect("second subtraction updates the selected nested Counter");
    *selected_subi = ImmediateAmount::Expression(Expr::Uint {
        maximum: u16::MAX.to_string(),
        value: "0".into(),
    });
    let dishonest = prepare(
        &altered,
        &inputs(&altered, 4, 7, 1, true),
        &selected_one,
        parameters,
        address,
    )
    .expect("altered nested subtraction still prepares");
    refused_in(
        "native relation accepted an altered selected Subi",
        dishonest.preimage.check(&reduce_circuit),
        "Public transcript input mismatch",
    );
}

fn counter(value: u64) -> StateValue<Db> {
    StateValue::Cell(Sp::new(AlignedValue::from(value)))
}

fn near_limit_state(selected: u64) -> ChargedState<Db> {
    let nested = HashMap::new()
        .insert(AlignedValue::from([7u8; 32]), counter(selected))
        .insert(AlignedValue::from([9u8; 32]), counter(9));
    let owners = HashMap::new().insert(AlignedValue::from([4u8; 32]), StateValue::Map(nested));
    ChargedState::new(StateValue::Array(
        vec![counter(10), StateValue::Map(owners)].into(),
    ))
}

fn tagged_state(state: ChargedState<Db>) -> Vec<u8> {
    let mut contract = ContractState::<Db>::default();
    contract.data = state;
    let mut bytes = Vec::new();
    tagged_serialize(&contract, &mut bytes).unwrap();
    bytes
}

#[test]
#[ignore = "requires fresh CounterAmounts ledger outputs in NOCTIUM_COUNTER_AMOUNTS_DIR"]
fn nested_increment_overflow_rejects_after_valid_root_increment() {
    let directory = artifacts();
    let (apply, circuit) = fixture(&directory, "apply");
    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();
    let accepted_start = near_limit_state(u64::MAX - 1);
    let accepted = prepare(
        &apply,
        &inputs(&apply, 4, 7, 1, true),
        &accepted_start,
        parameters,
        address,
    )
    .unwrap();
    check(&accepted, &circuit).unwrap();
    assert_amount_immediate(&accepted, 1, false);
    assert_eq!(
        accepted.returns_json(),
        BTreeMap::from([
            ("totalValue".into(), json!("11")),
            ("epochValue".into(), json!(u64::MAX.to_string())),
        ])
    );
    assert_eq!(total(&accepted.after.state), AlignedValue::from(11u64));
    assert_eq!(
        epoch(&accepted.after.state, 4, 7),
        AlignedValue::from(u64::MAX)
    );
    assert_eq!(epoch(&accepted.after.state, 4, 9), AlignedValue::from(9u64));

    let rejected_start = near_limit_state(u64::MAX);
    let before = tagged_state(rejected_start.clone());
    assert!(
        prepare(
            &apply,
            &inputs(&apply, 4, 7, 1, true),
            &rejected_start,
            parameters,
            address,
        )
        .is_err()
    );
    assert_eq!(tagged_state(rejected_start.clone()), before);
    assert_eq!(total(&rejected_start), AlignedValue::from(10u64));
    assert_eq!(epoch(&rejected_start, 4, 7), AlignedValue::from(u64::MAX));
    assert_eq!(epoch(&rejected_start, 4, 9), AlignedValue::from(9u64));
}
