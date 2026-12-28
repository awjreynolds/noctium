use base_crypto::fab::AlignedValue;
use noctium_runtime::{
    Db, Expr, Plan, construct_state,
    constructor::{ConstructorAction, InitialValue, Initializer, MapInsert},
    field_value,
};
use onchain_runtime::state::{ChargedState, StateValue};
use serde_json::{Value as Json, json};
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

fn plan(guard: Json, key: Json, value: Json) -> Plan {
    serde_json::from_value(json!({
        "schemaVersion": 2,
        "entrypoint": "inspect",
        "circuit": {"sharedBindings":[],"inputs": [], "outputs": []},
        "state": [
            {"kind": {"map": ["Native", "Native"]}, "name": "seeded", "sealed": true},
            {"kind": {"cell": "Bool"}, "name": "present", "sealed": true}
        ],
        "operations": [],
        "reads": [],
        "constructor": {
            "parameters": [],
            "initializers": [],
            "actions": [
                {
                    "kind": "mapInsert",
                    "state": "seeded",
                    "key": key,
                    "value": value,
                    "guard": guard
                },
                {
                    "kind": "initializeCellFromMapMember",
                    "state": "present",
                    "map": "seeded",
                    "key": {"tag": "constant", "value": "19"}
                }
            ]
        }
    }))
    .expect("valid constructor action plan")
}

fn map_and_presence(state: &ChargedState<Db>) -> (usize, bool) {
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Map(entries) = root.get(0).expect("seeded Map") else {
        panic!("expected seeded Map")
    };
    let present = root.get(1).expect("presence cell");
    let StateValue::Cell(present) = present else {
        panic!("expected Bool cell")
    };
    (entries.size(), **present == AlignedValue::from(true))
}

#[test]
fn ordered_map_insert_initializes_sealed_membership_cell() {
    let enabled = plan(
        json!({"tag": "bool", "value": true}),
        json!({"tag": "constant", "value": "19"}),
        json!({"tag": "constant", "value": "41"}),
    );
    let seeded = construct_state(&enabled, &BTreeMap::new()).unwrap();
    assert_eq!(map_and_presence(&seeded), (1, true));
    let StateValue::Array(root) = seeded.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Map(entries) = root.get(0).expect("seeded Map") else {
        panic!("expected seeded Map")
    };
    let inserted = entries
        .get(&field_value(Fr::from(19u64)))
        .expect("inserted Map value");
    let StateValue::Cell(value) = &*inserted else {
        panic!("expected inserted scalar value")
    };
    assert_eq!(&**value, &field_value(Fr::from(41u64)));

    // A false guard skips both expression evaluations. These unknown references would
    // fail if the runtime evaluated either expression before checking the guard.
    let disabled = plan(
        json!({"tag": "bool", "value": false}),
        json!({"tag": "reference", "name": "missingKey"}),
        json!({"tag": "reference", "name": "missingValue"}),
    );
    let empty = construct_state(&disabled, &BTreeMap::new()).unwrap();
    assert_eq!(map_and_presence(&empty), (0, false));
}

#[test]
fn ordered_constructor_actions_reject_invalid_combinations_and_targets() {
    let valid = plan(
        json!({"tag": "bool", "value": true}),
        json!({"tag": "constant", "value": "19"}),
        json!({"tag": "constant", "value": "41"}),
    );

    let mut mixed_legacy = valid.clone();
    mixed_legacy
        .constructor
        .as_mut()
        .unwrap()
        .map_inserts
        .push(MapInsert {
            state: "seeded".into(),
            key: Expr::Constant { value: "20".into() },
            value: Expr::Constant { value: "42".into() },
        });
    let error = construct_state(&mixed_legacy, &BTreeMap::new())
        .expect_err("legacy and ordered Map inserts must reject");
    assert!(error.to_string().contains("cannot be mixed"), "{error:#}");

    let mut duplicate_initializer = valid.clone();
    duplicate_initializer
        .constructor
        .as_mut()
        .unwrap()
        .initializers
        .push(Initializer {
            state: "present".into(),
            ty: "Bool".into(),
            value: InitialValue::ScalarExpression {
                expression: Expr::Bool { value: true },
            },
        });
    let error = construct_state(&duplicate_initializer, &BTreeMap::new())
        .expect_err("duplicate initializers must reject");
    assert!(
        error
            .to_string()
            .contains("duplicate constructor initializer"),
        "{error:#}"
    );

    let mut invalid_reference = valid.clone();
    invalid_reference.constructor.as_mut().unwrap().actions[0] = ConstructorAction::MapInsert {
        state: "missing".into(),
        key: Expr::Constant { value: "19".into() },
        value: Expr::Constant { value: "41".into() },
        guard: Some(Expr::Bool { value: false }),
    };
    let error = construct_state(&invalid_reference, &BTreeMap::new())
        .expect_err("unknown action targets must reject");
    assert!(error.to_string().contains("unknown constructor Map state"));

    let invalid_key_type = plan(
        json!({"tag": "bool", "value": true}),
        json!({"tag": "bool", "value": true}),
        json!({"tag": "constant", "value": "41"}),
    );
    let error = construct_state(&invalid_key_type, &BTreeMap::new())
        .expect_err("Map insert key type mismatch must reject");
    assert!(
        error
            .to_string()
            .contains("constructor Map key type mismatch")
    );

    let mut too_many = valid;
    let insert = too_many.constructor.as_ref().unwrap().actions[0].clone();
    too_many.constructor.as_mut().unwrap().actions = vec![insert; 65];
    let error = construct_state(&too_many, &BTreeMap::new())
        .expect_err("constructor action limit must reject");
    assert!(
        error
            .to_string()
            .contains("too many constructor collection actions")
    );
}

#[test]
fn constructor_split_characterization_actions_preserve_effect_order_and_refusals() {
    let mut ordered = plan(
        json!({"tag": "bool", "value": true}),
        json!({"tag": "constant", "value": "19"}),
        json!({"tag": "constant", "value": "41"}),
    );
    ordered.constructor.as_mut().unwrap().actions.insert(
        1,
        ConstructorAction::MapInsert {
            state: "seeded".into(),
            key: Expr::Constant { value: "19".into() },
            value: Expr::Constant { value: "42".into() },
            guard: None,
        },
    );
    let state = construct_state(&ordered, &BTreeMap::new()).unwrap();
    assert_eq!(map_and_presence(&state), (1, true));
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Map(entries) = root.get(0).expect("seeded Map") else {
        panic!("expected seeded Map")
    };
    let StateValue::Cell(value) = &*entries
        .get(&field_value(Fr::from(19u64)))
        .expect("inserted Map value")
    else {
        panic!("expected inserted scalar value")
    };
    assert_eq!(&**value, &field_value(Fr::from(42u64)));

    let mut first_runtime_failure = plan(
        json!({"tag": "bool", "value": true}),
        json!({"tag": "bool", "value": true}),
        json!({"tag": "constant", "value": "41"}),
    );
    first_runtime_failure
        .constructor
        .as_mut()
        .unwrap()
        .actions
        .push(ConstructorAction::MapInsert {
            state: "seeded".into(),
            key: Expr::Constant { value: "19".into() },
            value: Expr::Reference {
                name: "missingValue".into(),
            },
            guard: None,
        });
    let error = construct_state(&first_runtime_failure, &BTreeMap::new()).unwrap_err();
    assert_eq!(error.to_string(), "constructor Map key type mismatch");

    let mut preflight_failure = first_runtime_failure;
    preflight_failure
        .constructor
        .as_mut()
        .unwrap()
        .actions
        .push(ConstructorAction::MapInsert {
            state: "missing".into(),
            key: Expr::Constant { value: "19".into() },
            value: Expr::Constant { value: "41".into() },
            guard: Some(Expr::Bool { value: false }),
        });
    let error = construct_state(&preflight_failure, &BTreeMap::new()).unwrap_err();
    assert_eq!(error.to_string(), "unknown constructor Map state");

    let disabled = plan(
        json!({"tag": "bool", "value": false}),
        json!({"tag": "reference", "name": "missingKey"}),
        json!({"tag": "reference", "name": "missingValue"}),
    );
    let state = construct_state(&disabled, &BTreeMap::new()).unwrap();
    assert_eq!(map_and_presence(&state), (0, false));
}

fn constructor_split_initialization_plan() -> Plan {
    serde_json::from_value(json!({
        "schemaVersion": 2,
        "entrypoint": "inspect",
        "circuit": {"sharedBindings": [], "inputs": [], "outputs": []},
        "state": [{"kind": {"cell": "Native"}, "name": "amount", "sealed": true}],
        "operations": [],
        "reads": [],
        "constructor": {
            "parameters": [{"name": "amountInput", "type": "Native"}],
            "initializers": [{
                "state": "amount",
                "type": "Native",
                "value": {
                    "kind": "scalarExpression",
                    "expression": {"tag": "reference", "name": "amountInput"}
                }
            }]
        }
    }))
    .expect("valid constructor initialization plan")
}

#[test]
fn constructor_split_characterization_initialization_preserves_values_and_errors() {
    let plan = constructor_split_initialization_plan();
    let arguments = BTreeMap::from([("amountInput".into(), json!("17"))]);
    let state = construct_state(&plan, &arguments).unwrap();
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Cell(amount) = root.get(0).expect("amount cell") else {
        panic!("expected Native cell")
    };
    assert_eq!(&**amount, &field_value(Fr::from(17u64)));

    let error = construct_state(&plan, &BTreeMap::new()).unwrap_err();
    assert_eq!(error.to_string(), "missing constructor argument");
    let extra = BTreeMap::from([
        ("amountInput".into(), json!("17")),
        ("extra".into(), json!("18")),
    ]);
    let error = construct_state(&plan, &extra).unwrap_err();
    assert_eq!(error.to_string(), "constructor argument schema mismatch");

    let mut bad_type = plan;
    bad_type.constructor.as_mut().unwrap().initializers[0].ty = "Bool".into();
    let error = construct_state(&bad_type, &arguments).unwrap_err();
    assert_eq!(error.to_string(), "constructor initializer type mismatch");
}

#[test]
fn constructor_split_characterization_step_keeps_inactive_read_value() {
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion":2,
        "entrypoint":"inspect",
        "circuit":{"sharedBindings":[],"inputs":[],"outputs":[]},
        "state":[
            {"kind":{"map":["Native","Native"]},"name":"seeded","sealed":true},
            {"kind":{"tree":{"list":{"scalar":"Bool"}}},"name":"items","sealed":false}
        ],
        "operations":[],
        "reads":[],
        "constructor":{
            "parameters":[],
            "initializers":[],
            "actions":[
                {
                    "kind":"step",
                    "effect":{"op":"member","state":"seeded","key":{"tag":"reference","name":"missingKey"},"destination":"member"},
                    "guard":{"tag":"bool","value":false}
                },
                {
                    "kind":"step",
                    "effect":{"op":"pushFront","state":"items","value":{"tag":"reference","name":"member"}}
                }
            ]
        }
    }))
    .unwrap();
    let state = construct_state(&plan, &BTreeMap::new()).unwrap();
    let StateValue::Array(root) = state.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Array(items) = root.get(1).expect("items List") else {
        panic!("expected native List array")
    };
    let StateValue::Cell(head) = items.get(0).expect("List head") else {
        panic!("expected List head Cell")
    };
    assert_eq!(**head, AlignedValue::from(false));
}
