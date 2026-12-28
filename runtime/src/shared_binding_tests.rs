use crate::environment::{
    parse_input_environment, refresh_circuit_outputs, validate_environment_schema,
};
use crate::refusal::refused;
use crate::{
    Circuit, Environment, Plan, Value, canonical_field, environment, field_decimal, profile,
};
use serde_json::Value as Json;
use serde_json::json;
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;

fn mk_plan(circuit: Json) -> Plan {
    let mut plan: Plan = serde_json::from_value(json!({
        "schemaVersion": 2,
        "entrypoint": "sharedBindings",
        "circuit": circuit,
        "state": [],
        "operations": [],
        "reads": []
    }))
    .unwrap();
    plan.target = Some(profile::NAME.into());
    plan.target_profile = Some(profile::target_json());
    plan
}

fn reference(name: &str) -> Json {
    json!({"tag":"reference", "name":name})
}

fn native(env: &Environment, name: &str) -> Fr {
    let Value::Native(value) = env.get(name).unwrap() else {
        panic!("expected Native circuit value")
    };
    *value
}

#[test]
fn shared_prefix_runs_in_order_and_stays_local() {
    let plan = mk_plan(json!({
        "inputs": [{"name":"x", "type":"Native", "visibility":"public"}],
        "sharedBindings": [
            ["_noctium_shared_0", {"tag":"add", "left":reference("x"), "right":{"tag":"constant", "value":"1"}}],
            ["_noctium_shared_1", {"tag":"add", "left":reference("_noctium_shared_0"), "right":{"tag":"constant", "value":"1"}}]
        ],
        "outputs": [
            {"name":"first", "visibility":"public", "type":"Native", "expression":reference("_noctium_shared_1")},
            {"name":"second", "visibility":"public", "type":"Native", "expression":{"tag":"add", "left":reference("first"), "right":reference("_noctium_shared_0")}}
        ]
    }));
    let env = environment(&plan, &BTreeMap::from([("x".into(), json!("2"))])).unwrap();
    assert_eq!(field_decimal(native(&env, "first")), "4");
    assert_eq!(field_decimal(native(&env, "second")), "7");
    assert!(!env.contains_key("_noctium_shared_0"));
    assert!(!env.contains_key("_noctium_shared_1"));

    let mut wrong_schema = plan;
    wrong_schema.schema_version = 1;
    refused(
        validate_environment_schema(&wrong_schema),
        "unsupported plan schema",
    );
    wrong_schema.schema_version = 2;
    wrong_schema.circuit.shared_bindings.clear();
    refused(
        validate_environment_schema(&wrong_schema),
        "unbound circuit output reference",
    );
}

#[test]
fn shared_prefix_defers_private_inputs_and_rejects_unsafe_shapes() {
    let plan = mk_plan(json!({
        "inputs": [
            {"name":"x", "type":"Native", "visibility":"public"},
            {"name":"later", "type":"Native", "visibility":"private"}
        ],
        "sharedBindings": [["_noctium_shared_0", {"tag":"add", "left":reference("x"), "right":reference("later")}]],
        "outputs": [
            {"name":"throughShared", "visibility":"public", "type":"Native", "expression":reference("_noctium_shared_0")},
            {"name":"direct", "visibility":"public", "type":"Native", "expression":{"tag":"constant", "value":"9"}}
        ]
    }));
    let mut env =
        parse_input_environment(&plan, &BTreeMap::from([("x".into(), json!("2"))]), true).unwrap();
    let deferred = refresh_circuit_outputs(&plan, &mut env).unwrap();
    assert_eq!(deferred.len(), 2);
    assert_eq!(deferred["throughShared"][0].name, "later");
    assert_eq!(deferred["direct"][0].name, "later");
    assert!(!env.contains_key("direct"));
    assert!(!env.contains_key("_noctium_shared_0"));

    env.insert("later".into(), Value::Native(canonical_field("3").unwrap()));
    assert!(refresh_circuit_outputs(&plan, &mut env).unwrap().is_empty());
    assert_eq!(field_decimal(native(&env, "throughShared")), "5");
    assert!(!env.contains_key("_noctium_shared_0"));

    refused(
        serde_json::from_value::<Circuit>(json!({
            "inputs": [], "outputs": [], "sharedBindings": [["_bad"]]
        })),
        "invalid length 1, expected a tuple of size 2",
    );

    let output_dependency = mk_plan(json!({
        "inputs": [],
        "sharedBindings": [["_noctium_shared_0", reference("base")]],
        "outputs": [
            {"name":"base", "visibility":"public", "type":"Native", "expression":{"tag":"constant", "value":"1"}},
            {"name":"derived", "visibility":"public", "type":"Native", "expression":reference("_noctium_shared_0")}
        ]
    }));
    refused(
        environment(&output_dependency, &BTreeMap::new()),
        "shared binding depends on a circuit output",
    );

    let collision = mk_plan(json!({
        "inputs": [{"name":"x", "type":"Native", "visibility":"public"}],
        "sharedBindings": [["x", {"tag":"constant", "value":"1"}]],
        "outputs": []
    }));
    refused(
        environment(&collision, &BTreeMap::from([("x".into(), json!("2"))])),
        "shared binding shadows an existing name",
    );
}
