#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use refusal::{refused, refused_in};
mod common;
use noctium_runtime::{
    Expr, MODULUS, Plan, Value, canonical_field, environment, evaluate, field_decimal,
};
use serde_json::json;
use std::collections::BTreeMap;

fn expr(value: serde_json::Value) -> Expr {
    serde_json::from_value(value).unwrap()
}

#[test]
fn canonical_native_boundaries() {
    refused(
        canonical_field(&"1".repeat(10_000)),
        "Native input must be a canonical decimal string",
    );
    for invalid in ["", "00", "042", "+1", "-1", " 1", MODULUS] {
        exact::refused(
            canonical_field(invalid),
            if invalid == MODULUS {
                "Native input out of range"
            } else {
                "Native input must be a canonical decimal string"
            },
        );
    }
    for valid in [
        "0",
        "1",
        "256",
        "52435875175126190479447740508185965837690552500527637822603658699938581184512",
    ] {
        assert_eq!(field_decimal(canonical_field(valid).unwrap()), valid);
    }
}

#[test]
fn only_declared_public_outputs_leave_the_runtime() {
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion":2,"entrypoint":"claim",
        "circuit":{"sharedBindings":[],"inputs":[],"outputs":[{
            "name":"secret","visibility":"private","type":"Native",
            "expression":{"tag":"constant","value":"42"}
        }]},"state":[],"operations":[],"reads":[]
    }))
    .unwrap();
    let plan = common::selected(plan);
    exact::refused(
        environment(&plan, &BTreeMap::new()),
        "unsupported output visibility",
    );
}

#[test]
fn eager_selection_and_type_errors_are_preserved() {
    let tree = expr(
        json!({"tag":"select","condition":{"tag":"bool","value":true},"yes":{"tag":"constant","value":"1"},"no":{"tag":"reference","name":"missing"}}),
    );
    exact::refused(
        evaluate(&tree, &noctium_runtime::Environment::new()),
        "unbound reference 'missing'",
    );
    let mismatch = expr(
        json!({"tag":"eq","left":{"tag":"constant","value":"1"},"right":{"tag":"bool","value":true}}),
    );
    exact::refused(
        evaluate(&mismatch, &noctium_runtime::Environment::new()),
        "equality type mismatch",
    );
}

#[test]
fn native_arithmetic_wraps_at_field_modulus() {
    let tree = expr(
        json!({"tag":"add","left":{"tag":"constant","value":"52435875175126190479447740508185965837690552500527637822603658699938581184512"},"right":{"tag":"constant","value":"1"}}),
    );
    assert_eq!(
        evaluate(&tree, &noctium_runtime::Environment::new()).unwrap(),
        Value::Native(canonical_field("0").unwrap())
    );
}

#[test]
fn official_poseidon_matches_qualified_public_fixture_vector() {
    let tree = expr(
        json!({"tag":"poseidon2","domain":"3","left":{"tag":"constant","value":"42"},"right":{"tag":"constant","value":"9"}}),
    );
    let Value::Native(result) = evaluate(&tree, &noctium_runtime::Environment::new()).unwrap()
    else {
        panic!("wrong hash type")
    };
    assert_eq!(
        field_decimal(result),
        "16533581147424469099777953019315187868248076859940057971562926865714239641352"
    );
}

#[test]
fn call_inputs_match_the_schema_exactly_and_are_not_coerced() {
    let plan: Plan = serde_json::from_value(json!({
        "schemaVersion":2,"entrypoint":"claim",
        "circuit":{"sharedBindings":[],"inputs":[
            {"name":"x","type":"Bool","visibility":"private"},
            {"name":"n","type":"Native","visibility":"private"}
        ],"outputs":[]},"state":[],"operations":[],"reads":[]
    }))
    .unwrap();
    let plan = common::selected(plan);
    let good = json!({"x":true,"n":"42"});
    let parse = |plan: &Plan, inputs: &serde_json::Value| {
        environment(plan, &serde_json::from_value(inputs.clone()).unwrap())
    };
    assert_eq!(
        *parse(&plan, &good).unwrap(),
        BTreeMap::from([
            ("x".into(), Value::Bool(true)),
            ("n".into(), Value::Native(canonical_field("42").unwrap())),
        ])
    );
    let schema = "input schema mismatch (missing or unknown input)";
    let boolean = "invalid input 'x': Bool input requires boolean";
    let decimal = "invalid input 'n': Native input must be a canonical decimal string";
    for (case, inputs, reason) in [
        ("no x", json!({"n":"42"}), schema),
        ("no n", json!({"x":true}), schema),
        ("extra", json!({"x":true,"n":"42","extra":false}), schema),
        ("text for x", json!({"x":"true","n":"42"}), boolean),
        ("number for x", json!({"x":1,"n":"42"}), boolean),
        ("leading zero", json!({"x":true,"n":"042"}), decimal),
        (
            "field modulus",
            json!({"x":true,"n":MODULUS}),
            "invalid input 'n': Native input out of range",
        ),
    ] {
        refused_in(case, parse(&plan, &inputs), reason);
    }
    let mut unsupported = plan;
    for version in [1, 3] {
        unsupported.schema_version = version;
        refused_in(
            version,
            parse(&unsupported, &good),
            "unsupported plan schema",
        );
    }
}

#[test]
fn unknown_expression_variants_and_fields_reject() {
    refused(
        serde_json::from_value::<Expr>(json!({"tag":"eval","code":"untrusted"})),
        "unknown variant `eval`",
    );
    exact::refused(
        serde_json::from_value::<Expr>(json!({"tag":"constant","value":"1","unknown":"x"})),
        "unknown field `unknown`, expected `value`",
    );
}

#[test]
fn unqualified_nonempty_map_state_rejects() {
    let plan:Plan=serde_json::from_value(json!({"schemaVersion":2,"entrypoint":"claim","circuit":{"sharedBindings":[],"inputs":[],"outputs":[]},"state":[{"name":"spent","kind":{"map":["Native","Bool"]}}],"operations":[],"reads":[]})).unwrap();
    let plan = common::selected(plan);
    let config = serde_json::from_value(json!({"spent":[["1",true]]})).unwrap();
    exact::refused(
        noctium_runtime::create_state(&plan, &config),
        "initial map must be explicitly empty",
    );
}

#[test]
fn state_read_after_write_uses_the_native_tentative_state() {
    let plan:Plan=serde_json::from_value(json!({"schemaVersion":2,"entrypoint":"claim","circuit":{"sharedBindings":[],"inputs":[],"outputs":[]},"state":[{"name":"root","kind":{"cell":"Native"}}],"operations":[
        {"op":"push","storage":false,"alignment":"bytes:1","expression":{"tag":"constant","value":"0"}},
        {"op":"push","storage":true,"alignment":"field","expression":{"tag":"constant","value":"2"}},
        {"op":"insert","n":1},{"op":"dup"},{"op":"index","slot":0,"pushPath":false},
        {"op":"popeq","alignment":"field","expression":{"tag":"reference","name":"post"}}
    ],"reads":[{"name":"post","type":"Native"}]})).unwrap();
    let plan = common::selected(plan);
    let state =
        noctium_runtime::create_state(&plan, &serde_json::from_value(json!({"root":"1"})).unwrap())
            .unwrap();
    let execution = noctium_runtime::prepare(
        &plan,
        &BTreeMap::new(),
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )
    .unwrap();
    assert_eq!(execution.preimage.public_transcript_outputs.len(), 1);
    assert_eq!(
        field_decimal(execution.preimage.public_transcript_outputs[0]),
        "2"
    );
}
