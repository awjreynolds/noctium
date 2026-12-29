use super::super::plan::Plan;
use super::super::session::Session;
use super::super::test_support::{host_plan, run_host_plan, source_context};
use serde_json::{Value as Json, json};

#[test]
fn unsigned_order_is_strict_across_widths_in_native_and_host_plans() {
    let uint = |maximum: u32, value: u32| json!({"tag":"uint","maximum":maximum.to_string(),"value":value.to_string()});
    let order = |left: Json, right: Json| json!({"tag":"ult","left":left,"right":right});
    let native = |v: &Json| {
        crate::evaluate(
            &serde_json::from_value(v.clone()).unwrap(),
            &crate::Environment::new(),
        )
    };
    for (a, b) in [
        (0, 0),
        (0, 65535),
        (255, 255),
        (255, 0),
        (255, 256),
        (7, 6),
        (6, 7),
    ] {
        for (left, right, expected) in [
            (uint(255, a), uint(65535, b), a < b),
            (uint(65535, b), uint(255, a), b < a),
        ] {
            let comparison = order(left, right);
            assert_eq!(native(&comparison).unwrap(), crate::Value::Bool(expected));
            let result = run_host_plan(host_plan("Bool", comparison));
            assert_eq!(result["result"], json!(expected));
        }
    }
    for invalid in [
        json!({"tag":"bool","value":true}),
        json!({"tag":"constant","value":"1"}),
    ] {
        for expr in [
            order(invalid.clone(), uint(255, 1)),
            order(uint(255, 1), invalid),
        ] {
            crate::refusal::refused(native(&expr), "order comparison requires UInt operands");
            crate::refusal::refused(
                Plan::parse(&host_plan("Bool", expr), None),
                "order comparison requires UInt operands",
            );
        }
    }
    let overflow = order(uint(255, 256), uint(65535, 257));
    crate::refusal::refused(native(&overflow), "unsigned value outside declared type");
    crate::refusal::refused(
        Plan::parse(&host_plan("Bool", overflow), None),
        "unsigned value outside declared type",
    );
}

#[test]
fn eager_boolean_gates_match_truth_tables_and_evaluate_both_operands() {
    fn boolean(value: bool) -> Json {
        json!({"tag":"bool","value":value})
    }

    fn gate(tag: &str, left: Json, right: Json) -> Json {
        json!({"tag":tag,"left":left,"right":right})
    }

    let cases = [
        ("boolAnd", true, true, true),
        ("boolAnd", true, false, false),
        ("boolAnd", false, true, false),
        ("boolAnd", false, false, false),
        ("boolOr", true, true, true),
        ("boolOr", true, false, true),
        ("boolOr", false, true, true),
        ("boolOr", false, false, false),
        ("boolXor", true, true, false),
        ("boolXor", true, false, true),
        ("boolXor", false, true, true),
        ("boolXor", false, false, false),
    ];
    let mut checks = cases
        .into_iter()
        .map(|(operator, left, right, expected)| {
            json!({
                "tag":"eq",
                "left":gate(operator, boolean(left), boolean(right)),
                "right":boolean(expected)
            })
        })
        .collect::<Vec<_>>();
    let chained_xor = gate(
        "boolXor",
        gate(
            "boolXor",
            gate("boolXor", boolean(true), boolean(false)),
            boolean(true),
        ),
        boolean(false),
    );
    checks.push(json!({
        "tag":"eq",
        "left":chained_xor,
        "right":boolean(false)
    }));
    let all = checks
        .into_iter()
        .reduce(|left, right| gate("boolAnd", left, right))
        .unwrap();
    let completed = run_host_plan(host_plan("Bool", all));
    assert_eq!(completed["status"], "completed");
    assert_eq!(completed["result"], json!(true));

    let failing_bool = json!({
        "tag":"eq",
        "left":{
            "tag":"cast",
            "type":"UIntRange<256>",
            "value":{"tag":"constant","value":"300"}
        },
        "right":{"tag":"uint","maximum":"255","value":"0"}
    });
    let failed_and = run_host_plan(host_plan(
        "Bool",
        gate("boolAnd", boolean(false), failing_bool.clone()),
    ));
    assert_eq!(failed_and["status"], "failed");
    let failed_or = run_host_plan(host_plan(
        "Bool",
        gate("boolOr", boolean(true), failing_bool),
    ));
    assert_eq!(failed_or["status"], "failed");

    let invalid_type = host_plan(
        "Bool",
        gate(
            "boolAnd",
            boolean(true),
            json!({"tag":"constant","value":"1"}),
        ),
    );
    crate::refusal::refused(
        Plan::parse(&invalid_type, None),
        "control eager Boolean operands require Bool",
    );
    let invalid_arity = host_plan(
        "Bool",
        json!({"tag":"boolXor","left":{"tag":"bool","value":true}}),
    );
    crate::refusal::refused(Plan::parse(&invalid_arity, None), "invalid control fields");
}

#[test]
fn an_aggregate_input_above_a_ledger_cell_is_refused_by_name() {
    let begin = |length: usize| {
        let mut plan = host_plan("Native", json!({"tag":"constant","value":"5"}));
        plan["types"] = json!([{"id":"t0", "schema":{
            "schemaVersion":1,
            "typeFingerprint":"NoctiumCompositeTypeV1;t1;[sS]NoctiumCompositeLayoutV1;0;0;",
            "layout":{"kind":"tuple","items":[{"kind":"opaque","type":"OpaqueString"}]},
            "counts":{"leaves":1,"expandedNodes":2,"layoutNodes":2}
        }}]);
        plan["inputs"] = json!([{"name":"profile","type":"Aggregate:t0","visibility":"private"}]);
        plan["functions"][0]["parameters"] = json!([{"name":"profile","type":"Aggregate:t0"}]);
        let parsed = Plan::parse(&plan, None).unwrap();
        let context = source_context(&parsed, &"d".repeat(64));
        let text = json!({"kind":"opaqueString","value":"q".repeat(length)});
        let value = json!({"kind":"tuple","items":[text]});
        Session::from_json(plan, [("profile".to_owned(), value)].into(), context).map(|_| ())
    };
    begin(32_764).unwrap();
    assert_eq!(
        begin(32_765).unwrap_err().to_string(),
        "profile has 32765 bytes, the limit is 32764 bytes"
    );
}
