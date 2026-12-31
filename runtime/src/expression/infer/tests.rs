use super::*;
use crate::expression::evaluate::evaluate;
use crate::refusal::refused_in;
use crate::value::Value;
use serde_json::{Value as Json, json};

fn environment() -> crate::Environment {
    crate::Environment::from_iter([
        ("native".into(), Value::Native(5u64.into())),
        ("flag".into(), Value::Bool(true)),
        (
            "small".into(),
            Value::UInt {
                number: 5u8.into(),
                maximum: 255u8.into(),
            },
        ),
        ("digest".into(), Value::Bytes(vec![1; 32])),
        ("short".into(), Value::Bytes(vec![1; 3])),
        ("text".into(), Value::OpaqueString("a".into())),
    ])
}

fn name(name: &str) -> Json {
    json!({"tag": "reference", "name": name})
}

fn cases() -> Vec<(Json, &'static [&'static str])> {
    let (native, flag, small) = (name("native"), name("flag"), name("small"));
    let (digest, short) = (name("digest"), name("short"));
    let two = |tag: &str, value: &Json| json!({"tag": tag, "left": value, "right": value});
    let mut cases: Vec<(Json, &[&str])> = vec![
        (json!({"tag": "constant", "value": "1"}), &[]),
        (json!({"tag": "bool", "value": true}), &[]),
        (json!({"tag": "uint", "maximum": "9", "value": "1"}), &[]),
        (
            json!({"tag": "bytesLiteral", "length": 2, "values": [1, 2]}),
            &[],
        ),
        (json!({"tag": "opaqueEmpty", "type": "OpaqueString"}), &[]),
        (
            json!({"tag": "cast", "type": "Native", "value": small}),
            &["value"],
        ),
        (json!({"tag": "inv", "value": native}), &["value"]),
        (
            json!({"tag": "byteAt", "index": 0, "value": short}),
            &["value"],
        ),
        (
            json!({"tag": "bytesField", "index": 0, "value": short}),
            &["value"],
        ),
        (json!({"tag": "toBytes32", "value": native}), &["value"]),
        (
            json!({"tag": "reverseBytes32", "value": digest}),
            &["value"],
        ),
        (
            json!({"tag": "reverseBytes", "length": 3, "value": short}),
            &["value"],
        ),
        (
            json!({"tag": "sha256", "length": 3, "value": short}),
            &["value"],
        ),
        (
            json!({"tag": "sha512", "length": 3, "value": short}),
            &["value"],
        ),
        (
            json!({"tag": "keccak256", "length": 3, "value": short}),
            &["value"],
        ),
        (
            json!({"tag": "sliceBytes", "length": 3, "start": 1, "end": 3, "value": short}),
            &["value"],
        ),
        (
            json!({"tag": "concatBytes", "leftLength": 3, "rightLength": 32, "left": short,
            "right": digest}),
            &["left", "right"],
        ),
        (
            json!({"tag": "fromBytes32", "type": "JubjubScalar", "value": digest}),
            &["value"],
        ),
        (
            json!({"tag": "fromBytes", "type": "Native", "length": 3, "value": short}),
            &["value"],
        ),
        (
            json!({"tag": "persistentHash32", "value": digest}),
            &["value"],
        ),
        (
            json!({"tag": "persistentHashNative", "value": native}),
            &["value"],
        ),
        (
            json!({"tag": "jubjubScalarFromNative", "value": native}),
            &["value"],
        ),
        (
            json!({"tag": "transientHash", "values": [native,
            {"tag": "opaqueProjection", "value": name("text")}]}),
            &[],
        ),
        (json!({"tag": "hashToCurve", "values": [native]}), &[]),
        (
            json!({"tag": "poseidon2", "domain": "1", "left": native, "right": native}),
            &["left", "right"],
        ),
        (
            json!({"tag": "select", "condition": flag, "yes": small, "no": small}),
            &["condition", "yes", "no"],
        ),
        (
            json!({"tag": "assertThen", "condition": flag, "body": small}),
            &["condition"],
        ),
        (
            json!({"tag": "let", "name": "native", "value": flag, "body": native}),
            &[],
        ),
        (
            json!({"tag": "lets", "bindings": [["a", flag], ["b", name("a")]], "body": name("b")}),
            &[],
        ),
        (two("eq", &small), &["left", "right"]),
        (two("ult", &small), &["left", "right"]),
    ];
    for tag in ["boolAnd", "boolOr", "boolXor"] {
        cases.push((two(tag, &flag), &["left", "right"]));
    }
    for tag in ["add", "sub", "mul"] {
        cases.push((two(tag, &native), &["left", "right"]));
    }
    for (tag, maximum) in [("uadd", "510"), ("usub", "255"), ("umul", "65025")] {
        let mut case = two(tag, &small);
        case["maximum"] = json!(maximum);
        cases.push((case, &["left", "right"]));
    }
    cases
}

#[test]
fn inferred_types_equal_evaluated_types_and_refuse_each_wrong_operand() {
    let environment = environment();
    let types: Types = environment
        .iter()
        .map(|(name, value)| (name.clone(), value.scalar_type()))
        .collect();
    for (case, operands) in cases() {
        let expr: Expr = serde_json::from_value(case.clone()).unwrap();
        let value = evaluate(&expr, &environment).unwrap_or_else(|error| panic!("{case}: {error}"));
        assert_eq!(infer(&expr, &types).unwrap(), value.scalar_type(), "{case}");
        for operand in operands {
            let mut wrong = case.clone();
            wrong[*operand] = name("text");
            let expr: Expr = serde_json::from_value(wrong.clone()).unwrap();
            let evaluated = evaluate(&expr, &environment).map(|value| value.scalar_type());
            let refusal = infer(&expr, &types)
                .err()
                .unwrap_or_else(|| panic!("accepted {wrong}"))
                .to_string();
            assert_eq!(evaluated.ok(), None, "{wrong}");
            assert!(
                ["requires", "instead of", "cast changes"]
                    .iter()
                    .any(|reason| refusal.contains(reason)),
                "{wrong}: {refusal}"
            );
        }
    }
    let unbound: Expr = serde_json::from_value(name("absent")).unwrap();
    refused_in(
        "absent",
        infer(&unbound, &types),
        "unbound reference 'absent'",
    );
}
