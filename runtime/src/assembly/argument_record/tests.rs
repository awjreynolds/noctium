use super::*;
use crate::expression::Environment;
use crate::plan::continuation::{Arguments, Layout, Site};
use crate::refusal::{refused, refused_in};
use serde_json::json;

const EXPECTED: &str = "Expected fields: amount, fee, approved";

fn layout() -> Json {
    json!({
        "argumentGroup": "order", "interface": "Checkout", "method": "pay",
        "parameters": [
            {"name": "amount", "type": "UIntRange<256>"},
            {"name": "fee", "type": "UIntRange<256>"},
            {"name": "approved", "type": "Bool"}
        ],
        "resultGroup": "receipt",
        "returns": [{"name": "paid", "type": "UIntRange<256>"}]
    })
}

fn fields() -> Vec<Field> {
    serde_json::from_value(layout()["parameters"].clone()).unwrap()
}

fn uint(number: u8) -> Value {
    Value::UInt {
        number: number.into(),
        maximum: 255u8.into(),
    }
}

fn members() -> Vec<(String, Value)> {
    vec![
        ("approved".into(), Value::Bool(true)),
        ("fee".into(), uint(3)),
        ("amount".into(), uint(7)),
    ]
}

fn callee() -> Plan {
    let mut plan: Json = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/contract-caller/321/ProtectedCallee.move.impact.json"
    ))
    .unwrap();
    let names = ["request.amount", "request.fee", "request.approved"];
    plan["callInputs"] = json!(names);
    plan["circuit"]["inputs"] = names
        .map(|name| json!({"name": name, "type": "Native", "visibility": "private"}))
        .into();
    plan["circuit"]["inputViews"] = json!([{"name": "request", "fields": [
        {"name": "request.amount", "type": "UIntRange<256>"},
        {"name": "request.fee", "type": "UIntRange<256>"},
        {"name": "request.approved", "type": "Bool"}
    ]}]);
    serde_json::from_value(plan).unwrap()
}

fn wrong_type(value: &Value) -> Value {
    match value {
        Value::Bool(_) => uint(1),
        _ => Value::Bool(true),
    }
}

#[test]
fn argument_record_is_bound_by_name_to_the_callee_slots() {
    let bound = bind(&callee(), "order", &fields(), &members()).unwrap();
    assert_eq!(
        bound,
        BTreeMap::from([
            ("request.amount".into(), json!("7")),
            ("request.fee".into(), json!("3")),
            ("request.approved".into(), json!("1")),
        ])
    );
}

#[test]
fn argument_record_refuses_every_changed_member() {
    let plan = callee();
    let bind = |members: &[(String, Value)]| bind(&plan, "order", &fields(), members);
    for index in 0..members().len() {
        let (name, value) = members()[index].clone();
        let mut missing = members();
        missing.remove(index);
        refused_in(
            &name,
            bind(&missing),
            &format!("argument 'order' misses field '{name}'. {EXPECTED}"),
        );
        let mut unknown = members();
        unknown[index].0.push('x');
        refused_in(
            &name,
            bind(&unknown),
            &format!("argument 'order' has unknown field '{name}x'. {EXPECTED}"),
        );
        let mut extra = members();
        extra.push((format!("{name}x"), value.clone()));
        refused_in(
            &name,
            bind(&extra),
            &format!("argument 'order' has unknown field '{name}x'. {EXPECTED}"),
        );
        let mut doubled = members();
        doubled.push((name.clone(), value.clone()));
        refused_in(
            &name,
            bind(&doubled),
            &format!("argument 'order' repeats field '{name}'. {EXPECTED}"),
        );
        let mut changed = members();
        changed[index].1 = wrong_type(&value);
        refused_in(
            &name,
            bind(&changed),
            &format!("argument 'order', field '{name}' requires a scalar value of type"),
        );
        let mut native = members();
        native[index].1 = Value::Native(1u64.into());
        refused_in(&name, bind(&native), EXPECTED);
    }
    let mut wide = members();
    wide[2].1 = Value::UInt {
        number: 256u16.into(),
        maximum: 255u8.into(),
    };
    refused(
        bind(&wide),
        "argument 'order', field 'amount' requires a scalar value of type UIntRange<256>",
    );
}

#[test]
fn argument_record_refuses_every_changed_callee_field() {
    let refuses = |case: &str, plan: &Plan, layout: &[Field], reason: &str| {
        refused_in(case, bind(plan, "order", layout, &members()), reason);
    };
    let one_record = "the callee does not take argument 'order' as its one record";
    for index in 0..fields().len() {
        let mut plan = callee();
        plan.circuit.input_views[0].fields[index].name.push('x');
        refuses("renamed view", &plan, &fields(), one_record);
        plan.call_inputs[index].push('x');
        plan.circuit.inputs[index].name.push('x');
        refuses(
            "renamed callee field",
            &plan,
            &fields(),
            "has unknown field",
        );
        let mut plan = callee();
        plan.circuit.input_views[0].fields.remove(index);
        refuses("missing view field", &plan, &fields(), one_record);
        let mut plan = callee();
        let ty = &mut plan.circuit.input_views[0].fields[index].ty;
        *ty = if ty == "Bool" {
            "UIntRange<256>"
        } else {
            "Bool"
        }
        .into();
        refuses(
            "retyped view",
            &plan,
            &fields(),
            "requires a scalar value of type",
        );
        let mut plan = callee();
        let view = &mut plan.circuit.input_views[0].fields[index];
        view.name = view.name.replace("request.", "request.inner.");
        plan.call_inputs[index] = view.name.clone();
        refuses(
            "nested",
            &plan,
            &fields(),
            "takes argument 'order' as a nested record",
        );
        let mut plan = callee();
        plan.circuit.inputs[index].name.push('x');
        refuses(
            "missing slot",
            &plan,
            &fields(),
            "missing callee record input",
        );
        let mut layout = fields();
        layout.swap(index, (index + 1) % 3);
        refuses("reordered caller", &callee(), &layout, "in field order");
        let mut layout = fields();
        layout[index].ty = "Native".into();
        refuses(
            "retyped caller",
            &callee(),
            &layout,
            "in field order or type",
        );
    }
    let mut plan = callee();
    plan.circuit.input_views[0].name = "other".into();
    refuses("renamed record", &plan, &fields(), "as a nested record");
    let mut plan = callee();
    plan.circuit.input_views.clear();
    refuses("scalar callee", &plan, &fields(), one_record);
    let mut plan = callee();
    let second = plan.circuit.input_views[0].clone();
    plan.circuit.input_views.push(second);
    refuses("two records", &plan, &fields(), one_record);
}

fn site_inputs() -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "target".into(),
            json!({"kind": "bytes", "values": vec![22u8; 32]}),
        ),
        ("enabled".into(), json!(true)),
        ("amount".into(), json!("7")),
    ])
}

fn site(arguments: &str, layout: &Json) -> Result<(Plan, Site)> {
    let mut plan: Plan = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/contract-caller/321/ForwardingCaller.forward.impact.json"
    ))?;
    let mut site = plan.continuations.remove(0);
    site.arguments = serde_json::from_str(arguments)?;
    site.layout = serde_json::from_value::<Layout>(layout.clone())?;
    site.interface_digest = crate::artifacts::digest(&serde_json::to_vec(&site.layout)?);
    plan.circuit.inputs.last_mut().unwrap().ty = "UIntRange<256>".into();
    Ok((plan, site))
}

const AMOUNT: &str = r#"{"tag":"uint","maximum":"255","value":"7"}"#;

fn record(values: &[(&str, &str)]) -> String {
    let items: Vec<_> = values
        .iter()
        .map(|(name, value)| format!("\"{name}\":{value}"))
        .collect();
    format!("{{{}}}", items.join(","))
}

fn supplied() -> Vec<(&'static str, &'static str)> {
    vec![
        ("approved", r#"{"tag":"bool","value":true}"#),
        ("amount", AMOUNT),
        ("fee", AMOUNT),
    ]
}

#[test]
fn argument_record_is_checked_before_the_caller_runs() {
    let check = |arguments: &str, layout: &Json| -> Result<()> {
        let (plan, site) = site(arguments, layout)?;
        site.validate(&plan, &site_inputs())
    };
    check(&record(&supplied()), &layout()).unwrap();
    for index in 0..supplied().len() {
        let (name, value) = supplied()[index];
        let mut missing = supplied();
        missing.remove(index);
        refused_in(
            name,
            check(&record(&missing), &layout()),
            &format!("argument 'order' misses field '{name}'. {EXPECTED}"),
        );
        let mut unknown = supplied();
        unknown[index].0 = "other";
        refused_in(
            name,
            check(&record(&unknown), &layout()),
            &format!("argument 'order' has unknown field 'other'. {EXPECTED}"),
        );
        let mut doubled = supplied();
        doubled.push((name, value));
        refused_in(
            name,
            check(&record(&doubled), &layout()),
            &format!("argument 'order' repeats field '{name}'. {EXPECTED}"),
        );
        let mut nominal = layout();
        nominal["parameters"][index]["nominal"] = json!("Count");
        let field = nominal["parameters"][index]["name"].as_str().unwrap();
        refused_in(
            field,
            check(&record(&supplied()), &nominal),
            &format!("argument 'order', field '{field}' has nominal type 'Count'"),
        );
        let mut repeated = layout();
        repeated["parameters"][index]["name"] =
            repeated["parameters"][(index + 1) % 3]["name"].clone();
        refused_in(
            name,
            check(&record(&supplied()), &repeated),
            "invalid call continuation",
        );
    }
    let values: Vec<_> = supplied().iter().map(|(_, value)| *value).collect();
    let list = format!("[{}]", values.join(","));
    refused(
        check(&list, &layout()),
        "argument 'order' must be one record with named fields",
    );
    let mut ungrouped = layout();
    ungrouped.as_object_mut().unwrap().remove("argumentGroup");
    refused(
        check(&record(&supplied()), &ungrouped),
        "a call without an argument record takes a list of scalar arguments",
    );
    check(&list, &ungrouped).unwrap();
    let mut unnamed = layout();
    unnamed["argumentGroup"] = json!("");
    refused(
        check(&record(&supplied()), &unnamed),
        "invalid call continuation",
    );
    refused(
        check("7", &layout()),
        "a list of scalar arguments or one argument record",
    );
}

#[test]
fn argument_record_types_are_checked_before_the_callee_is_resolved() {
    let evaluate = |values: &[(&str, &str)]| {
        site(&record(values), &layout())
            .unwrap()
            .1
            .evaluate_arguments(&Environment::new())
    };
    let Arguments::Record(found) = evaluate(&supplied()).unwrap() else {
        panic!("expected a record")
    };
    assert_eq!(
        found
            .iter()
            .map(|(name, value)| (name.as_str(), value.public_json()))
            .collect::<Vec<_>>(),
        [
            ("approved", json!(true)),
            ("amount", json!("7")),
            ("fee", json!("7"))
        ]
    );
    for index in 0..supplied().len() {
        let mut wrong = supplied();
        wrong[index].1 = r#"{"tag":"constant","value":"1"}"#;
        refused_in(
            wrong[index].0,
            evaluate(&wrong),
            &format!(
                "argument 'order', field '{}' requires a scalar value of type",
                wrong[index].0
            ),
        );
    }
}

#[test]
fn argument_record_layout_matches_the_compiler_digest() {
    let layout = json!({
        "argumentGroup": "order", "interface": "Checkout", "method": "pay",
        "parameters": layout()["parameters"],
        "resultGroup": "receipt",
        "returns": [{"name": "paid", "type": "UIntRange<256>"}, {"name": "approved", "type": "Bool"}]
    });
    let layout: Layout = serde_json::from_value(layout).unwrap();
    assert_eq!(
        crate::artifacts::digest(&serde_json::to_vec(&layout).unwrap()),
        "be860ef8a639cc967586743364b7c3ded5e7264add7f2841262f08748187ce3f"
    );
}
