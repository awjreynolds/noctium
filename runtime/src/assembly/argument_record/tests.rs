use super::*;
use crate::assembly::prepared_callee::{bind_arguments, claims, project};
use crate::assembly::{
    CheckedNativeCall, EntryPointBuf, OsRng, PathBuf, PublicAddress, QueryContext, Role,
    assemble_checked_calls, create_state, finish_preparation, fs,
};
use crate::bundles::{self, Fixture, emitted_recipe};
use crate::plan::continuation::{Arguments, Site};
use crate::refusal::{refused, refused_in};
use crate::{Execution, PreparationCursor};
use base_crypto::hash::HashOutput;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use serde_json::json;

const UNMATCHED_CLAIM: &str = "contract claim has no matching later call in this intent";
const EXPECTED: &str = "Expected fields: amount, fee, approved";

fn fields() -> Vec<Field> {
    caller().1.layout.parameters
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
    serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/grouped-call/GroupedCallArguments/OrderTarget.pay.impact.json"
    ))
    .unwrap()
}

fn caller() -> (Plan, Site) {
    let mut plan: Plan = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/grouped-call/GroupedCallArguments/OrderVault.forward.impact.json"
    ))
    .unwrap();
    let site = plan.continuations.remove(0);
    (plan, site)
}

fn caller_inputs(enabled: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        (
            "target".into(),
            json!({"kind": "bytes", "values": vec![22u8; 32]}),
        ),
        ("enabled".into(), json!(enabled)),
        ("requested".into(), json!("7")),
        ("charge".into(), json!("3")),
    ])
}

fn ones() -> Vec<(String, Value)> {
    vec![
        ("approved".into(), Value::Bool(true)),
        ("fee".into(), uint(1)),
        ("amount".into(), uint(1)),
    ]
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
        plan.call_input_views[0].fields[index].name.push('x');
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
        plan.call_input_views[0].fields.remove(index);
        refuses("missing view field", &plan, &fields(), one_record);
        let mut plan = callee();
        let ty = &mut plan.call_input_views[0].fields[index].ty;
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
        let view = &mut plan.call_input_views[0].fields[index];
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
            "has no callee input. Expected fields: amount, fee, approved",
        );
        for ty in ["UIntRange<256>", "Bool", "UIntRange<2>", "Bytes<32>"] {
            let mut plan = callee();
            if plan.call_input_views[0].fields[index].ty == ty {
                continue;
            }
            plan.circuit.inputs[index].ty = ty.into();
            refused(
                bind(&plan, "order", &fields(), &ones()),
                "needs a private callee input of type",
            );
        }
        let mut plan = callee();
        plan.circuit.inputs[index].visibility = "public".into();
        refuses(
            "public slot",
            &plan,
            &fields(),
            "needs a private callee input of type",
        );
        let mut plan = callee();
        plan.circuit.inputs[index].ty = fields()[index].ty.clone();
        bind(&plan, "order", &fields(), &ones()).unwrap();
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
    plan.call_input_views[0].name = "other".into();
    refuses("renamed record", &plan, &fields(), "as a nested record");
    let mut plan = callee();
    plan.call_input_views.clear();
    refuses("scalar callee", &plan, &fields(), one_record);
    let mut plan = callee();
    let second = plan.call_input_views[0].clone();
    plan.call_input_views.push(second);
    refuses("two records", &plan, &fields(), one_record);
}

type Members<'a> = Vec<(&'a str, Json)>;

fn supplied() -> Members<'static> {
    let plan: Json = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/grouped-call/GroupedCallArguments/OrderVault.forward.impact.json"
    ))
    .unwrap();
    let arguments = &plan["continuations"][0]["arguments"];
    ["approved", "amount", "fee"]
        .map(|name| (name, arguments[name].clone()))
        .into()
}

fn record(members: &Members<'_>) -> Arguments<Expr> {
    let items: Vec<_> = members
        .iter()
        .map(|(name, value)| format!("\"{name}\":{value}"))
        .collect();
    serde_json::from_str(&format!("{{{}}}", items.join(","))).unwrap()
}

fn check(change: impl Fn(&mut Site)) -> Result<()> {
    let (plan, mut site) = caller();
    change(&mut site);
    site.interface_digest = crate::artifacts::digest(&serde_json::to_vec(&site.layout)?);
    let checked = [true, false].map(|enabled| site.validate(&plan, &caller_inputs(enabled)));
    let [active, skipped] = checked;
    assert_eq!(
        active.as_ref().err().map(ToString::to_string),
        skipped.err().map(|error| error.to_string())
    );
    active
}

#[test]
fn argument_record_names_are_checked_before_the_caller_runs() {
    check(|_| ()).unwrap();
    let mut stored = supplied();
    stored[1].1 = json!({"tag": "reference", "name": "current"});
    check(|site| site.arguments = record(&stored)).unwrap();
    let refuses = |case: &str, members: &Members<'_>, reason: &str| {
        refused_in(
            case,
            check(|site| site.arguments = record(members)),
            &format!("argument 'order' {reason}. {EXPECTED}"),
        );
    };
    for index in 0..supplied().len() {
        let (name, value) = supplied()[index].clone();
        let mut missing = supplied();
        missing.remove(index);
        refuses(name, &missing, &format!("misses field '{name}'"));
        let mut unknown = supplied();
        unknown[index].0 = "other";
        refuses(name, &unknown, "has unknown field 'other'");
        let mut doubled = supplied();
        doubled.push((name, value));
        refuses(name, &doubled, &format!("repeats field '{name}'"));
        refused_in(
            name,
            check(|site| site.layout.parameters[index].nominal = Some("Count".into())),
            "has nominal type 'Count'",
        );
        refused_in(
            name,
            check(|site| {
                site.layout.parameters[index].name =
                    site.layout.parameters[(index + 1) % 3].name.clone();
            }),
            "invalid call continuation",
        );
    }
    refused(
        check(|site| site.layout.argument_group = Some(String::new())),
        "invalid call continuation",
    );
    refused(
        check(|site| site.layout.argument_group = None),
        "a call without an argument record takes a list of scalar arguments",
    );
    refused(
        serde_json::from_str::<Arguments<Expr>>("7"),
        "a list of scalar arguments or one argument record",
    );
}

#[test]
fn argument_record_types_are_checked_before_the_caller_runs_for_both_guards() {
    let wrong = [
        json!({"tag": "constant", "value": "1"}),
        json!({"tag": "bytes32Literal", "values": vec![0; 32]}),
        json!({"tag": "reference", "name": "target"}),
        json!({"tag": "reference", "name": "noctium_opening_0"}),
        json!({"tag": "reference", "name": "absent"}),
        json!({"tag": "reference", "name": "noctium_result_1"}),
        json!({"tag": "reference", "name": "noctium_result_2"}),
        json!({"tag": "uint", "maximum": "7", "value": "1"}),
    ];
    let flags = [
        json!({"tag": "bool", "value": true}),
        json!({"tag": "reference", "name": "enabled"}),
    ];
    let numbers = [
        json!({"tag": "uint", "maximum": "255", "value": "1"}),
        json!({"tag": "reference", "name": "requested"}),
        json!({"tag": "reference", "name": "current"}),
    ];
    for index in 0..supplied().len() {
        let name = supplied()[index].0;
        let others: &[Json] = if name == "approved" { &numbers } else { &flags };
        for value in wrong.iter().chain(others) {
            let mut members = supplied();
            members[index].1 = value.clone();
            let refusal = check(|site| site.arguments = record(&members))
                .err()
                .unwrap_or_else(|| panic!("{name}: accepted {value}"));
            let refusal = format!("{refusal:#}");
            assert!(refusal.contains(&format!("argument 'order', field '{name}'")));
            assert!(refusal.contains(EXPECTED), "{refusal}");
        }
    }
}

#[test]
fn scalar_call_types_are_checked_before_the_caller_runs() {
    let scalar = |value: Json| {
        check(|site| {
            site.layout.argument_group = None;
            site.layout.parameters.truncate(1);
            site.arguments = serde_json::from_value(json!([value])).unwrap();
        })
    };
    scalar(json!({"tag": "reference", "name": "requested"})).unwrap();
    refused(
        scalar(json!({"tag": "bool", "value": true})),
        "call argument 'amount' requires a value of type UIntRange<256>",
    );
    let list = json!([{"tag": "reference", "name": "requested"}]);
    refused(
        check(|site| site.arguments = serde_json::from_value(list.clone()).unwrap()),
        "argument 'order' must be one record with named fields",
    );
    for guard in [true, false] {
        let changed = json!({"tag": "bytes32Literal", "values": vec![0; 32]});
        let changed: Expr = serde_json::from_value(changed).unwrap();
        let other: Expr = serde_json::from_value(json!({"tag": "bool", "value": true})).unwrap();
        refused(
            check(|site| {
                if guard {
                    site.guard = changed.clone();
                } else {
                    site.target = other.clone();
                }
            }),
            "a call needs a Bool guard and a Bytes32 target",
        );
    }
}

#[test]
fn compiled_order_runs_from_the_caller_to_the_callee_without_a_ledger() -> Result<()> {
    let circuit = |bytes: &[u8]| crate::load_circuit(bytes).unwrap();
    let caller_circuit = circuit(include_bytes!(
        "../../../tests/fixtures/grouped-call/GroupedCallArguments/OrderVault.forward.zkir"
    ));
    let callee_circuit = circuit(include_bytes!(
        "../../../tests/fixtures/grouped-call/GroupedCallArguments/OrderTarget.pay.zkir"
    ));
    let parent = ContractAddress(HashOutput([21; 32]));
    let child = ContractAddress(HashOutput([22; 32]));
    let (plan, site) = caller();
    let inputs = caller_inputs(true);
    site.validate(&plan, &inputs)?;
    let vault = |total: &str, accepted: bool| {
        BTreeMap::from([
            ("total".into(), json!(total)),
            ("accepted".into(), json!(accepted)),
        ])
    };
    let context = QueryContext::new(create_state(&plan, &vault("0", false))?, parent);
    let mut cursor = PreparationCursor::from_context(
        &plan,
        &inputs,
        context.clone(),
        &INITIAL_PARAMETERS,
        true,
    )?;
    while !claims(&plan.operations[cursor.next_operation]) {
        cursor.step()?;
    }
    let arguments = site.evaluate_arguments(&cursor.env)?;
    let callee = callee();
    let bound = bind_arguments(
        &callee,
        site.layout.argument_group.as_deref(),
        &site.layout.parameters,
        &arguments,
    )?;
    let calls = |count: &str| BTreeMap::from([("calls".into(), json!(count))]);
    let mut callee_context = QueryContext::new(create_state(&callee, &calls("0"))?, child);
    callee_context.call_context.caller = Some(PublicAddress::Contract(parent));
    let execute = |inputs: &BTreeMap<String, Json>| {
        let execution = crate::prepare_with_context(
            &callee,
            inputs,
            callee_context.clone(),
            &INITIAL_PARAMETERS,
        )?;
        crate::check(&execution, &callee_circuit)?;
        anyhow::Ok(execution)
    };
    let paid = execute(&bound)?;
    let received = project(paid.returns(), &site.layout.returns)?;
    let mut additions = BTreeMap::from([(site.opening.clone(), json!("101"))]);
    additions.extend(
        site.wires
            .iter()
            .cloned()
            .zip(received.iter().map(Value::public_json)),
    );
    cursor.supply_inputs(&additions)?;
    let forwarded = finish_preparation(cursor)?;
    crate::check(&forwarded, &caller_circuit)?;
    assert_eq!(
        forwarded.after.state,
        create_state(&plan, &vault("7", true))?
    );
    assert_eq!(paid.after.state, create_state(&callee, &calls("1"))?);
    let assemble = |execution: &Execution| {
        let call =
            |execution, circuit, initial_context, entry: &[u8], opening: u64| CheckedNativeCall {
                execution,
                circuit,
                initial_context,
                entry_point: EntryPointBuf(entry.to_vec()),
                communication_commitment_rand: opening.into(),
            };
        assemble_checked_calls(
            &[
                call(&forwarded, &caller_circuit, context.clone(), b"forward", 53),
                call(
                    execution,
                    &callee_circuit,
                    callee_context.clone(),
                    b"pay",
                    101,
                ),
            ],
            &INITIAL_PARAMETERS,
            1_800_000_000,
            &mut OsRng,
        )
    };
    assemble(&paid)?;
    for name in bound.keys() {
        let mut changed = bound.clone();
        changed.insert(name.clone(), json!("0"));
        refused_in(name, assemble(&execute(&changed)?), UNMATCHED_CLAIM);
    }
    Ok(())
}

#[test]
fn ordered_scalars_are_refused_for_a_callee_record_of_any_size() -> Result<()> {
    let native = |name: &str| Field {
        name: name.into(),
        nominal: None,
        ty: "Native".into(),
    };
    let values = [7u64, 3, 1].map(|value| Value::Native(value.into()));
    for size in 1..=3 {
        let mut plan = callee();
        plan.call_inputs.truncate(size);
        plan.call_input_views[0].fields.truncate(size);
        let layout: Vec<_> = ["a", "b", "c"][..size]
            .iter()
            .map(|name| native(name))
            .collect();
        let arguments = Arguments::Ordered(values[..size].to_vec());
        refused(
            bind_arguments(&plan, None, &layout, &arguments),
            "takes argument 'request' as one record, not scalar arguments. Expected fields: request.amount",
        );
    }
    let scalar: Plan = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/contract-caller/321/ProtectedCallee.move.impact.json"
    ))?;
    let one = Arguments::Ordered(values[..1].to_vec());
    assert_eq!(
        bind_arguments(&scalar, None, &[native("amount")], &one)?,
        BTreeMap::from([("amount".into(), json!("7"))])
    );
    Ok(())
}

#[test]
fn compiled_grouped_call_bundles_have_no_host_witness() {
    let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/grouped-call");
    let folder = Fixture::new();
    for (source, contract, called) in [
        ("GroupedCallArguments", "OrderVault", "forward"),
        ("GroupedCallArguments", "OrderTarget", "pay"),
        ("GroupedCallResults", "PaymentVault", "forward"),
        ("GroupedCallResults", "PaymentTarget", "pay"),
    ] {
        let recipe = emitted_recipe(
            &format!("tests/{source}.lean"),
            &fixtures.join(source),
            &format!("{contract}.{called}"),
        );
        bundles::assemble(recipe, &folder.path(contract)).unwrap();
        let bundle = folder.verified(contract);
        assert!(
            bundle
                .manifest()
                .entries
                .iter()
                .all(|entry| !matches!(entry.role, Role::WitnessBinding | Role::WitnessControl))
        );
        let plan: Plan = serde_json::from_slice(bundle.file(Role::Plan).unwrap()).unwrap();
        assert_eq!(plan.entrypoint, called);
    }
}

#[test]
fn bundle_refuses_a_callee_record_that_differs_from_the_compiler_metadata() {
    let fixtures = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/grouped-call/GroupedCallArguments");
    let folder = Fixture::new();
    let emitted = folder.path("emitted");
    fs::create_dir(&emitted).unwrap();
    for file in [
        "noctium.json",
        "OrderTarget.pay.impact.json",
        "OrderTarget.pay.zkir",
    ] {
        fs::copy(fixtures.join(file), emitted.join(file)).unwrap();
    }
    let mut metadata: Json =
        serde_json::from_slice(&fs::read(emitted.join("noctium.json")).unwrap()).unwrap();
    let entry = metadata["contracts"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|contract| contract["name"] == "OrderTarget")
        .unwrap();
    entry["entrypoints"][0]["callInputViews"][0]["name"] = json!("other");
    fs::write(emitted.join("noctium.json"), metadata.to_string()).unwrap();
    let recipe = emitted_recipe(
        "tests/GroupedCallArguments.lean",
        &emitted,
        "OrderTarget.pay",
    );
    refused(
        bundles::assemble(recipe, &folder.path("changed")),
        "native call input views differ from compiler metadata",
    );
}

#[test]
fn argument_record_layout_matches_the_compiler_digest() {
    let (_, site) = caller();
    assert_eq!(
        crate::artifacts::digest(&serde_json::to_vec(&site.layout).unwrap()),
        site.interface_digest
    );
}
