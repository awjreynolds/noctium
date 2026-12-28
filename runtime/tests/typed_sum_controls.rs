#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    CheckedCircuit, Expr, Plan, Value, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn start(control: &Json, entrypoint: &str, inputs: BTreeMap<String, Json>) -> Result<Session> {
    let binding_text = control["binding"].as_str().expect("witness binding");
    let pin = hex::encode(Sha256::digest(binding_text.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        inputs,
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: "b".repeat(64),
            capabilities: vec![Capability {
                id: "commit".into(),
                namespace: "noctium".into(),
                key_prefix: "noctium/".into(),
                operations: vec![host::CAS.into()],
            }],
            operations: vec![],
            providers: vec![],
            commit_capability: "commit".into(),
            limits: Limits::default(),
        },
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: entrypoint.into(),
        }),
    )
}

type Inputs = BTreeMap<String, Json>;

fn load(variable: &str, stem: &str) -> Result<(Plan, CheckedCircuit, Json)> {
    let dir = PathBuf::from(std::env::var(variable)?);
    let open = |suffix: &str| fs::File::open(dir.join(format!("{stem}.{suffix}")));
    Ok((
        serde_json::from_reader(open("impact.json")?)?,
        load_circuit(open("zkir")?)?,
        serde_json::from_reader(open("witness.control.json")?)?,
    ))
}

fn native_inputs(control: &Json, entry: &str, args: Inputs) -> Result<Inputs> {
    let binding: Json = serde_json::from_str(control["binding"].as_str().expect("binding"))?;
    let mut session = start(control, entry, args)?;
    assert_eq!(session.advance()?["status"], "completed");
    let completion = session.private_completion(&binding["nativeRelation"])?;
    Ok(serde_json::from_value(completion["inputs"].clone())?)
}

fn view<'a>(plan: &'a Plan, name: &str) -> &'a noctium_runtime::ReturnView {
    plan.return_views
        .iter()
        .find(|v| v.name == name)
        .expect("logical return")
}

fn id<'a>(plan: &'a Plan, name: &str) -> &'a str {
    view(plan, name).schema["layout"]["id"]
        .as_str()
        .expect("nominal id")
}

fn change_return(plan: &Plan, name: &str, index: usize, replacement: Expr) -> Plan {
    let field = &view(plan, name).fields[index];
    let mut altered = plan.clone();
    altered
        .returns
        .iter_mut()
        .find(|v| v.name == *field)
        .expect("return leaf")
        .expression = replacement;
    altered
}

fn maybe(id: &str, is_some: bool, value: Json) -> Json {
    json!({
        "kind":"struct", "id":id,
        "fields":[
            {"name":"is_some","value":{"kind":"bool","value":is_some}},
            {"name":"value","value":value}
        ]
    })
}

fn nested(outer: bool, inner: bool, value: u16) -> Json {
    maybe(
        "NestedMaybeInput.MaybeMaybeUInt8",
        outer,
        maybe(
            "NestedMaybeInput.MaybeUInt8",
            inner,
            json!({"kind":"uint","maximum":"255","value":value.to_string()}),
        ),
    )
}

fn either(id: &str, is_left: bool, left: Json, right: Json) -> Json {
    json!({
        "kind":"struct",
        "id":id,
        "fields":[
            {"name":"is_left","value":{"kind":"bool","value":is_left}},
            {"name":"left","value":left},
            {"name":"right","value":right}
        ]
    })
}

#[test]
#[ignore = "requires fresh NestedMaybeInput and NestedMaybeUInt artifacts"]
fn supplied_maybe_keeps_inactive_values_and_constructors_clear_them() -> Result<()> {
    let (echo, echo_relation, control) =
        load("NOCTIUM_NESTED_MAYBE_INPUT_DIR", "NestedMaybeInput.echo")?;
    let (make, make_relation, constructor) =
        load("NOCTIUM_NESTED_MAYBE_UINT_DIR", "NestedMaybeUInt.inspect")?;
    let state = create_state(&echo, &BTreeMap::new())?;
    let run = |plan: &Plan, inputs: &Inputs| {
        prepare(
            plan,
            inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )
    };

    for (outer, inner, value, expected) in [
        (false, true, 255, [0, 0, 0]),
        (true, false, 255, [1, 0, 0]),
        (true, true, 0, [1, 1, 0]),
        (true, true, 255, [1, 1, 255]),
    ] {
        let source = nested(outer, inner, value);
        for inner_type in [true, false] {
            let mut wrong = source.clone();
            if inner_type {
                wrong["fields"][1]["value"]["id"] = json!("NestedMaybeInput.OtherUInt8");
            } else {
                wrong["id"] = json!("NestedMaybeInput.OtherMaybeUInt8");
            }
            let error = start(&control, "echo", BTreeMap::from([("value".into(), wrong)]))
                .err()
                .expect("wrong nominal declaration");
            assert_eq!(format!("{error:#}"), "aggregate nominal type mismatch");
        }
        let raw_inputs = native_inputs(
            &control,
            "echo",
            BTreeMap::from([("value".into(), source.clone())]),
        )?;
        let echoed = run(&echo, &raw_inputs)?;
        check(&echoed, &echo_relation)?;
        assert_eq!(echoed.returns_json()["echoed"], source);

        let args = BTreeMap::from([
            ("outer".into(), json!(outer)),
            ("inner".into(), json!(inner)),
            ("value".into(), json!(value.to_string())),
        ]);
        let args = native_inputs(&constructor, "inspect", args)?;
        let built = run(&make, &args)?;
        check(&built, &make_relation)?;
        let lanes = built
            .returns()
            .iter()
            .map(|(_, v)| v.clone())
            .collect::<Vec<_>>();
        assert_eq!(lanes, expected.map(|x: u64| Value::Native(Fr::from(x))));
        for index in [0, 1] {
            let changed = change_return(
                &make,
                "result",
                index,
                Expr::Constant {
                    value: (1 - expected[index]).to_string(),
                },
            );
            let altered = run(&changed, &args)?;
            assert_ne!(built.returns_json(), altered.returns_json());
            refused_in(
                format_args!("accepted changed tag at index {index}"),
                altered.preimage.check(make_relation.as_ir()),
                "Communications commitment mismatch",
            );
        }
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh TypedSumControls artifacts in NOCTIUM_TYPED_SUM_CONTROLS_DIR"]
fn opaque_either_preserves_supplied_arms_and_defaults_the_unselected_arm() -> Result<()> {
    let (plan, circuit, control) = load("NOCTIUM_TYPED_SUM_CONTROLS_DIR", "TypedSumControls.echo")?;
    let state = |seen: bool| create_state(&plan, &BTreeMap::from([("seen".into(), json!(seen))]));
    let text = json!({"kind":"opaqueString","value":"A\u{0}B"});
    let bytes = json!({"kind":"opaqueBytes","values":[0,255,0,1]});
    for tag in [true, false] {
        let args = BTreeMap::from([
            ("tag".into(), json!(tag)),
            ("text".into(), text.clone()),
            ("binary".into(), bytes.clone()),
        ]);
        let mut wrong = args.clone();
        wrong.insert(
            if tag { "binary" } else { "text" }.into(),
            if tag { text.clone() } else { bytes.clone() },
        );
        exact::refused(
            start(&control, "echo", wrong),
            if tag {
                "invalid opaque byte object"
            } else {
                "invalid opaque string object"
            },
        );
        let inputs = native_inputs(&control, "echo", args)?;
        let initial = state(!tag)?;
        let run = |plan: &Plan| {
            prepare(
                plan,
                &inputs,
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
        };
        let execution = run(&plan)?;
        check(&execution, &circuit)?;
        assert_eq!(execution.after.state.get_ref(), state(tag)?.get_ref());
        assert_eq!(
            execution.returns_json()["echoed"],
            either(
                "TypedSumControls.TextOrBytes",
                tag,
                text.clone(),
                bytes.clone()
            )
        );
        assert_eq!(
            execution.returns_json()["selected"],
            either(
                id(&plan, "selected"),
                tag,
                if tag {
                    text.clone()
                } else {
                    json!({"kind":"opaqueString","value":""})
                },
                if tag {
                    json!({"kind":"opaqueBytes","values":[]})
                } else {
                    bytes.clone()
                },
            )
        );

        // Clearing the inactive raw arm changes the committed result even when
        // the separately constructed Either already defaults the same arm.
        let (index, ty) = if tag {
            (2, "OpaqueBytes")
        } else {
            (1, "OpaqueString")
        };
        let changed = change_return(&plan, "echoed", index, Expr::OpaqueEmpty { ty: ty.into() });
        let altered = run(&changed)?;
        assert_eq!(
            execution.returns_json()["selected"],
            altered.returns_json()["selected"]
        );
        assert_ne!(
            execution.returns_json()["echoed"],
            altered.returns_json()["echoed"]
        );
        refused(
            altered.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }
    Ok(())
}

#[test]
#[ignore = "requires fresh TypedSumControls artifacts in NOCTIUM_TYPED_SUM_CONTROLS_DIR"]
fn maybe_vector_none_defaults_each_element() -> Result<()> {
    let (plan, circuit, control) =
        load("NOCTIUM_TYPED_SUM_CONTROLS_DIR", "TypedSumControls.options")?;
    let vector = |flag| {
        json!({"kind":"vector","items":[
            {"kind":"bool","value":flag},{"kind":"bool","value":flag}
        ]})
    };
    let args = BTreeMap::from([("pair".into(), vector(true))]);
    let inputs = native_inputs(&control, "options", args)?;
    let state = create_state(&plan, &BTreeMap::from([("seen".into(), json!(true))]))?;
    let execution = prepare(
        &plan,
        &inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    check(&execution, &circuit)?;
    let expected_id = id(&plan, "presentPair");
    assert_eq!(
        execution.returns_json()["presentPair"],
        maybe(expected_id, true, vector(true))
    );
    assert_eq!(
        execution.returns_json()["absentPair"],
        maybe(expected_id, false, vector(false))
    );
    Ok(())
}
