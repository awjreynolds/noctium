#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn packet(enabled: bool, first: &str, second: &str) -> Json {
    json!({
        "kind":"struct",
        "id":"GroupedRecordTupleInput.Packet",
        "fields":[
            {"name":"enabled","value":{"kind":"bool","value":enabled}},
            {"name":"values","value":{"kind":"vector","items":[
                {"kind":"uint","maximum":"255","value":first},
                {"kind":"uint","maximum":"255","value":second}
            ]}}
        ]
    })
}

fn pair(value: Json, suffix: &str) -> Json {
    json!({"kind":"tuple","items":[
        value, {"kind":"uint","maximum":"255","value":suffix}
    ]})
}

fn session(control: &Json, value: Json) -> anyhow::Result<Session> {
    let binding = control["binding"]
        .as_str()
        .expect("embedded witness binding");
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("pair".into(), value)]),
        Context {
            protocol_version: 1,
            namespace: "noctium".into(),
            base_revision: "r0".into(),
            attempt_id: "a".repeat(64),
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
            entrypoint: "compare".into(),
        }),
    )
}

#[test]
#[ignore = "requires fresh GroupedRecordTupleInput artifacts in NOCTIUM_GROUPED_RECORD_TUPLE_DIR"]
fn grouped_record_tuple_keeps_declaration_order_and_native_outputs() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_GROUPED_RECORD_TUPLE_DIR")
            .expect("NOCTIUM_GROUPED_RECORD_TUPLE_DIR"),
    );
    let stem = "GroupedRecordTupleInput.compare";
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let metadata: Json = serde_json::from_slice(&fs::read(directory.join("noctium.json"))?)?;
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let fields = [
        "pair.0.enabled",
        "pair.0.values.0",
        "pair.0.values.1",
        "pair.1",
    ];
    assert_eq!(plan.call_inputs, fields);
    assert_eq!(control["inputs"][0]["name"], "pair");
    assert_eq!(control["inputs"][0]["visibility"], "private");
    assert_eq!(binding["inputBindings"][0]["inputs"], json!(fields));
    let layout = &binding["types"][0]["schema"]["layout"];
    assert_eq!(layout["kind"], "tuple");
    assert_eq!(layout["items"][0]["id"], "GroupedRecordTupleInput.Packet");
    assert_eq!(layout["items"][0]["fields"][0]["name"], "enabled");
    assert_eq!(layout["items"][0]["fields"][1]["name"], "values");
    assert_eq!(layout["items"][0]["fields"][1]["layout"]["length"], 2);
    let entrypoint = &metadata["contracts"][0]["entrypoints"][0];
    assert_eq!(entrypoint["callInputViews"][0]["name"], "pair");
    assert_eq!(
        entrypoint["callInputViews"][0]["fields"],
        json!([
            {"name":"pair.0.enabled","type":"Bool"},
            {"name":"pair.0.values.0","type":"UIntRange<256>"},
            {"name":"pair.0.values.1","type":"UIntRange<256>"},
            {"name":"pair.1","type":"UIntRange<256>"}
        ])
    );

    let initial = create_state(&plan, &BTreeMap::new())?;
    let baseline = packet(false, "0", "0");
    for (value, expected) in [
        (pair(baseline.clone(), "0"), [0u64, 0, 0, 0]),
        (pair(packet(true, "0", "255"), "7"), [1u64, 0, 255, 7]),
    ] {
        let mut invocation = session(&control, value.clone())?;
        assert_eq!(invocation.advance()?["status"], "completed");
        let completion = invocation.private_completion(&binding["nativeRelation"])?;
        let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
        let execution = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.preimage.inputs, expected.map(Fr::from));
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("baseline".into(), baseline.clone()),
                ("observed".into(), value),
            ])
        );
    }

    let short_tuple = json!({"kind":"tuple","items":[baseline.clone()]});
    exact::refused(
        session(&control, short_tuple),
        "aggregate tuple arity mismatch",
    );
    let short_vector = pair(
        json!({
            "kind":"struct", "id":"GroupedRecordTupleInput.Packet", "fields":[
                {"name":"enabled","value":{"kind":"bool","value":true}},
                {"name":"values","value":{"kind":"vector","items":[
                    {"kind":"uint","maximum":"255","value":"0"}
                ]}}
            ]
        }),
        "7",
    );
    exact::refused(
        session(&control, short_vector),
        "aggregate vector length mismatch",
    );

    let mut invocation = session(&control, pair(packet(true, "0", "255"), "7"))?;
    assert_eq!(invocation.advance()?["status"], "completed");
    let completion = invocation.private_completion(&binding["nativeRelation"])?;
    let inputs: BTreeMap<String, Json> = serde_json::from_value(completion["inputs"].clone())?;
    let mut changed_plan = plan.clone();
    let output_name = changed_plan.return_views[1].fields[2].clone();
    changed_plan
        .returns
        .iter_mut()
        .find(|output| output.name == output_name)
        .unwrap()
        .expression = Expr::Constant {
        value: "254".into(),
    };
    let changed = prepare(
        &changed_plan,
        &inputs,
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    refused(
        changed.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
