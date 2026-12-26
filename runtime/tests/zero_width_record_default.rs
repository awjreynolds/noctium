#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session},
    create_state,
    host::{self, Capability, Context, Limits},
    prepare,
    zkir::IrSource,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

const PACKET: &str = "ZeroWidthRecordDefault.Packet";
const INNER: &str = "ZeroWidthRecordDefault.Inner";

fn packet(count: &str, enabled: bool) -> Json {
    json!({
        "kind":"struct", "id":PACKET,
        "fields":[
            {"name":"inner","value":{
                "kind":"struct", "id":INNER,
                "fields":[
                    {"name":"emptyBytes","value":{"kind":"bytes","values":[]}},
                    {"name":"emptyVector","value":{"kind":"vector","items":[]}},
                    {"name":"count","value":{"kind":"uint","maximum":"255","value":count}}
                ]
            }},
            {"name":"enabled","value":{"kind":"bool","value":enabled}}
        ]
    })
}

fn session(control: &Json, packet: Json) -> Result<Session> {
    let binding = control["binding"]
        .as_str()
        .expect("embedded witness binding");
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([("packet".into(), packet)]),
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
#[ignore = "requires fresh artifacts in NOCTIUM_ZERO_WIDTH_RECORD_DEFAULT_DIR"]
fn nested_record_default_preserves_zero_width_members() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_ZERO_WIDTH_RECORD_DEFAULT_DIR")
            .expect("NOCTIUM_ZERO_WIDTH_RECORD_DEFAULT_DIR"),
    );
    let stem = "ZeroWidthRecordDefault.compare";
    let control: Json = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let plan: Plan = serde_json::from_reader(fs::File::open(
        directory.join(format!("{stem}.impact.json")),
    )?)?;
    let circuit = IrSource::load(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    let fields = ["packet.inner.count", "packet.enabled"];
    assert_eq!(plan.call_inputs, fields);
    assert_eq!(plan.returns.len(), 3);
    assert_eq!(binding["inputBindings"][0]["name"], "packet");
    assert_eq!(binding["inputBindings"][0]["inputs"], json!(fields));

    let uint8 = json!({"kind":"scalar","leaf":{"kind":"uint","maximum":"255"}});
    let layout = json!({
        "kind":"struct","id":PACKET,
        "fields":[
            {"name":"inner","layout":{
                "kind":"struct","id":INNER,
                "fields":[
                    {"name":"emptyBytes","layout":{"kind":"bytes","length":0}},
                    {"name":"emptyVector","layout":{"kind":"vector","length":0,"element":uint8}},
                    {"name":"count","layout":uint8}
                ]
            }},
            {"name":"enabled","layout":{"kind":"scalar","leaf":{"kind":"bool"}}}
        ]
    });
    let input_type = control["inputs"][0]["type"]
        .as_str()
        .and_then(|ty| ty.strip_prefix("Aggregate:"))
        .expect("logical packet aggregate");
    let input_schema = &binding["types"]
        .as_array()
        .unwrap()
        .iter()
        .find(|ty| ty["id"] == input_type)
        .expect("bound packet type")["schema"];
    assert_eq!(input_schema["layout"], layout);
    assert_eq!(input_schema["counts"]["leaves"], 2);
    let baseline_view = plan
        .return_views
        .iter()
        .find(|view| view.name == "baseline")
        .expect("logical default packet");
    assert_eq!(baseline_view.schema["layout"], layout);
    assert_eq!(baseline_view.schema["counts"]["leaves"], 2);
    assert_eq!(baseline_view.fields.len(), 2);

    let state = create_state(&plan, &BTreeMap::new())?;
    let baseline = packet("0", false);
    let verify = |value, physical: [u64; 2], equal| -> Result<BTreeMap<String, Json>> {
        let mut session = session(&control, value)?;
        assert_eq!(
            session.advance()?,
            json!({"abiVersion":1,"status":"completed","result":{
                "kind":"struct","id":"ZeroWidthRecordDefault.compare.Output",
                "fields":[
                    {"name":"baseline","value":baseline},
                    {"name":"equalValue","value":{"kind":"bool","value":equal}}
                ]
            }}),
        );
        let completion = session.private_completion(&binding["nativeRelation"])?;
        let inputs = serde_json::from_value(completion["inputs"].clone())?;
        let execution = prepare(
            &plan,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(execution.preimage.inputs, physical.map(Fr::from));
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([
                ("baseline".into(), baseline.clone()),
                ("same".into(), json!(equal)),
            ]),
        );
        Ok(inputs)
    };

    let default_inputs = verify(baseline.clone(), [0, 0], true)?;
    verify(packet("1", false), [1, 0], false)?;
    verify(packet("0", true), [0, 1], false)?;

    let mut nonempty_bytes = baseline.clone();
    nonempty_bytes["fields"][0]["value"]["fields"][0]["value"]["values"] = json!([1]);
    let mut nonempty_vector = baseline;
    nonempty_vector["fields"][0]["value"]["fields"][1]["value"]["items"] =
        json!([{"kind":"uint","maximum":"255","value":"1"}]);
    for (invalid, expected_error) in [
        (nonempty_bytes, "aggregate byte length mismatch"),
        (nonempty_vector, "aggregate vector length mismatch"),
    ] {
        let error = session(&control, invalid)
            .err()
            .expect("malformed logical packet must fail session admission");
        assert!(format!("{error:#}").contains(expected_error), "{error:#}");
    }

    let mut changed_plan = plan.clone();
    let count_output = changed_plan
        .returns
        .iter_mut()
        .find(|output| output.name == baseline_view.fields[0])
        .expect("first physical default field is count");
    count_output.expression = Expr::Constant { value: "1".into() };
    let changed = prepare(
        &changed_plan,
        &default_inputs,
        &state,
        &ledger::structure::INITIAL_PARAMETERS,
        ContractAddress::default(),
    )?;
    assert_eq!(changed.returns_json()["baseline"], packet("1", false));
    refused(
        changed.preimage.check(&circuit),
        "Communications commitment mismatch",
    );
    Ok(())
}
