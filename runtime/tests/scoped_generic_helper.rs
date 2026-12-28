#[path = "common/exact.rs"]
mod exact;
#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use refusal::refused;
use serde::Deserialize;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, env, fs, fs::File, path::PathBuf};
use transient_crypto::curve::Fr;

#[derive(Deserialize)]
#[serde(rename_all = "camelCase")]
struct CompactOracle {
    argument_maxima: [u64; 2],
    cases: [CompactCase; 2],
}

#[derive(Deserialize)]
struct CompactCase {
    inputs: [String; 2],
    calls: [[String; 2]; 2],
    result: [String; 2],
}

#[test]
#[ignore = "requires fresh ScopedGenericHelper outputs and compact.json in NOCTIUM_SCOPED_GENERIC_DIR"]
fn scoped_generic_witness_calls_match_compact() -> anyhow::Result<()> {
    let directory = PathBuf::from(env::var("NOCTIUM_SCOPED_GENERIC_DIR")?);
    let oracle: CompactOracle =
        serde_json::from_reader(File::open(directory.join("compact.json"))?)?;
    let stem = "ScopedGenericHelper.compare";
    let plan: Plan =
        serde_json::from_reader(File::open(directory.join(format!("{stem}.impact.json")))?)?;
    let relation_bytes = fs::read(directory.join(format!("{stem}.zkir")))?;
    let relation: Json = serde_json::from_slice(&relation_bytes)?;
    let circuit = load_circuit(relation_bytes.as_slice())?;
    let control: Json = serde_json::from_reader(File::open(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let encoded = control["binding"]
        .as_str()
        .expect("embedded witness binding");
    let binding: Json = serde_json::from_str(encoded)?;
    let digest = hex::encode(Sha256::digest(encoded.as_bytes()));
    let state = create_state(&plan, &BTreeMap::new())?;

    let [small_max, wide_max] = oracle.argument_maxima;
    let inputs = binding["inputBindings"]
        .as_array()
        .expect("entry input bindings");
    assert_eq!(inputs.len(), 2);
    for (input, (name, max)) in inputs
        .iter()
        .zip([("small", small_max), ("wide", wide_max)])
    {
        assert_eq!(input["name"], name);
        assert_eq!(input["type"], format!("UIntRange<{}>", max + 1));
    }
    let calls = binding["calls"].as_array().expect("witness calls");
    assert_eq!(calls.len(), 2);
    assert_ne!(calls[0]["site"], calls[1]["site"]);
    assert_ne!(calls[0]["path"], calls[1]["path"]);

    let provider = "ScopedGenericHelper.observe";
    let specialization: Json = serde_json::from_reader(File::open(
        directory.join("ScopedGenericHelper.scopedCompare.specialization.json"),
    )?)?;
    assert_eq!(specialization["sourceExport"], "compare");
    let instances: Vec<_> = specialization["declarations"]
        .as_array()
        .expect("specialization declarations")
        .iter()
        .filter(|declaration| declaration["witnesses"][0]["name"] == provider)
        .collect();
    let [small_instance, wide_instance] = instances.as_slice() else {
        anyhow::bail!("expected two instances of the observation helper");
    };
    assert_eq!(small_instance["sourceScope"], wide_instance["sourceScope"]);
    assert_eq!(
        small_instance["sourceOrdinal"],
        wide_instance["sourceOrdinal"]
    );
    for (instance, maximum) in [(*small_instance, small_max), (*wide_instance, wide_max)] {
        let width = json!({"uint": {"maximum": maximum.to_string()}});
        assert_eq!(instance["arguments"][0]["type"]["value"], width);
        assert_eq!(instance["result"], width);
    }

    let witness = &control["witnesses"][0];
    let operation = witness["operation"].as_str().expect("provider operation");
    let capability = witness["capability"].as_str().expect("provider capability");
    let attempt = "2".repeat(64);
    let session = |small: &str, wide: &str| {
        let capability_for = |id: &str, op: &str| Capability {
            id: id.into(),
            namespace: "noctium".into(),
            key_prefix: "noctium/".into(),
            operations: vec![op.into()],
        };
        Session::from_json_with_invocation_target(
            control.clone(),
            BTreeMap::from([("small".into(), json!(small)), ("wide".into(), json!(wide))]),
            Context {
                protocol_version: host::PROTOCOL_VERSION,
                namespace: "noctium".into(),
                base_revision: "r0".into(),
                attempt_id: attempt.clone(),
                capabilities: vec![
                    capability_for("commit", host::CAS),
                    capability_for(capability, operation),
                ],
                operations: vec![Operation {
                    operation: operation.into(),
                    argument_schema: BTreeMap::from([
                        ("left".into(), "Native".into()),
                        ("right".into(), "Native".into()),
                    ]),
                    result_schema: "Native".into(),
                }],
                providers: vec![Provider {
                    input: provider.into(),
                    operation: operation.into(),
                    capability: capability.into(),
                    arguments: BTreeMap::new(),
                }],
                commit_capability: "commit".into(),
                limits: Limits::default(),
            },
            Some(&digest),
            Some(InvocationTarget {
                contract_address: "a".repeat(64),
                entrypoint: "compare".into(),
            }),
        )
    };
    exact::refused(
        session(&(small_max + 1).to_string(), "513"),
        "unsigned value outside declared type",
    );
    exact::refused(
        session("7", &(wide_max + 1).to_string()),
        "unsigned value outside declared type",
    );

    for case in oracle.cases {
        let mut invocation = session(&case.inputs[0], &case.inputs[1])?;
        for [left, right] in case.calls {
            let pending = invocation.advance()?;
            assert_eq!(pending["status"], "need_host");
            let request = &pending["request"];
            assert_eq!(request["name"], provider);
            assert_eq!(
                invocation.private_request()?["arguments"],
                json!({"left": left, "right": right})
            );
            let reply: TypedResponse = serde_json::from_value(json!({
                "protocolVersion": 2,
                "requestId": request["requestId"],
                "attemptId": attempt,
                "outcome": "value",
                "operation": request["operation"],
                "capability": request["capability"],
                "schema": request["schema"],
                "value": left,
            }))?;
            invocation.resume_typed(reply)?;
        }
        let completed = invocation.advance()?;
        assert_eq!(completed["status"], "completed");
        let expected = json!({"kind":"tuple", "items":[
            {"kind":"uint", "maximum":small_max.to_string(), "value":case.result[0]},
            {"kind":"uint", "maximum":wide_max.to_string(), "value":case.result[1]},
        ]});
        assert_eq!(completed["result"], expected);

        let completion = invocation.private_completion(&relation)?;
        let inputs = serde_json::from_value(completion["inputs"].clone())?;
        let mut execution = prepare(
            &plan,
            &inputs,
            &state,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), expected)])
        );
        let [first, second] = case.result.map(|value| value.parse::<u64>());
        let observed = [Fr::from(first?), Fr::from(second?)];
        assert_eq!(execution.preimage.private_transcript, observed);
        for (index, value) in observed.into_iter().enumerate() {
            // Change just one provider value, keeping its width and the accepted public statement.
            execution.preimage.private_transcript[index] = value - Fr::from(1u64);
            refused(
                execution.preimage.check(circuit.as_ir()),
                "Failed direct assertion",
            );
            execution.preimage.private_transcript[index] = value;
        }
    }
    Ok(())
}
