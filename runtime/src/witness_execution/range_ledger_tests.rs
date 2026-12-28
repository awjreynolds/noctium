use super::ledger_tests::{advance_native, complete_native_inputs, source_execution};
use super::*;
use crate::refusal::refused;
use crate::{Plan, create_state};
use serde_json::json;

const PLAN: &str = include_str!(
    "../../tests/fixtures/finite-range-witness/321/FiniteRangeWitness.update.impact.json"
);
const CIRCUIT: &[u8] =
    include_bytes!("../../tests/fixtures/finite-range-witness/321/FiniteRangeWitness.update.zkir");
const CONTROL: &[u8] = include_bytes!(
    "../../tests/fixtures/finite-range-witness/321/FiniteRangeWitness.update.witness.control.json"
);
const BINDING: &[u8] = include_bytes!(
    "../../tests/fixtures/finite-range-witness/321/FiniteRangeWitness.update.witness.json"
);

fn range_context(attempt: &str) -> host::Context {
    serde_json::from_value(json!({
        "protocolVersion":1,"namespace":"noctium","baseRevision":"r0","attemptId":attempt,
        "capabilities":[
            {"id":"step","namespace":"noctium","keyPrefix":"loop/","operations":["noctium.range-step.v1"]},
            {"id":"private","namespace":"noctium","keyPrefix":"loop/","operations":[host::STAGE]},
            {"id":"commit","namespace":"noctium","keyPrefix":"loop/","operations":[host::CAS]}
        ],
        "operations":[{"operation":"noctium.range-step.v1","argumentSchema":{"index":"Native","before":"Native"},"resultSchema":"Native"}],
        "providers":[{"input":"step","operation":"noctium.range-step.v1","capability":"step","arguments":{}}],
        "commitCapability":"commit"
    })).unwrap()
}

#[test]
fn finite_range_orders_state_dependent_providers_and_private_stages() {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))])).unwrap();
    for enabled in [true, false] {
        let attempt = if enabled {
            "a".repeat(64)
        } else {
            "b".repeat(64)
        };
        let context = range_context(&attempt);
        let expected = if enabled { "6" } else { "0" };
        let (mut execution, plan, circuit) = source_execution(
            PLAN,
            CIRCUIT,
            CONTROL,
            BINDING,
            BTreeMap::from([
                ("enabled".into(), json!(enabled)),
                ("expected".into(), json!(expected)),
            ]),
            &initial,
            context,
        );
        if enabled {
            for (index, before) in [(1, 0), (2, 1), (3, 3)] {
                let status = execution.advance().unwrap();
                assert_eq!(status["status"], "need_host");
                let request = &status["request"];
                assert_eq!(request["name"], "step");
                let private = execution.private_request().unwrap();
                assert_eq!(
                    private["arguments"],
                    json!({"index":index.to_string(),"before":before.to_string()})
                );
                if index > 1 {
                    assert_eq!(
                        private["invocationWrites"]["loop/last"]["value"],
                        (index - 1).to_string()
                    );
                }
                let response = serde_json::from_value(json!({
                    "protocolVersion":2,"requestId":request["requestId"],"attemptId":attempt,
                    "operation":request["operation"],"capability":request["capability"],"schema":request["schema"],
                    "outcome":"value","value":index.to_string()
                })).unwrap();
                execution.resume_typed(response).unwrap();
            }
        }
        let result = execution.advance().unwrap();
        assert_eq!(result["status"], "completed");
        assert_eq!(result["result"], expected);
        let session = execution.session.as_mut().unwrap();
        let relation = serde_json::from_slice(CIRCUIT).unwrap();
        let completion = session.private_completion(&relation).unwrap();
        if enabled {
            assert_eq!(completion["hostWrites"]["loop/last"]["value"], "3");
        } else {
            assert_eq!(completion["hostWrites"], json!({}));
        }
        let inputs = complete_native_inputs(session, &relation);
        let native = advance_native(&plan, &circuit, &initial, &inputs);
        assert_eq!(
            native.returns_json(),
            BTreeMap::from([("result".into(), json!(expected))])
        );
        assert_eq!(
            native.after.state,
            create_state(&plan, &BTreeMap::from([("total".into(), json!(expected))])).unwrap()
        );
    }
}

#[test]
#[ignore = "requires fresh FiniteRangeBoundaryControls artifacts"]
fn finite_range_boundary_controls_prepare_and_check() -> anyhow::Result<()> {
    let root = std::path::PathBuf::from(std::env::var("NOCTIUM_RANGE_BOUNDARY_DIR")?);
    for (entry, calls, expected) in [
        ("nonEmptyRange", &[(1u32, 0u32), (2, 1)][..], "3"),
        ("equalRange", &[][..], "0"),
    ] {
        let stem = format!("FiniteRangeBoundaryControls.{entry}");
        let impact = std::fs::read_to_string(root.join(format!("{stem}.impact.json")))?;
        let circuit_bytes = std::fs::read(root.join(format!("{stem}.zkir")))?;
        let control = root.join(format!("{stem}.witness.control.json"));
        let binding = root.join(format!("{stem}.witness.json"));
        let plan: Plan = serde_json::from_str(&impact)?;
        assert_eq!(
            plan.target.as_deref(),
            Some("midnight-ledger-10-zkir-4.0.0-rc.2")
        );
        let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))]))?;
        let source_inputs = BTreeMap::from([
            ("enabled".into(), json!(true)),
            ("expected".into(), json!(expected)),
        ]);
        let (inputs, plan, circuit) = if calls.is_empty() {
            assert!(!control.try_exists()?);
            assert!(!binding.try_exists()?);
            let circuit = crate::load_circuit(circuit_bytes.as_slice())?;
            (source_inputs, plan, circuit)
        } else {
            let attempt = "1".repeat(64);
            let (mut execution, plan, circuit) = source_execution(
                &impact,
                &circuit_bytes,
                &std::fs::read(control)?,
                &std::fs::read(binding)?,
                source_inputs,
                &initial,
                range_context(&attempt),
            );
            for (index, before) in calls {
                let pending = execution.advance()?;
                assert_eq!(pending["status"], "need_host");
                let request = &pending["request"];
                assert_eq!(request["name"], "step");
                assert_eq!(
                    execution.private_request()?["arguments"],
                    json!({"index":index.to_string(),"before":before.to_string()})
                );
                execution.resume_typed(serde_json::from_value(json!({
                    "protocolVersion":2,"requestId":request["requestId"],"attemptId":attempt,
                    "operation":request["operation"],"capability":request["capability"],"schema":request["schema"],
                    "outcome":"value","value":index.to_string()
                }))?)?;
            }
            let completed = execution.advance()?;
            assert_eq!(completed["status"], "completed");
            assert_eq!(completed["result"], expected);
            let relation = serde_json::from_slice(&circuit_bytes)?;
            let inputs = complete_native_inputs(execution.session.as_mut().unwrap(), &relation);
            (inputs, plan, circuit)
        };
        let native = advance_native(&plan, &circuit, &initial, &inputs);
        assert_eq!(
            native.returns_json(),
            BTreeMap::from([("result".into(), json!(expected))])
        );
        assert_eq!(
            native.after.state,
            create_state(&plan, &BTreeMap::from([("total".into(), json!(expected))]))?
        );
    }

    // The 1025th calculated local is 1025. Omitting the final block would
    // accept both inputs, and extending the range would reject both.
    let stem = "FiniteRangeBoundaryControls.checkRange";
    let plan: Plan =
        serde_json::from_slice(&std::fs::read(root.join(format!("{stem}.impact.json")))?)?;
    let circuit = crate::load_circuit(std::fs::File::open(root.join(format!("{stem}.zkir")))?)?;
    let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))]))?;
    let input = |value: u64| BTreeMap::from([("forbidden".into(), json!(value.to_string()))]);
    let accepted = advance_native(&plan, &circuit, &initial, &input(1026));
    assert_eq!(accepted.returns_json()["result"], "1026");
    assert_eq!(
        accepted.after.state,
        create_state(&plan, &BTreeMap::from([("total".into(), json!("1026"))]))?
    );
    let rejected = crate::prepare(
        &plan,
        &input(1025),
        &initial,
        &ledger::structure::INITIAL_PARAMETERS,
        Default::default(),
    )?;
    refused(
        rejected.preimage.check(circuit.as_ir()),
        "Failed direct assertion",
    );
    Ok(())
}
