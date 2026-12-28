use super::ledger_tests::{advance_native, complete_native_inputs, source_execution};
use super::*;
use crate::refusal::refused;
use crate::{Plan, control::TypedResponse, create_state, load_circuit};
use coin_structure::contract::ContractAddress;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn root() -> PathBuf {
    PathBuf::from(
        std::env::var_os("NOCTIUM_NESTED_WITNESS_RANGE_DIR")
            .expect("set NOCTIUM_NESTED_WITNESS_RANGE_DIR to fresh nested range artifacts"),
    )
}

fn host_context(attempt: &str) -> host::Context {
    serde_json::from_value(json!({
        "protocolVersion": 1,
        "namespace": "noctium",
        "baseRevision": "r0",
        "attemptId": attempt,
        "capabilities": [
            {"id": "visit", "namespace": "noctium", "keyPrefix": "lookup/",
             "operations": ["noctium.nested-visit.v1"]},
            {"id": "commit", "namespace": "noctium", "keyPrefix": "claims/",
             "operations": [host::CAS]}
        ],
        "operations": [{
            "operation": "noctium.nested-visit.v1",
            "argumentSchema": {"row":"Native", "column":"Native"},
            "resultSchema": "Native"
        }],
        "providers": [{
            "input": "visit", "operation": "noctium.nested-visit.v1",
            "capability": "visit", "arguments": {}
        }],
        "commitCapability": "commit"
    }))
    .unwrap()
}

fn reply(request: &Json, attempt: &str, value: &str) -> TypedResponse {
    serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value
    }))
    .unwrap()
}

#[test]
#[ignore = "requires fresh NestedWitnessRange artifacts in NOCTIUM_NESTED_WITNESS_RANGE_DIR"]
fn nested_witness_range_orders_selected_pairs_and_checks_result() {
    let root = root();
    for (entry, expected_pairs, expected_total) in [
        ("selected", &[(0u64, 0u64), (0, 2), (1, 1)][..], "16"),
        ("emptyInner", &[][..], "0"),
    ] {
        let stem = format!("NestedWitnessRange.{entry}");
        let impact = fs::read_to_string(root.join(format!("{stem}.impact.json"))).unwrap();
        let circuit = fs::read(root.join(format!("{stem}.zkir"))).unwrap();
        let plan: Plan = serde_json::from_str(&impact).unwrap();
        let initial = create_state(&plan, &BTreeMap::from([("total".into(), json!("0"))])).unwrap();
        if entry == "emptyInner" {
            assert!(!root.join(format!("{stem}.witness.control.json")).exists());
            assert!(plan.circuit.inputs.is_empty());
            let relation = load_circuit(&circuit[..]).unwrap();
            let native = crate::prepare(
                &plan,
                &BTreeMap::new(),
                &initial,
                &ledger::structure::INITIAL_PARAMETERS,
                ContractAddress::default(),
            )
            .unwrap();
            assert_eq!(
                crate::check(&native, &relation).unwrap(),
                native.activity_schedule
            );
            assert_eq!(native.returns_json()["result"], "0");
            assert_eq!(native.after.state, initial);
            continue;
        }
        let control = fs::read(root.join(format!("{stem}.witness.control.json"))).unwrap();
        let binding = fs::read(root.join(format!("{stem}.witness.json"))).unwrap();
        let attempt = "c".repeat(64);
        let (mut execution, plan, relation) = source_execution(
            &impact,
            &circuit,
            &control,
            &binding,
            BTreeMap::new(),
            &initial,
            host_context(&attempt),
        );

        let mut seen = Vec::new();
        loop {
            let status = execution.advance().unwrap();
            if status["status"] == "completed" {
                assert_eq!(status["result"], expected_total);
                break;
            }
            assert_eq!(status["status"], "need_host");
            let request = &status["request"];
            assert_eq!(request["name"], "visit");
            assert_eq!(request["schema"], "Native");
            assert_eq!(
                request["arguments"],
                json!([
                    {"name":"row","type":"Native"},
                    {"name":"column","type":"Native"}
                ])
            );
            let private = execution.private_request().unwrap();
            let row = private["arguments"]["row"]
                .as_str()
                .unwrap()
                .parse::<u64>()
                .unwrap();
            let column = private["arguments"]["column"]
                .as_str()
                .unwrap()
                .parse::<u64>()
                .unwrap();
            seen.push((row, column));
            assert_eq!(seen.as_slice(), &expected_pairs[..seen.len()]);
            let value = row * 10 + column + 1;
            execution
                .resume_typed(reply(request, &attempt, &value.to_string()))
                .unwrap();
        }
        assert_eq!(seen.as_slice(), expected_pairs);
        let session = execution.session.as_mut().unwrap();
        let relation_json: Json = serde_json::from_slice(&circuit).unwrap();
        let native_inputs = complete_native_inputs(session, &relation_json);
        let mut native = advance_native(&plan, &relation, &initial, &native_inputs);
        assert_eq!(native.returns_json()["result"], expected_total);
        assert_eq!(
            native.after.state,
            create_state(
                &plan,
                &BTreeMap::from([("total".into(), json!(expected_total))])
            )
            .unwrap()
        );
        if entry == "selected" {
            let binding_json: Json = serde_json::from_slice(&binding).unwrap();
            let first_visit = binding_json["calls"]
                .as_array()
                .unwrap()
                .iter()
                .find(|call| call["name"] == "visit")
                .expect("binding lists the first visit");
            assert_eq!(first_visit["resultType"], "Native");
            let result_fields = first_visit["inputs"].as_array().unwrap();
            assert_eq!(result_fields.len(), 1);
            let result_name = result_fields[0].as_str().unwrap();
            assert_eq!(native_inputs[result_name], "1");

            let private_inputs: Vec<_> = plan
                .circuit
                .inputs
                .iter()
                .filter(|input| {
                    input.visibility == "private" && !plan.call_inputs.contains(&input.name)
                })
                .collect();
            assert!(private_inputs.iter().all(|input| input.ty == "Native"));
            assert_eq!(
                private_inputs.len(),
                native.preimage.private_transcript.len()
            );
            let visit_slot = private_inputs
                .iter()
                .position(|input| input.name == result_name)
                .expect("visit result is a private transcript input");
            assert_eq!(
                native.preimage.private_transcript[visit_slot],
                Fr::from(1u64)
            );
            native.preimage.private_transcript[visit_slot] = Fr::from(99u64);
            refused(
                native.preimage.check(relation.as_ir()),
                "Failed direct assertion",
            );

            let bad_attempt = "d".repeat(64);
            let (mut bad, _, _) = source_execution(
                &impact,
                &circuit,
                &control,
                &binding,
                BTreeMap::new(),
                &initial,
                host_context(&bad_attempt),
            );
            let first = bad.advance().unwrap();
            assert_eq!(first["status"], "need_host");
            assert_eq!(
                bad.private_request().unwrap()["arguments"],
                json!({"row":"0", "column":"0"})
            );
            bad.resume_typed(reply(&first["request"], &bad_attempt, "99"))
                .unwrap();
            assert_eq!(bad.advance().unwrap()["status"], "failed");
        } else {
            assert!(native.preimage.private_transcript.is_empty());
        }
    }
}
