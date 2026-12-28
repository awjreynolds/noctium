#[path = "common/refusal.rs"]
mod refusal;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{
    Expr, Plan, check,
    control::{InvocationTarget, Session, TypedResponse},
    create_state,
    host::{self, Capability, Context, Limits, Operation, Provider},
    load_circuit, prepare,
};
use refusal::refused;
use serde_json::{Value as Json, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn context(control: &Json, attempt_id: &str) -> Context {
    let mut capabilities = vec![Capability {
        id: "commit".into(),
        namespace: "noctium".into(),
        key_prefix: "noctium/".into(),
        operations: vec![host::CAS.into()],
    }];
    let mut operations = Vec::new();
    let mut providers = Vec::new();
    for witness in control["witnesses"].as_array().unwrap() {
        let name = witness["name"].as_str().unwrap().to_owned();
        let operation = witness["operation"].as_str().unwrap().to_owned();
        let capability = witness["capability"].as_str().unwrap().to_owned();
        capabilities.push(Capability {
            id: capability.clone(),
            namespace: "noctium".into(),
            key_prefix: "noctium/".into(),
            operations: vec![operation.clone()],
        });
        operations.push(Operation {
            operation: operation.clone(),
            argument_schema: BTreeMap::new(),
            result_schema: witness["resultType"].as_str().unwrap().to_owned(),
        });
        providers.push(Provider {
            input: name,
            operation,
            capability,
            arguments: BTreeMap::new(),
        });
    }
    Context {
        protocol_version: 1,
        namespace: "noctium".into(),
        base_revision: "r0".into(),
        attempt_id: attempt_id.into(),
        capabilities,
        operations,
        providers,
        commit_capability: "commit".into(),
        limits: Limits::default(),
    }
}

fn session(
    control: &Json,
    choice: bool,
    first: bool,
    second: bool,
    attempt_id: &str,
) -> anyhow::Result<Session> {
    let binding = control["binding"].as_str().unwrap();
    let pin = hex::encode(Sha256::digest(binding.as_bytes()));
    Ok(Session::from_json_with_invocation_target(
        control.clone(),
        BTreeMap::from([
            ("choice".into(), json!(choice)),
            ("firstAllowed".into(), json!(first)),
            ("secondAllowed".into(), json!(second)),
        ]),
        context(control, attempt_id),
        Some(&pin),
        Some(InvocationTarget {
            contract_address: "a".repeat(64),
            entrypoint: "compare".into(),
        }),
    )?)
}

fn reply(request: &Json, attempt_id: &str, value: &str) -> anyhow::Result<TypedResponse> {
    Ok(serde_json::from_value(json!({
        "protocolVersion": 2,
        "requestId": request["requestId"],
        "attemptId": attempt_id,
        "outcome": "value",
        "operation": request["operation"],
        "capability": request["capability"],
        "schema": request["schema"],
        "value": value,
    }))?)
}

#[test]
#[ignore = "requires fresh SelectedRecordAssertion artifacts in NOCTIUM_SELECTED_RECORD_ASSERTION_DIR"]
fn selected_record_assertion_runs_only_the_chosen_effect_and_binds_result() -> anyhow::Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_SELECTED_RECORD_ASSERTION_DIR")
            .expect("NOCTIUM_SELECTED_RECORD_ASSERTION_DIR"),
    );
    let stem = "SelectedRecordAssertion.compare";
    let control: Json = serde_json::from_slice(&fs::read(
        directory.join(format!("{stem}.witness.control.json")),
    )?)?;
    let binding: Json = serde_json::from_str(control["binding"].as_str().unwrap())?;
    let plan: Plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json")))?)?;
    let circuit = load_circuit(fs::File::open(directory.join(format!("{stem}.zkir")))?)?;
    assert_eq!(binding["calls"].as_array().unwrap().len(), 2);
    assert_eq!(binding["circuitOutputs"].as_array().unwrap().len(), 1);
    assert!(binding["types"].as_array().unwrap().iter().any(|ty| {
        let layout = &ty["schema"]["layout"];
        layout["id"] == "SelectedRecordAssertion.Outer"
            && layout["fields"][0]["name"] == "nested"
            && layout["fields"][0]["layout"]["id"] == "SelectedRecordAssertion.Inner"
            && layout["fields"][1]["name"] == "marker"
    }));
    assert!(plan.return_views.is_empty());
    let initial = create_state(&plan, &BTreeMap::new())?;

    for (index, choice, first, second, provider, amount) in [
        (1, true, true, false, "markLeft", "7"),
        (2, false, false, true, "markRight", "9"),
    ] {
        let attempt_id = format!("{index:064x}");
        let mut invocation = session(&control, choice, first, second, &attempt_id)?;
        let pending = invocation.advance()?;
        assert_eq!(pending["status"], "need_host");
        assert_eq!(
            pending["request"]["name"],
            format!("SelectedRecordAssertion.{provider}")
        );
        invocation.resume_typed(reply(&pending["request"], &attempt_id, amount)?)?;
        let completed = invocation.advance()?;
        assert_eq!(completed["status"], "completed");
        assert_eq!(completed["result"], amount);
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
        assert_eq!(
            execution.returns_json(),
            BTreeMap::from([("result".into(), json!(amount))])
        );
        let public_fields = &execution.preimage.public_transcript_inputs;
        assert_eq!(public_fields.len(), 27);
        for (slot, value) in [(4, choice), (13, first), (22, second)] {
            assert_eq!(public_fields[slot], Fr::from(u64::from(value)));
            assert_eq!(public_fields[slot + 4], Fr::from(u64::from(value)));
        }
        let mut changed_condition = prepare(
            &plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        let selected_condition_slot = if choice { 13 } else { 22 };
        changed_condition.preimage.public_transcript_inputs[selected_condition_slot] =
            Fr::from(0u64);
        changed_condition.preimage.public_transcript_inputs[selected_condition_slot + 4] =
            Fr::from(0u64);
        refused(
            changed_condition.preimage.check(circuit.as_ir()),
            "Public transcript input mismatch",
        );
        let mut changed_plan = plan.clone();
        changed_plan.returns[0].expression = Expr::Constant { value: "8".into() };
        let changed_result = prepare(
            &changed_plan,
            &inputs,
            &initial,
            &ledger::structure::INITIAL_PARAMETERS,
            ContractAddress::default(),
        )?;
        refused(
            changed_result.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }

    for (choice, first, second, message) in [
        (true, false, true, "left record denied"),
        (false, true, false, "right record denied"),
    ] {
        let mut invocation = session(&control, choice, first, second, &"f".repeat(64))?;
        let failed = invocation.advance()?;
        assert_eq!(failed["status"], "failed");
        assert_eq!(failed["error"]["message"], message);
    }
    Ok(())
}
