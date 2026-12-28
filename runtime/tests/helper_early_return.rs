#[path = "common/refusal.rs"]
mod refusal;
use noctium_runtime::{Expr, Plan, check, create_state, load_circuit, prepare};
use refusal::refused;
use serde_json::json;
use std::collections::BTreeMap;

const PLAN: &str =
    include_str!("fixtures/helper-early-return/321/HelperEarlyReturn.evaluate.impact.json");
const CIRCUIT: &[u8] =
    include_bytes!("fixtures/helper-early-return/321/HelperEarlyReturn.evaluate.zkir");

fn inputs(early: bool, amount: u64) -> BTreeMap<String, serde_json::Value> {
    BTreeMap::from([
        ("early".into(), json!(early)),
        ("amount".into(), json!(amount.to_string())),
    ])
}

#[test]
fn typed_helper_early_return_skips_failing_continuation() {
    let plan: Plan = serde_json::from_str(PLAN).unwrap();
    let circuit = load_circuit(CIRCUIT).unwrap();
    let initial = create_state(&plan, &BTreeMap::new()).unwrap();
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    for (early, amount, expected) in [(true, 8, "17"), (false, 7, "7")] {
        let supplied = inputs(early, amount);
        let execution = prepare(&plan, &supplied, &initial, params, address).unwrap();
        check(&execution, &circuit).unwrap();
        assert_eq!(execution.after.state, initial);
        assert_eq!(execution.returns_json()["observed"], json!(expected));

        let mut altered = plan.clone();
        altered.returns[0].expression = Expr::Constant { value: "18".into() };
        let forged = prepare(&altered, &supplied, &initial, params, address).unwrap();
        refused(
            forged.preimage.check(circuit.as_ir()),
            "Communications commitment mismatch",
        );
    }

    refused(
        prepare(&plan, &inputs(false, 8), &initial, params, address),
        "helper assertion failed",
    );
}
