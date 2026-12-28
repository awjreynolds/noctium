#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::cost_model::CostDuration;
use noctium_runtime::{Execution, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::{context::QueryContext, ops::Op};
use refusal::refused;
use serde_json::json;
use std::{collections::BTreeMap, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn divided(run_within: impl Fn(u64) -> Execution) -> Option<Execution> {
    let (mut divided, mut whole) = (0, 100_000_000_000);
    if run_within(whole).fallible.is_some() {
        return None;
    }
    while whole - divided > 1 {
        let middle = divided + (whole - divided) / 2;
        if run_within(middle).fallible.is_none() {
            whole = middle;
        } else {
            divided = middle;
        }
    }
    Some(run_within(divided)).filter(|run| run.guaranteed.is_some() && run.fallible.is_some())
}

#[test]
#[ignore = "requires fresh Lean output via NOCTIUM_NATIVE_TEST_ARTIFACTS"]
fn checkpoint_binds_the_ordered_native_transcript() {
    let artifacts = PathBuf::from(std::env::var_os("NOCTIUM_NATIVE_TEST_ARTIFACTS").unwrap());
    let plan_bytes = fs::read(artifacts.join("NativeCheckpoint.apply.impact.json")).unwrap();
    let circuit_bytes = fs::read(artifacts.join("NativeCheckpoint.apply.zkir")).unwrap();
    let plan: Plan = serde_json::from_slice(&plan_bytes).unwrap();
    let circuit = load_circuit(circuit_bytes.as_slice()).unwrap();
    let state = |first: &str, second: &str| {
        create_state(
            &plan,
            &BTreeMap::from([
                ("firstMark".into(), json!(first)),
                ("secondMark".into(), json!(second)),
            ]),
        )
        .unwrap()
    };
    let initial = state("0", "0");
    let expected = state("1", "2");
    let params = &ledger::structure::INITIAL_PARAMETERS;
    let address = coin_structure::contract::ContractAddress::default();

    for enabled in [true, false] {
        let execution = prepare(
            &plan,
            &BTreeMap::from([("enabled".into(), json!(enabled))]),
            &initial,
            params,
            address,
        )
        .unwrap();
        assert_eq!(
            check(&execution, &circuit).unwrap(),
            execution.activity_schedule
        );
        assert_eq!(execution.after.state.get_ref(), expected.get_ref());
        assert_eq!(execution.returns_json()["current"], json!("2"));
        let ordered: Vec<_> = execution
            .program
            .iter()
            .filter(|op| matches!(op, Op::Ins { .. } | Op::Ckpt))
            .map(|op| matches!(op, Op::Ckpt))
            .collect();
        if enabled {
            assert_eq!(ordered, [false, true, false]);
            let mut preimage = execution.preimage;
            let marker = preimage
                .public_transcript_inputs
                .iter_mut()
                .find(|field| **field == Fr::from(0xffu64))
                .expect("the checkpoint is part of the public transcript");
            *marker = Fr::from(0u64);
            refused(
                preimage.check(circuit.as_ir()),
                "Public transcript input mismatch",
            );
        } else {
            assert_eq!(ordered, [false, false]);
            assert!(execution.activity_schedule.contains(&Some(1)));
        }
    }

    let run_within = |enabled: bool, picoseconds| {
        let mut limited = params.clone();
        limited.limits.time_to_dismiss_per_byte = CostDuration::ZERO;
        limited.limits.min_time_to_dismiss = CostDuration::from_picoseconds(picoseconds);
        prepare(
            &plan,
            &BTreeMap::from([("enabled".into(), json!(enabled))]),
            &initial,
            &limited,
            address,
        )
        .unwrap()
    };
    assert!(
        divided(|limit| run_within(false, limit)).is_none(),
        "a call without a checkpoint was divided"
    );
    let split = divided(|limit| run_within(true, limit)).expect("no time limit divides the call");
    let guaranteed = split.guaranteed.as_ref().expect("guaranteed prefix");
    let fallible = split.fallible.as_ref().expect("fallible continuation");
    assert!(matches!(
        fallible.program.iter_deref().next(),
        Some(Op::Ckpt)
    ));
    let prefix = QueryContext::new(initial, address)
        .run_transcript(guaranteed, &params.cost_model.runtime_cost_model)
        .unwrap();
    assert_eq!(prefix.context.state.get_ref(), state("1", "0").get_ref());
    assert_eq!(split.after.state.get_ref(), expected.get_ref());
    assert_eq!(check(&split, &circuit).unwrap(), split.activity_schedule);
}
