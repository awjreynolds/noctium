#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::{hash::HashOutput, time::Timestamp};
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use noctium_runtime::{
    CheckedCircuit, Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    check, create_state, load_circuit, prepare_with_context,
};
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use rand::rngs::OsRng;
use refusal::refused;
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

fn load(directory: &std::path::Path, stem: &str) -> (Plan, CheckedCircuit) {
    let plan =
        serde_json::from_slice(&fs::read(directory.join(format!("{stem}.impact.json"))).unwrap())
            .unwrap();
    let circuit = load_circuit(
        fs::read(directory.join(format!("{stem}.zkir")))
            .unwrap()
            .as_slice(),
    )
    .unwrap();
    (plan, circuit)
}

fn inputs(cutoff: u64, enabled: bool) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("cutoff".into(), json!(cutoff.to_string())),
        ("enabled".into(), json!(enabled)),
    ])
}

fn caller_inputs(
    cutoff: u64,
    enabled: bool,
    target: ContractAddress,
    before: bool,
    after: bool,
) -> BTreeMap<String, Json> {
    let mut values = inputs(cutoff, enabled);
    values.insert(
        "target".into(),
        json!({"kind":"bytes", "values":target.0.0}),
    );
    values.insert("opening".into(), json!("101"));
    values.insert("expectedBefore".into(), json!(before));
    values.insert("expectedAfter".into(), json!(after));
    values
}

#[test]
#[ignore = "requires fresh StrictBlockTimeCall artifacts"]
fn strict_callee_result_binds_checked_claim_and_shared_clock() {
    let directory = PathBuf::from(
        env::var_os("NOCTIUM_STRICT_BLOCK_TIME_CALL_DIR")
            .expect("fresh artifacts in NOCTIUM_STRICT_BLOCK_TIME_CALL_DIR"),
    );
    let (caller_plan, caller_circuit) = load(&directory, "StrictTimeCaller.claim");
    let (callee_plan, callee_circuit) = load(&directory, "StrictTimeCallee.observe");
    let caller_address = ContractAddress(HashOutput([11; 32]));
    let callee_address = ContractAddress(HashOutput([22; 32]));
    let caller_state = create_state(&caller_plan, &BTreeMap::new()).unwrap();
    let callee_state = create_state(&callee_plan, &BTreeMap::new()).unwrap();
    let context = |state, address, time| {
        let mut context = QueryContext::new(state, address);
        context.call_context.tblock = Timestamp::from_secs(time);
        context.call_context.tblock_err = 3;
        context
    };
    let params = &INITIAL_PARAMETERS;

    for (time, enabled, before, after) in [
        (9, true, true, false),
        (10, true, false, false),
        (11, true, false, true),
        (11, false, false, false),
    ] {
        let caller_context = context(caller_state.clone(), caller_address, time);
        let callee_context = context(callee_state.clone(), callee_address, time);
        let caller = prepare_with_context(
            &caller_plan,
            &caller_inputs(10, enabled, callee_address, before, after),
            caller_context.clone(),
            params,
        )
        .unwrap();
        let callee = prepare_with_context(
            &callee_plan,
            &inputs(10, enabled),
            callee_context.clone(),
            params,
        )
        .unwrap();
        assert_eq!(
            check(&caller, &caller_circuit).unwrap(),
            caller.activity_schedule
        );
        assert_eq!(
            check(&callee, &callee_circuit).unwrap(),
            callee.activity_schedule
        );
        assert_eq!(callee.returns_json()["beforeCutoff"], json!(before));
        assert_eq!(callee.returns_json()["afterCutoff"], json!(after));
        assert_eq!(callee.after.state, callee_state);
        let parent = CheckedNativeCall {
            execution: &caller,
            circuit: &caller_circuit,
            initial_context: caller_context,
            entry_point: EntryPointBuf(b"claim".to_vec()),
            communication_commitment_rand: Fr::from(73u64),
        };
        let child = CheckedNativeCall {
            execution: &callee,
            circuit: &callee_circuit,
            initial_context: callee_context,
            entry_point: EntryPointBuf(b"observe".to_vec()),
            communication_commitment_rand: Fr::from(101u64),
        };
        let calls = [parent, child];
        let intent = assemble_checked_calls(
            if enabled { &calls[..] } else { &calls[..1] },
            params,
            1_800_000_000,
            &mut OsRng,
        )
        .unwrap();
        assert_eq!(intent.actions.len(), if enabled { 2 } else { 1 });

        if time == 9 && enabled {
            let stale_context = context(callee_state.clone(), callee_address, 10);
            refused(
                stale_context.query(&callee.program, None, &params.cost_model.runtime_cost_model),
                "mismatch between expected",
            );
            let stale_child = CheckedNativeCall {
                execution: &callee,
                circuit: &callee_circuit,
                initial_context: stale_context,
                entry_point: EntryPointBuf(b"observe".to_vec()),
                communication_commitment_rand: Fr::from(101u64),
            };
            refused(
                assemble_checked_calls(
                    &[
                        CheckedNativeCall {
                            execution: &caller,
                            circuit: &caller_circuit,
                            initial_context: context(caller_state.clone(), caller_address, 9),
                            entry_point: EntryPointBuf(b"claim".to_vec()),
                            communication_commitment_rand: Fr::from(73u64),
                        },
                        stale_child,
                    ],
                    params,
                    1_800_000_000,
                    &mut OsRng,
                ),
                "native execution does not replay from the supplied context",
            );
            let wrong_claim = prepare_with_context(
                &caller_plan,
                &caller_inputs(10, true, callee_address, false, false),
                context(caller_state.clone(), caller_address, 9),
                params,
            )
            .unwrap();
            check(&wrong_claim, &caller_circuit).unwrap();
            let wrong_parent = CheckedNativeCall {
                execution: &wrong_claim,
                circuit: &caller_circuit,
                initial_context: context(caller_state.clone(), caller_address, 9),
                entry_point: EntryPointBuf(b"claim".to_vec()),
                communication_commitment_rand: Fr::from(73u64),
            };
            refused(
                assemble_checked_calls(
                    &[
                        wrong_parent,
                        CheckedNativeCall {
                            execution: &callee,
                            circuit: &callee_circuit,
                            initial_context: context(callee_state.clone(), callee_address, 9),
                            entry_point: EntryPointBuf(b"observe".to_vec()),
                            communication_commitment_rand: Fr::from(101u64),
                        },
                    ],
                    params,
                    1_800_000_000,
                    &mut OsRng,
                ),
                "contract claim has no matching later call in this intent",
            );
        }
    }
}
