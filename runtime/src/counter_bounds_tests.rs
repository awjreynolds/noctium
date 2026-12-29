use crate::refusal::refused;
use crate::{Db, Execution, Expr, Instruction, Plan, create_state, prepare, profile};
use anyhow::Result;
use coin_structure::contract::ContractAddress;
use ledger::structure::INITIAL_PARAMETERS;
use onchain_runtime::context::QueryContext;
use onchain_runtime::state::ChargedState;
use serde_json::json;
use std::collections::BTreeMap;
use transient_crypto::curve::Fr;
use transient_crypto::repr::FieldRepr;

const UINT64: &str = "UIntRange<18446744073709551616>";

fn plan(op: &str) -> Plan {
    serde_json::from_value(json!({
        "schemaVersion":2,
        "target":profile::NAME,
        "targetProfile":profile::target_json(),
        "entrypoint":"bound",
        "circuit":{"inputs":[
            {"name":"limit", "type":UINT64, "visibility":"private"},
            {"name":"enabled", "type":"Bool", "visibility":"private"}
        ], "outputs":[], "sharedBindings":[]},
        "state":[{"name":"total", "kind":{"tree":{"counter":true}}}],
        "constructor":{"parameters":[],"initializers":[]},
        "operations":[{"op":"guarded","guard":{"tag":"reference","name":"enabled"},
            "operation":{"op":op, "slot":0, "keys":[],
                "threshold":{"tag":"reference", "name":"limit"}}}],
        "reads":[]
    }))
    .unwrap()
}

fn state(plan: &Plan, value: u64) -> ChargedState<Db> {
    create_state(
        plan,
        &BTreeMap::from([("total".into(), json!(value.to_string()))]),
    )
    .unwrap()
}

fn run(plan: &Plan, before: u64, limit: u128, enabled: bool) -> Result<Execution> {
    prepare(
        plan,
        &BTreeMap::from([
            ("limit".into(), json!(limit.to_string())),
            ("enabled".into(), json!(enabled)),
        ]),
        &state(plan, before),
        &INITIAL_PARAMETERS,
        ContractAddress::default(),
    )
}

fn check_bound(op: &str, pick: fn(u64, u64) -> u64) {
    let p = plan(op);
    for limit in [0u64, 7, u64::MAX] {
        let prepared = run(&p, 5, limit.into(), true).unwrap();
        assert_eq!(
            prepared.after.state.get_ref(),
            state(&p, pick(5, limit)).get_ref()
        );
        assert!(prepared.preimage.public_transcript_outputs.is_empty());
        let mut shape = Vec::new();
        for operation in &prepared.program {
            let mut words = Vec::new();
            operation.field_repr(&mut words);
            shape.push(Some(words.len()));
        }
        let inactive = run(&p, 5, limit.into(), false).unwrap();
        assert_eq!(inactive.activity_schedule, shape);
        assert_eq!(inactive.after.state.get_ref(), state(&p, 5).get_ref());
        for current in [0, 7, 11, u64::MAX] {
            let context = QueryContext::new(state(&p, current), ContractAddress::default());
            let replay = context
                .query(
                    &prepared.program,
                    None,
                    &INITIAL_PARAMETERS.cost_model.runtime_cost_model,
                )
                .unwrap();
            assert_eq!(
                replay.context.state.get_ref(),
                state(&p, pick(current, limit)).get_ref()
            );
        }
    }
    refused(
        run(&p, 5, u128::from(u64::MAX) + 1, false),
        "unsigned value outside declared type",
    );
    let mut wrong_type = p.clone();
    wrong_type.circuit.inputs[0].ty = "UIntRange<256>".into();
    refused(
        run(&wrong_type, 5, 7, true),
        "counter alignment requires UInt64",
    );
    let mut wrong_path = p.clone();
    wrong_path.state[0].kind = json!({"tree":{"scalar":"Native"}});
    refused(
        run(&wrong_path, 5, 7, true),
        "counter comparison path schema mismatch",
    );
    let mut observed = p;
    observed.operations.extend([
        Instruction::Dup,
        Instruction::Index {
            slot: 0,
            push_path: false,
            key: None,
        },
        Instruction::Popeq {
            expression: Expr::Reference {
                name: "current".into(),
            },
            alignment: "u64".into(),
        },
    ]);
    observed
        .reads
        .push(serde_json::from_value(json!({"name":"current","type":UINT64})).unwrap());
    for (before, limit) in [(3u64, 7u64), (9, 7)] {
        let checked = run(&observed, before, limit.into(), true).unwrap();
        assert_eq!(
            checked.preimage.public_transcript_outputs,
            vec![Fr::from(pick(before, limit))]
        );
    }
}

#[test]
fn raise_to_rechecks_the_live_counter_without_a_bound_read() {
    check_bound("counterRaiseTo", u64::max);
}

#[test]
fn lower_to_rechecks_the_live_counter_without_a_bound_read() {
    check_bound("counterLowerTo", u64::min);
}
