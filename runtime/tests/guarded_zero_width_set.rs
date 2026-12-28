#[path = "common/refusal.rs"]
mod refusal;
use anyhow::Result;
use base_crypto::fab::AlignedValue;
use coin_structure::contract::ContractAddress;
use noctium_runtime::{Db, Expr, Instruction, Plan, check, create_state, load_circuit, prepare};
use onchain_runtime::state::{ChargedState, StateValue};
use refusal::{refused, refused_in};
use serde_json::{Value as Json, json};
use std::{collections::BTreeMap, fs, path::PathBuf};

fn inputs(adding: bool, member: &[u8]) -> BTreeMap<String, Json> {
    BTreeMap::from([
        ("adding".into(), json!(adding)),
        (
            "memberValue".into(),
            json!({"kind":"bytes","values":member}),
        ),
    ])
}

fn snapshot(state: &ChargedState<Db>) -> Json {
    let StateValue::Array(slots) = state.get_ref() else {
        panic!("expected root state array")
    };
    let StateValue::Map(set) = slots.get(0).expect("members slot") else {
        panic!("expected root Set map")
    };
    assert!(set.size() <= 1, "Bytes0 has one possible member");
    let key: AlignedValue = [0u8; 0].into();
    let marker = set.get(&key);
    let present = marker.is_some();
    assert_eq!(present, set.size() == 1);
    if let Some(marker) = marker {
        assert!(
            matches!(&*marker, StateValue::Null),
            "Set value must be Null"
        );
    }
    json!({
        "members": if present { json!([[]]) } else { json!([]) },
        "size": set.size().to_string(),
        "empty": set.size() == 0,
    })
}

#[test]
#[ignore = "requires fresh selected-profile GuardedZeroWidthSet artifacts and pinned Compact output"]
fn guarded_zero_width_set_matches_compact_and_binds_guard() -> Result<()> {
    let directory = PathBuf::from(
        std::env::var_os("NOCTIUM_GUARDED_ZERO_WIDTH_SET_DIR")
            .expect("set NOCTIUM_GUARDED_ZERO_WIDTH_SET_DIR to fresh compiler output"),
    );
    let oracle: Json = serde_json::from_slice(&fs::read(
        std::env::var_os("NOCTIUM_GUARDED_ZERO_WIDTH_SET_COMPACT")
            .expect("set NOCTIUM_GUARDED_ZERO_WIDTH_SET_COMPACT to pinned runner output"),
    )?)?;
    assert_eq!(oracle["compact"], "0.38.0 (d542da7d7 2026-12-18)");
    assert_eq!(oracle["runtime"], "0.23.0");
    assert_eq!(oracle["oneByte"], "rejected-before-write");
    let steps = oracle["steps"]
        .as_array()
        .expect("Compact guarded insertion steps");
    assert_eq!(steps.len(), 3);

    let plan: Plan = serde_json::from_slice(&fs::read(
        directory.join("GuardedZeroWidthSet.update.impact.json"),
    )?)?;
    let circuit = load_circuit(fs::File::open(
        directory.join("GuardedZeroWidthSet.update.zkir"),
    )?)?;
    assert_eq!(plan.state.len(), 1);
    assert_eq!(plan.state[0].name, "members");
    assert_eq!(plan.returns.len(), 2);
    let guarded = plan.operations.iter().filter(|operation| matches!(
        operation, Instruction::Guarded { guard: Expr::Reference { name }, .. } if name == "adding"
    )).count();
    assert_eq!(
        guarded, 5,
        "Impact binds each Set insertion operation to adding"
    );
    assert!(plan.operations.iter().any(|operation| matches!(
        operation,
        Instruction::Guarded { operation, .. } if matches!(operation.as_ref(), Instruction::Insert { n: 2 })
    )));

    let parameters = &ledger::structure::INITIAL_PARAMETERS;
    let address = ContractAddress::default();
    let mut state = create_state(&plan, &BTreeMap::from([("members".into(), json!([]))]))?;
    for (index, name, adding) in [
        (0, "skip", false),
        (1, "insert", true),
        (2, "reinsert", true),
    ] {
        assert_eq!(steps[index]["name"], name);
        assert_eq!(steps[index]["adding"], adding);
        let before = state.clone();
        let execution = prepare(&plan, &inputs(adding, &[]), &state, parameters, address)?;
        assert_eq!(check(&execution, &circuit)?, execution.activity_schedule);
        let returns = execution.returns_json();
        assert_eq!(
            json!([returns["containsMember"], returns["memberCount"]]),
            steps[index]["result"],
            "{name} bound result",
        );
        state = execution.after.state;
        assert_eq!(
            snapshot(&state),
            steps[index]["snapshot"],
            "{name} exact Set state"
        );
        if name != "insert" {
            assert_eq!(state, before, "{name} must preserve native state");
        }
    }

    let initial = create_state(&plan, &BTreeMap::from([("members".into(), json!([]))]))?;
    refused(
        prepare(&plan, &inputs(true, &[7]), &initial, parameters, address),
        "invalid input 'memberValue': byte input length mismatch",
    );
    assert_eq!(
        snapshot(&initial),
        json!({"members": [], "size": "0", "empty": true})
    );

    let mut changed_guard = plan.clone();
    for operation in &mut changed_guard.operations {
        if let Instruction::Guarded { guard, .. } = operation {
            *guard = Expr::Bool { value: true };
        }
    }
    let altered = prepare(
        &changed_guard,
        &inputs(false, &[]),
        &initial,
        parameters,
        address,
    )?;
    refused_in(
        "changed guard must reject in ZKIR check",
        altered.preimage.check(circuit.as_ir()),
        "Public transcript input mismatch",
    );

    let mut changed_result = plan.clone();
    changed_result.returns[0].expression = Expr::Bool { value: true };
    let altered = prepare(
        &changed_result,
        &inputs(false, &[]),
        &initial,
        parameters,
        address,
    )?;
    refused_in(
        "changed result must reject in ZKIR check",
        altered.preimage.check(circuit.as_ir()),
        "Communications commitment mismatch",
    );
    Ok(())
}
