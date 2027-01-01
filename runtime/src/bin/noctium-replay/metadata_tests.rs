use super::replay_limits;
use serde_json::json;

#[test]
fn opaque_storage_requires_the_exact_marker() {
    let mut kind = json!({"opaqueString": true});
    let accepted = |kind| replay_limits(&json!({"state": [{"kind": kind}]})).is_empty();
    assert!(accepted(kind.clone()));
    for field in kind.as_object().unwrap().keys() {
        for changed in [json!(false), json!(1), json!("true"), json!(null)] {
            let mut altered = kind.clone();
            altered[field] = changed;
            assert!(!accepted(altered));
        }
        let mut missing = kind.clone();
        missing.as_object_mut().unwrap().remove(field);
        assert!(!accepted(missing));
    }
    kind["unexpected"] = json!(true);
    assert!(!accepted(kind));
}

#[test]
fn ledger_refusal_requires_the_recorded_operation_field_and_occurrence() {
    use super::{Instruction, LedgerFailure, LedgerRefusal, Plan, RefusalSite, bare};
    let plan: Plan = serde_json::from_str(include_str!(
        "../../../tests/fixtures/native-counter/321/NativeCounter.bump.impact.json"
    ))
    .unwrap();
    let additions: Vec<_> = plan
        .operations
        .iter()
        .enumerate()
        .filter(|(_, step)| matches!(bare(step), Instruction::AddImmediate { .. }))
        .map(|(i, _)| i)
        .collect();
    let [_, second] = additions[..] else {
        panic!("expected two increments")
    };
    let matches = |kind, field: &str, number| {
        let site = RefusalSite {
            field: field.into(),
            number,
        };
        LedgerRefusal {
            kind,
            site,
            later_assertions: 0,
        }
        .step(&plan)
            == Some(second)
    };
    assert!(matches(LedgerFailure::CounterOverflow, "epochs", 2));
    assert!(!matches(LedgerFailure::CounterOverflow, "total", 2));
    assert!(!matches(LedgerFailure::CounterOverflow, "epochs", 1));
    assert!(!matches(LedgerFailure::MissingSizeParent, "epochs", 2));
}
