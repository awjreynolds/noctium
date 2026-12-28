#[path = "refusal.rs"]
mod refusal;
use noctium_runtime::{CheckedCircuit, Db, Execution, Plan, check, prepare};
use refusal::refused_in;
use serde_json::Value;
use std::collections::BTreeMap;

/// Substitute exactly one same-typed result. First check the altered return against
/// the unmodified relation, then restore the original communication commitment.
pub fn reject_substitution(
    plan: &Plan,
    inputs: &BTreeMap<String, Value>,
    initial: &onchain_runtime::state::ChargedState<Db>,
    original: &Execution,
    relation: &CheckedCircuit,
    target: &str,
    replacement: &str,
) -> anyhow::Result<()> {
    let mut changed = plan.clone();
    let source = plan.returns.iter().find(|r| r.name == replacement).unwrap();
    let result = changed
        .returns
        .iter_mut()
        .find(|r| r.name == target)
        .unwrap();
    assert_eq!(source.ty, result.ty);
    result.expression = source.expression.clone();
    let mut altered = prepare(
        &changed,
        inputs,
        initial,
        &ledger::structure::INITIAL_PARAMETERS,
        coin_structure::contract::ContractAddress::default(),
    )?;
    let mut expected = original.returns_json();
    let value = expected[replacement].clone();
    assert_ne!(expected[target], value, "{target}");
    expected.insert(target.into(), value);
    assert_eq!(altered.returns_json(), expected);
    refused_in(
        format_args!("{target} substituted in relation"),
        altered.preimage.check(relation.as_ir()),
        "Communications commitment mismatch",
    );
    altered.preimage.communications_commitment = original.preimage.communications_commitment;
    let error = check(&altered, relation).unwrap_err();
    assert!(
        error.to_string().contains("committed communication"),
        "{target}: {error}"
    );
    Ok(())
}
