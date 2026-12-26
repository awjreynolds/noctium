#[path = "common/refusal.rs"]
mod refusal;
use base_crypto::time::Timestamp;
use coin_structure::contract::ContractAddress;
use ledger::structure::{ContractAction, INITIAL_PARAMETERS};
use noctium_runtime::{
    Plan,
    assembly::{CheckedNativeCall, assemble_checked_calls},
    create_state, prepare_with_context,
    zkir::IrSource,
};
use onchain_runtime::{context::QueryContext, state::EntryPointBuf};
use rand::rngs::OsRng;
use refusal::{refused, refused_in};
use serde_json::json;
use std::{collections::BTreeMap, env, fs, path::PathBuf};
use transient_crypto::curve::Fr;

#[test]
#[ignore = "requires freshly emitted partial checkpoint artifacts"]
fn a_call_prepared_after_its_cutoff_is_refused_without_a_transaction() {
    let directory = PathBuf::from(env::var_os("NOCTIUM_CHECKPOINT_CUTOFF_DIR").unwrap());
    let artifact =
        |kind| fs::read(directory.join(format!("NativeCheckpointPartial.apply.{kind}"))).unwrap();
    let plan: Plan = serde_json::from_slice(&artifact("impact.json")).unwrap();
    let circuit = IrSource::load(&artifact("zkir")[..]).unwrap();
    let cutoff = 1_900_000_000;
    let parameters = &INITIAL_PARAMETERS;
    let cost = &parameters.cost_model.runtime_cost_model;
    let marks = BTreeMap::from([
        ("firstMark".into(), json!("0")),
        ("secondMark".into(), json!("0")),
    ]);
    let state = create_state(&plan, &marks).unwrap();
    let context = |time| {
        let mut context = QueryContext::new(state.clone(), ContractAddress::default());
        context.call_context.tblock = Timestamp::from_secs(time);
        context
    };
    let inputs = BTreeMap::from([("cutoff".into(), json!(cutoff.to_string()))]);
    let prepared = |time| prepare_with_context(&plan, &inputs, context(time), parameters).unwrap();
    let assembled = |time| {
        let call = CheckedNativeCall {
            execution: &prepared(time),
            circuit: &circuit,
            initial_context: context(time),
            entry_point: EntryPointBuf(b"apply".to_vec()),
            communication_commitment_rand: Fr::from(7u64),
        };
        assemble_checked_calls(&[call], parameters, cutoff + 600, &mut OsRng)
    };

    let intent = assembled(cutoff - 1).unwrap();
    assert_eq!(intent.actions.len(), 1);
    let Some(ContractAction::Call(call)) = intent.actions.iter_deref().next() else {
        panic!("expected the timed call");
    };
    let prefix = context(cutoff)
        .run_transcript(call.guaranteed_transcript.as_ref().unwrap(), cost)
        .unwrap();
    refused(
        prefix
            .context
            .run_transcript(call.fallible_transcript.as_ref().unwrap(), cost),
        "mismatch between expected",
    );

    for late in [cutoff, cutoff + 1] {
        refused_in(
            late,
            prepared(late).preimage.check(&circuit),
            "Failed direct assertion",
        );
        refused_in(
            late,
            assembled(late),
            "native circuit assertion or preimage check failed",
        );
    }
}
